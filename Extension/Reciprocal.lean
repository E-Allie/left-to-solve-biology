import Extension.PassTables

/-!
Rescale all three multiplier parameters by the reciprocal clearance ρ.
For low frequencies the only quadratic dependence on ρ can be lowered
by a tangent, leaving an affine test. At high frequencies use the full
positive constant term in the diagonal when bounding all phases.
-/
open Real
namespace Bio.glucose_insulin_sdm_global_stability.Sector

noncomputable def rhoForm (n C μ ρ θ σ : ℝ) :=
  (3*(n*σ)^2+C*μ+μ^2)*(1+ρ^2*σ^2)-1 +
    (C-2*n*ρ*σ^2)*cos (σ*θ) - (C*ρ+2*n)*σ*sin (σ*θ)

noncomputable def rhoPoly (n C μ ρ v T y : ℝ) :=
  (3*n^2*y+C*μ+μ^2)*(1+(2*v*ρ-v^2)*y)-1 +
    (C-2*n*ρ*y)*(1-T^2*y/2+T^4*y^2/24-T^6*y^3/720) -
    (C*ρ+2*n)*(T*y-T^3*y^2/6+T^5*y^3/120)

lemma rho_rewrite {ρ q : ℝ} (h : ρ*q = 1) (n C μ θ σ : ℝ) :
    form (n*ρ) (C*ρ) (μ*ρ) q θ σ = rhoForm n C μ ρ θ σ := by
  unfold form rhoForm
  linear_combination ((3*(n*σ)^2+C*μ+μ^2)*(ρ*q+1)+C*cos (σ*θ)-
    2*n*σ*sin (σ*θ))*h

structure RhoPass (n C μ b k v T : ℝ) : Prop where
  hn : 0 < n
  hc : 0 < C
  hm : 0 ≤ μ
  hb : 0 < b
  hb' : b < 1
  hk : 0 < k
  ht : 0 < T
  ht1 : k*T ≤ 157/100
  ht2 : 2*n*k^2 ≤ C
  h0 : (C*μ+μ^2)*(1+b^2*k^2) ≤ 1
  h1 : 1 ≤ 3*((n*k)^2*(1+b^2*k^2))
  h2 : (C^2+4*(n*k)^2)*(1+b^2*k^2) ≤
    (3*((n*k)^2*(1+b^2*k^2))-(1-(C*μ+μ^2)*(1+b^2*k^2)))^2
  left : ∀ y, y ≤ k^2 → 0 ≤ rhoPoly n C μ b v T y
  right : ∀ y, y ≤ k^2 → 0 ≤ rhoPoly n C μ 1 v T y

namespace RhoPass
variable {n C μ b k v T ρ θ σ : ℝ}

set_option maxHeartbeats 1500000

lemma affine (h : RhoPass n C μ b k v T) (hb : b ≤ ρ) (hu : ρ ≤ 1)
    {y : ℝ} (hy : y ≤ k^2) : 0 ≤ rhoPoly n C μ ρ v T y := by
  have hh := mul_nonneg (h.left _ hy) (sub_nonneg.mpr hu)
  have hh' := mul_nonneg (h.right _ hy) (sub_nonneg.mpr hb)
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr h.hb')
  unfold rhoPoly at *
  linarith only [hh,hh']

lemma infinite (h : RhoPass n C μ b k v T) (hb : b ≤ ρ) (hσ : k ≤ σ)
    (θ : ℝ) : 0 ≤ rhoForm n C μ ρ θ σ := by
  have hn := h.hn
  have hk := h.hk
  have hC := h.hc
  have hm := h.hm
  let H := 1-(C*μ+μ^2)*(1+b^2*k^2)
  have hL : 0 ≤ H := sub_nonneg.mpr h.h0
  have hU : H ≤ 1 := sub_le_self _ (by positivity)
  have hz := pow_le_pow_left₀ (mul_pos hn hk).le (mul_le_mul_of_nonneg_left hσ hn.le) 2
  have hr := add_le_add (le_refl (1:ℝ)) (mul_le_mul
    (pow_le_pow_left₀ h.hb.le hb 2) (pow_le_pow_left₀ hk.le hσ 2)
    (sq_nonneg _) (sq_nonneg _))
  have ha := amplify hL hU (sq_pos_of_pos (mul_pos hn hk)) (by positivity) hz hr h.h1 h.h2
  have ht := mul_le_mul hz hr (by positivity) (by positivity)
  have h1 : 0 ≤ 3*((n*σ)^2*(1+ρ^2*σ^2))-H := by linarith only [ht,h.h1,hU]
  have h2 : 0 ≤ (3*((n*σ)^2*(1+ρ^2*σ^2))-H)*(3*((n*σ)^2*(1+ρ^2*σ^2))-H) -
      ((C-2*n*ρ*σ^2)*(C-2*n*ρ*σ^2) +
      (-(C*ρ+2*n)*σ)*(-(C*ρ+2*n)*σ)) := by linarith only [ha]
  have h3 := Freq.all_angles (x := σ*θ) h1 h2
  unfold H at h3
  unfold rhoForm
  linarith only [h3,mul_le_mul_of_nonneg_left hr (show 0 ≤ C*μ+μ^2 by positivity)]

lemma small (h : RhoPass n C μ b k v T) (hb : b ≤ ρ) (hu : ρ ≤ 1)
    (hθ : 0 ≤ θ) (hT : θ ≤ T) (hσ : 0 ≤ σ) (hc : σ ≤ k) :
    0 ≤ rhoForm n C μ ρ θ σ := by
  have hn := h.hn
  have hC := h.hc
  have hm := h.hm
  have ht := h.ht
  have hρ := h.hb.trans_le hb
  have hs2 := pow_le_pow_left₀ hσ hc 2
  have hα := mul_nonneg hσ ht.le
  have hβ := mul_nonneg hσ hθ
  have hγ := mul_le_mul_of_nonneg_left hT hσ
  have hπ : σ*T ≤ π/2 := by
    linarith only [(mul_le_mul_of_nonneg_right hc ht.le).trans h.ht1,Real.pi_gt_d6]
  have hcos := (c6_bound _ hα).trans
    (Real.cos_le_cos_of_nonneg_of_le_pi hβ (by linarith [pi_pos]) hγ)
  have hsin := (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos] : -(π/2) ≤ σ*θ) hπ hγ).trans (s5_bound _ hα)
  have hB : 0 ≤ C-2*n*ρ*σ^2 := sub_nonneg.mpr
    ((mul_le_mul (mul_le_of_le_one_right (by positivity : 0 ≤ 2*n) hu) hs2
        (sq_nonneg _) (by positivity)).trans h.ht2)
  have hh := mul_le_mul_of_nonneg_left hcos hB
  have hh' := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ (C*ρ+2*n)*σ)
  have hj := mul_nonneg (show 0 ≤ (3*n^2*σ^2+C*μ+μ^2)*σ^2 by positivity)
    (sq_nonneg (ρ-v))
  have hp := h.affine hb hu hs2
  unfold rhoPoly at hp
  unfold c6 at hh
  unfold s5 at hh'
  unfold rhoForm
  linarith only [hp,hh,hh',hj]

theorem nonneg (h : RhoPass n C μ b k v T) (hb : b ≤ ρ) (hu : ρ ≤ 1)
    (hθ : 0 ≤ θ) (hT : θ ≤ T) {q : ℝ} (hq : ρ*q = 1) (σ : ℝ) :
    0 ≤ form (n*ρ) (C*ρ) (μ*ρ) q θ σ := by
  rw [rho_rewrite hq]
  have H (w : ℝ) (hw : 0 ≤ w) : 0 ≤ rhoForm n C μ ρ θ w := by
    rcases le_total w k with hs|hs
    · exact h.small hb hu hθ hT hw hs
    exact h.infinite hb hs _
  rcases le_total 0 σ with hs|hs
  · exact H σ hs
  simpa [rhoForm] using H (-σ) (neg_nonneg.mpr hs)

end RhoPass
end Bio.glucose_insulin_sdm_global_stability.Sector
