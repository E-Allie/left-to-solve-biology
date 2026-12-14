import Extension.WaveBound

/-! A polynomial check on the first cell gives the sign on the entire
frequency line, uniformly over smaller delays and larger clearance rates. -/
open Real
namespace Bio.glucose_insulin_sdm_global_stability.Sector

lemma cut_pos : 0 < cut := by norm_num [cut]

lemma amplify {C z Z r R H : ℝ} (hL : 0 ≤ H) (hU : H ≤ 1) (hz : 0 < z) (hr : 0 < r) (hZ : z ≤ Z) (hR : r ≤ R)
    (hu : 1 ≤ 3*(z*r)) (h : (C^2+4*z)*r ≤ (3*(z*r)-H)^2) :
    (C^2+4*Z)*R ≤ (3*(Z*R)-H)^2 := by
  have hZ' := hz.trans_le hZ
  have hR' := hr.trans_le hR
  have h0 := mul_le_mul hZ hR hr.le hZ'.le
  have h1 : 1 ≤ 3*(Z*R) := by linarith only [h0,hu]
  have h2 : 1 ≤ (3*(Z*R))*(3*(z*r)) := one_le_mul_of_one_le_of_one_le h1 hu
  have ha : H^2 ≤ 1 := by simpa using pow_le_pow_left₀ hL hU 2
  have h3 := mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr (ha.trans h2))
  have hc := mul_nonneg (sub_nonneg.mpr hZ) (show 0 ≤ C^2*r*R by positivity)
  apply le_of_mul_le_mul_left _ (mul_pos hz hr)
  linarith only [h3,hc,mul_le_mul_of_nonneg_left h (mul_pos hZ' hR').le]

lemma Pass.infinite {n C μ q₀ T q σ : ℝ} (h : Pass n C μ q₀ T)
    (hq : q₀ ≤ q) (hσ : cut ≤ σ) (θ : ℝ) : 0 ≤ form n C μ q θ σ := by
  have hn := h.hn
  have hp := cut_pos
  have hq₀ := h.hq
  have hz := pow_le_pow_left₀ (mul_pos hn hp).le (mul_le_mul_of_nonneg_left hσ hn.le) 2
  have hr := add_le_add (pow_le_pow_left₀ hq₀.le hq 2) (pow_le_pow_left₀ hp.le hσ 2)
  have ha := amplify zero_le_one le_rfl (sq_pos_of_pos (mul_pos hn hp)) (by positivity) hz hr h.hu h.hv
  have ht := mul_le_mul hz hr (by positivity) (by positivity)
  have h1 : 0 ≤ 3*((n*σ)^2*(q^2+σ^2))-1 := by linarith only [ht,h.hu]
  have h2 : 0 ≤ (3*((n*σ)^2*(q^2+σ^2))-1)*(3*((n*σ)^2*(q^2+σ^2))-1) -
      ((C*q-2*n*σ^2)*(C*q-2*n*σ^2) +
      (-(C+2*n*q)*σ)*(-(C+2*n*q)*σ)) := by linarith only [ha]
  have h3 := Freq.all_angles (x := σ*θ) h1 h2
  have hm := h.hm
  have hc := h.hc
  unfold form
  linarith only [h3,show 0 ≤ (C*μ+μ^2)*(q^2+σ^2) by positivity]

lemma Pass.small {n C μ q₀ T q σ θ : ℝ} (h : Pass n C μ q₀ T) (hq : q₀ ≤ q)
    (hθ : 0 ≤ θ) (hT : θ ≤ T) (hσ : 0 ≤ σ) (hc : σ ≤ cut) :
    0 ≤ form n C μ q θ σ := by
  have hn := h.hn
  have hC := h.hc
  have hq₀ := h.hq
  have hq' := hq₀.trans_le hq
  have hm := h.hm
  have ht := h.ht
  have hs2 := pow_le_pow_left₀ hσ hc 2
  have hα := mul_nonneg hσ ht.le
  have hβ := mul_nonneg hσ hθ
  have hγ := mul_le_mul_of_nonneg_left hT hσ
  have hπ : σ*T ≤ π/2 := by
    linarith only [(mul_le_mul_of_nonneg_right hc ht.le).trans h.ht1,Real.pi_gt_d6]
  have hco := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos] : -(π/2) ≤ σ*θ)
    (hγ.trans hπ)
  have hcos := (c6_bound _ hα).trans
    (Real.cos_le_cos_of_nonneg_of_le_pi hβ (by linarith [pi_pos]) hγ)
  have hsin := (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos] : -(π/2) ≤ σ*θ) hπ hγ).trans (s5_bound _ hα)
  have hB : 0 ≤ C*q₀-2*n*σ^2 := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 2*n)).trans h.ht2)
  have hk : 0 ≤ form n C μ q₀ θ σ := by
    have hp := h.test _ (sq_nonneg _) hs2
    unfold poly at hp
    unfold form
    have hh := mul_le_mul_of_nonneg_left hcos hB
    have hh' := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ (C+2*n*q₀)*σ)
    unfold c6 at hh
    unfold s5 at hh'
    linarith only [hp,hh,hh']
  have hb : 0 ≤ (3*(n*σ)^2+C*μ+μ^2)*(q+q₀) + C*cos (σ*θ)-2*n*σ*sin (σ*θ) := by
    have hs := (Real.sin_le hβ).trans (hγ.trans (mul_le_mul_of_nonneg_left h.ht3 hσ))
    have h1 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*n*σ)
    have h2 := mul_nonneg (show 0 ≤ 3*(n*σ)^2 by positivity) (sub_nonneg.mpr hq)
    linarith only [h1,h2,mul_nonneg hC.le hco,
      show 0 ≤ (C*μ+μ^2)*(q+q₀) by positivity]
  unfold form at hk ⊢
  linarith only [hk,mul_nonneg (sub_nonneg.mpr hq) hb]

theorem Pass.nonneg {n C μ q₀ T q θ : ℝ} (h : Pass n C μ q₀ T)
    (hq : q₀ ≤ q) (hθ : 0 ≤ θ) (hT : θ ≤ T) (σ : ℝ) : 0 ≤ form n C μ q θ σ := by
  have H (w : ℝ) (hw : 0 ≤ w) : 0 ≤ form n C μ q θ w := by
    rcases le_total w cut with hs|hs
    · exact h.small hq hθ hT hw hs
    exact h.infinite hq hs _
  rcases le_total 0 σ with hs|hs
  · exact H σ hs
  simpa [form] using H (-σ) (neg_nonneg.mpr hs)

end Bio.glucose_insulin_sdm_global_stability.Sector
