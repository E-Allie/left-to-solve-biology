import Extension.SectorGlobal
import Full.Ray

/-! Two rational affine minorants for the Hill nonlinearity. -/
namespace Bio.glucose_insulin_sdm_global_stability.Sector
open Pack (Code Ray At num mul sub add power)

def lineTest (A B d n : ℕ) (r : Ray) : Bool :=
  let x := power r.a d
  let y := power r.b d
  let s := power r.a n
  let t := power r.b n
  Pack.check 768 30 (add (mul (sub (mul (num B) y) (mul (num A) x)) (add t s))
    (mul (mul (num 1000) s) y))

lemma line_ok {A B d n : ℕ} {r : Ray} {x : ℝ} (hx : r.has x)
    (h : lineTest A B d n r = true) :
    0 ≤ ((B:ℝ)-A*x^d)*(1+x^n)+1000*x^n := by
  obtain ⟨t,z,ht,hz,ha,hb⟩ := Ray.maps hx
  have h₁ := ((At.nat t B).times (hb.pow d)).diff ((At.nat t A).times (ha.pow d))
  have h₂ := (hb.pow n).plus (ha.pow n)
  have h₃ := ((At.nat t 1000).times (ha.pow n)).times (hb.pow d)
  have h₄ := ((h₁.times h₂).plus h₃).nn ht (b := 768) (n := 30) h
  rw [mul_pow,mul_pow,Nat.cast_ofNat] at h₄
  apply nonneg_of_mul_nonneg_right _ (mul_pos (pow_pos hz d) (pow_pos hz n))
  exact h₄.trans_eq (by ring)

noncomputable def hill (γ z : ℝ) := z^γ/(1+z^γ)

def Tangent (γ a b : ℝ) : Prop :=
  ∀ (z x : ℝ), 0 < z → x ≤ 1 → x ≤ z → a*x-b ≤ hill γ z

lemma tangent {A B d n : ℕ} (hd : 0 < d) {cuts : List ℕ}
    (h : Pack.chain (lineTest A B d n) 101 0 cuts = true)
    {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ (n:ℝ)/d) :
    Tangent γ (A/1000) (B/1000) := by
  intro z x hz hx hx'
  have hs := Real.rpow_pos_of_pos hz γ
  rcases le_or_gt x 0 with h₁|h₁
  · exact le_trans (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) h₁).trans
      (by positivity))) (by unfold hill;positivity)
  let t := x^((1:ℝ)/d)
  have ht : 0 < t := Real.rpow_pos_of_pos h₁ _
  have hle : t ≤ 1 := Real.rpow_le_one h₁.le hx (by positivity)
  have hmem : (Ray.mk 0 101).has t :=
    ⟨by simpa [Pack.at100] using ht.le,Or.inr (hle.trans_lt (by norm_num [Pack.at100]))⟩
  have hbound : 0 ≤ ((B:ℝ)-A*t^d)*(1+t^n)+1000*t^n :=
    Pack.chain_sound h (fun _ hr hv => line_ok hr hv) hmem
  have h₀ : t^d = x := by
    unfold t
    rw [← Real.rpow_mul_natCast h₁.le,one_div,inv_mul_cancel₀
      (by positivity : (d:ℝ) ≠ 0),Real.rpow_one]
  have h₂ : t^n ≤ z^γ := by
    have he : t^n = x^((n:ℝ)/d) := by
      unfold t
      rw [← Real.rpow_mul_natCast h₁.le,div_mul_eq_mul_div,one_mul]
    rw [he]
    exact (Real.rpow_le_rpow_of_exponent_ge h₁ hx hg').trans (Real.rpow_le_rpow h₁.le hx' hg.le)
  rw [h₀] at hbound
  apply le_trans (b := t^n/(1+t^n))
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hbound]
  unfold hill
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₂]

lemma tangent7 {γ : ℝ} (h : 0 < γ) (hu : γ ≤ 13/3) : Tangent γ (790/1000) (381/1000) :=
  tangent (A := 790) (B := 381) (d := 3) (n := 13) (by decide)
    (cuts := [50,75,88]) (by decide +kernel) h (by simpa using hu)

lemma tangent27 {γ : ℝ} (h : 0 < γ) (hu : γ ≤ 21/5) : Tangent γ (730/1000) (336/1000) :=
  tangent (A := 730) (B := 336) (d := 5) (n := 21) (by decide)
    (cuts := [50,75,88,94]) (by decide +kernel) h (by simpa using hu)

end Bio.glucose_insulin_sdm_global_stability.Sector
