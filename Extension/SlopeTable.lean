import Extension.Roof
import Full.Tight

/-! Upper bounds on the logarithmic slope, globally and on Z ≤ U. -/
namespace Bio.glucose_insulin_sdm_global_stability.Model

lemma global_slope {m : Model} {r n : ℝ} (hr : 0 < r) (hn : 0 < n)
    (h : n*(m.amplitude r*m.γ) ≤ 4) (z : ℝ) (hz : 0 < z) :
    n*m.gain z ≤ r^2 := by
  apply le_trans (mul_le_mul_of_nonneg_left (m.gain_le hz) hn.le)
  unfold slope
  rw [amplitude,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hr)] at h
  linarith only [h]

lemma easy_slopes {m : Model} {r n : ℝ} (hr : 0 < r) (hn : 0 < n)
    (h : n*(m.amplitude r*m.γ) ≤ 4) (U : ℝ) : m.Slopes r n 0 U := by
  intro z hz _
  rw [zero_mul]
  exact ⟨global_slope hr hn h _ hz,mul_pos hn m.hb⟩

lemma with_floor {m : Model} {r n μ U : ℝ} (hr : 0 < r) (hn : 0 < n)
    (hm : 0 ≤ μ) (h : n*(m.amplitude r*m.γ) ≤ 4) (hx : μ*U < n*m.supply r) :
    m.Slopes r n μ (m.α*U) := by
  intro z hz hu
  refine ⟨global_slope hr hn h _ hz,?_⟩
  rw [supply,← mul_div_assoc,lt_div_iff₀ (mul_pos m.hα hr)] at hx
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hr.le) hm) _
  linarith only [hx]

noncomputable def bell (u : ℝ) := u/(1+u)^2

lemma bell_mono {x y : ℝ} (hx : 0 < x) (hle : x ≤ y) (hy : y ≤ 1) : bell x ≤ bell y := by
  have hp := hx.trans_le hle
  have h : x*y ≤ 1 := (mul_le_of_le_one_right hx.le hy).trans (hle.trans hy)
  rw [bell,bell,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr h)]

lemma gain_bell (m : Model) {z : ℝ} (hz : 0 < z) :
    m.gain z = m.a*m.d*m.γ*bell ((z/m.α)^m.γ) := by
  have h1 := Real.rpow_pos_of_pos hz m.γ
  have h2 := Real.rpow_pos_of_pos m.hα m.γ
  rw [gain,bell,Real.div_rpow hz.le m.hα.le]
  field_simp

lemma low_slopes {m : Model} {r n U L H P A : ℝ} (hr : 0 < r) (hn : 0 < n)
    (hu : 0 < U) (hu' : U ≤ 1) (hL : L ≤ m.γ) (hH : m.γ ≤ H)
    (ha : m.amplitude r ≤ A) (hp : U^L ≤ P) (hp' : P ≤ 1)
    (hs : n*(A*H)*bell P ≤ 1) : m.Slopes r n 0 (m.α*U) := by
  intro z hz hz'
  rw [zero_mul]
  refine ⟨?_,mul_pos hn m.hb⟩
  have h1 := div_pos hz m.hα
  have h2 : z/m.α ≤ U := (div_le_iff₀ m.hα).mpr (by rwa [mul_comm])
  have h3 := Real.rpow_pos_of_pos h1 m.γ
  have h4 := (Real.rpow_le_rpow h1.le h2 m.hγ.le).trans
    ((Real.rpow_le_rpow_of_exponent_ge hu hu' hL).trans hp)
  have hx := mul_le_mul ha hH m.hγ.le ((m.amplitude_pos hr).le.trans ha)
  have h5 := mul_le_mul (mul_le_mul_of_nonneg_left hx hn.le)
    (bell_mono h3 h4 hp') (by unfold bell;positivity)
    (mul_nonneg hn.le ((mul_pos (m.amplitude_pos hr) m.hγ).le.trans hx))
  have h6 := h5.trans hs
  rw [amplitude,div_mul_eq_mul_div,← mul_div_assoc,div_mul_eq_mul_div,
      div_le_one (sq_pos_of_pos hr)] at h6
  rw [m.gain_bell hz,← mul_assoc]
  exact h6

lemma amp_max {m : Model} {r A G : ℝ} (hr : 0 < r) (ha : m.amplitude r ≤ A)
    (hg : m.γ ≤ G) : m.amplitude r*m.γ ≤ A*G :=
  mul_le_mul ha hg m.hγ.le ((m.amplitude_pos hr).le.trans ha)

end Bio.glucose_insulin_sdm_global_stability.Model
