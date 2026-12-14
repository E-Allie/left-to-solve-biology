import Extension.SlopeTable

/-!
The fit-7 enclosure does not need a prescribed glucose supply. At higher
supply the instantaneous feedback has a uniform lower slope. At lower
supply the upper glucose bound reduces the maximum delayed slope.
-/
namespace Bio.glucose_insulin_sdm_global_stability.Model
open Sector

lemma cap7 {m : Model} {r τ U : ℝ} (hr : 0 < r) (ht : 0 ≤ τ) (hT : r*τ ≤ 42/25)
    (ha : 65/100 ≤ m.amplitude r) (hq : m.c/r ≤ 28/25) (hg : m.γ ≤ 4305/1000)
    (hu : 832/1000 ≤ U) (hs : m.supply r ≤ U*(5/64)) : m.Roof τ (m.α*U) := by
  have hU : 0 < U := lt_of_lt_of_le (by norm_num) hu
  apply affine_roof (u := 832/1000) (b := 65/1000) hr ht hT (by norm_num) hu
    (by norm_num) hU _ (by norm_num : (0:ℝ)<790/1000)
    (tangent7 m.hγ (hg.trans (by norm_num))) (by norm_num) ha (by norm_num) hq
  · exact lt_of_le_of_lt hs (mul_lt_mul_of_pos_left (by norm_num) hU)
  linarith only [hs]

lemma slow7 {m : Model} {r : ℝ} (hr : 0 < r) (ha : m.amplitude r ≤ 7351/10000)
    (hg : m.γ ≤ 4305/1000) (hL : 19/5 ≤ m.γ) :
    m.Slopes r (100/71) 0 (m.α*(832/1000)) := by
  have he : ((832/1000:ℝ)^(19/5:ℝ)) ≤ 498/1000 := by
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (show 5 ≠ (0:ℕ) by decide),← Real.rpow_mul_natCast (by norm_num),
      show (19/5:ℝ)*((5:ℕ):ℝ) = ((19:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  apply low_slopes hr (by norm_num) (by norm_num) (by norm_num) hL hg ha he
  all_goals norm_num [bell]

theorem chamber7 {m : Model} {r τ : ℝ} (hr : 0 < r) (ht : 0 ≤ τ) (hT : r*τ ≤ 42/25)
    (hq : 1 ≤ m.c/r) (ha : m.amplitude r ≤ 7351/10000) (hg : m.γ ≤ 4305/1000) :
    m.CompleteGAS τ := by
  have htop : (125/99)*(m.amplitude r*m.γ) ≤ 4 :=
    (mul_le_mul_of_nonneg_left (amp_max hr ha hg) (by norm_num : (0:ℝ)≤125/99)).trans
      (by norm_num)
  rcases le_total (28/25) (m.c/r) with hl|hh
  · exact sector_stability high7 hr hl ht hT (m.roof τ)
      (easy_slopes hr high7.hn htop _)
  by_cases hsmall : (100/71)*(m.amplitude r*m.γ) ≤ 4
  · exact sector_stability low7 hr hq ht hT (m.roof τ)
      (easy_slopes hr low7.hn hsmall _)
  have ha' : 65/100 ≤ m.amplitude r := by
    linarith only [hsmall,mul_le_mul_of_nonneg_left hg (m.amplitude_pos hr).le]
  have hg' : 19/5 ≤ m.γ := by
    linarith only [hsmall,mul_le_mul_of_nonneg_right ha m.hγ.le]
  rcases le_total (m.supply r) (65/1000) with hb|hb
  · have h := cap7 hr ht hT ha' hh hg le_rfl (by linarith only [hb])
    exact sector_stability low7 hr hq ht hT h (slow7 hr ha hg hg')
  have hu : 832/1000 ≤ (64/5)*m.supply r := by linarith only [hb]
  have h := cap7 hr ht hT ha' hh hg hu (by linarith)
  refine sector_stability mid7 hr hq ht hT h
    (with_floor hr mid7.hn mid7.hm htop ?_)
  linarith only [m.supply_pos hr]

end Bio.glucose_insulin_sdm_global_stability.Model
