import Extension.Chamber7

/-! The fit-27 enclosure uses its supply bound to keep the delayed gain
small. The four exponent intervals are all checked on the same roof. -/
namespace Bio.glucose_insulin_sdm_global_stability.Model
open Sector

lemma cap27 {m : Model} {r τ : ℝ} (hr : 0 < r) (ht : 0 ≤ τ) (hT : r*τ ≤ 7/4)
    (ha : 65/100 ≤ m.amplitude r) (hq : m.c/r ≤ 13/10) (hg : m.γ ≤ 104/25)
    (hs : m.supply r ≤ 455/10000) : m.Roof τ (m.α*(755/1000)) := by
  apply affine_roof (u := 755/1000) (b := 455/10000) hr ht hT (by norm_num) le_rfl
    (by norm_num) (by norm_num) _ (by norm_num : (0:ℝ)<730/1000)
    (tangent27 m.hγ (hg.trans (by norm_num))) (by norm_num) ha (by norm_num) hq
  · exact lt_of_le_of_lt hs (by norm_num)
  linarith only [hs]

lemma slow27 {m : Model} {r : ℝ} (hr : 0 < r) (ha : m.amplitude r ≤ 878/1000)
    (hg : m.γ ≤ 104/25) (hL : 3 ≤ m.γ) :
    m.Slopes r (25/17) 0 (m.α*(755/1000)) := by
  rcases le_total m.γ (7/2) with h0|h'0
  · have he : ((755/1000:ℝ)^(3:ℝ)) ≤ 431/1000 := by
      rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
        (show 1 ≠ (0:ℕ) by decide),← Real.rpow_mul_natCast (by norm_num),
        show (3:ℝ)*((1:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      norm_num
    apply low_slopes hr (by norm_num) (by norm_num) (by norm_num) hL h0 ha he
    all_goals norm_num [bell]
  rcases le_total m.γ (77/20) with h1|h'1
  · have he : ((755/1000:ℝ)^(7/2:ℝ)) ≤ 374/1000 := by
      rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
        (show 2 ≠ (0:ℕ) by decide),← Real.rpow_mul_natCast (by norm_num),
        show (7/2:ℝ)*((2:ℕ):ℝ) = ((7:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      norm_num
    apply low_slopes hr (by norm_num) (by norm_num) (by norm_num) h'0 h1 ha he
    all_goals norm_num [bell]
  rcases le_total m.γ (4) with h2|h'2
  · have he : ((755/1000:ℝ)^(77/20:ℝ)) ≤ 339/1000 := by
      rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
        (show 20 ≠ (0:ℕ) by decide),← Real.rpow_mul_natCast (by norm_num),
        show (77/20:ℝ)*((20:ℕ):ℝ) = ((77:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      norm_num
    apply low_slopes hr (by norm_num) (by norm_num) (by norm_num) h'1 h2 ha he
    all_goals norm_num [bell]
  have he : ((755/1000:ℝ)^(4:ℝ)) ≤ 325/1000 := by
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (show 1 ≠ (0:ℕ) by decide),← Real.rpow_mul_natCast (by norm_num),
      show (4:ℝ)*((1:ℕ):ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  apply low_slopes hr (by norm_num) (by norm_num) (by norm_num) h'2 hg ha he
  all_goals norm_num [bell]

theorem chamber27 {m : Model} {r τ : ℝ} (hr : 0 < r) (ht : 0 ≤ τ) (hT : r*τ ≤ 7/4)
    (hq : 1 ≤ m.c/r) (ha : m.amplitude r ≤ 878/1000) (hg : m.γ ≤ 104/25)
    (hs : m.supply r ≤ 455/10000) :
    m.CompleteGAS τ := by
  have htop : (500/457)*(m.amplitude r*m.γ) ≤ 4 :=
    (mul_le_mul_of_nonneg_left (amp_max hr ha hg) (by norm_num : (0:ℝ)≤500/457)).trans
      (by norm_num)
  rcases le_total (13/10) (m.c/r) with hl|hh
  · exact sector_stability high27 hr hl ht hT (m.roof τ)
      (easy_slopes hr high27.hn htop _)
  by_cases hsmall : (25/17)*(m.amplitude r*m.γ) ≤ 4
  · exact sector_stability low27 hr hq ht hT (m.roof τ)
      (easy_slopes hr low27.hn hsmall _)
  have ha' : 65/100 ≤ m.amplitude r := by
    linarith only [hsmall,mul_le_mul_of_nonneg_left hg (m.amplitude_pos hr).le]
  have hg' : 3 ≤ m.γ := by
    linarith only [hsmall,mul_le_mul_of_nonneg_right ha m.hγ.le]
  have h := cap27 hr ht hT ha' hh hg hs
  exact sector_stability low27 hr hq ht hT h (slow27 hr ha hg hg')

end Bio.glucose_insulin_sdm_global_stability.Model
