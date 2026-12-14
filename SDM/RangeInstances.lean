import SDM.Parameters
import SDM.TableG7
import SDM.TableG27
import SDM.TableM27
import SDM.TableS27

/-! Entire-trajectory bounds for the two exact parameter sets. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid

lemma start7 (s : Scale subject7) :
    s.E.1 * val 3600000000 ≤ subject7.b/(subject7.e+subject7.a*(subject7.d/subject7.c)) := by
  apply (mul_le_mul_of_nonneg_right (basal7 s).2 (val_nn _)).trans
  norm_num [val,unit,subject7]

lemma start27 (s : Scale subject27) :
    s.E.1 * val 1200000000 ≤ subject27.b/(subject27.e+subject27.a*(subject27.d/subject27.c)) := by
  apply (mul_le_mul_of_nonneg_right (basal27 s).2 (val_nn _)).trans
  norm_num [val,unit,subject27]

theorem range7 (s : Scale subject7) {τ : ℝ} (ht : s.A * τ ≤ 1067/1000) :
    s.RangeData τ (59/100) (161/100) := by
  have h := chainG7 (validG7 s)
  rw [show val 5900000000 = 59/100 by norm_num [val,unit],
      show val 16100000000 = 161/100 by norm_num [val,unit]] at h
  exact ⟨_,_,start7 s,ht.trans (by norm_num [gridG7, Data.step]),h⟩

theorem range27 (s : Scale subject27) {τ : ℝ} (ht : s.A * τ ≤ 727/1000) :
    s.RangeData τ (63/100) (1337/1000) := by
  have h := chainG27 (validG27 s)
  rw [show val 6300000000 = 63/100 by norm_num [val,unit],
      show val 13370000000 = 1337/1000 by norm_num [val,unit]] at h
  exact ⟨_,_,start27 s,ht.trans (by norm_num [gridG27,Data.step]),h⟩

theorem middle27 (s : Scale subject27) {τ : ℝ} (ht : s.A * τ ≤ 6543/10000) :
    s.RangeData τ (78/100) (120384/100000) := by
  have h := chainM27 (validM27 s)
  rw [show val 7800000000 = 78/100 by norm_num [val,unit],
      show val 12038400000 = 120384/100000 by norm_num [val,unit]] at h
  exact ⟨_,_,start27 s,ht.trans (by norm_num [gridM27,Data.step]),h⟩

theorem short27 (s : Scale subject27) {τ : ℝ} (ht : s.A * τ ≤ 59614/100000) :
    s.RangeData τ (966/1000) (1034/1000) := by
  have h := chainS27 (validS27 s)
  rw [show val 9660000000 = 966/1000 by norm_num [val,unit],
      show val 10340000000 = 1034/1000 by norm_num [val,unit]] at h
  exact ⟨_,_,start27 s,ht.trans (by norm_num [gridS27,Data.step]),h⟩

end Bio.glucose_insulin_sdm_global_stability.Grid
