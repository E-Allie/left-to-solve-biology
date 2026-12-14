import SDM.Fits
import SDM.Global

namespace Bio.glucose_insulin_sdm_global_stability

theorem interval7 {τ : ℝ} (ht : 0 < τ) (hu : τ < 22682500000000000/725886724697739) :
    subject7.CompleteGAS τ := by
  apply subject7.complete_of_slope ht
  norm_num [subject7, Model.slope]
  linarith only [hu]

theorem interval27 {τ : ℝ} (ht : 0 < τ) (hu : τ < 1406250000000/25768670101) :
    subject27.CompleteGAS τ := by
  apply subject27.complete_of_slope ht
  norm_num [subject27, Model.slope]
  linarith only [hu]

theorem zero_delay : subject7.GAS 0 ∧ subject27.GAS 0 :=
  ⟨subject7.gas_of_slope le_rfl (by rw [mul_zero]; exact subject7.hc),
    subject27.gas_of_slope le_rfl (by rw [mul_zero]; exact subject27.hc)⟩

theorem fitted_complete :
    subject7.CompleteGAS (101688/10000) ∧ subject27.CompleteGAS (85/4) :=
  ⟨interval7 (by norm_num) (by norm_num), interval27 (by norm_num) (by norm_num)⟩

end Bio.glucose_insulin_sdm_global_stability
