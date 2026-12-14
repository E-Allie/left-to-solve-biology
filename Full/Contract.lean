import Full.Stability
import Full.Minutes

/-! The fitted result as an application of the entire delay intervals. -/
namespace Bio.glucose_insulin_sdm_global_stability

theorem fitted_from_crossing :
    subject7.CompleteGAS (101688/10000) ∧ subject27.CompleteGAS (85/4) :=
  ⟨stability_through_crossing.1.2.2 _ (by norm_num)
    (le_trans (by norm_num) precise_delays.1.1),
   stability_through_crossing.2.2.2 _ (by norm_num)
    (le_trans (by norm_num) precise_delays.2.1)⟩

theorem all_five_at_zero :
    subject7.CompleteGAS 0 ∧ subject27.CompleteGAS 0 ∧ subject6.CompleteGAS 0 ∧
    subject8.CompleteGAS 0 ∧ subject13.CompleteGAS 0 :=
  ⟨stability_through_crossing.1.2.2 0 le_rfl critical7.first_pos.le,
    stability_through_crossing.2.2.2 0 le_rfl critical27.first_pos.le,
    subject6.complete_nonneg le_rfl (transfer6 le_rfl),
    subject8.complete_nonneg le_rfl (transfer8 le_rfl),
    subject13.complete_nonneg le_rfl (transfer13 le_rfl)⟩

theorem all_five_at_fits :
    subject7.CompleteGAS (101688/10000) ∧ subject27.CompleteGAS (85/4) ∧
    subject6.CompleteGAS (33/4) ∧ subject8.CompleteGAS (624999/100000) ∧
    subject13.CompleteGAS 18 :=
  ⟨fitted_from_crossing.1,fitted_from_crossing.2,
    subject6.complete_nonneg (by norm_num) (transfer6 (by norm_num)),
    subject8.complete_nonneg (by norm_num) (transfer8 (by norm_num)),
    subject13.complete_nonneg (by norm_num) (transfer13 (by norm_num))⟩

theorem proof : type_of% @Bio.glucose_insulin_sdm_global_stability.statement :=
  ⟨fitted_from_crossing.1.1,fitted_from_crossing.2.1⟩

end Bio.glucose_insulin_sdm_global_stability
