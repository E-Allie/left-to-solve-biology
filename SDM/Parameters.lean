import SDM.GridInputs

/-! Outward bounds on the exponential weights, checked via the
fourteen-term Taylor polynomial with the explicit exponential tail. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid

set_option maxHeartbeats 1800000 in
lemma validG7 (s : Scale subject7) : Valid gridG7 s := by
  have hp : Profile gridG7 s := by
    apply profile_of_bracket s gridG7 (by norm_num) (basal7 s)
    · constructor <;> norm_num [gridG7,Data.beta,subject7]
    all_goals norm_num [gridG7,subject7,val,unit]
  apply valid_of_exp hp (by decide) (by decide) (basal7 s) rfl rfl
  all_goals norm_num [subject7,gridG7,Data.step,val,unit,series,err,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 1800000 in
lemma validG27 (s : Scale subject27) : Valid gridG27 s := by
  have hp : Profile gridG27 s := by
    apply profile_of_bracket s gridG27 (by norm_num) (basal27 s)
    · constructor <;> norm_num [gridG27,Data.beta,subject27]
    all_goals norm_num [gridG27,subject27,val,unit]
  apply valid_of_exp hp (by decide) (by decide) (basal27 s) rfl rfl
  all_goals norm_num [subject27,gridG27,Data.step,val,unit,series,err,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 1800000 in
lemma validM27 (s : Scale subject27) : Valid gridM27 s := by
  have hp : Profile gridM27 s := by
    apply profile_of_bracket s gridM27 (by norm_num) (basal27 s)
    · constructor <;> norm_num [gridM27,Data.beta,subject27]
    all_goals norm_num [gridM27,subject27,val,unit]
  apply valid_of_exp hp (by decide) (by decide) (basal27 s) rfl rfl
  all_goals norm_num [subject27,gridM27,Data.step,val,unit,series,err,Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 1800000 in
lemma validS27 (s : Scale subject27) : Valid gridS27 s := by
  have hp : Profile gridS27 s := by
    apply profile_of_bracket s gridS27 (by norm_num) (basal27 s)
    · constructor <;> norm_num [gridS27,Data.beta,subject27]
    all_goals norm_num [gridS27,subject27,val,unit]
  apply valid_of_exp hp (by decide) (by decide) (basal27 s) rfl rfl
  all_goals norm_num [subject27,gridS27,Data.step,val,unit,series,err,Finset.sum_range_succ,Nat.factorial]

end Bio.glucose_insulin_sdm_global_stability.Grid
