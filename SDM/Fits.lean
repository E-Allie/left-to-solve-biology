import SDM.Basics

/-! Exact fitted parameter values from Li et al., Figures 3 and 5. -/
namespace Bio.glucose_insulin_sdm_global_stability

noncomputable def subject7 : Model :=
  ⟨369212/1000000000, 124217/100000, 18146/100000, 189992/10000,
    10081/10000000000, 102628/1000, 331137/100000, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

noncomputable def subject27 : Model :=
  ⟨637576/10000000000, 246901/1000000, 9/100, 323333/10000,
    1/20000, 160, 16/5, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

end Bio.glucose_insulin_sdm_global_stability
