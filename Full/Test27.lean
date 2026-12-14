import Full.Input27

namespace Bio.glucose_insulin_sdm_global_stability.Freq

set_option maxRecDepth 4096
set_option maxHeartbeats 24000000

lemma lead27_1 : data27.leadTest 1 = true := by decide +kernel
lemma lead27_2 : data27.leadTest 2 = true := by decide +kernel
lemma lead27_3 : data27.leadTest 3 = true := by decide +kernel
lemma lead27_4 : data27.leadTest 4 = true := by decide +kernel
lemma lead27_5 : data27.leadTest 5 = true := by decide +kernel

lemma diag27 : data27.sumTest = true := by decide +kernel
lemma off27 : data27.offTest = true := by decide +kernel

theorem tested27 : Tested data27 := by
  refine ⟨?_,diag27,off27⟩
  intro k h₁ h₂
  interval_cases k
  · exact lead27_1
  · exact lead27_2
  · exact lead27_3
  · exact lead27_4
  · exact lead27_5

end Bio.glucose_insulin_sdm_global_stability.Freq
