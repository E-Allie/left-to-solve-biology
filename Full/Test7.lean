import Full.Input7

namespace Bio.glucose_insulin_sdm_global_stability.Freq

set_option maxRecDepth 4096
set_option maxHeartbeats 24000000

lemma lead7_1 : data7.leadTest 1 = true := by decide +kernel
lemma lead7_2 : data7.leadTest 2 = true := by decide +kernel
lemma lead7_3 : data7.leadTest 3 = true := by decide +kernel
lemma lead7_4 : data7.leadTest 4 = true := by decide +kernel
lemma lead7_5 : data7.leadTest 5 = true := by decide +kernel

lemma diag7 : data7.sumTest = true := by decide +kernel
lemma off7 : data7.offTest = true := by decide +kernel

theorem tested7 : Tested data7 := by
  refine ⟨?_,diag7,off7⟩
  intro k h₁ h₂
  interval_cases k
  · exact lead7_1
  · exact lead7_2
  · exact lead7_3
  · exact lead7_4
  · exact lead7_5

end Bio.glucose_insulin_sdm_global_stability.Freq
