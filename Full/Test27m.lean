import Full.Input27m

namespace Bio.glucose_insulin_sdm_global_stability.Freq

set_option maxRecDepth 4096
set_option maxHeartbeats 24000000

lemma lead27m_1 : data27m.leadTest 1 = true := by decide +kernel
lemma lead27m_2 : data27m.leadTest 2 = true := by decide +kernel
lemma lead27m_3 : data27m.leadTest 3 = true := by decide +kernel
lemma lead27m_4 : data27m.leadTest 4 = true := by decide +kernel
lemma lead27m_5 : data27m.leadTest 5 = true := by decide +kernel

lemma diag27m : data27m.sumTest = true := by decide +kernel
lemma off27m : data27m.offTest = true := by decide +kernel

theorem tested27m : Tested data27m := by
  refine ⟨?_,diag27m,off27m⟩
  intro k h₁ h₂
  interval_cases k
  · exact lead27m_1
  · exact lead27m_2
  · exact lead27m_3
  · exact lead27m_4
  · exact lead27m_5

end Bio.glucose_insulin_sdm_global_stability.Freq
