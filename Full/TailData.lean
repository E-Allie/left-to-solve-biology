import Full.Tail
import Full.Inputs

namespace Bio.glucose_insulin_sdm_global_stability.Freq
set_option maxRecDepth 4096
set_option maxHeartbeats 18000000

lemma lengths7 : data7.lengthOK = true := by decide +kernel
lemma leading7 (k : ℕ) (h : 0 < k) (hu : k ≤ 5) :
    leadPass (data7.first k) = true := by
  interval_cases k <;> decide +kernel

lemma amplitude7 : ampCheck data7 ⟨130,0⟩ = true := by decide +kernel

lemma lengths27 : data27.lengthOK = true := by decide +kernel
lemma leading27 (k : ℕ) (h : 0 < k) (hu : k ≤ 5) :
    leadPass (data27.first k) = true := by
  interval_cases k <;> decide +kernel

lemma amplitude27 : ampCheck data27 ⟨440,0⟩ = true := by decide +kernel

lemma lengths27m : data27m.lengthOK = true := by decide +kernel
lemma leading27m (k : ℕ) (h : 0 < k) (hu : k ≤ 5) :
    leadPass (data27m.first k) = true := by
  interval_cases k <;> decide +kernel

lemma amplitude27m : ampCheck data27m ⟨405,0⟩ = true := by decide +kernel

end Bio.glucose_insulin_sdm_global_stability.Freq
