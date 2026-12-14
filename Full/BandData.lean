import Full.Band
import Full.TailData

/-! Continuous phase checks for the three witnesses. -/
namespace Bio.glucose_insulin_sdm_global_stability.Freq
open Tight (seed7 seed27)

set_option maxHeartbeats 30000000
set_option maxRecDepth 8000

lemma band7 : Band data7 seed7 0 130 := by
  refine ⟨by decide,by decide,by decide,by decide,lengths7,?_,?_,?_,?_,?_,amplitude7⟩
  all_goals decide +kernel

lemma band27m : Band data27m seed27 82 405 := by
  refine ⟨by decide,by decide,by decide,by decide,lengths27m,?_,?_,?_,?_,?_,amplitude27m⟩
  all_goals decide +kernel

lemma band27 : Band data27 seed27 90 440 := by
  refine ⟨by decide,by decide,by decide,by decide,lengths27,?_,?_,?_,?_,?_,amplitude27⟩
  all_goals decide +kernel

end Bio.glucose_insulin_sdm_global_stability.Freq
