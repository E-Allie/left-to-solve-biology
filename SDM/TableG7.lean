import SDM.Chain

/-! Exact integer inequality checks for G7. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid
open Envelope

def scheduleG7 : Schedule :=
  [(5463080000,3),(16242210000,3),(5803540000,3),(15860020000,3),(5900000000,2),(16100000000,2)]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 100000 in
theorem chainG7 {m : Model} {s : Scale m} (hd : Valid gridG7 s) :
    Squeeze s.P (m.c/s.A) (gridG7.n*gridG7.step) (val 3600000000)
      (val 5900000000) (val 16100000000) := by
  exact hd.chain 3600000000 17638570000 3 scheduleG7 (by decide +kernel)

end Bio.glucose_insulin_sdm_global_stability.Grid
