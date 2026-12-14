import SDM.Chain

/-! Exact integer inequality checks for M27. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid
open Envelope

def scheduleM27 : Schedule :=
  [(6179040000,9),(13028330000,9),(6830760000,9),(12694880000,9),(7154510000,9),(12498250000,9),
   (7350340000,9),(12369560000,9),(7480440000,9),(12279830000,9),(7571830000,9),(12214840000,9),
   (7638510000,9),(12166470000,9),(7688350000,9),(12129730000,9),(7726240000,9),(12101660000,9),
   (7755300000,9),(12079880000,9),(7777980000,9),(12062710000,9),(7795770000,9),(12049230000,9),
   (7800000000,6),(12038400000,12)]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 100000 in
theorem chainM27 {m : Model} {s : Scale m} (hd : Valid gridM27 s) :
    Squeeze s.P (m.c/s.A) (gridM27.n*gridM27.step) (val 1200000000)
      (val 7800000000) (val 12038400000) := by
  exact hd.chain 1200000000 13741010000 9 scheduleM27 (by decide +kernel)

end Bio.glucose_insulin_sdm_global_stability.Grid
