import SDM.Chain

/-! Exact integer inequality checks for G27. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid
open Envelope

def scheduleG27 : Schedule :=
  [(5494860000,13),(13730480000,13),(5965010000,13),(13525730000,13),(6150650000,13),(13432490000,13),
   (6237020000,13),(13386700000,13),(6279940000,13),(13363430000,13),(6300000000,11),(13370000000,10)]

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 100000 in
theorem chainG27 {m : Model} {s : Scale m} (hd : Valid gridG27 s) :
    Squeeze s.P (m.c/s.A) (gridG27.n*gridG27.step) (val 1200000000)
      (val 6300000000) (val 13370000000) := by
  exact hd.chain 1200000000 14281240000 13 scheduleG27 (by decide +kernel)

end Bio.glucose_insulin_sdm_global_stability.Grid
