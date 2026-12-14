import Full.DPositive
import Full.Polys27m
import Full.DData27m

namespace Bio.glucose_insulin_sdm_global_stability.Local
open Freq

set_option maxHeartbeats 40000000
set_option maxRecDepth 8192

lemma dTest27m :
    dCheck raw27m region27m poly27m 20000 1 dCert27m = true := by
  decide +kernel

end Bio.glucose_insulin_sdm_global_stability.Local
