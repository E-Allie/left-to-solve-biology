import Full.DPositive
import Full.Polys7
import Full.DData7

namespace Bio.glucose_insulin_sdm_global_stability.Local
open Freq

set_option maxHeartbeats 40000000
set_option maxRecDepth 8192

lemma dTest7 :
    dCheck raw7 region7 poly7 50000000 100 dCert7 = true := by
  decide +kernel

end Bio.glucose_insulin_sdm_global_stability.Local
