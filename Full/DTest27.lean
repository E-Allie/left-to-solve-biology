import Full.DPositive
import Full.Polys27
import Full.DData27

namespace Bio.glucose_insulin_sdm_global_stability.Local
open Freq

set_option maxHeartbeats 40000000
set_option maxRecDepth 8192

lemma dTest27 :
    dCheck raw27 region27 poly27 800000 10 dCert27 = true := by
  decide +kernel

end Bio.glucose_insulin_sdm_global_stability.Local
