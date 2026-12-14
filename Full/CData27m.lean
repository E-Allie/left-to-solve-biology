import Full.Quad

namespace Bio.glucose_insulin_sdm_global_stability.Local
open Freq

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def region27m : Region := ⟨300,420,220,false⟩

/- The rows of each block are squared and summed. A pair (i,c) denotes
   the integer coefficient c of u^(i/11) w^(i%11), with integer division. -/
def c27mb0r0 : Pack.Row :=
  [(0,-1867693513874553),(2,2036160820948783),(13,1291729209284567)]
def c27mb0r1 : Pack.Row :=
  [(0,5302351588313980),(1,-2229448479528836),(11,-2783066574299680),(12,4227475863648798),(13,-291292926958271),
   (22,-3532285392726348),(33,-1512617008827446)]
def c27mb0r2 : Pack.Row :=
  [(33,950142352313702)]
def c27mb1r0 : Pack.Row :=
  [(0,-26893983103675524),(1,11932745632841316),(11,-9176555947802700),(22,-5954252173451159)]
def c27mb2r0 : Pack.Row :=
  [(0,3747484302276754),(1,1986282810706608),(11,-6531553616816436),(12,1324166122287853)]
def c27mb2r1 : Pack.Row :=
  [(0,-2493241340583112),(1,-7901488169319134),(11,-1096077511846930),(22,-938738127347784)]

def cCert27m : Cert where
  base := [c27mb0r0,c27mb0r1,c27mb0r2]
  glucose := [c27mb1r0]
  velocity := [c27mb2r0,c27mb2r1]
  lower := []
  upper := []

lemma cTest27m : cCheck raw27m region27m 40000000 cCert27m = true := by
  decide +kernel

end Bio.glucose_insulin_sdm_global_stability.Local
