import Full.Quad

namespace Bio.glucose_insulin_sdm_global_stability.Local
open Freq

set_option maxRecDepth 8192
set_option maxHeartbeats 32000000

def region7 : Region := ⟨550,880,500,false⟩

/- The rows of each block are squared and summed. A pair (i,c) denotes
   the integer coefficient c of u^(i/11) w^(i%11), with integer division. -/
def c7b0r0 : Pack.Row :=
  [(0,-5538950995256017),(2,1608519250391374),(11,14937376501490948),(12,-10937711792415338),(13,2531627513944845),
   (33,-5738296908605727)]
def c7b0r1 : Pack.Row :=
  [(1,15059156187350702),(13,6458063468755185),(22,13465118506922816),(23,-14246003919475842),(33,5355534867026590)]
def c7b0r2 : Pack.Row :=
  [(13,-6584420960316153),(22,-9392267136527696)]
def c7b1r0 : Pack.Row :=
  [(0,11963962523898240),(1,-8406370865221790),(2,17209239782484300),(11,16055496609905442),(12,-17672919675797980),
   (22,14271257031773530)]
def c7b1r1 : Pack.Row :=
  [(1,-28167673335300220),(11,-14926082522162482)]
def c7b2r0 : Pack.Row :=
  [(11,17809301512044182),(12,1372059042621684)]
def c7b2r1 : Pack.Row :=
  [(0,5287486366130142),(1,44755510834803424)]

def cCert7 : Cert where
  base := [c7b0r0,c7b0r1,c7b0r2]
  glucose := [c7b1r0,c7b1r1]
  velocity := [c7b2r0,c7b2r1]
  lower := []
  upper := []

lemma cTest7 : cCheck raw7 region7 200000000 cCert7 = true := by
  decide +kernel

end Bio.glucose_insulin_sdm_global_stability.Local
