import Full.ApproxCheck
import Full.Boxes
import Full.Polys7
import Full.Polys27m
import Full.Polys27

/-! The weighted nonlinear approximation is valid throughout each region. -/
namespace Bio.glucose_insulin_sdm_global_stability.Jet
open Local

set_option maxHeartbeats 30000000
set_option maxRecDepth 6000

def p7 := params Tight.seed7 region7 331137

lemma valid7 : Valid p7 critical7 region7 :=
  valid_params Tight.anchor7 (by norm_num [subject7]) (by norm_num [subject7])
    (by norm_num [radius,region7]) (by norm_num [radius,region7])
    (by decide +kernel)

lemma passes7 : Passed p7 region7 poly7 9091 := by
  constructor <;> decide +kernel

def p27m := params Tight.seed27 region27m 320000

lemma valid27m : Valid p27m critical27 region27m :=
  valid_params Tight.anchor27 (by norm_num [subject27]) (by norm_num [subject27])
    (by norm_num [radius,region27m]) (by norm_num [radius,region27m])
    (by decide +kernel)

lemma passes27m : Passed p27m region27m poly27m 7334 := by
  constructor <;> decide +kernel

def p27 := params Tight.seed27 region27 320000

lemma valid27 : Valid p27 critical27 region27 :=
  valid_params Tight.anchor27 (by norm_num [subject27]) (by norm_num [subject27])
    (by norm_num [radius,region27]) (by norm_num [radius,region27])
    (by decide +kernel)

lemma passes27 : Passed p27 region27 poly27 6345 := by
  constructor <;> decide +kernel

end Bio.glucose_insulin_sdm_global_stability.Jet
