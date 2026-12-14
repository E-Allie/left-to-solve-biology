import Full.Anchor7
import Full.Anchor27
import Full.Test7
import Full.Test27m
import Full.Test27
import Full.Matches

/-! The three exact forms and unconditional enclosures for every coefficient. -/
namespace Bio.glucose_insulin_sdm_global_stability.Freq
open Spectral Tight

noncomputable def criticalLoop {m : Model} (s : Scale m) := s.loop s.first_pos.le

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

lemma fit7 : Tight.Fit seed7 (criticalLoop critical7) :=
  Tight.fit anchor7 (by decide +kernel) (by decide +kernel)
lemma fit27 : Tight.Fit seed27 (criticalLoop critical27) :=
  Tight.fit anchor27 (by decide +kernel) (by decide +kernel)

noncomputable def Q7 := Touch.witness (criticalLoop critical7) raw7.real
lemma input7 : raw7.input.Valid scale (criticalLoop critical7) Q7 :=
  Tight.calibrated fit7 (by decide +kernel) (by decide +kernel)
lemma enclosed7 : Enclosed data7 (criticalLoop critical7) Q7 :=
  enclose input7 tested7

noncomputable def Q27m := Touch.witness (criticalLoop critical27) raw27m.real
lemma input27m : raw27m.input.Valid scale (criticalLoop critical27) Q27m :=
  Tight.calibrated fit27 (by decide +kernel) (by decide +kernel)
lemma enclosed27m : Enclosed data27m (criticalLoop critical27) Q27m :=
  enclose input27m tested27m

noncomputable def Q27 := Touch.witness (criticalLoop critical27) raw27.real
lemma input27 : raw27.input.Valid scale (criticalLoop critical27) Q27 :=
  Tight.calibrated fit27 (by decide +kernel) (by decide +kernel)
lemma enclosed27 : Enclosed data27 (criticalLoop critical27) Q27 :=
  enclose input27 tested27

end Bio.glucose_insulin_sdm_global_stability.Freq
