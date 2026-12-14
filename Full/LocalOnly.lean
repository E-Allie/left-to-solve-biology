import Full.Spectrum

/-! Only the two state coordinates remain in this implication. All
frequency, derivative, phase, parameter, and history conditions are proved. -/
namespace Bio.glucose_insulin_sdm_global_stability
open Freq Spectral

def StateTest {m : Model} (s : Scale m) (Q : Touch.Coeff) (l u : ℝ) :=
  ∀ x v : ℝ, (x,v,0) ∈ s.band l u →
    LocalDet (s.loop (le_refl (0:ℝ))) Q s.weight x v

theorem matrix7_of_state (h : StateTest critical7 Q7 (59/100) (161/100)) : Matrix7 :=
  ⟨Q7,Touch.symmetric _ _,h,fun _ ht _ hu => spectrum7 ht hu⟩

theorem matrix27_of_state
    (h : StateTest critical27 Q27m (78/100) (120384/100000))
    (k : StateTest critical27 Q27 (63/100) (1337/1000)) : Matrix27 := by
  have hm : 90/100*critical27.firstDelay ≤ critical27.firstDelay :=
    mul_le_of_le_one_left critical27.first_pos.le (by norm_num)
  exact ⟨⟨Q27m,Touch.symmetric _ _,h,fun _ ht hl hu => spectrum27m ht hl (hu.trans hm)⟩,
    ⟨Q27,Touch.symmetric _ _,k,fun _ ht hl hu => spectrum27 ht hl hu⟩⟩

theorem stretch_from_states
    (h : StateTest critical7 Q7 (59/100) (161/100))
    (k : StateTest critical27 Q27m (78/100) (120384/100000))
    (l : StateTest critical27 Q27 (63/100) (1337/1000)) :
    ThroughCrossing critical7 ∧ ThroughCrossing critical27 :=
  stretch_from_matrices (matrix7_of_state h) (matrix27_of_state k l)

end Bio.glucose_insulin_sdm_global_stability
