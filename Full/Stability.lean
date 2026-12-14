import Full.LocalOnly
import Full.Validated
import Full.DTest7
import Full.DTest27m
import Full.DTest27

/-!
Global asymptotic stability for the two fitted parameter sets with any
nonnegative delay through the first imaginary-root delay. There are no
numerical hypotheses on these results.
-/
namespace Bio.glucose_insulin_sdm_global_stability
open Freq Local

theorem state7 : StateTest critical7 Q7 (59/100) (161/100) := by
  intro x v h
  obtain ⟨u,w,hp⟩ := domain7 h
  have h₀ := Jet.on_region Jet.valid7 hp Jet.passes7
  exact point_test input7 (structural _ _) hp h₀ (Jet.represents _ _ _)
    cTest7 dTest7 (critical7.weight_pos x)

theorem state27m : StateTest critical27 Q27m (78/100) (120384/100000) := by
  intro x v h
  obtain ⟨u,w,hp⟩ := domain27m h
  have h₀ := Jet.on_region Jet.valid27m hp Jet.passes27m
  exact point_test input27m (structural _ _) hp h₀ (Jet.represents _ _ _)
    cTest27m dTest27m (critical27.weight_pos x)

theorem state27 : StateTest critical27 Q27 (63/100) (1337/1000) := by
  intro x v h
  obtain ⟨u,w,hp⟩ := domain27 h
  have h₀ := Jet.on_region Jet.valid27 hp Jet.passes27
  exact point_test input27 (structural _ _) hp h₀ (Jet.represents _ _ _)
    cTest27 dTest27 (critical27.weight_pos x)

theorem verified7 : Matrix7 := matrix7_of_state state7
theorem verified27 : Matrix27 := matrix27_of_state state27m state27

theorem stability_through_crossing :
    ThroughCrossing critical7 ∧ ThroughCrossing critical27 :=
  stretch_from_matrices verified7 verified27

theorem stretch_goal :
    (∀ τ : ℝ, 0 ≤ τ → τ < critical7.firstDelay → subject7.CompleteGAS τ) ∧
    (∀ τ : ℝ, 0 ≤ τ → τ < critical27.firstDelay → subject27.CompleteGAS τ) :=
  ⟨fun τ ht h => stability_through_crossing.1.2.2 τ ht h.le,
   fun τ ht h => stability_through_crossing.2.2.2 τ ht h.le⟩

theorem at_crossing :
    subject7.CompleteGAS critical7.firstDelay ∧ subject27.CompleteGAS critical27.firstDelay :=
  ⟨stability_through_crossing.1.2.2 _ critical7.first_pos.le le_rfl,
   stability_through_crossing.2.2.2 _ critical27.first_pos.le le_rfl⟩

end Bio.glucose_insulin_sdm_global_stability
