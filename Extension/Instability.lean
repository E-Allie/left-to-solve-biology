import Extension.Join
import Extension.Results

/-!
Nonlinear instability above the first crossing. The proof uses no
linearization principle from an external library. A root supplies the
past, stability would supply an arbitrarily accurate approximate solution,
and the uniform gap rules that out.
-/
namespace Bio.glucose_insulin_sdm_global_stability

theorem Scale.unstable_of_root {m : Model} (s : Scale m) {τ : ℝ} (ht : 0 < τ)
    {z : ℂ} (hz : 0 < z.re) (hr : s.characteristic τ z = 0) : ¬s.Stable τ := by
  intro hs
  obtain ⟨β,hb,hβ,hgap⟩ := s.gap_weighted ht.le hz
  obtain ⟨ε,he,hi⟩ := Weighted.threshold hgap
  obtain ⟨r⟩ := s.mode ht.le hb hβ hr
  obtain ⟨δ,hd,hl⟩ := s.tolerance he
  obtain ⟨k,G,I,h⟩ := Scale.close_of_stable hs ht hb r hd
  exact hi h.X h.Y (h.small_error he hl)

theorem Scale.unstable_after {m : Model} (s : Scale m) (h : s.Balanced)
    {τ : ℝ} (ht : s.firstDelay < τ) : ¬s.Stable τ := by
  have hp := s.first_pos.trans ht
  obtain ⟨z,hz,hr⟩ := (s.right_half_plane h hp.le).mpr ht
  exact s.unstable_of_root hp hz hr

def Sharp {m : Model} (s : Scale m) : Prop :=
  ∀ τ : ℝ, 0 ≤ τ →
    (m.GAS τ ↔ τ ≤ s.firstDelay) ∧
    (m.CompleteGAS τ ↔ τ ≤ s.firstDelay) ∧
    (s.Stable τ ↔ τ ≤ s.firstDelay)

theorem sharp_of_crossing {m : Model} (s : Scale m) (hb : s.Balanced)
    (h : ThroughCrossing s) : Sharp s := by
  intro τ ht
  have stable (hg : m.GAS τ) : s.Stable τ := (hg.2 _ s.eqm).1
  have necessary (hs : s.Stable τ) : τ ≤ s.firstDelay :=
    le_of_not_gt fun h' => s.unstable_after hb h' hs
  exact ⟨⟨fun hg => necessary (stable hg),h.2.1 τ ht⟩,
    ⟨fun hg => necessary (stable hg.1),h.2.2 τ ht⟩,
    ⟨necessary,fun hu => stable (h.2.1 τ ht hu)⟩⟩

theorem exact_stability_ranges : Sharp critical7 ∧ Sharp critical27 :=
  ⟨sharp_of_crossing critical7 balanced7 stability_through_crossing.1,
    sharp_of_crossing critical27 balanced27 stability_through_crossing.2⟩

theorem every_delay_classified (τ : ℝ) (ht : 0 ≤ τ) :
    (subject7.CompleteGAS τ ↔ τ ≤ critical7.firstDelay) ∧
    (subject27.CompleteGAS τ ↔ τ ≤ critical27.firstDelay) ∧
    subject6.CompleteGAS τ ∧ subject8.CompleteGAS τ ∧ subject13.CompleteGAS τ :=
  ⟨(exact_stability_ranges.1 τ ht).2.1,(exact_stability_ranges.2 τ ht).2.1,
   subject6.complete_nonneg ht (transfer6 ht),subject8.complete_nonneg ht (transfer8 ht),
   subject13.complete_nonneg ht (transfer13 ht)⟩

end Bio.glucose_insulin_sdm_global_stability
