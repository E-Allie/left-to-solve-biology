import Full.Anchor7
import Full.Anchor27

/-! First-delay enclosures in physical minutes. The bounds are rational. -/
namespace Bio.glucose_insulin_sdm_global_stability
open Tight

lemma minute_interval {m : Model} {s : Scale m} {t : Seed} (h : Tight.Valid t s)
    {l u : ℝ} (h1 : 0 < low t.G 2) (h2 : 0 < low t.w 100) (h3 : 0 ≤ low t.θ 500)
    (hl : l ≤ low t.θ 500/(high t.w 100*(m.b/low t.G 2)))
    (hu : high t.θ 500/(low t.w 100*(m.b/high t.G 2)) ≤ u) :
    l ≤ s.firstDelay ∧ s.firstDelay ≤ u := by
  obtain ⟨a,b⟩ := bracket_critical s h1 h.basal h2 ⟨h.box.wl,h.box.wu⟩ h.phase h3
  exact ⟨hl.trans a,b.trans hu⟩

theorem precise_delays :
    (74882090140508/10^12 ≤ critical7.firstDelay ∧
      critical7.firstDelay ≤ 74882090140509/10^12) ∧
    (254561173659448/10^12 ≤ critical27.firstDelay ∧
      critical27.firstDelay ≤ 254561173659449/10^12) := by
  constructor
  · apply minute_interval anchor7
    all_goals norm_num [seed7,subject7,low,high,Tight.unit]
  apply minute_interval anchor27
  all_goals norm_num [seed27,subject27,low,high,Tight.unit]

end Bio.glucose_insulin_sdm_global_stability
