import Extension.Chamber27
import Extension.Robustness

/-! Independent 30 percent perturbations, with no constraint linking
the parameter choices. The bounds include all smaller nonnegative delays. -/
namespace Bio.glucose_insulin_sdm_global_stability

lemma Nearby.prod {m n : Model} {e : ℝ} (h : Nearby m n e) :
    n.a*n.d ≤ ((1+e)*m.a)*((1+e)*m.d) :=
  mul_le_mul h.a.2 h.d.2 n.hd.le (n.ha.le.trans h.a.2)

theorem box7_30 : StableBox subject7 (101688/10000) (3/10) := by
  intro m h τ ht hu
  apply Model.chamber7 (m := m) (r := 127/1000) (by norm_num) ht
  · linarith only [hu]
  · rw [le_div_iff₀ (by norm_num)]
    exact le_trans (by norm_num [subject7]) h.c.1
  · rw [Model.amplitude,div_le_iff₀ (by norm_num)]
    exact h.prod.trans (by norm_num [subject7])
  exact h.γ.2.trans (by norm_num [subject7])

theorem box27_30 : StableBox subject27 (85/4) (3/10) := by
  intro m h τ ht hu
  apply Model.chamber27 (m := m) (r := 63/1000) (by norm_num) ht
  · linarith only [hu]
  · rw [le_div_iff₀ (by norm_num)]
    exact le_trans (by norm_num [subject27]) h.c.1
  · rw [Model.amplitude,div_le_iff₀ (by norm_num)]
    exact h.prod.trans (by norm_num [subject27])
  · exact h.γ.2.trans (by norm_num [subject27])
  have ha := m.hα
  rw [Model.supply,div_le_iff₀ (by positivity)]
  have hh := h.b.2
  have hh' := h.α.1
  norm_num [subject27] at hh hh'
  linarith only [hh,hh']

theorem box6_30 : StableBox subject6 (33/4) (3/10) := by
  apply slope_box (by norm_num)
  norm_num [subject6]

theorem box8_30 : StableBox subject8 (624999/100000) (3/10) := by
  apply slope_box (by norm_num)
  norm_num [subject8]

theorem robust_four :
    StableBox subject7 (101688/10000) (3/10) ∧
    StableBox subject27 (85/4) (3/10) ∧
    StableBox subject6 (33/4) (3/10) ∧
    StableBox subject8 (624999/100000) (3/10) :=
  ⟨box7_30,box27_30,box6_30,box8_30⟩

end Bio.glucose_insulin_sdm_global_stability
