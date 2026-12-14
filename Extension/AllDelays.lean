import Extension.UnitGain
import Extension.Instability

/-!
An all-parameter equivalence for γ > 1, including equality in the
delay-independent test of Palumbo, Panunzi and De Gaetano.
-/
open Set
namespace Bio.glucose_insulin_sdm_global_stability
namespace Scale
variable {m : Model} (s : Scale m)

theorem unit_gain (hg : 1 < m.γ) (hk : s.K ≤ 1) {τ : ℝ} (ht : 0 ≤ τ) :
    m.CompleteGAS τ := by
  apply m.complete_nonneg ht
  apply m.gas_of_trivial_orbits ht
  intro G I h
  obtain ⟨B,_,hb⟩ := h.1
  let l := sInf (range G)
  let u := sSup (range G)
  have hlo : BddBelow (range G) := ⟨0,by rintro _ ⟨t,rfl⟩;exact (hb t).1.1⟩
  have hhi : BddAbove (range G) := ⟨B,by rintro _ ⟨t,rfl⟩;exact (hb t).1.2⟩
  have hgu (t : ℝ) : l ≤ G t ∧ G t ≤ u :=
    ⟨csInf_le hlo (mem_range_self t),le_csSup hhi (mem_range_self t)⟩
  obtain ⟨hI,hG⟩ := m.range_map h hgu
  have h1 : m.H u ≤ l := le_csInf (range_nonempty G) (by
    rintro _ ⟨t,rfl⟩;exact (hG t).1)
  have h2 : u ≤ m.H l := csSup_le (range_nonempty G) (by
    rintro _ ⟨t,rfl⟩;exact (hG t).2)
  have heq := s.collapse hg hk ((hgu 0).1.trans (hgu 0).2) h1 h2
  have ha := s.bracket (heq.le.trans h2) (h1.trans heq.le)
  have hg0 := le_antisymm ((hgu 0).2.trans (heq.ge.trans ha.1))
    (ha.2.trans (heq.ge.trans (hgu 0).1))
  have hJ : m.J s.E.1 = s.E.2 := by
    have hs : m.secretion s.E.1 = m.c*s.E.2 := sub_eq_zero.mp s.eqm.2.2.2
    rw [Model.J,hs,mul_div_cancel_left₀ _ m.hc.ne']
  have hl := le_antisymm ha.1 (ha.2.trans heq.ge)
  have hu := heq.symm.trans hl
  have hi0 := le_antisymm ((hI 0).2.trans_eq ((congrArg m.J hu).trans hJ))
    (((congrArg m.J hl).trans hJ).symm.trans_le (hI 0).1)
  rw [hg0,hi0]
  exact s.eqm

theorem delay_independent_iff (hg : 1 < m.γ) :
    (∀ τ : ℝ, 0 ≤ τ → m.CompleteGAS τ) ↔ s.K ≤ 1 := by
  refine ⟨fun h => ?_,fun hk _ ht => s.unit_gain hg hk ht⟩
  by_contra! hK
  let z := s.critical hK
  have hz : z.Balanced := s.critical_balanced hK
  have hτ : z.firstDelay < z.firstDelay+1 := lt_add_one _
  exact z.unstable_after hz hτ (((h _ (z.first_pos.trans hτ).le).1.2 _ z.eqm).1)

lemma biological_gain : s.K ≤ 1 ↔
    m.γ*m.a*s.E.2/(1+(s.E.1/m.α)^m.γ) ≤ m.e+m.a*s.E.2 := by
  change s.K ≤ 1 ↔ m.γ*m.a*s.E.2/(1+s.ρ) ≤ _
  have h := s.posA
  have hr := s.posρ
  rw [← s.rest,K,div_le_one (by positivity),div_le_iff₀ (by positivity)]
  rw [show 1-m.e/s.A = (m.a*s.E.2)/s.A from by field_simp; linarith only [s.rest],
    div_mul_eq_mul_div,div_le_iff₀ h]
  constructor <;> intro h' <;> linarith only [h']

end Scale

/-- The criterion is necessary and sufficient for stability at all delays.
It makes no general sufficiency claim at an individual subcritical delay. -/
theorem all_delays_iff (m : Model) (hg : 1 < m.γ) (E : ℝ × ℝ) (h : m.Eqm E) :
    (∀ τ : ℝ, 0 ≤ τ → m.CompleteGAS τ) ↔
      m.γ*m.a*E.2/(1+(E.1/m.α)^m.γ) ≤ m.e+m.a*E.2 := by
  let s : Scale m := ⟨E,h,1,one_pos⟩
  exact (s.delay_independent_iff hg).trans s.biological_gain

theorem comparison_gains :
    (baseScale subject6).K ≤ 1 ∧ (baseScale subject8).K ≤ 1 ∧
    (baseScale subject13).K ≤ 1 ∧ 1 < critical7.K ∧ 1 < critical27.K := by
  refine ⟨((baseScale subject6).delay_independent_iff (by norm_num [subject6])).mp
      (fun _ ht => (every_delay_classified _ ht).2.2.1),
    ((baseScale subject8).delay_independent_iff (by norm_num [subject8])).mp
      (fun _ ht => (every_delay_classified _ ht).2.2.2.1),
    ((baseScale subject13).delay_independent_iff (by norm_num [subject13])).mp
      (fun _ ht => (every_delay_classified _ ht).2.2.2.2),
    critical7.strong (by norm_num [subject7]) (by norm_num [subject7]),
    critical27.strong (by norm_num [subject27]) (by norm_num [subject27])⟩

end Bio.glucose_insulin_sdm_global_stability
