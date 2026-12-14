import SDM.ZeroEstimate

/-!
No compact positive nonconstant complete trajectory implies GAS.
The argument even gives uniform eventual attraction for bounded sets
of initial present values, allowing unbounded variation in the history.
-/
open Filter Set Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

def TrivialOrbits (m : Model) (τ : ℝ) : Prop :=
  ∀ G I : ℝ → ℝ, m.Entire τ G I → m.Eqm (G 0,I 0)

theorem bounded_attraction (m : Model) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : m.TrivialOrbits τ) {E : ℝ × ℝ} (hE : m.Eqm E)
    {C : ℝ} (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ G I, m.Sol τ G I → G 0 ≤ C → I 0 ≤ C →
      ∀ t ≥ (N : ℝ), |G t-E.1| < ε ∧ |I t-E.2| < ε := by
  by_contra H
  have bad (n : ℕ) :
      ∃ G I, m.Sol τ G I ∧ G 0 ≤ C ∧ I 0 ≤ C ∧
        ∃ t ≥ (n : ℝ), ¬ (|G t-E.1| < ε ∧ |I t-E.2| < ε) := by
    by_contra! ha
    exact H ⟨n,ha⟩
  choose G I hs hG hI S hS he using bad
  obtain ⟨B,hB,hb⟩ := m.uniform_bounds hτ hC
  have ht : Tendsto S atTop atTop := tendsto_atTop_mono hS tendsto_natCast_atTop_atTop
  obtain ⟨l,hl,g,i,hfull,hg,hi⟩ := m.translate_limit G I hs hB
    (fun n => hb _ _ (hs n) (hG n) (hI n)) ht
  have eq := m.equilibrium.unique (h g i hfull) hE
  change (g 0,i 0) = E at eq
  have heqG : g 0 = E.1 := congrArg Prod.fst eq
  have heqI : i 0 = E.2 := congrArg Prod.snd eq
  rw [heqG] at hg
  rw [heqI] at hi
  obtain ⟨n,hx,hy⟩ := ((Metric.tendsto_nhds.mp hg ε hε).and
    (Metric.tendsto_nhds.mp hi ε hε)).exists
  apply he n
  exact ⟨by simpa only [Real.dist_eq] using hx, by simpa only [Real.dist_eq] using hy⟩

lemma finite_time (m : Model) {τ : ℝ} (hτ : 0 ≤ τ) {E : ℝ × ℝ} (hE : m.Eqm E)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ G I, m.Sol τ G I →
      (∀ t ∈ Icc (-τ) 0, |G t-E.1| < δ ∧ |I t-E.2| < δ) →
      ∀ t ∈ Icc 0 (N:ℝ), |G t-E.1| < ε ∧ |I t-E.2| < ε := by
  rcases hτ.eq_or_lt with rfl|hτ
  · exact m.finite_zero hE _ _ hε
  obtain ⟨n,hn⟩ := exists_nat_gt (N/τ)
  obtain ⟨δ,hδ,hf⟩ := m.finite_stability hτ.le hE n ε hε
  refine ⟨δ,hδ,?_⟩
  intro G I hs hist t ht
  exact hf _ _ hs hist t ⟨(neg_nonpos.mpr hτ.le).trans ht.1,ht.2.trans ((div_lt_iff₀ hτ).mp hn).le⟩

theorem gas_of_trivial_orbits (m : Model) {τ : ℝ} (hτ : 0 ≤ τ)
    (h : m.TrivialOrbits τ) : m.GAS τ := by
  refine ⟨m.equilibrium,?_⟩
  intro E hE
  constructor
  · intro ε hε
    have hc := add_pos (add_pos hE.1 hE.2.1) one_pos
    obtain ⟨N,hN⟩ := m.bounded_attraction hτ h hE hc hε
    obtain ⟨δ,hδ,hf⟩ := m.finite_time hτ hE N hε
    refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
    intro G I hs hist t ht
    rcases le_total t (N:ℝ) with hlow|hhigh
    · exact hf _ _ hs (fun s h' => ⟨(lt_min_iff.mp (hist s h').1).1,
        (lt_min_iff.mp (hist s h').2).1⟩) t ⟨ht,hlow⟩
    obtain ⟨hG,hI⟩ := hist 0 ⟨neg_nonpos.mpr hτ,le_rfl⟩
    apply hN _ _ hs _ _ t hhigh
    · linarith only [(abs_lt.mp (lt_min_iff.mp hG).2).2,hE.2.1]
    · linarith only [(abs_lt.mp (lt_min_iff.mp hI).2).2,hE.1]
  · intro G I hs
    have hp := hs.2.2.1 0 ⟨neg_nonpos.mpr hτ,le_rfl⟩
    have H (ε : ℝ) (he : 0 < ε) :
        ∃ b, ∀ t ≥ b, |G t-E.1| < ε ∧ |I t-E.2| < ε := by
      obtain ⟨N,hN⟩ := m.bounded_attraction hτ h hE (add_pos hp.1 hp.2) he
      exact ⟨N,hN _ _ hs (le_add_of_nonneg_right hp.2.le) (le_add_of_nonneg_left hp.1.le)⟩
    constructor
    · apply Metric.tendsto_atTop.mpr
      intro ε he
      obtain ⟨b,hb⟩ := H ε he
      exact ⟨b,fun t ht => by rw [Real.dist_eq]; exact (hb t ht).1⟩
    · apply Metric.tendsto_atTop.mpr
      intro ε he
      obtain ⟨b,hb⟩ := H ε he
      exact ⟨b,fun t ht => by rw [Real.dist_eq]; exact (hb t ht).2⟩

end Bio.glucose_insulin_sdm_global_stability.Model
