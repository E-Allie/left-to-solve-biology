import SDM.LogModel

/-! Logarithmic velocity and the full initial-value problem. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

noncomputable def vel (m : Model) (z i : ℝ) : ℝ := m.b / z - m.e - m.a * i

lemma vel_eq (m : Model) {E : ℝ × ℝ} (hE : m.Eqm E) : m.vel E.1 E.2 = 0 := by
  have he := hE.2.2.1
  unfold vel
  field_simp [hE.1.ne']
  linarith

lemma clamp_deriv {f : ℝ → ℝ} {t y a : ℝ} (ht : a < t) (h : HasDerivAt f y t) :
    HasDerivAt (fun s => f (max a s)) y t := by
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [max_eq_right (mem_Ioi.mp hs).le]

/-- The contract plus existence, positivity and uniqueness on the entire
physical time domain for each positive continuous history. -/
def CompleteGAS (m : Model) (τ : ℝ) : Prop :=
  m.GAS τ ∧ ∀ g i : ℝ → ℝ,
    ContinuousOn g (Icc (-τ) 0) → ContinuousOn i (Icc (-τ) 0) →
    (∀ t ∈ Icc (-τ) 0, 0 < g t ∧ 0 < i t) →
    ∃ G I, m.Sol τ G I ∧ EqOn G g (Icc (-τ) 0) ∧ EqOn I i (Icc (-τ) 0) ∧
      (∀ t ≥ -τ, 0 < G t ∧ 0 < I t) ∧
      ∀ G' I', m.Sol τ G' I' → EqOn G' g (Icc (-τ) 0) → EqOn I' i (Icc (-τ) 0) →
        EqOn G' G (Ici (-τ)) ∧ EqOn I' I (Ici (-τ))

theorem complete_of_gas (m : Model) {τ : ℝ} (ht : 0 < τ) (h : m.GAS τ) :
    m.CompleteGAS τ := by
  refine ⟨h, ?_⟩
  intro g i hg hi hp
  obtain ⟨G,I,hs,hG,hI⟩ := m.exists_solution ht hg hi hp
  refine ⟨G,I,hs,hG,hI,fun _ hu => m.solution_pos ht.le hs hu,?_⟩
  intro G' I' hs' hG' hI'
  have h0 : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨by linarith, le_rfl⟩
  obtain ⟨H,K⟩ := m.future_unique ht hs' hs (hG'.trans hG.symm) ((hI' h0).trans (hI h0).symm)
  exact ⟨H, fun t hu => (le_total t 0).elim (fun h' => (hI'.trans hI.symm) ⟨hu,h'⟩)
    (fun h' => K h')⟩

end Bio.glucose_insulin_sdm_global_stability.Model
