import SDM.ZeroDelay

/-! Existence and uniqueness at every nonnegative delay. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

theorem complete_nonneg (m : Model) {τ : ℝ} (ht : 0 ≤ τ) (h : m.GAS τ) :
    m.CompleteGAS τ := by
  rcases ht.eq_or_lt with rfl|ht
  · refine ⟨h,?_⟩
    intro g i _ _ hp
    have hz : (0:ℝ) ∈ Icc (-(0:ℝ)) 0 := by simp
    obtain ⟨G,I,hs,hG,hI⟩ := m.zero_solution (hp _ hz).1 (hp _ hz).2
    refine ⟨G,I,hs,?_,?_,fun _ ht => m.solution_pos le_rfl hs ht,?_⟩
    · intro t ht
      have he : t = 0 := by simpa using ht
      rwa [he]
    · intro t ht
      have he : t = 0 := by simpa using ht
      rwa [he]
    intro G' I' hs' hG' hI'
    rw [neg_zero]
    exact m.zero_unique hs' hs ((hG' hz).trans hG.symm) ((hI' hz).trans hI.symm)
  exact m.complete_of_gas ht h

end Bio.glucose_insulin_sdm_global_stability.Model
