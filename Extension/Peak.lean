import Extension.Almost

/-! Normalize at a point exceeding half the supremum. The exceptional
joining time then moves with the approximate solution. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Weighted

structure SmallError (d : Weighted) (ε : ℝ) (X Y : ℝ → ℝ) : Prop where
  cx : Continuous X
  cy : Continuous Y
  bd : ∃ b, ∀ t, |X t|+|Y t| ≤ b
  nz : X 0 ≠ 0
  dx : ∀ t, t ≠ 0 → ∃ r, HasDerivAt X r t ∧ |r-(-d.p*X t-Y t)| ≤ ε*|X t|
  dy : ∀ t, t ≠ 0 → ∃ r, HasDerivAt Y r t ∧
    |r-(d.k*X (t-d.τ)-d.q*Y t)| ≤ ε*|X (t-d.τ)|

lemma normalize {d : Weighted} {ε : ℝ} (he : 0 < ε) {X Y : ℝ → ℝ}
    (h : d.SmallError ε X Y) : ∃ c U V, d.Almost ε c U V := by
  let f := fun t => |X t| + |Y t|
  let B := sSup (range f)
  obtain ⟨b,hb⟩ := h.bd
  have hbd : BddAbove (range f) := ⟨b,by rintro _ ⟨t,rfl⟩;exact hb t⟩
  have hf (t) : f t ≤ B := le_csSup hbd (mem_range_self t)
  have hp : 0 < B := lt_of_lt_of_le
    (add_pos_of_pos_of_nonneg (abs_pos.mpr h.nz) (abs_nonneg _)) (hf 0)
  have hx (t) : |X t| ≤ B := (le_add_of_nonneg_right (abs_nonneg _)).trans (hf t)
  have hy (t) : |Y t| ≤ B := (le_add_of_nonneg_left (abs_nonneg _)).trans (hf t)
  obtain ⟨z,hz,hh⟩ := exists_lt_of_lt_csSup (range_nonempty f) (half_lt_self hp)
  obtain ⟨T,rfl⟩ := hz
  let U := fun t => X (T+t)/B
  let V := fun t => Y (T+t)/B
  refine ⟨-T,U,V,(h.cx.comp (continuous_const.add continuous_id)).div_const _,
    (h.cy.comp (continuous_const.add continuous_id)).div_const _,?_,?_,?_,?_,?_⟩
  · intro t
    rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact hx _
  · intro t
    rw [abs_div,abs_of_pos hp,div_le_one hp]
    exact hy _
  · unfold U V
    rw [add_zero,abs_div,abs_div,abs_of_pos hp,← add_div,le_div_iff₀ hp]
    unfold f at hh
    linarith only [hh]
  · intro t ht
    obtain ⟨r,hr,he'⟩ := h.dx (T+t) (by intro h₀;apply ht;linarith)
    refine ⟨_,(Model.shift_deriv hr).div_const B,?_⟩
    unfold U V
    rw [← mul_div_assoc,← sub_div,← sub_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact he'.trans (mul_le_mul_of_nonneg_left (hx _) he.le)
  intro t ht
  obtain ⟨r,hr,he'⟩ := h.dy (T+t) (by intro h₀;apply ht;linarith)
  refine ⟨_,(Model.shift_deriv hr).div_const B,?_⟩
  unfold U V
  rw [← add_sub_assoc,← mul_div_assoc,← mul_div_assoc,← sub_div,← sub_div,abs_div,
    abs_of_pos hp,div_le_iff₀ hp]
  exact he'.trans (mul_le_mul_of_nonneg_left (hx _) he.le)

theorem threshold {d : Weighted} (h : d.Gap) :
    ∃ ε > 0, ∀ X Y, ¬d.SmallError ε X Y := by
  obtain ⟨ε,hε,h₀⟩ := uniform_gap h
  refine ⟨ε,hε,?_⟩
  intro X Y hk
  obtain ⟨c,U,V,hu⟩ := normalize hε hk
  exact h₀ c U V hu

end Bio.glucose_insulin_sdm_global_stability.Weighted
