import SDM.Reduction

/-! Entire solutions satisfy the feedback interval inclusions. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

lemma ceiling_on_line {u : ℝ → ℝ} {k b D : ℝ} (hk : 0 < k) (hb : ∀ t, u t ≤ b)
    (hd : ∀ t, ∃ d, HasDerivAt u d t ∧ d ≤ k * (D - u t)) (t : ℝ) : u t ≤ D := by
  let w := fun x => Real.exp (k*x) * (u x - D)
  have Hw (x : ℝ) : ∃ z, HasDerivAt w z x ∧ z ≤ 0 := by
    obtain ⟨d,hx,hu⟩ := hd x
    have H := (((hasDerivAt_id' x).const_mul k).exp).mul (hx.sub_const D)
    refine ⟨_,H,?_⟩
    linarith only [mul_le_mul_of_nonneg_left hu (Real.exp_pos (k*x)).le]
  have hm : Antitone w := by
    apply antitone_of_deriv_nonpos
    · intro x
      obtain ⟨_,h,_⟩ := Hw x
      exact h.differentiableAt
    intro x
    obtain ⟨z,h,hz⟩ := Hw x
    rwa [h.deriv]
  have H : Tendsto (fun s : ℝ => Real.exp (k*s) * (b-D)) atBot (𝓝 (0:ℝ)) := by
    have ht : Tendsto (fun s : ℝ => k*s) atBot atBot :=
      Tendsto.const_mul_atBot hk tendsto_id
    simpa only [Function.comp_def,zero_mul] using (Real.tendsto_exp_atBot.comp ht).mul_const (b-D)
  have hw : w t ≤ 0 := by
    apply ge_of_tendsto H
    filter_upwards [eventually_le_atBot t] with s hs
    exact (hm hs).trans (mul_le_mul_of_nonneg_left (sub_le_sub (hb s) le_rfl)
      (Real.exp_pos _).le)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hw (Real.exp_pos _))

lemma floor_on_line {u : ℝ → ℝ} {k b D : ℝ} (hk : 0 < k) (hb : ∀ t, b ≤ u t)
    (hd : ∀ t, ∃ d, HasDerivAt u d t ∧ k * (D - u t) ≤ d) (t : ℝ) : D ≤ u t := by
  apply le_of_neg_le_neg
  apply ceiling_on_line (u := fun x => -u x) hk (fun s => neg_le_neg (hb s)) _ t
  intro x
  obtain ⟨d,hx,h⟩ := hd x
  exact ⟨-d,hx.neg,by linarith⟩

noncomputable def J (m : Model) (x : ℝ) := m.secretion x / m.c
noncomputable def drain (m : Model) (x : ℝ) := m.e + m.a * m.J x
noncomputable def H (m : Model) (x : ℝ) := m.b / m.drain x

lemma drain_pos (m : Model) (x : ℝ) : 0 < m.drain x :=
  add_pos_of_pos_of_nonneg m.he (mul_nonneg m.ha.le (div_nonneg (m.secretion_nn _) m.hc.le))
lemma Hpos (m : Model) (x : ℝ) : 0 < m.H x := div_pos m.hb (m.drain_pos x)

lemma Hmax (m : Model) (x : ℝ) : m.H x ≤ m.b / m.e :=
  div_le_div_of_nonneg_left m.hb.le m.he
    (le_add_of_nonneg_right (mul_nonneg m.ha.le (div_nonneg (m.secretion_nn x) m.hc.le)))

lemma Hanti (m : Model) : Antitone m.H := by
  intro x y h
  exact div_le_div_of_nonneg_left m.hb.le (m.drain_pos x) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (m.secretion_mono h) m.hc.le) m.ha.le))

theorem range_map (m : Model) {τ l u : ℝ} {G I : ℝ → ℝ} (h : m.Entire τ G I)
    (hg : ∀ t, l ≤ G t ∧ G t ≤ u) :
    (∀ t, m.J l ≤ I t ∧ I t ≤ m.J u) ∧ (∀ t, m.H u ≤ G t ∧ G t ≤ m.H l) := by
  obtain ⟨B,_,hb⟩ := h.1
  have hI (t : ℝ) : m.J l ≤ I t ∧ I t ≤ m.J u := by
    have hc (z : ℝ) : m.c * m.J z = m.secretion z := mul_div_cancel₀ _ m.hc.ne'
    constructor
    · apply floor_on_line m.hc (fun x => (hb x).2.1) _ t
      intro x
      refine ⟨_,h.2.2 x,?_⟩
      rw [mul_sub,hc]
      exact sub_le_sub (m.secretion_mono (hg (x-τ)).1) le_rfl
    apply ceiling_on_line m.hc (fun x => (hb x).2.2) _ t
    intro x
    refine ⟨_,h.2.2 x,?_⟩
    rw [mul_sub,hc]
    exact sub_le_sub (m.secretion_mono (hg (x-τ)).2) le_rfl
  have hc (z : ℝ) : m.drain z * m.H z = m.b := mul_div_cancel₀ _ (m.drain_pos z).ne'
  refine ⟨hI,fun t => ⟨?_,?_⟩⟩
  · apply floor_on_line (m.drain_pos u) (fun x => (hb x).1.1) _ t
    intro x
    refine ⟨_,h.2.1 x,?_⟩
    rw [mul_sub,hc]
    unfold drain
    linarith only [mul_le_mul_of_nonneg_left (hI x).2
      (mul_nonneg m.ha.le (hb x).1.1)]
  apply ceiling_on_line (m.drain_pos l) (fun x => (hb x).1.2) _ t
  intro x
  refine ⟨_,h.2.1 x,?_⟩
  rw [mul_sub,hc]
  unfold drain
  linarith only [mul_le_mul_of_nonneg_left (hI x).1 (mul_nonneg m.ha.le (hb x).1.1)]

end Bio.glucose_insulin_sdm_global_stability.Model
