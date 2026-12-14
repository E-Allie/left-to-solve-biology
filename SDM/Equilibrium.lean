import SDM.WellPosed

/-! Positive trajectories and the unique positive equilibrium. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model
open Steps

lemma positive_linear {y q : ℝ → ℝ} (h0 : 0 < y 0)
    (hy : ContinuousOn y (Ici 0)) (hq : Continuous q)
    (h : ∀ t, 0 < t → ∃ z, HasDerivAt y z t ∧ 0 ≤ z + q t * y t)
    {t : ℝ} (ht : 0 ≤ t) : 0 < y t := by
  let f := fun s => Real.exp (prim q s) * y s
  have hfc : ContinuousOn f (Ici 0) :=
    (Real.continuous_exp.comp (prim_cont hq)).continuousOn.mul hy
  have hf (s : ℝ) (hs : s ∈ interior (Ici (0 : ℝ))) :
      DifferentiableAt ℝ f s ∧ 0 ≤ deriv f s := by
    rw [interior_Ici] at hs
    obtain ⟨z, hz, hn⟩ := h s hs
    have hd : HasDerivAt f (Real.exp (prim q s) * q s * y s + Real.exp (prim q s) * z) s :=
      (prim_deriv hq s).exp.mul hz
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    nlinarith only [mul_nonneg (Real.exp_pos (prim q s)).le hn]
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici _) hfc
    (fun s hs => (hf s hs).1.differentiableWithinAt) (fun s hs => (hf s hs).2)
  have H : 0 < f t := lt_of_lt_of_le (show 0 < f 0 from mul_pos (Real.exp_pos _) h0)
    (hm (mem_Ici.mpr le_rfl) ht ht)
  exact pos_of_mul_pos_right H (Real.exp_pos _).le

theorem solution_pos (m : Model) {τ : ℝ} (hτ : 0 ≤ τ) {G I : ℝ → ℝ} (hs : m.Sol τ G I)
    {t : ℝ} (ht : -τ ≤ t) : 0 < G t ∧ 0 < I t := by
  rcases le_total t 0 with h | h
  · exact hs.2.2.1 t ⟨ht, h⟩
  have hz : -τ ≤ 0 := neg_nonpos.mpr hτ
  have h0 := hs.2.2.1 0 ⟨hz, le_rfl⟩
  have hG : ContinuousOn G (Ici 0) := hs.1.mono (Ici_subset_Ici.mpr hz)
  have hI : ContinuousOn I (Ici 0) := hs.2.1.mono (Ici_subset_Ici.mpr hz)
  let q := fun s => m.e + m.a * I (max 0 s)
  have hq : Continuous q := continuous_const.add (continuous_const.mul
    (hI.comp_continuous (continuous_const.max continuous_id) (le_max_left 0)))
  constructor
  · apply positive_linear h0.1 hG hq _ h
    intro s hs'
    refine ⟨_, hs.2.2.2.1 s hs', ?_⟩
    dsimp [q]
    rw [max_eq_right hs'.le]
    linarith only [m.hb]
  · apply positive_linear h0.2 hI (continuous_const (y := m.c)) _ h
    intro s hs'
    refine ⟨_, hs.2.2.2.2 s hs', ?_⟩
    rw [sub_add_cancel]
    exact m.secretion_nn _

lemma secretion_pos (m : Model) {x : ℝ} (hx : 0 < x) : 0 < m.secretion x := by
  unfold secretion hill
  rw [max_eq_left hx.le]
  have hn := Real.rpow_pos_of_pos hx m.γ
  exact mul_pos m.hd (div_pos hn (add_pos (Real.rpow_pos_of_pos m.hα m.γ) hn))

lemma secretion_mono (m : Model) : Monotone m.secretion := by
  intro x y hxy
  apply mul_le_mul_of_nonneg_left _ m.hd.le
  have ha := Real.rpow_pos_of_pos m.hα m.γ
  have hp := Real.rpow_le_rpow (le_max_right x 0) (max_le_max hxy (le_refl (0 : ℝ))) m.hγ.le
  unfold hill
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg ha (Real.rpow_nonneg (le_max_right x 0) _))
    (add_pos_of_pos_of_nonneg ha (Real.rpow_nonneg (le_max_right y 0) _))]
  nlinarith only [mul_le_mul_of_nonneg_left hp ha.le]

theorem equilibrium (m : Model) : ∃! E, m.Eqm E := by
  let j := fun x => m.secretion x / m.c
  let f := fun x => x * (m.e + m.a * j x)
  have hj (x) : 0 ≤ j x := div_nonneg (m.secretion_nn x) m.hc.le
  have hjm : Monotone j := fun _ _ h => div_le_div_of_nonneg_right (m.secretion_mono h) m.hc.le
  have hf : Continuous f := continuous_id.mul
    (continuous_const.add (continuous_const.mul (m.secretion_cont.div_const _)))
  have hfm : StrictMonoOn f (Ici 0) := by
    intro x hx y hy hxy
    exact lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hxy (add_pos_of_pos_of_nonneg m.he
        (mul_nonneg m.ha.le (hj x))))
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hjm hxy.le) m.ha.le)) hy)
  have he := m.he
  have hbe := div_pos m.hb he
  have hi : m.b ≤ f (m.b / m.e) := by
    have hn := mul_nonneg hbe.le (mul_nonneg m.ha.le (hj (m.b / m.e)))
    dsimp [f]
    rw [mul_add, div_mul_cancel₀ _ he.ne']
    exact le_add_of_nonneg_right hn
  have hlo : f 0 < m.b := by simpa [f] using m.hb
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hbe.le hf.continuousOn
    (show m.b ∈ Icc (f 0) (f (m.b / m.e)) from ⟨hlo.le, hi⟩)
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 (by
    rintro rfl
    exact hlo.ne hfx)
  refine ⟨(x, j x), ⟨hx0, div_pos (m.secretion_pos hx0) m.hc, ?_, ?_⟩, ?_⟩
  · change m.b - m.e * x - m.a * x * j x = 0
    dsimp [f] at hfx
    linarith
  · change m.secretion x - m.c * (m.secretion x / m.c) = 0
    rw [mul_div_cancel₀ _ m.hc.ne', sub_self]
  · rintro ⟨y, i⟩ ⟨hy, _, h1, h2⟩
    change 0 < y at hy
    change m.secretion y - m.c * i = 0 at h2
    have hiy : i = j y := (eq_div_iff m.hc.ne').mpr (by linarith)
    have hfy : f y = m.b := by
      change m.b - m.e * y - m.a * y * i = 0 at h1
      dsimp [f]
      rw [← hiy]
      linarith
    have hyx := hfm.injOn hy.le hx0.le (hfy.trans hfx.symm)
    rw [hiy, hyx]

end Bio.glucose_insulin_sdm_global_stability.Model
