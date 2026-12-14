import SDM.Dissipation

/-!
A nonnegative function cannot decrease at a uniformly positive rate forever.
One mean value theorem application gives a time when the full energy is small.
Monotonicity then keeps it small for every later time.
-/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Oscillator.Margin

lemma slow_time {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (u : o.Motion τ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, τ < t ∧ u.v t ^ 2 + o.p (u.x t) ^ 2 + u.cost t < δ := by
  let b := m.q / 2 * δ
  have hb : 0 < b := mul_pos (half_pos m.hq) hδ
  let T := τ + (m.V u τ + 1) / b
  have hT : τ < T := lt_add_of_pos_right _ (div_pos
    (add_pos_of_nonneg_of_pos (m.nonneg u _) one_pos) hb)
  have hd (x : ℝ) (hx : x ∈ Ioo τ T) : DifferentiableAt ℝ (m.V u) x :=
    (m.derivative u (m.ht.trans_lt hx.1)).differentiableAt
  obtain ⟨t, ht, h⟩ := exists_deriv_eq_slope (m.V u) hT (m.continuous u).continuousOn
    (fun x hx => (hd x hx).differentiableWithinAt)
  refine ⟨t, ht.1, ?_⟩
  have hs : -b < deriv (m.V u) t := by
    rw [h, lt_div_iff₀ (sub_pos.mpr hT)]
    have he : (T - τ) * b = m.V u τ + 1 := by
      dsimp [T]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ hb.ne']
    linarith only [he, m.nonneg u T]
  dsimp [b] at hs
  apply lt_of_mul_lt_mul_left _ (half_pos m.hq).le
  linarith only [hs, m.dissipation u ht.1]

lemma small_time {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (u : o.Motion τ) {ε : ℝ} (he : 0 < ε) : ∃ t, τ < t ∧ m.V u t < ε := by
  obtain ⟨r, hr, hrE⟩ := m.well.small (half_pos he)
  obtain ⟨s, hs, hsp⟩ := gap_of_increasing o.mp o.p0 hr
  have hR := m.r_pos
  have hτ := m.ht
  have hden : 0 < m.R * τ + 1 := by positivity
  let δ := min (min (r^2) (s^2)) (ε / 2 / (m.R * τ + 1))
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨t, ht, h⟩ := m.slow_time u hδ
  simp only [δ, lt_min_iff] at h
  obtain ⟨⟨hv, hp⟩, hJ⟩ := h
  have hJn := u.cost_nn hτ t
  have hsv : |u.v t| < r := by
    have hvs : u.v t ^ 2 < r ^ 2 := by linarith only [hv, sq_nonneg (o.p (u.x t)), hJn]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hvs hr.le)
  have hxp : |o.p (u.x t)| < s := by
    have hps : o.p (u.x t) ^ 2 < s ^ 2 := by linarith only [hp, sq_nonneg (u.v t), hJn]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hps hs.le)
  have hm : m.R * (τ * u.cost t) < ε / 2 := by
    have hJ' : u.cost t < ε / 2 / (m.R * τ + 1) := by
      linarith only [hJ, sq_nonneg (u.v t), sq_nonneg (o.p (u.x t))]
    linarith only [(lt_div_iff₀ hden).mp hJ', hJn]
  exact ⟨t, ht, (m.upper u t).trans_lt (by
    linarith only [hm, hrE _ _ (hsp _ hxp) hsv])⟩

theorem attraction {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (u : o.Motion τ) : Tendsto u.x atTop (𝓝 0) ∧ Tendsto u.v atTop (𝓝 0) := by
  have H (ε : ℝ) (he : 0 < ε) :
      ∃ t, ∀ s ≥ t, |u.x s| < ε ∧ |u.v s| < ε := by
    obtain ⟨δ, hδ, h⟩ := m.well.gap he
    obtain ⟨t, ht, ht'⟩ := m.small_time u hδ
    exact ⟨t, fun s hs => h _ _ ((m.lower u s).trans_lt
      ((m.decreasing u ht.le (ht.le.trans hs) hs).trans_lt ht'))⟩
  constructor
  · apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨t, ht⟩ := H ε he
    exact ⟨t, fun s hs => by simpa only [Real.dist_eq, sub_zero] using (ht s hs).1⟩
  · apply Metric.tendsto_atTop.mpr
    intro ε he
    obtain ⟨t, ht⟩ := H ε he
    exact ⟨t, fun s hs => by simpa only [Real.dist_eq, sub_zero] using (ht s hs).2⟩

end Bio.glucose_insulin_sdm_global_stability.Oscillator.Margin
