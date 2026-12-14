import SDM.Attraction

/-!
The initial history need only be continuous. On the first delay interval
the delayed force acts as a bounded input. No history derivative is used.
-/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Oscillator
open Steps

noncomputable def initial (o : Oscillator) : Well where
  force x := o.c * o.f x
  shift _ := 0
  fc := continuous_const.mul o.cf
  sc := continuous_const
  s0 := rfl
  left _ hx := mul_neg_of_pos_of_neg o.hc ((o.mf hx).trans_eq o.f0)
  right _ hx := mul_pos o.hc (o.f0.symm.trans_lt (o.mf hx))

noncomputable def inputCost (o : Oscillator) (x : ℝ) := o.p x ^ 2 / (4 * o.c)
noncomputable def Motion.W {o : Oscillator} {τ : ℝ} (u : o.Motion τ) (t : ℝ) :=
  o.initial.energy (u.x t) (u.v t)

lemma Motion.start_bound {o : Oscillator} {τ : ℝ} (u : o.Motion τ) {t : ℝ} (ht : 0 < t) :
    ∃ z, HasDerivAt u.W z t ∧ z ≤ o.inputCost (u.x (t - τ)) := by
  let v := u.v t
  let y := o.p (u.x (t - τ))
  refine ⟨-(o.c + o.k (u.x t)) * v ^ 2 - v * y, ?_, ?_⟩
  · have hU := (prim_deriv o.initial.fc (u.x t)).comp t (u.dx t ht)
    have H := hU.add (((u.dv t ht).pow 2).div_const 2)
    have e : u.W = fun s => prim o.initial.force (u.x s) + u.v s ^ 2 / 2 := by
      funext s
      simp [W, Well.energy, initial]
    rw [e]
    convert H using 1 <;> try rfl
    simp only [v, y, initial]
    ring
  · change _ ≤ y ^ 2 / (4 * o.c)
    rw [le_div_iff₀ (mul_pos (by norm_num) o.hc)]
    linarith only [sq_nonneg (2 * o.c * v + y),
      mul_nonneg (mul_pos o.hc (o.hk (u.x t))).le (sq_nonneg v)]

lemma Motion.start_growth {o : Oscillator} {τ : ℝ} (u : o.Motion τ) {r : ℝ}
    (h : ∀ s ∈ Icc (-τ) 0, o.inputCost (u.x s) ≤ r)
    {t : ℝ} (ht : t ∈ Icc 0 τ) : u.W t ≤ u.W 0 + r * t := by
  rcases ht.1.eq_or_lt with h0 | h0
  · simp [← h0]
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : DifferentiableAt ℝ u.W s := by
    obtain ⟨_, h', _⟩ := u.start_bound hs.1
    exact h'.differentiableAt
  have hc : Continuous u.W := o.initial.continuous.comp (u.cx.prodMk u.cv)
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope u.W h0 hc.continuousOn
    (fun s hs => (hd s hs).differentiableWithinAt)
  obtain ⟨z,hz,hz'⟩ := u.start_bound hs.1
  have hsm : s - τ ∈ Icc (-τ) 0 := ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
  rw [hz.deriv, sub_zero] at he
  have hr := (div_le_iff₀ h0).mp (he.symm.trans_le (hz'.trans (h _ hsm)))
  linarith

lemma initial_stable (o : Oscillator) {τ : ℝ} (hτ : 0 ≤ τ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ u : o.Motion τ, (∀ s ∈ Icc (-τ) 0, |u.x s| < δ) → |u.v 0| < δ →
      ∀ s ∈ Icc 0 τ, |u.x s| < ε ∧ |u.v s| < ε := by
  obtain ⟨b, hb, h⟩ := o.initial.gap he
  let r := b / (1 + τ)
  have hr : 0 < r := div_pos hb (by positivity)
  obtain ⟨d, hd, hd'⟩ := o.initial.small hr
  have hc : Continuous o.inputCost := (o.cp.pow 2).div_const _
  obtain ⟨a, ha, ha'⟩ := small_one hc.continuousAt (by simp [inputCost, o.p0]) hr
  refine ⟨min d a, lt_min hd ha, ?_⟩
  intro u hx hv s hs
  have h0 : u.W 0 < r :=
    hd' _ _ (lt_min_iff.mp (hx 0 ⟨by linarith, le_rfl⟩)).1 (lt_min_iff.mp hv).1
  have h1 : u.W s ≤ u.W 0 + r * s :=
    u.start_growth (fun t ht => (le_abs_self _).trans (ha' _ (lt_min_iff.mp (hx t ht)).2).le) hs
  have hrb : r * (1 + τ) = b := div_mul_cancel₀ _ (by positivity)
  apply h
  change u.W s < b
  linarith only [h0, h1, hrb, mul_le_mul_of_nonneg_left hs.2 hr.le]

theorem Margin.stability {o : Oscillator} {τ : ℝ} (m : o.Margin τ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ u : o.Motion τ, (∀ s ∈ Icc (-τ) 0, |u.x s| < δ) → |u.v 0| < δ →
      ∀ t : ℝ, 0 ≤ t → |u.x t| < ε ∧ |u.v t| < ε := by
  obtain ⟨b, hb, hgap⟩ := m.well.gap he
  obtain ⟨d, hd, hsmall⟩ := m.well.small (half_pos hb)
  have hc : Continuous (fun x : ℝ => m.R * (τ * (τ * x^2))) := by fun_prop
  obtain ⟨a, ha, ha'⟩ := small_one hc.continuousAt (by simp) (half_pos hb)
  let r := min (min ε d) (a/2)
  have hr : 0 < r := lt_min (lt_min he hd) (half_pos ha)
  have hre : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hrd : r ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hra : |r| < a := by
    rw [abs_of_pos hr]
    exact (min_le_right _ _).trans_lt (half_lt_self ha)
  obtain ⟨δ,hδ,h0⟩ := o.initial_stable m.ht hr
  refine ⟨δ,hδ,?_⟩
  intro u hx hv t ht
  have hu := h0 u hx hv
  rcases le_total t τ with h | h
  · obtain ⟨gx,gv⟩ := hu t ⟨ht,h⟩
    exact ⟨gx.trans_le hre, gv.trans_le hre⟩
  have hJ := u.cost_upper m.ht (fun s hs => (hu s hs).2)
  have hM : m.R * (τ * u.cost τ) < b / 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ m.ht) m.r_pos.le).trans_lt
      ((le_abs_self _).trans_lt (ha' r hra))
  obtain ⟨gx,gv⟩ := hu τ ⟨m.ht,le_rfl⟩
  have hE := hsmall _ _ (gx.trans_le hrd) (gv.trans_le hrd)
  have hV : m.V u τ < b := by linarith only [m.upper u τ, hM, hE]
  exact hgap _ _ ((m.lower u t).trans_lt
    ((m.decreasing u (mem_Ici.mpr le_rfl) h h).trans_lt hV))

end Bio.glucose_insulin_sdm_global_stability.Oscillator
