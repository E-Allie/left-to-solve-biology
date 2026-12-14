import SDM.Memory

/-!
A strict Lyapunov functional. Multiplication by the velocity alone controls
only the kinetic energy. A small multiple of the feedback in the multiplier
controls the position as well. The memory term pays for the delayed force.
-/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Oscillator
open Steps

structure Margin (o : Oscillator) (τ : ℝ) where
  q : ℝ
  ht : 0 ≤ τ
  hq : 0 < q
  gap : o.L * τ + q * (1 + o.L + (1 + o.L^2 * τ) * τ / 2) ≤ o.c

noncomputable def margin {o : Oscillator} {τ : ℝ} (hτ : 0 ≤ τ) (hc : o.L * τ < o.c) : o.Margin τ := by
  have hl := o.hL
  have hh : 0 < 1 + o.L + (1 + o.L^2 * τ) * τ / 2 := by positivity
  refine ⟨(o.c - o.L * τ) / (1 + o.L + (1 + o.L^2 * τ) * τ / 2),
    hτ, div_pos (sub_pos.mpr hc) hh, ?_⟩
  rw [div_mul_cancel₀ _ hh.ne']
  linarith

namespace Margin

noncomputable def R {o : Oscillator} {τ : ℝ} (m : o.Margin τ) : ℝ := (o.L + m.q * (1 + o.L^2 * τ)) / 2

lemma r_pos {o : Oscillator} {τ : ℝ} (m : o.Margin τ) : 0 < m.R := by
  have hl := o.hL
  have hq := m.hq
  have ht := m.ht
  unfold R
  positivity

noncomputable def B {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (x : ℝ) : ℝ := o.c + o.k x - m.q * o.l x

lemma b_pos {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (x : ℝ) : 0 < m.B x := by
  have hq := m.hq
  have hl := o.hL
  have ht := m.ht
  have hnn : 0 ≤ m.q * ((1 + o.L^2 * τ) * τ / 2) := by positivity
  unfold B
  linarith only [hq, hnn, mul_nonneg hl.le ht, m.gap, o.hk x,
    mul_le_mul_of_nonneg_left (o.hmax x) hq.le]

noncomputable def well {o : Oscillator} {τ : ℝ} (m : o.Margin τ) : Well where
  force x := o.c * o.f x + o.p x + m.q * o.p x * m.B x
  shift x := m.q * o.p x
  fc := ((continuous_const.mul o.cf).add o.cp).add ((continuous_const.mul o.cp).mul
    ((continuous_const.add o.ck).sub (continuous_const.mul o.cl)))
  sc := continuous_const.mul o.cp
  s0 := by rw [o.p0, mul_zero]
  left x hx := by
    have hf : o.f x < 0 := (o.mf hx).trans_eq o.f0
    have hp : o.p x < 0 := (o.mp hx).trans_eq o.p0
    exact add_neg (add_neg (mul_neg_of_pos_of_neg o.hc hf) hp)
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg m.hq hp) (m.b_pos x))
  right x hx := by
    have hf : 0 < o.f x := o.f0.symm.trans_lt (o.mf hx)
    have hp : 0 < o.p x := o.p0.symm.trans_lt (o.mp hx)
    exact add_pos (add_pos (mul_pos o.hc hf) hp)
      (mul_pos (mul_pos m.hq hp) (m.b_pos x))

noncomputable def V {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (u : o.Motion τ) (t : ℝ) := m.well.energy (u.x t) (u.v t) + m.R * u.memory t

lemma lower {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (u : o.Motion τ) (t : ℝ) : m.well.energy (u.x t) (u.v t) ≤ m.V u t :=
  le_add_of_nonneg_right (mul_nonneg m.r_pos.le (u.memory_bounds m.ht t).1)

lemma nonneg {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (u : o.Motion τ) (t : ℝ) : 0 ≤ m.V u t := (m.well.nonneg _ _).trans (m.lower u t)

lemma upper {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (u : o.Motion τ) (t : ℝ) :
    m.V u t ≤ m.well.energy (u.x t) (u.v t) + m.R * (τ * u.cost t) :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (u.memory_bounds m.ht t).2 m.r_pos.le)

lemma continuous {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (u : o.Motion τ) : Continuous (m.V u) :=
  (m.well.continuous.comp (u.cx.prodMk u.cv)).add (continuous_const.mul
    (continuous_iff_continuousAt.mpr fun t => (u.memory_deriv t).continuousAt))

noncomputable def rate {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (x v y J : ℝ) : ℝ :=
  -m.B x * v ^ 2 - m.q * o.p x * (o.c * o.f x + o.p x)
  + (v + m.q * o.p x) * (o.p x - o.p y) + m.R * (τ * v ^ 2 - J)

lemma derivative {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (u : o.Motion τ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (m.V u) (m.rate (u.x t) (u.v t) (u.x (t - τ)) (u.cost t)) t := by
  have hx := u.dx t ht
  have hv := u.dv t ht
  have hU := (prim_deriv m.well.fc (u.x t)).comp t hx
  have hw := hv.add (((o.dp (u.x t)).comp t hx).const_mul m.q)
  have h := (hU.add ((hw.pow 2).div_const 2)).add ((u.memory_deriv t).const_mul m.R)
  convert h using 1 <;> try rfl
  simp only [rate, well, B, Pi.add_apply, Function.comp_apply]
  ring

/-- Two quadratic estimates on the delay error. This proof includes τ = 0. -/
lemma delay_cross {o : Oscillator} {τ : ℝ} (hτ : 0 ≤ τ) (v Δ J : ℝ) (hJ : 0 ≤ J) (hd : Δ^2 ≤ o.L^2 * τ * J) :
    2 * v * Δ ≤ o.L * (τ * v^2 + J) := by
  rcases hτ.eq_or_lt with h | h
  · rw [← h] at hd ⊢
    have : Δ = 0 := by nlinarith
    rw [this, mul_zero]
    simpa using mul_nonneg o.hL.le hJ
  apply le_of_mul_le_mul_left _ (mul_pos o.hL h)
  linarith only [hd, sq_nonneg (o.L * τ * v - Δ)]

lemma rate_bound {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (x v y J : ℝ) (hJ : 0 ≤ J)
    (hd : (o.p x - o.p y)^2 ≤ o.L^2 * τ * J) :
    m.rate x v y J ≤ -(m.q / 2) * (v^2 + o.p x ^ 2 + J) := by
  have h1 := delay_cross (o := o) m.ht v (o.p x - o.p y) J hJ hd
  have h2 := mul_le_mul_of_nonneg_left
    (show 2 * o.p x * (o.p x - o.p y) ≤ o.p x ^ 2 + o.L^2 * τ * J by
      linarith only [hd, sq_nonneg (o.p x - (o.p x - o.p y))]) m.hq.le
  have h3 := mul_nonneg (mul_pos m.hq o.hc).le (o.fp_nn x)
  have h4 := mul_le_mul_of_nonneg_right m.gap (sq_nonneg v)
  have h5 := mul_nonneg (o.hk x).le (sq_nonneg v)
  have h6 := mul_le_mul_of_nonneg_left (o.hmax x) (mul_nonneg m.hq.le (sq_nonneg v))
  have h7 := mul_nonneg m.hq.le (sq_nonneg v)
  unfold rate B R
  linarith only [h1,h2,h3,h4,h5,h6,h7]

lemma dissipation {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (u : o.Motion τ) {t : ℝ} (ht : τ < t) :
    deriv (m.V u) t ≤ -(m.q / 2) * (u.v t ^ 2 + o.p (u.x t) ^ 2 + u.cost t) := by
  rw [(m.derivative u (m.ht.trans_lt ht)).deriv]
  exact m.rate_bound _ _ _ _ (u.cost_nn m.ht t) (u.delayed_increment m.ht ht)

lemma decreasing {o : Oscillator} {τ : ℝ} (m : o.Margin τ) (u : o.Motion τ) : AntitoneOn (m.V u) (Ici τ) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) (m.continuous u).continuousOn
  · intro t ht
    rw [interior_Ici] at ht
    exact (m.derivative u (m.ht.trans_lt ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (m.dissipation u ht).trans (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (half_pos m.hq).le)
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (u.cost_nn m.ht t)))

end Margin
end Bio.glucose_insulin_sdm_global_stability.Oscillator
