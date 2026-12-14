import Extension.SectorExclusion
import SDM.Physical

/-! Convert the glucose model to the two signals of the sector argument.
The original normalized time is retained by changing the derivative scale. -/
open Filter Set Real Topology
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability.Scale
open Spectral

noncomputable def direct {m : Model} (s : Scale m) (r x : ℝ) :=
  s.A/r*(1-Real.exp (-x))
noncomputable def delayed {m : Model} (s : Scale m) (r x : ℝ) :=
  m.a*(m.secretion (s.E.1 * Real.exp x)-m.secretion s.E.1)/r^2

lemma delayed_eq {m : Model} (s : Scale m) (r x : ℝ) :
    s.delayed r x = s.A*s.K*m.c*s.feedback x/r^2 := by
  have he : m.secretion s.E.1 = m.c*s.E.2 := sub_eq_zero.mp s.eqm.2.2.2
  unfold delayed
  rw [he,s.response]

lemma delayed_diff {m : Model} (s : Scale m) (r x : ℝ) :
    HasDerivAt (s.delayed r) (m.gain (s.E.1 * Real.exp x)/r^2) x :=
  (m.response_deriv s.eqm.1 x).div_const _

lemma direct_diff {m : Model} (s : Scale m) (r x : ℝ) :
    HasDerivAt (s.direct r) (m.b/(r*(s.E.1 * Real.exp x))) x := by
  have h := (((hasDerivAt_id' x).neg.exp).const_sub 1).const_mul (s.A/r)
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply,Real.exp_neg,A]
  ring

noncomputable def sectorMotion {m : Model} (s : Scale m) {r τ : ℝ}
    (hr : 0 < r) (ht : 0 ≤ τ)
    {G I : ℝ → ℝ} (h : m.Entire τ G I) :
    Sector.Motion (s.direct r) (s.delayed r) (r/s.speed) (m.c/r) (s.speed*τ) := by
  let u := s.curve ht h
  let b := s.A*s.K/r
  let J := fun t => b * u.j t
  have hJ : Tracked 2 J := (u.tracking 2).2.compose
    (g := fun y : ℝ => b*y) (contDiff_const.mul contDiff_id)
  refine ⟨u.x,J,div_pos hr s.posSpeed,mul_nonneg s.posSpeed.le ht,(u.tracking 2).1,hJ,?_,?_,?_,?_,?_⟩
  · intro hx
    have hj : Tendsto u.j tails (𝓝 0) := u.signal_decay hx 5
    simpa only [mul_zero] using hj.const_mul b
  · unfold direct
    fun_prop
  · have he : s.delayed r = fun x => s.A*s.K*m.c*s.feedback x/r^2 :=
      funext (s.delayed_eq r)
    rw [he]
    have hh : ContDiff ℝ ∞ s.feedback := (s.loop ht).ch
    exact (contDiff_const.mul (hh.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞))).div_const _
  · intro t
    have he : s.w*deriv u.x t = -(1-Real.exp (-u.x t)) - s.K*u.j (t-s.speed*τ) := u.eqx t
    unfold direct J b
    rw [div_div_eq_mul_div]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← sub_div]
    apply congrArg (fun z : ℝ => z/r)
    unfold speed at he ⊢
    linear_combination s.A*he
  intro t
  have he : s.speed/m.c*deriv u.j t = s.feedback (u.x t) - u.j t := u.eqj t
  have hd : deriv J t = b * deriv u.j t :=
    ((diff_smooth u.sj t).hasDerivAt.const_mul b).deriv
  rw [hd,s.delayed_eq]
  unfold J b
  have hc := m.hc
  field_simp at he ⊢
  linear_combination -s.A*s.K*he

end Bio.glucose_insulin_sdm_global_stability.Scale
