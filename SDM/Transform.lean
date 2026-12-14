import SDM.Basics
import SDM.Oscillator

/-! Each solution gives a motion. Both changes of coordinates are continuous
at the corresponding equilibria. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

noncomputable def lx (g z : ℝ) : ℝ := Real.log z - Real.log g
noncomputable def recover (m : Model) (g x v : ℝ) : ℝ :=
  (m.b / (g * Real.exp x) - m.e - v) / m.a

lemma inv_lx {g z : ℝ} (hg : 0 < g) (hz : 0 < z) : g * Real.exp (lx g z) = z := by
  rw [lx, Real.exp_sub, Real.exp_log hz, Real.exp_log hg, mul_div_cancel₀ _ hg.ne']

lemma inv_vel (m : Model) {g z : ℝ} (hg : 0 < g) (hz : 0 < z) (i : ℝ) :
    m.recover g (lx g z) (m.vel z i) = i := by
  rw [recover, inv_lx hg hz, vel, sub_sub_cancel, mul_div_cancel_left₀ _ m.ha.ne']

lemma recover_eq (m : Model) {E : ℝ × ℝ} (hE : m.Eqm E) :
    m.recover E.1 0 0 = E.2 := by
  have h := m.inv_vel hE.1 hE.1 E.2
  simpa only [lx, sub_self, m.vel_eq hE] using h

lemma recover_cont (m : Model) {g : ℝ} (hg : 0 < g) :
    Continuous (fun z : ℝ × ℝ => m.recover g z.1 z.2) :=
  (((continuous_const.div (continuous_const.mul (Real.continuous_exp.comp continuous_fst))
    (fun z => (mul_pos hg (Real.exp_pos z.1)).ne')).sub continuous_const).sub
    continuous_snd).div_const _

lemma derivative_vel (m : Model) {E : ℝ × ℝ} (hE : m.Eqm E)
    {z i : ℝ → ℝ} {t y : ℝ} (hz : 0 < z t) (hy : 0 < y)
    (dz : HasDerivAt z (m.b - m.e * z t - m.a * z t * i t) t)
    (di : HasDerivAt i (m.secretion y - m.c * i t) t) :
    HasDerivAt (fun s => m.vel (z s) (i s))
      (-(m.c + (m.osc hE.1).k (lx E.1 (z t))) * m.vel (z t) (i t) -
        m.c * (m.osc hE.1).f (lx E.1 (z t)) - (m.osc hE.1).p (lx E.1 y)) t := by
  have h := (((hasDerivAt_const t m.b).div dz hz.ne').sub_const m.e).sub (di.const_mul m.a)
  convert h using 1 <;> try rfl
  simp only [osc, inv_lx hE.1 hz, inv_lx hE.1 hy]
  have hsec : m.secretion E.1 = m.c * E.2 := sub_eq_zero.mp hE.2.2.2
  have hrest : m.b / E.1 = m.e + m.a * E.2 := by
    have he := m.vel_eq hE
    unfold vel at he
    linarith
  rw [hsec, hrest]
  unfold vel
  field_simp [hz.ne']
  ring

theorem transform (m : Model) {E : ℝ × ℝ} (hE : m.Eqm E)
    {τ : ℝ} (hτ : 0 ≤ τ) {G I : ℝ → ℝ} (hs : m.Sol τ G I) :
    ∃ u : (m.osc hE.1).Motion τ,
      (∀ t ≥ -τ, u.x t = lx E.1 (G t)) ∧
      (∀ t ≥ 0, u.v t = m.vel (G t) (I t)) := by
  let z := fun t => G (max (-τ) t)
  let i := fun t => I (max (-τ) t)
  have cz : Continuous z :=
    hs.1.comp_continuous (continuous_const.max continuous_id) (le_max_left (-τ))
  have ci : Continuous i :=
    hs.2.1.comp_continuous (continuous_const.max continuous_id) (le_max_left (-τ))
  have hz (s : ℝ) : 0 < z s := (m.solution_pos hτ hs (le_max_left (-τ) s)).1
  have dz (t : ℝ) (ht : 0 < t) :
      HasDerivAt z (m.b - m.e * z t - m.a * z t * i t) t := by
    have h : -τ < t := by linarith
    simpa only [z, i, max_eq_right h.le] using clamp_deriv h (hs.2.2.2.1 t ht)
  have di (t : ℝ) (ht : 0 < t) :
      HasDerivAt i (m.secretion (z (t - τ)) - m.c * i t) t := by
    have h : -τ < t := by linarith
    have h' : -τ ≤ t - τ := by linarith
    simpa only [z, i, max_eq_right h.le, max_eq_right h', secretion] using
      clamp_deriv h (hs.2.2.2.2 t ht)
  let x := fun t => lx E.1 (z t)
  let v := fun t => m.vel (z t) (i t)
  have cx : Continuous x := (cz.log (fun s => (hz s).ne')).sub continuous_const
  have cv : Continuous v := ((continuous_const.div cz (fun s => (hz s).ne')).sub
    continuous_const).sub (continuous_const.mul ci)
  have dx (t : ℝ) (ht : 0 < t) : HasDerivAt x (v t) t := by
    convert ((dz t ht).log (hz t).ne').sub_const (Real.log E.1) using 1 <;> try rfl
    dsimp [v, vel]
    field_simp [(hz t).ne']
  exact ⟨⟨x,v,cx,cv,dx, fun t ht =>
      m.derivative_vel hE (hz t) (hz (t - τ)) (dz t ht) (di t ht)⟩,
    fun t ht => by simp only [x, z, max_eq_right ht],
    fun t ht => by simp only [v, z, i, max_eq_right (neg_nonpos.mpr hτ |>.trans ht)]⟩

end Bio.glucose_insulin_sdm_global_stability.Model
