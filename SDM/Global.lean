import SDM.Transform
import SDM.Stability

/-! Global asymptotic stability under a single symbolic inequality. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

lemma near_equilibrium (m : Model) {E : ℝ × ℝ} (hE : m.Eqm E)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ z i : ℝ, |z - E.1| < δ → |i - E.2| < δ →
        |lx E.1 z| < r ∧ |m.vel z i| < r := by
  have hc : ContinuousAt (fun x : ℝ => lx E.1 (x + E.1)) 0 :=
    ((continuousAt_id.add continuousAt_const).log
      (show (0 : ℝ) + E.1 ≠ 0 by simpa using hE.1.ne')).sub continuousAt_const
  obtain ⟨a, ha, hx⟩ := small_one hc (by simp [lx]) hr
  have hv : ContinuousAt (fun p : ℝ × ℝ => m.vel (p.1 + E.1) (p.2 + E.2)) (0,0) :=
    ((continuousAt_const.div (continuous_fst.continuousAt.add continuousAt_const)
      (show (0 : ℝ) + E.1 ≠ 0 by simpa using hE.1.ne')).sub continuousAt_const).sub
      (continuousAt_const.mul (continuous_snd.continuousAt.add continuousAt_const))
  obtain ⟨b, hb, hy⟩ := small_pair hv (by simpa only [zero_add] using m.vel_eq hE) hr
  refine ⟨min a b, lt_min ha hb, fun z i hz hi => ?_⟩
  exact ⟨by simpa only [sub_add_cancel] using hx _ (lt_min_iff.mp hz).1,
    by simpa only [sub_add_cancel] using hy _ _ (lt_min_iff.mp hz).2 (lt_min_iff.mp hi).2⟩

lemma from_origin (m : Model) {E : ℝ × ℝ} (hE : m.Eqm E)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ z i : ℝ, 0 < z → |lx E.1 z| < r → |m.vel z i| < r →
      |z - E.1| < ε ∧ |i - E.2| < ε := by
  have hx : Continuous (fun x : ℝ => E.1 * Real.exp x - E.1) :=
    (continuous_const.mul Real.continuous_exp).sub continuous_const
  have hr : Continuous (fun p : ℝ × ℝ => m.recover E.1 p.1 p.2 - E.2) :=
    (m.recover_cont hE.1).sub continuous_const
  obtain ⟨a, ha, ha'⟩ := small_one hx.continuousAt (by simp) he
  obtain ⟨b, hb, hb'⟩ := small_pair hr.continuousAt (by simp [m.recover_eq hE]) he
  refine ⟨min a b, lt_min ha hb, fun z i hz hx' hv => ?_⟩
  exact ⟨by simpa only [inv_lx hE.1 hz] using ha' _ (lt_min_iff.mp hx').1,
    by simpa only [m.inv_vel hE.1 hz] using hb' _ _ (lt_min_iff.mp hx').2 (lt_min_iff.mp hv).2⟩

/-- A sufficient condition for GAS. The zero-delay case is included. -/
theorem gas_of_slope (m : Model) {τ : ℝ} (hτ : 0 ≤ τ) (h : m.slope * τ < m.c) :
    m.GAS τ := by
  refine ⟨m.equilibrium, ?_⟩
  intro E hE
  let M : (m.osc hE.1).Margin τ := Oscillator.margin hτ h
  have hz : -τ ≤ 0 := neg_nonpos.mpr hτ
  constructor
  · intro ε he
    obtain ⟨r, hr, back⟩ := m.from_origin hE he
    obtain ⟨s, hsp, keep⟩ := M.stability hr
    obtain ⟨δ, hδ, start⟩ := m.near_equilibrium hE hsp
    refine ⟨δ, hδ, ?_⟩
    intro G I hsol hist t ht
    obtain ⟨u,hx,hv⟩ := m.transform hE hτ hsol
    have hx0 (a : ℝ) (ha : a ∈ Icc (-τ) 0) : |u.x a| < s := by
      rw [hx a ha.1]
      exact (start _ _ (hist a ha).1 (hist a ha).2).1
    have h0 := hist 0 ⟨hz,le_rfl⟩
    have hv0 : |u.v 0| < s := by
      rw [hv 0 le_rfl]
      exact (start _ _ h0.1 h0.2).2
    have H := keep u hx0 hv0 t ht
    rw [hx t (hz.trans ht), hv t ht] at H
    exact back _ _ (m.solution_pos hτ hsol (hz.trans ht)).1 H.1 H.2
  · intro G I hsol
    obtain ⟨u,hx,hv⟩ := m.transform hE hτ hsol
    obtain ⟨tx,tv⟩ := M.attraction u
    have tg : Tendsto (fun t => E.1 * Real.exp (u.x t)) atTop (𝓝 E.1) := by
      simpa only [Real.exp_zero, mul_one] using (tx.rexp.const_mul E.1)
    have ti : Tendsto (fun t => m.recover E.1 (u.x t) (u.v t)) atTop (𝓝 E.2) := by
      have H := ((m.recover_cont hE.1).tendsto (0,0)).comp (tx.prodMk_nhds tv)
      simpa only [Function.comp_def, m.recover_eq hE] using H
    constructor
    · apply tg.congr'
      filter_upwards [eventually_ge_atTop (-τ)] with t ht
      rw [hx t ht, inv_lx hE.1 (m.solution_pos hτ hsol ht).1]
    · apply ti.congr'
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [hx t (hz.trans ht), hv t ht, m.inv_vel hE.1 (m.solution_pos hτ hsol (hz.trans ht)).1]

theorem complete_of_slope (m : Model) {τ : ℝ} (hτ : 0 < τ) (h : m.slope * τ < m.c) :
    m.CompleteGAS τ :=
  m.complete_of_gas hτ (m.gas_of_slope hτ.le h)

end Bio.glucose_insulin_sdm_global_stability.Model
