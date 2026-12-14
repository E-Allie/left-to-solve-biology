import Extension.Ceiling

/-! Localize the energy proof to a glucose ceiling that every trajectory
eventually enters. The delay inequality is strict. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

lemma cap_gain (m : Model) {E : ℝ × ℝ} (hE : m.Eqm E) {U : ℝ} (hU : E.1 < U)
    (x : ℝ) (hx : x ≤ lx E.1 U) :
    (m.osc hE.1).l x ≤ m.γ*m.a*m.secretion U := by
  have he := Real.exp_le_exp.mpr (show x + Real.log E.1 ≤ Real.log U from
    le_sub_iff_add_le.mp hx)
  rw [Real.exp_add,Real.exp_log hE.1,Real.exp_log (hE.1.trans hU),mul_comm] at he
  exact (m.gain_vs_secretion (mul_pos hE.1 (Real.exp_pos x))).trans
    (mul_le_mul_of_nonneg_left (m.secretion_mono he) (mul_pos m.hγ m.ha).le)

theorem gas_of_ceiling (m : Model) {τ U : ℝ} (hτ : 0 ≤ τ)
    (h : m.Inward τ U) (hL : m.γ*m.a*m.secretion U*τ < m.c) : m.GAS τ := by
  refine ⟨m.equilibrium,?_⟩
  intro E hE
  have he := h.basal _ hE
  have hu : 0 ≤ lx E.1 U := sub_nonneg.mpr (Real.log_le_log hE.1 he.le)
  have hpos := mul_pos (mul_pos m.hγ m.ha) (m.secretion_pos (hE.1.trans he))
  let o := (m.osc hE.1).cut hu hpos (m.cap_gain hE he)
  let M : o.Margin τ := Oscillator.margin hτ hL
  have hz := neg_nonpos.mpr hτ
  constructor
  · intro ε hε
    obtain ⟨r,hr,hb⟩ := m.from_origin hE hε
    obtain ⟨s,hsp,keep⟩ := M.stability hr
    obtain ⟨d,hd,hstart⟩ := m.near_equilibrium hE hsp
    obtain ⟨e,hee,hstay⟩ := h.close hτ hE
    refine ⟨min d e,lt_min hd hee,?_⟩
    intro G I hs hist t ht
    obtain ⟨u,hx,hv⟩ := m.transform hE hτ hs
    have h0 := hstay _ _ hs (fun t hh =>
      ⟨(lt_min_iff.mp (hist t hh).1).2,(lt_min_iff.mp (hist t hh).2).2⟩)
    have h1 (a : ℝ) (ha : -τ ≤ a) : u.x (0+a) ≤ lx E.1 U := by
      rw [zero_add,hx a ha]
      exact sub_le_sub (Real.log_le_log (m.solution_pos hτ hs ha).1 (h0 _ ha)) le_rfl
    let v : o.Motion τ := Oscillator.shiftCut u hu hpos (m.cap_gain hE he) le_rfl h1
    have h2 (a : ℝ) (ha : a ∈ Icc (-τ) 0) := hstart _ _
      (lt_min_iff.mp (hist a ha).1).1 (lt_min_iff.mp (hist a ha).2).1
    have h3 (a : ℝ) (ha : a ∈ Icc (-τ) 0) : |v.x a| < s := by
      change |u.x (0+a)| < s
      rw [zero_add,hx a ha.1]
      exact (h2 a ha).1
    have h4 : |v.v 0| < s := by
      change |u.v (0+0)| < s
      rw [zero_add,hv 0 le_rfl]
      exact (h2 _ ⟨hz,le_rfl⟩).2
    have H : |u.x (0+t)| < r ∧ |u.v (0+t)| < r := keep v h3 h4 t ht
    rw [zero_add,hx t (hz.trans ht),hv t ht] at H
    exact hb _ _ (m.solution_pos hτ hs (hz.trans ht)).1 H.1 H.2
  intro G I hs
  obtain ⟨S,hS,hstay⟩ := h.eventual hτ hs
  obtain ⟨u,hx,hv⟩ := m.transform hE hτ hs
  let T := S+τ
  have ht : 0 ≤ T := add_nonneg hS hτ
  have h1 (a : ℝ) (ha : -τ ≤ a) : u.x (T+a) ≤ lx E.1 U := by
    have hr : S ≤ T+a := by unfold T;linarith
    have h' := hz.trans (hS.trans hr)
    rw [hx (T+a) h']
    exact sub_le_sub (Real.log_le_log (m.solution_pos hτ hs h').1 (hstay _ hr)) le_rfl
  let v : o.Motion τ := Oscillator.shiftCut u hu hpos (m.cap_gain hE he) ht h1
  obtain ⟨hx',hv'⟩ := M.attraction v
  have htime := tendsto_atTop_add_const_right atTop (-T)
    (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
  have tx : Tendsto u.x atTop (𝓝 0) := by
    apply (hx'.comp htime).congr'
    exact Eventually.of_forall (fun s => congrArg u.x (show T+(s + -T)=s by ring))
  have tv : Tendsto u.v atTop (𝓝 0) := by
    apply (hv'.comp htime).congr'
    exact Eventually.of_forall (fun s => congrArg u.v (show T+(s + -T)=s by ring))
  have tg : Tendsto (fun t => E.1 * Real.exp (u.x t)) atTop (𝓝 E.1) := by
    simpa only [Real.exp_zero,mul_one] using (tx.rexp.const_mul E.1)
  have ti : Tendsto (fun t => m.recover E.1 (u.x t) (u.v t)) atTop (𝓝 E.2) := by
    have H := ((m.recover_cont hE.1).tendsto (0,0)).comp (tx.prodMk_nhds tv)
    simpa only [Function.comp_def,m.recover_eq hE] using H
  constructor
  · apply tg.congr'
    filter_upwards [eventually_ge_atTop (-τ)] with t htt
    rw [hx t htt,inv_lx hE.1 (m.solution_pos hτ hs htt).1]
  apply ti.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t htt
  rw [hx t (hz.trans htt),hv t htt,m.inv_vel hE.1 (m.solution_pos hτ hs (hz.trans htt)).1]

end Bio.glucose_insulin_sdm_global_stability.Model
