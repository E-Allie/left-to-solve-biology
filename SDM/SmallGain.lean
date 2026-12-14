import SDM.Range

/-! Delay-independent criterion on a range containing all complete orbits. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

lemma gain_vs_secretion (m : Model) {z : ℝ} (hz : 0 < z) :
    m.gain z ≤ m.γ * m.a * m.secretion z := by
  have hα := Real.rpow_pos_of_pos m.hα m.γ
  have ht := Real.rpow_pos_of_pos hz m.γ
  have hd := add_pos hα ht
  unfold gain secretion hill
  rw [max_eq_left hz.le]
  field_simp [hd.ne', hd]
  linarith only [mul_pos (mul_pos (mul_pos m.ha m.hd) m.hγ) ht]

lemma drain_deriv (m : Model) (t : ℝ) :
    HasDerivAt (fun x => m.drain (Real.exp x)) (m.gain (Real.exp t) / m.c) t := by
  have h := m.response_deriv (g := 1) one_pos t
  simp only [one_mul] at h
  have h' := ((h.add_const (m.a*m.secretion 1)).div_const m.c).const_add m.e
  have he : (fun x => m.drain (Real.exp x)) =
      fun x => m.e + (m.a * (m.secretion (Real.exp x) - m.secretion 1) +
        m.a*m.secretion 1) / m.c := by
    funext x
    unfold drain J
    ring
  rw [he]
  exact h'

lemma ratio_decreases (m : Model) {U : ℝ} (hγ : 1 ≤ m.γ)
    (hc : (m.γ-1)*m.a*m.secretion U < m.c*m.e)
    {l u : ℝ} (hl : 0 < l) (hlu : l < u) (hu : u ≤ U) :
    m.drain u / u < m.drain l / l := by
  let f := fun x => m.drain (Real.exp x) / Real.exp x
  have hd (x : ℝ) :
      HasDerivAt f ((m.gain (Real.exp x)/m.c*Real.exp x -
        m.drain (Real.exp x)*Real.exp x)/(Real.exp x)^2) x :=
    (m.drain_deriv x).div (Real.hasDerivAt_exp x) (Real.exp_pos x).ne'
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hlog := Real.log_lt_log hl hlu
  have hu0 := hl.trans hlu
  have H : StrictAntiOn f (Icc (Real.log l) (Real.log u)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuousOn
    intro x hx
    have hxu := (interior_subset hx).2
    have hz : Real.exp x ≤ U := by
      have hh := Real.exp_le_exp.mpr hxu
      rw [Real.exp_log hu0] at hh
      exact hh.trans hu
    have hs := mul_le_mul_of_nonneg_left (m.secretion_mono hz)
      (mul_nonneg (sub_nonneg.mpr hγ) m.ha.le)
    have hsmall : m.gain (Real.exp x)/m.c < m.drain (Real.exp x) := by
      rw [div_lt_iff₀ m.hc,drain,J,add_mul,mul_assoc,div_mul_cancel₀ _ m.hc.ne']
      linarith only [hs,hc,m.gain_vs_secretion (Real.exp_pos x)]
    rw [(hd x).deriv]
    exact div_neg_of_neg_of_pos (sub_neg.mpr
      (mul_lt_mul_of_pos_right hsmall (Real.exp_pos x))) (sq_pos_of_pos (Real.exp_pos x))
  simpa only [f,Real.exp_log hu0,Real.exp_log hl] using
    H (left_mem_Icc.mpr hlog.le) (right_mem_Icc.mpr hlog.le) hlog

/-- A sufficient condition for every nonnegative delay. The alternative
upper bound permits two applications of the decreasing feedback map. -/
theorem all_delays (m : Model) {U : ℝ} (hγ : 1 ≤ m.γ)
    (hU : m.b/m.e ≤ U ∨ m.H (m.H (m.b/m.e)) ≤ U)
    (hc : (m.γ-1)*m.a*m.secretion U < m.c*m.e)
    {τ : ℝ} (hτ : 0 ≤ τ) : m.GAS τ := by
  apply m.gas_of_trivial_orbits hτ
  intro G I h
  obtain ⟨B,_,hb⟩ := h.1
  let l := sInf (range G)
  let u := sSup (range G)
  have hlo : BddBelow (range G) := ⟨0,by rintro _ ⟨t,rfl⟩; exact (hb t).1.1⟩
  have hhi : BddAbove (range G) := ⟨B,by rintro _ ⟨t,rfl⟩; exact (hb t).1.2⟩
  have hgu (t : ℝ) : l ≤ G t ∧ G t ≤ u :=
    ⟨csInf_le hlo (mem_range_self t), le_csSup hhi (mem_range_self t)⟩
  obtain ⟨hI,hG⟩ := m.range_map h hgu
  have H₁ : m.H u ≤ l := le_csInf (range_nonempty G) (by
    rintro _ ⟨t,rfl⟩
    exact (hG t).1)
  have H₂ : u ≤ m.H l := csSup_le (range_nonempty G) (by
    rintro _ ⟨t,rfl⟩
    exact (hG t).2)
  have hl := (m.Hpos u).trans_le H₁
  have hu := H₂.trans (m.Hmax l)
  have hcap : u ≤ U := hU.elim hu.trans
    (fun h' => H₂.trans ((m.Hanti ((m.Hanti hu).trans H₁)).trans h'))
  have heq : l = u := by
    apply le_antisymm ((hgu 0).1.trans (hgu 0).2)
    by_contra! hlt
    have hr := (div_lt_div_iff₀ (hl.trans hlt) hl).mp
      (m.ratio_decreases hγ hc hl hlt hcap)
    linarith only [hr,(div_le_iff₀ (m.drain_pos u)).mp H₁,
      (le_div_iff₀ (m.drain_pos l)).mp H₂]
  have gconst : G = fun _ => l := funext fun t =>
    le_antisymm ((hgu t).2.trans_eq heq.symm) (hgu t).1
  have iconst : I = fun _ => m.J l := funext fun t =>
    le_antisymm ((hI t).2.trans_eq (congrArg m.J heq.symm)) (hI t).1
  obtain ⟨hg,hi⟩ := m.entire_pos h 0
  have hdG : HasDerivAt G 0 0 := gconst.symm ▸ hasDerivAt_const (0:ℝ) l
  have hdI : HasDerivAt I 0 0 := iconst.symm ▸ hasDerivAt_const (0:ℝ) (m.J l)
  have hzero := (h.2.2 0).unique hdI
  rw [show G (0-τ) = G 0 by rw [gconst]] at hzero
  exact ⟨hg,hi,(h.2.1 0).unique hdG,hzero⟩

end Bio.glucose_insulin_sdm_global_stability.Model
