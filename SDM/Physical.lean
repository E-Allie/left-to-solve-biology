import SDM.Normalize
import SDM.Range

/-! Every bounded entire SDM solution yields a bounded normalized curve. -/
open Set Filter Topology
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability.Scale
open Spectral

noncomputable def logG {m : Model} (s : Scale m) (G : ℝ → ℝ) (t : ℝ) :=
  Real.log (G (t/s.speed)) - Real.log s.E.1

noncomputable def insulin {m : Model} (s : Scale m) (τ : ℝ) (I : ℝ → ℝ) (t : ℝ) :=
  m.a * (I (t/s.speed+τ)-s.E.2) / (s.A*s.K)

lemma logG_exp {m : Model} (s : Scale m) {τ : ℝ} {G I : ℝ → ℝ}
    (h : m.Entire τ G I) (t : ℝ) :
    Real.exp (s.logG G t) = G (t/s.speed)/s.E.1 := by
  rw [logG,Real.exp_sub,Real.exp_log (m.entire_pos h _).1,Real.exp_log s.eqm.1]

lemma z_response {m : Model} (s : Scale m) {z : ℝ} (hz : 0 < z) :
    s.K*s.feedback (Real.log z) =
      m.a*(m.J (s.E.1*z)-s.E.2) / s.A := by
  have he := s.response (Real.log z)
  rw [Real.exp_log hz] at he
  unfold Model.J
  field_simp [s.posA.ne',m.hc.ne']
  linarith only [he]

lemma logG_eq {m : Model} (s : Scale m) {τ : ℝ} (hτ : 0 ≤ τ)
    {G I : ℝ → ℝ} (h : m.Entire τ G I) (t : ℝ) :
    s.w * deriv (s.logG G) t =
      -(s.loop hτ).f (s.logG G t) - s.K * s.insulin τ I (t-s.speed*τ) := by
  have hg := (m.entire_pos h (t/s.speed)).1
  have hd := ((((h.2.1 (t/s.speed)).comp t ((hasDerivAt_id' t).div_const s.speed)).log
    hg.ne').sub_const (Real.log s.E.1)).deriv
  have he : (t-s.speed*τ)/s.speed+τ=t/s.speed := by
    field_simp [s.posSpeed.ne']
    ring
  have hexp : Real.exp (-s.logG G t) = s.E.1/G (t/s.speed) := by
    rw [Real.exp_neg,s.logG_exp h,inv_div]
  have ha : s.A * s.E.1 = m.b := div_mul_cancel₀ _ s.eqm.1.ne'
  have hr := s.rest
  change s.w * deriv (fun y => Real.log ((G ∘ fun x => x/s.speed) y) - Real.log s.E.1) t =
    -(1-Real.exp (-s.logG G t))-s.K*s.insulin τ I (t-s.speed*τ)
  rw [hd,hexp,insulin,he]
  simp only [Function.comp_apply]
  unfold speed at hg ⊢
  field_simp [s.hw.ne',s.posA.ne',s.posK.ne',hg.ne']
  linarith only [ha,congrArg (fun r => r * G (t/(s.w*s.A))) hr]

lemma insulin_eq {m : Model} (s : Scale m) {τ : ℝ} {G I : ℝ → ℝ}
    (h : m.Entire τ G I) (t : ℝ) :
    s.speed/m.c * deriv (s.insulin τ I) t =
      s.feedback (s.logG G t) - s.insulin τ I t := by
  have hd := ((((h.2.2 (t/s.speed+τ)).comp t
    (((hasDerivAt_id' t).div_const s.speed).add_const τ)).sub_const
      s.E.2).const_mul m.a).div_const (s.A*s.K)
  have he : s.E.1*Real.exp (s.logG G t) = G (t/s.speed) := by
    rw [s.logG_exp h,mul_div_cancel₀ _ s.eqm.1.ne']
  have h0 := s.response (s.logG G t)
  rw [he] at h0
  have de : deriv (s.insulin τ I) t = _ := hd.deriv
  rw [de,add_sub_cancel_right,insulin]
  field_simp [s.posSpeed.ne',s.posA.ne',s.posK.ne',m.hc.ne']
  linarith only [h0]

noncomputable def curve {m : Model} (s : Scale m) {τ : ℝ} (hτ : 0 ≤ τ)
    {G I : ℝ → ℝ} (h : m.Entire τ G I) : Curve (s.loop hτ) where
  x := s.logG G
  j := s.insulin τ I
  sx := (((m.entire_smooth h).1.comp (contDiff_id.div_const s.speed)).log
    (fun t => (m.entire_pos h _).1.ne')).sub contDiff_const
  sj := (contDiff_const.mul (((m.entire_smooth h).2.comp
    ((contDiff_id.div_const s.speed).add contDiff_const)).sub contDiff_const)).div_const _
  bounded := by
    obtain ⟨B,hB,hb⟩ := h.1
    have hb' := (m.range_map (l := 0) (u := B) h (fun t => (hb t).1)).2
    have hl := m.Hpos B
    have hlog : ContinuousOn (fun z => Real.log z - Real.log s.E.1) (Icc (m.H B) B) :=
      (continuousOn_id.log (fun _ hz => (hl.trans_le hz.1).ne')).sub continuousOn_const
    have hi : Continuous (fun y => m.a * (y-s.E.2)/(s.A*s.K)) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).div_const _
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hlog
    obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := B)).exists_bound_of_continuousOn
      hi.continuousOn
    refine ⟨max C (max D 1),one_pos.trans_le ((le_max_right _ _).trans (le_max_right _ _)),?_⟩
    intro t
    have h1 := hC (G (t/s.speed)) ⟨(hb' _).1,(hb _).1.2⟩
    have h2 := hD (I (t/s.speed+τ)) (hb _).2
    rw [Real.norm_eq_abs] at h1 h2
    exact ⟨h1.trans (le_max_left _ _),h2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  eqx := s.logG_eq hτ h
  eqj := s.insulin_eq h

lemma basal_of_zero {m : Model} (s : Scale m) {τ : ℝ} (ht : 0 ≤ τ)
    {G I : ℝ → ℝ} (h : m.Entire τ G I)
    (hz : ∀ t, (s.curve ht h).x t = 0) : m.Eqm (G 0,I 0) := by
  have hG (t : ℝ) : G t = s.E.1 := by
    have h₀ : s.logG G (t*s.speed) = 0 := hz _
    have h₁ := s.logG_exp h (t*s.speed)
    rw [h₀,Real.exp_zero,mul_div_cancel_right₀ _ s.posSpeed.ne'] at h₁
    exact (div_eq_one_iff_eq s.eqm.1.ne').mp h₁.symm
  have hg : HasDerivAt G 0 0 := (show G = fun _ => s.E.1 from funext hG).symm ▸
    hasDerivAt_const (0:ℝ) s.E.1
  have h0 := (h.2.1 0).unique hg
  rw [hG] at h0
  have he : I 0 = s.E.2 := by
    apply mul_left_cancel₀ (mul_pos m.ha s.eqm.1).ne'
    linarith only [s.eqm.2.2.1,h0]
  rw [hG,he]
  exact s.eqm

end Bio.glucose_insulin_sdm_global_stability.Scale
