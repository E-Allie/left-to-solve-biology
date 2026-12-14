import Extension.ScaledMotion
import SDM.Hopf
import SDM.Uniqueness

/-! A nonlinear stability criterion expressed in physical parameters. -/
open Set Filter Topology Real
namespace Bio.glucose_insulin_sdm_global_stability

def Model.Roof (m : Model) (τ U : ℝ) : Prop :=
  ∀ G I, m.Entire τ G I → ∀ t, G t ≤ U

lemma Model.roof (m : Model) (τ : ℝ) : m.Roof τ (m.b/m.e) := by
  intro G I h t
  obtain ⟨B,_,hb⟩ := h.1
  have ht := (m.range_map (l := 0) (u := B) h (fun t => (hb t).1)).2 t
  exact ht.2.trans (m.Hmax _)

lemma Model.Roof.basal {m : Model} {τ U : ℝ} (h : m.Roof τ U) (s : Scale m) :
    s.E.1 ≤ U := by
  have hg := s.eqm.1
  have hi := s.eqm.2.1
  have hb : m.Entire τ (fun _ => s.E.1) (fun _ => s.E.2) := by
    refine ⟨⟨s.E.1+s.E.2,add_pos hg hi,fun _ =>
      ⟨⟨hg.le,le_add_of_nonneg_right hi.le⟩,⟨hi.le,le_add_of_nonneg_left hg.le⟩⟩⟩,?_,?_⟩
    · intro t
      rw [s.eqm.2.2.1]
      exact hasDerivAt_const _ _
    intro t
    have he : m.secretion s.E.1 - m.c*s.E.2 = 0 := s.eqm.2.2.2
    rw [he]
    exact hasDerivAt_const _ _
  exact h _ _ hb 0

def Model.Slopes (m : Model) (r n μ U : ℝ) : Prop :=
  ∀ z, 0 < z → z ≤ U → n*m.gain z ≤ r^2 ∧ μ*(r*z) < n*m.b

namespace Scale

def below {m : Model} (s : Scale m) (U : ℝ) := {x : ℝ | s.E.1*exp x ≤ U}

lemma below_closed {m : Model} (s : Scale m) (U : ℝ) : IsClosed (s.below U) :=
  isClosed_le (continuous_const.mul continuous_exp) continuous_const

lemma sector {m : Model} (s : Scale m) {r n μ U : ℝ}
    (hr : 0 < r) (hn : 0 < n) (hm : 0 ≤ μ) (hu : s.E.1 ≤ U)
    (h : m.Slopes r n μ U) :
    Sector.SectorBound n μ (s.direct r) (s.delayed r) (s.below U) := by
  let F := s.direct r
  let P := s.delayed r
  have hd (x : ℝ) : ∃ y > 0, HasDerivAt P y x :=
    ⟨_,div_pos (m.gain_pos (mul_pos s.eqm.1 (exp_pos _))) (sq_pos_of_pos hr),s.delayed_diff _ _⟩
  have hp : StrictMono P :=
    strictMono_of_deriv_pos fun x => by obtain ⟨_,hy,h'⟩ := hd x;rwa [h'.deriv]
  have hF : F 0 = 0 := by simp [F,direct]
  have hP : P 0 = 0 := by simp [P,delayed]
  have h0 : (0:ℝ) ∈ s.below U := by simpa [below] using hu
  let W := fun t => F t - μ * P t
  have hw : StrictMonoOn W (s.below U) := by
    have hc : Convex ℝ (s.below U) := by
      have he : s.below U = Iic (Real.log (U/s.E.1)) := by
        ext t
        rw [mem_Iic,Real.le_log_iff_exp_le (div_pos (s.eqm.1.trans_le hu) s.eqm.1),
          le_div_iff₀ s.eqm.1,mul_comm]
        rfl
      rw [he];exact convex_Iic _
    have hdw (t : ℝ) := (s.direct_diff r t).sub ((s.delayed_diff r t).const_mul μ)
    apply strictMonoOn_of_deriv_pos hc
      (fun t _ => (hdw t).continuousAt.continuousWithinAt)
    intro t ht
    have hg := mul_pos s.eqm.1 (exp_pos t)
    have ht' : t ∈ s.below U := interior_subset ht
    obtain ⟨h1,h2⟩ := h _ hg ht'
    have hlow : n*(m.b/(r*(s.E.1*exp t))) > μ :=
      (lt_div_iff₀ (mul_pos hr hg)).mpr h2 |>.trans_eq (mul_div_assoc _ _ _)
    have hb : n*(m.gain (s.E.1*exp t)/r^2) ≤ 1 := by
      rw [← mul_div_assoc]
      exact (div_le_one (sq_pos_of_pos hr)).mpr h1
    have hhigh := mul_le_mul_of_nonneg_left hb hm
    rw [(hdw t).deriv]
    apply pos_of_mul_pos_right _ hn.le
    linarith only [hlow,hhigh]
  have hw0 : W 0 = 0 := by simp [W,hP,hF]
  intro x hx
  have hg := mul_pos s.eqm.1 (exp_pos x)
  have hb := (h _ hg hx).1
  rw [(s.delayed_diff r x).deriv]
  refine ⟨mul_nonneg hn.le (div_nonneg (m.gain_pos hg).le (sq_nonneg _)),?_,?_,?_⟩
  · rw [← mul_div_assoc]
    exact (div_le_one (sq_pos_of_pos hr)).mpr hb
  · intro he
    have hh : 0 < W x * P x := by
      rcases lt_or_gt_of_ne he with hl|hl
      · exact mul_pos_of_neg_of_neg ((hw hx h0 hl).trans_eq hw0) ((hp hl).trans_eq hP)
      exact mul_pos (hw0.symm.trans_lt (hw h0 hx hl)) (hP.symm.trans_lt (hp hl))
    unfold W F P at hh
    linarith only [hh]
  intro he;subst x;exact hP

end Scale

theorem Model.sector_constant {m : Model} {r n C μ τ U : ℝ}
    (hr : 0 < r) (ht : 0 ≤ τ) (hn : 0 < n) (hC : 0 < C) (hμ : 0 ≤ μ)
    (hp : ∀ σ, 0 ≤ Sector.form n C μ (m.c/r) (r*τ) σ)
    (h : m.Slopes r n μ U) {G I : ℝ → ℝ} (he : m.Entire τ G I)
    (hb : (baseScale m).E.1 ≤ U) (hU : ∀ t, G t ≤ U) : m.Eqm (G 0,I 0) := by
  let s := baseScale m
  let z := s.sectorMotion hr ht he
  have hc := s.sector hr hn hμ hb h
  have ht' : r/s.speed*(s.speed*τ) = r*τ := by
    rw [← mul_assoc,div_mul_cancel₀ _ s.posSpeed.ne']
  have hz (x : ℝ) : z.x x ∈ s.below U := by
    change s.E.1*Real.exp (s.logG G x) ≤ U
    rw [s.logG_exp he,mul_div_cancel₀ _ s.eqm.1.ne']
    exact hU _
  have h1 : 0 < Sector.coeff C μ := by unfold Sector.coeff;positivity
  exact s.basal_of_zero ht he (z.trivial h1 (by rw [ht'];exact hp) (s.below_closed _) hz hc)

theorem Model.sector_stability {m : Model} {r n C μ q₀ T τ U : ℝ}
    (hp : Sector.Pass n C μ q₀ T) (hr : 0 < r) (hq : q₀ ≤ m.c/r)
    (ht : 0 ≤ τ) (hτ : r*τ ≤ T) (hU : m.Roof τ U) (h : m.Slopes r n μ U) :
    m.CompleteGAS τ := by
  apply m.complete_nonneg ht
  apply m.gas_of_trivial_orbits ht
  intro G I he
  exact Model.sector_constant hr ht hp.hn hp.hc hp.hm (hp.nonneg hq (mul_nonneg hr.le ht) hτ)
    h he (hU.basal _) (hU _ _ he)

end Bio.glucose_insulin_sdm_global_stability
