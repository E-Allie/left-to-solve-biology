import Full.Stability
import Full.Minutes

/-!
Relate the frequency normalization to the physical linearization. The
secretion function includes the coefficient d, so the delayed gain in
the characteristic equation is a times basal glucose times its derivative.
-/
open Set Filter Topology Real
namespace Bio.glucose_insulin_sdm_global_stability

lemma Model.secretion_diff (m : Model) {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ m.secretion z := by
  have h : DifferentiableAt ℝ (fun x : ℝ => x^m.γ) z :=
    ((hasDerivAt_id' z).rpow_const (p := m.γ) (Or.inl hz.ne')).differentiableAt
  have hd := add_pos (rpow_pos_of_pos m.hα m.γ) (rpow_pos_of_pos hz m.γ)
  have hf : DifferentiableAt ℝ (fun x : ℝ => m.d*(x^m.γ/(m.α^m.γ+x^m.γ))) z :=
    (h.div (differentiableAt_const _ |>.add h) hd.ne').const_mul _
  apply hf.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hz] with x hx
  simp only [Model.secretion,hill,max_eq_left (mem_Ioi.mp hx).le]

namespace Scale

noncomputable def strength {m : Model} (s : Scale m) : ℝ :=
  m.a*s.E.1 * deriv m.secretion s.E.1

lemma strength_eq {m : Model} (s : Scale m) : s.strength = s.A*s.K*m.c := by
  have hp := (m.secretion_diff s.eqm.1).hasDerivAt
  have hg : HasDerivAt (fun t => s.E.1*Real.exp t) s.E.1 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul s.E.1
  have hp' : HasDerivAt m.secretion (deriv m.secretion s.E.1) (s.E.1 * Real.exp 0) := by
    simpa using hp
  have h1 := (((hp'.comp 0 hg).sub_const (m.c*s.E.2)).const_mul m.a)
  have h2 := (Grid.derivative_h s 0).const_mul (s.A*s.K*m.c)
  have he : (fun t => m.a*((m.secretion ∘ (fun x => s.E.1*Real.exp x)) t - m.c*s.E.2)) =
      (fun t => s.A*s.K*m.c*s.feedback t) := funext s.response
  rw [he] at h1
  have h0 : Grid.slopeH s 0 = 1 := by
    have h := s.posρ
    simp [Grid.slopeH,div_self (by positivity : (1+s.ρ)^2 ≠ 0)]
  have hh := h1.unique h2
  rw [h0,mul_one] at hh
  unfold strength
  linarith only [hh]

lemma strength_pos {m : Model} (s : Scale m) : 0 < s.strength := by
  rw [s.strength_eq]
  exact mul_pos (mul_pos s.posA s.posK) m.hc

noncomputable def characteristic {m : Model} (s : Scale m) (τ : ℝ) (z : ℂ) :=
  (z+↑(m.e+m.a*s.E.2:ℝ))*(z+m.c) + (s.strength:ℂ) * Complex.exp (-z*τ)

lemma char_eq {m : Model} (s : Scale m) (τ : ℝ) (z : ℂ) :
    s.characteristic τ z = (z+s.A)*(z+m.c) + (s.strength:ℂ)*Complex.exp (-z*τ) := by
  rw [characteristic,← s.rest]

lemma scaling {m : Model} (s : Scale m) (τ r : ℝ) :
    s.characteristic τ (Complex.I*↑(r*s.A)) = 0 ↔ s.Imaginary τ r := by
  have h1 : (s.A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr s.posA.ne'
  have h2 : (m.c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr m.hc.ne'
  rw [s.char_eq,Imaginary,s.strength_eq,add_eq_zero_iff_eq_neg]
  conv_rhs => rw [← mul_right_inj' (mul_ne_zero h1 h2)]
  push_cast
  have ha : -(Complex.I*(r*(s.A:ℂ)))*(τ:ℂ) = -Complex.I*(r*(s.A:ℂ)*τ) := by ring
  rw [ha]
  field_simp
  ring_nf

lemma physical_root {m : Model} (s : Scale m) (τ ω : ℝ) :
    s.characteristic τ (Complex.I*ω) = 0 ↔ s.Imaginary τ (ω/s.A) := by
  simpa only [div_mul_cancel₀ _ s.posA.ne'] using s.scaling τ (ω/s.A)

def FirstPhysical {m : Model} (s : Scale m) : Prop :=
  0 < s.speed ∧ 0 < s.firstDelay ∧
    s.characteristic s.firstDelay (Complex.I*s.speed) = 0 ∧
    ∀ τ ω : ℝ, 0 ≤ τ → 0 < ω → s.characteristic τ (Complex.I*ω) = 0 →
      ω = s.speed ∧ s.firstDelay ≤ τ

theorem first_physical {m : Model} (s : Scale m) (hb : s.Balanced) : s.FirstPhysical := by
  refine ⟨s.posSpeed,s.first_pos,(s.scaling _ _).mpr (s.at_critical hb),?_⟩
  intro τ ω ht hω hz
  have he := (s.physical_root τ ω).mp hz
  exact ⟨(div_eq_iff s.posA.ne').mp (s.only_frequency hb (div_pos hω s.posA) he),
    s.first_crossing hb ht (div_pos hω s.posA) he⟩

end Scale
end Bio.glucose_insulin_sdm_global_stability
