import SDM.Short
import SDM.Transfer

/-! Conversion from the exact physical SDM to the two-signal system. -/
open Set Filter Topology
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability
open Spectral

lemma Model.secretion_smooth (m : Model) {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hp : ∀ x, 0 < f x) :
    ContDiff ℝ n (fun x => m.secretion (f x)) := by
  have hr : ContDiff ℝ n (fun x => f x ^ m.γ) := by
    simp_rw [Real.rpow_def_of_pos (hp _)]
    exact ((hf.log (fun x => (hp x).ne')).mul contDiff_const).exp
  have hh : (fun x => m.secretion (f x)) =
      fun x => m.d * (f x ^ m.γ / (m.α ^ m.γ + f x ^ m.γ)) := by
    funext x
    simp only [Model.secretion,hill,max_eq_left (hp x).le]
  rw [hh]
  exact contDiff_const.mul (hr.div (contDiff_const.add hr)
    (fun x => (add_pos (Real.rpow_pos_of_pos m.hα m.γ) (Real.rpow_pos_of_pos (hp x) m.γ)).ne'))

lemma Model.entire_smooth (m : Model) {τ : ℝ} {G I : ℝ → ℝ} (h : m.Entire τ G I) :
    ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ I := by
  have hdG : Differentiable ℝ G := fun t => (h.2.1 t).differentiableAt
  have hdI : Differentiable ℝ I := fun t => (h.2.2 t).differentiableAt
  have hn (n : ℕ) : ContDiff ℝ n G ∧ ContDiff ℝ n I := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero,contDiff_zero]
      exact ⟨hdG.continuous,hdI.continuous⟩
    | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv]
      refine ⟨⟨hdG,by simp,?_⟩,⟨hdI,by simp,?_⟩⟩
      · have he : deriv G = fun t => m.b - m.e * G t - m.a * G t * I t :=
          funext fun t => (h.2.1 t).deriv
        rw [he]
        exact (contDiff_const.sub (contDiff_const.mul ih.1)).sub
          ((contDiff_const.mul ih.1).mul ih.2)
      · have he : deriv I = fun t => m.secretion (G (t-τ)) - m.c * I t :=
          funext fun t => (h.2.2 t).deriv
        rw [he]
        exact (m.secretion_smooth (ih.1.comp (contDiff_id.sub contDiff_const))
          (fun t => (m.entire_pos h (t-τ)).1)).sub (contDiff_const.mul ih.2)
  exact ⟨contDiff_infty.mpr (fun n => (hn n).1),contDiff_infty.mpr (fun n => (hn n).2)⟩

/-- The frequency is in units of inverse basal clearance time. The
reduction works at any positive rescaling of time. -/
structure Scale (m : Model) where
  E : ℝ × ℝ
  eqm : m.Eqm E
  w : ℝ
  hw : 0 < w

namespace Scale

noncomputable def A {m : Model} (s : Scale m) := m.b / s.E.1
noncomputable def ρ {m : Model} (s : Scale m) := (s.E.1/m.α)^m.γ
noncomputable def K {m : Model} (s : Scale m) := (1-m.e/s.A)*m.γ/(1+s.ρ)
noncomputable def speed {m : Model} (s : Scale m) := s.w * s.A

lemma posA {m : Model} (s : Scale m) : 0 < s.A := div_pos m.hb s.eqm.1
lemma posρ {m : Model} (s : Scale m) : 0 < s.ρ :=
  Real.rpow_pos_of_pos (div_pos s.eqm.1 m.hα) _
lemma posSpeed {m : Model} (s : Scale m) : 0 < s.speed := mul_pos s.hw s.posA

lemma rest {m : Model} (s : Scale m) : s.A = m.e + m.a*s.E.2 := by
  have h := m.vel_eq s.eqm
  unfold Model.vel at h
  unfold A
  linarith

lemma posK {m : Model} (s : Scale m) : 0 < s.K := by
  have h : m.e < s.A := by
    rw [s.rest]
    exact lt_add_of_pos_right _ (mul_pos m.ha s.eqm.2.1)
  exact div_pos (mul_pos (sub_pos.mpr ((div_lt_one s.posA).mpr h)) m.hγ)
    (add_pos one_pos s.posρ)

noncomputable def feedback {m : Model} (s : Scale m) (x : ℝ) :=
  (1+s.ρ)*(Real.exp (m.γ*x)-1)/(m.γ*(1+s.ρ*Real.exp (m.γ*x)))

noncomputable def loop {m : Model} (s : Scale m) {τ : ℝ} (ht : 0 ≤ τ) : Loop where
  w := s.w
  W := s.speed / m.c
  K := s.K
  θ := s.speed * τ
  b₂ := m.γ*(1-s.ρ)/(2*(1+s.ρ))
  f x := 1-Real.exp (-x)
  h := s.feedback
  hw := s.hw
  hW := div_pos s.posSpeed m.hc
  hK := s.posK
  hθ := mul_nonneg s.posSpeed.le ht
  cf := contDiff_const.sub contDiff_id.neg.exp
  ch := by
    unfold feedback
    have he : ContDiff ℝ ∞ (fun x => Real.exp (m.γ*x)) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_const.mul (he.sub contDiff_const)).div
      (contDiff_const.mul (contDiff_const.add (contDiff_const.mul he)))
      (fun x => (mul_pos m.hγ (add_pos one_pos (mul_pos s.posρ (Real.exp_pos _)))).ne')
  f0 := by simp
  h0 := by simp [feedback]

lemma response {m : Model} (s : Scale m) (x : ℝ) :
    m.a * (m.secretion (s.E.1*Real.exp x) - m.c*s.E.2) =
    s.A*s.K*m.c*s.feedback x := by
  have hE : m.secretion s.E.1 = m.c*s.E.2 := sub_eq_zero.mp s.eqm.2.2.2
  have h0 : m.d * (s.ρ / (1+s.ρ)) = m.c*s.E.2 :=
    (m.ratio_secretion s.eqm.1).symm.trans hE
  have hp : ((s.E.1*Real.exp x)/m.α)^m.γ = s.ρ * Real.exp (m.γ*x) := by
    rw [mul_div_right_comm,Real.mul_rpow (div_pos s.eqm.1 m.hα).le (Real.exp_pos _).le,
      Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm x m.γ]
    rfl
  have hρ := s.posρ
  have ha := s.posA
  have hγ := m.hγ
  have hz := Real.exp_pos (m.γ*x)
  have e1 : m.d*s.ρ = m.c*s.E.2*(1+s.ρ) := by
    rw [← mul_div_assoc] at h0
    exact (div_eq_iff (by positivity : 1+s.ρ ≠ 0)).mp h0
  rw [m.ratio_secretion (mul_pos s.eqm.1 (Real.exp_pos x)),hp]
  unfold feedback K
  field_simp
  have e2 := s.rest
  linear_combination m.a * Real.exp (m.γ*x) * e1 - m.c * (Real.exp (m.γ*x)-1) * e2

end Scale
end Bio.glucose_insulin_sdm_global_stability
