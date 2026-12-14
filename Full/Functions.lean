import Full.ExpWords
import Full.Actual

/-! Exact analytic quotients, including the value at log glucose zero. -/
open Real
namespace Bio.glucose_insulin_sdm_global_stability.Jet
open Spectral

noncomputable def J (g r x : ℝ) := 1+r*E g x 0
noncomputable def J₂ (g r x : ℝ) :=
  1 + (2*r)*E g x 0 + (r*r)*E (2*g) x 0
noncomputable def H (g r b x : ℝ) :=
  (1+r)/g * E g x 3 - r*E g x 2 - (r*b)*E g x 1
noncomputable def H₂ (g r b x : ℝ) :=
  (1+r*r)*E g x 2 - (r*r)*E (2*g) x 2 -
    (4*(b*r))*E g x 1 - (2*(b*(r*r)))*E (2*g) x 1

lemma exp2 (g x : ℝ) : exp (2*g*x) = exp (g*x)^2 := by
  rw [mul_assoc,two_mul,exp_add,sq]

lemma J_pos (g r x : ℝ) (hr : 0 < r) : 0 < J g r x := by
  rw [J,E0]
  positivity

lemma J_sq (g r x : ℝ) : J₂ g r x = J g r x ^ 2 := by
  rw [J₂,J,E0,E0,exp2]
  ring

lemma raw_H {g r b : ℝ} (hg : 0 < g) (hb : 2*b*(1+r) = g*(1-r)) (x : ℝ) :
    x^3 * H g r b x =
      (1+r)*(exp (g*x)-1)/g - (x+b*x^2)*J g r x := by
  have ht : x^3 * H g r b x =
      (1+r)/g * (x^3*E g x 3) - (r*x)*(x^2*E g x 2) -
        (r*b*x^2)*(x*E g x 1) := by unfold H;ring
  rw [ht,E3,E2,E1,J,E0]
  field_simp
  linear_combination (g*x^2)*hb

lemma raw_H₂ {g r b : ℝ} (hb : 2*b*(1+r) = g*(1-r)) (x : ℝ) :
    x^2 * H₂ g r b x = (1+r)^2 * exp (g*x) - (1+2*b*x)*J g r x^2 := by
  have ht : x^2 * H₂ g r b x =
      (1+r*r)*(x^2*E g x 2) - r*r*(x^2*E (2*g) x 2) -
      (4*b*r*x)*(x*E g x 1) - (2*b*r*r*x)*(x*E (2*g) x 1) := by unfold H₂;ring
  rw [ht,E2,E2,E1,E1,J,E0,exp2]
  linear_combination x*(1+r)*hb

lemma h_eq {m : Model} (s : Scale m) : 2*Tight.h2 s*(1+s.ρ) = m.γ*(1-s.ρ) := by
  have hr := s.posρ
  unfold Tight.h2
  field_simp

lemma feedback {m : Model} (s : Scale m) (x : ℝ) :
    x^3*(H m.γ s.ρ (Tight.h2 s) x / J m.γ s.ρ x) =
      s.feedback x - x - Tight.h2 s*x^2 := by
  rw [← mul_div_assoc,raw_H m.hγ (h_eq s),Scale.feedback,J,E0]
  have hr := s.posρ
  have hg := m.hγ
  field_simp
  ring

lemma slope {m : Model} (s : Scale m) (x : ℝ) :
    x^2*(H₂ m.γ s.ρ (Tight.h2 s) x / J₂ m.γ s.ρ x) =
      deriv s.feedback x - 1 - 2*Tight.h2 s*x := by
  rw [← mul_div_assoc,J_sq,raw_H₂ (h_eq s),(Grid.derivative_h s x).deriv,Grid.slopeH,J,E0]
  have hr := s.posρ
  field_simp
  ring

lemma simple (x : ℝ) :
    x^3 * (-E (-1) x 3) = 1-exp (-x)-x+x^2/2 ∧
    x^2 * E (-1) x 2 = deriv (fun t : ℝ => 1-exp (-t)) x - 1 + x := by
  constructor
  · rw [mul_neg,E3,neg_one_mul]
    ring
  have h : HasDerivAt (fun t : ℝ => 1-exp (-t)) (exp (-x)) x := by
    simpa using (((hasDerivAt_id' x).neg.exp).const_sub 1)
  rw [E2,neg_one_mul,h.deriv]
  ring

noncomputable def trueValues {m : Model} (s : Scale m) (x k : ℝ) : Local.Values where
  k := k
  f := k*(-E (-1) x 3)
  g := k*(H m.γ s.ρ (Tight.h2 s) x / J m.γ s.ρ x)
  df := k*E (-1) x 2
  dg := k*(H₂ m.γ s.ρ (Tight.h2 s) x / J₂ m.γ s.ρ x)

theorem represents {m : Model} (s : Scale m) (x k : ℝ) :
    Local.Represents (s.loop (le_refl (0:ℝ))) x (trueValues s x k) := by
  constructor
  · exact (congrArg (k*·) (simple x).1.symm).trans (mul_left_comm _ _ _)
  · exact (congrArg (k*·) (feedback s x).symm).trans (mul_left_comm _ _ _)
  · exact (congrArg (k*·) (simple x).2.symm).trans (mul_left_comm _ _ _)
  exact (congrArg (k*·) (slope s x).symm).trans (mul_left_comm _ _ _)

end Bio.glucose_insulin_sdm_global_stability.Jet
