import Full.Jet

/-! Exact equations for the quadratic forms. -/
open Matrix Complex
open scoped Matrix ComplexConjugate
namespace Bio.glucose_insulin_sdm_global_stability.Touch
open Spectral

noncomputable def g (Q : Fin 17 → Fin 17 → ℝ) (i : Fin 17) : ℂ := Q 0 i - I * Q 1 i
noncomputable def Z (Q : Fin 17 → Fin 17 → ℝ) : ℂ := g Q 8 + I*g Q 10

structure Equations (p : Loop) (Q : Fin 17 → Fin 17 → ℝ) : Prop where
  g0 : g Q 0 = 0
  g1 : g Q 1 = 0
  g2 : g Q 2 = 0
  g6 : g Q 6 = g Q 5 + I*g Q 7/2
  g7 : g Q 7 = 4*I/3 * (g Q 3 + I*g Q 4/2 + g Q 5/2 + (1/2+p.b₂*U p)*Z Q)
  g9 : g Q 9 + I*g Q 11 = -U p * Z Q
  g12 : g Q 12 = (g Q 14 - I*g Q 13)/3
  g15 : g Q 15 = -I*g Q 16/3
  deriv : (Z Q * slope p).re = 0

lemma left_start (Q : Fin 17 → Fin 17 → ℝ) (z : Fin 17 → ℂ) :
    pair Q start z = ∑ i, g Q i * z i := by
  have hs : start = Pi.single 0 1 + Pi.single 1 I := by
    funext i
    fin_cases i <;> simp +decide [start]
  unfold pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hs,Pi.single_apply,apply_ite (starRingEnd ℂ),add_mul,Finset.sum_add_distrib,ite_mul,g]
  ring

lemma column_expansion (p : Loop) {Q : Fin 17 → Fin 17 → ℝ} (h : Equations p Q)
    (z : Fin 6 → ℂ) :
    pair Q start (p.columns 1 z) =
      (g Q 3 + I*g Q 4/2 + g Q 6/2 + I*g Q 7/2)*z 1 +
      (g Q 5 - g Q 6 + I*g Q 7/2)*z 2 +
      Z Q * (-U p * z 0 + z 1/2 - p.K*exp (-I*p.θ)*z 5) +
      (g Q 9 + I*g Q 11)*(-z 0 - p.b₂*z 1 + (1+p.W*I)*z 5) +
      (g Q 12 + I*g Q 13/3 - g Q 14/3)*z 3 +
      (g Q 15 + I*g Q 16/3)*z 4 := by
  rw [left_start]
  simp [Fin.sum_univ_succ,Loop.columns,h.g0,h.g1,h.g2,U,Z]
  ring

lemma g7_eq (p : Loop) {Q : Fin 17 → Fin 17 → ℝ} (h : Equations p Q) :
    g Q 3 + I*g Q 4/2 + g Q 6/2 + I*g Q 7/2 = -(1/2+p.b₂*U p)*Z Q := by
  rw [h.g6,h.g7]
  linear_combination (g Q 3 + I*g Q 4/2 + g Q 5/2 + (1/2+p.b₂*U p)*Z Q) * I_sq

lemma null_column {p : Loop} {Q : Fin 17 → Fin 17 → ℝ} (h : Equations p Q)
    (hr : Root p) (z : Fin 6 → ℂ) :
    pair Q start (p.columns 1 z) = 0 := by
  have he : p.K*exp (-I*p.θ) = -(U p * (1+I*p.W)) := by
    rw [U,show (1+I*p.w)*(1+I*p.W) = -p.K*exp (-I*p.θ) from hr,
      neg_mul (p.K:ℂ),neg_neg]
  rw [column_expansion p h,g7_eq p h,he,h.g6,h.g9,h.g12,h.g15]
  ring

lemma null_slope {p : Loop} {Q : Fin 17 → Fin 17 → ℝ} (h : Equations p Q) :
    (pair Q start (tangent p)).re = 0 := by
  have he : pair Q start (tangent p) = -(Z Q*slope p) := by
    rw [left_start]
    simp [Fin.sum_univ_succ,tangent,h.g0,h.g1,h.g2]
    rw [show g Q 9 = -U p * Z Q - I*g Q 11 from eq_sub_of_add_eq h.g9]
    unfold Z slope
    ring
  rw [he,neg_re,h.deriv,neg_zero]

theorem contact {p : Loop} {Q : Fin 17 → Fin 17 → ℝ} (hq : ∀ i j, Q i j = Q j i)
    (hr : Root p) (h : Equations p Q) :
    (p.gram Q 1).det = 0 ∧ HasDerivAt (fun x => (p.gram Q x).det.re) 0 1 := by
  have h0 : ∀ j, pair Q (fun i => N p 1 i 0) (fun i => N p 1 i j) = 0 := by
    intro j
    rw [first hr]
    have hcol : (fun i => N p 1 i j) = p.columns 1 (fun k => T p k j) :=
      p.M_apply 1 _
    rw [hcol]
    exact null_column h hr _
  have hd : (pair Q (fun i => N p 1 i 0) (tangent p)).re = 0 := by
    rw [first hr]
    exact null_slope h
  obtain ⟨h1,h2⟩ := zero_gram Q hq (N p) (diff_N p) h0 (first_deriv hr) hd
  refine ⟨(det_N p Q 1).symm.trans h1, ?_⟩
  exact (re_deriv h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => congrArg Complex.re (det_N p Q x).symm)

lemma root_of_balanced {m : Model} (s : Scale m) (h : s.Balanced) :
    Root (s.loop s.first_pos.le) := by
  change (1+I*s.w)*(1+I*s.W) = -s.K * exp (-I*↑(s.speed*s.firstDelay))
  rw [Scale.firstDelay,mul_div_cancel₀ _ s.posSpeed.ne']
  exact s.phase_identity h

end Bio.glucose_insulin_sdm_global_stability.Touch
