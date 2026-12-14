import Full.Touch

/-! The first column after a constant shear at the first crossing. -/
open Matrix Complex
open scoped Matrix ComplexConjugate
namespace Bio.glucose_insulin_sdm_global_stability.Touch
open Spectral

def Root (p : Loop) : Prop :=
  (1+I*p.w)*(1+I*p.W) = -p.K * exp (-I*p.θ)

noncomputable def t₀ (p : Loop) : ℂ := (1 + I*p.W)⁻¹
noncomputable def U (p : Loop) : ℂ := 1 + I*p.w

lemma t_cancel (p : Loop) : (1+I*p.W)*t₀ p = 1 := by
  apply mul_inv_cancel₀
  intro h
  have := congrArg Complex.re h
  simp at this

noncomputable def B (p : Loop) (x : ℝ) : ℂ :=
  -(1+p.w*(I*x)) - p.K * exp (-(I*x)*p.θ) * t₀ p
noncomputable def C (p : Loop) (x : ℝ) : ℂ :=
  -1 + (1+p.W*(I*x))*t₀ p
noncomputable def dB (p : Loop) : ℂ := -I*p.w - I*p.θ*U p
noncomputable def dC (p : Loop) : ℂ := I*p.W*t₀ p
noncomputable def slope (p : Loop) : ℂ := U p * dC p - dB p

lemma shift_eq {p : Loop} (h : Root p) :
    p.K * exp (-I*p.θ) * t₀ p = -U p := by
  have he : -(p.K * exp (-I*p.θ) * t₀ p) = U p := by
    rw [← neg_mul,← neg_mul,← show (1+I*p.w)*(1+I*p.W) = -p.K * exp (-I*p.θ) from h,
      mul_assoc,t_cancel,mul_one]
    rfl
  exact neg_eq_iff_eq_neg.mp he

lemma B_root {p : Loop} (h : Root p) : B p 1 = 0 := by
  rw [B,ofReal_one,mul_one,shift_eq h,U]
  ring

lemma C_root (p : Loop) : C p 1 = 0 := by
  simp only [C,ofReal_one,mul_one,mul_comm (p.W:ℂ) I,t_cancel,neg_add_cancel]

lemma dx : HasDerivAt (fun x : ℝ => I*x) I 1 := by
  simpa using (hasDerivAt_id' (1:ℝ)).ofReal_comp.const_mul I

lemma B_deriv {p : Loop} (h : Root p) : HasDerivAt (B p) (dB p) 1 := by
  have he := (((dx.neg.mul_const (p.θ:ℂ)).cexp.const_mul (p.K:ℂ)).mul_const (t₀ p))
  refine (((dx.const_mul (p.w:ℂ)).const_add 1).neg.sub he).congr_deriv ?_
  rw [dB,← neg_eq_iff_eq_neg.mpr (shift_eq h)]
  simp only [Pi.neg_apply,ofReal_one,mul_one]
  ring

lemma C_deriv (p : Loop) : HasDerivAt (C p) (dC p) 1 := by
  refine ((((dx.const_mul (p.W:ℂ)).const_add 1).mul_const (t₀ p)).const_add (-1)).congr_deriv ?_
  rw [dC,mul_comm I]

noncomputable def T (p : Loop) : Matrix (Fin 6) (Fin 6) ℂ :=
  transvection 5 0 (t₀ p)

noncomputable def N (p : Loop) (x : ℝ) := p.M x * T p

noncomputable def start : Fin 17 → ℂ :=
  ![1,I,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

noncomputable def tangent (p : Loop) : Fin 17 → ℂ :=
  ![0,I,-2,0,0,0,0,0,dB p,dC p,I*dB p,I*dC p,0,0,0,0,0]

noncomputable def col (p : Loop) (x : ℝ) : Fin 17 → ℂ :=
  let u := I * x
  ![1,u,1+u^2,0,0,0,0,0,B p x,C p x,u*B p x,u*C p x,0,0,0,0,0]

set_option maxHeartbeats 1500000 in
lemma col_eq (p : Loop) (x : ℝ) (i : Fin 17) : N p x i 0 = col p x i := by
  rw [N,T,Matrix.mul_transvection_apply_same]
  fin_cases i <;> simp +decide [Loop.M,Loop.columns,Pi.single_apply,col,B,C] <;> ring

lemma first {p : Loop} (h : Root p) : (fun i => N p 1 i 0) = start := by
  funext i
  simp only [col_eq,col,B_root h,C_root,ofReal_one,mul_one,I_sq,add_neg_cancel,
    mul_zero,start]

lemma first_deriv {p : Loop} (h : Root p) (i : Fin 17) :
    HasDerivAt (fun x => N p x i 0) (tangent p i) 1 := by
  have hs : HasDerivAt (fun x : ℝ => 1+(I*x)^2) (-2) 1 := by
    refine ((dx.pow 2).const_add 1).congr_deriv ?_
    norm_num
    linear_combination 2 * Complex.I_sq
  have hb : HasDerivAt (fun x : ℝ => I*x*B p x) (I*dB p) 1 := by
    refine (dx.fun_mul (B_deriv h)).congr_deriv ?_
    simp [B_root h]
  have hc : HasDerivAt (fun x : ℝ => I*x*C p x) (I*dC p) 1 := by
    refine (dx.fun_mul (C_deriv p)).congr_deriv ?_
    simp [C_root p]
  simp only [col_eq]
  fin_cases i <;> first
    | exact hasDerivAt_const _ (1:ℂ)
    | exact hasDerivAt_const _ (0:ℂ)
    | exact dx
    | exact hs
    | exact B_deriv h
    | exact C_deriv p
    | exact hb
    | exact hc

lemma diff_column (p : Loop) (z : Fin 6 → ℂ) (i : Fin 17) :
    DifferentiableAt ℝ (fun x => p.columns x z i) 1 := by
  fin_cases i <;> simp only [Loop.columns] <;> simp <;> fun_prop

lemma diff_N (p : Loop) (i : Fin 17) (j : Fin 6) :
    DifferentiableAt ℝ (fun x => N p x i j) 1 := by
  simp only [N,Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ =>
    (diff_column p (Pi.single k 1) i).mul_const (T p k j)

lemma det_N (p : Loop) (Q : Fin 17 → Fin 17 → ℝ) (x : ℝ) :
    ((N p x)ᴴ * complexMatrix Q * N p x).det = (p.gram Q x).det := by
  have ht : (T p).det = 1 := Matrix.det_transvection_of_ne _ _ (by decide) _
  have he : (N p x)ᴴ * complexMatrix Q * N p x = (T p)ᴴ * p.gram Q x * T p := by
    simp only [N,conjTranspose_mul,Loop.gram,Matrix.mul_assoc]
  rw [he,Matrix.det_mul,Matrix.det_mul,det_conjTranspose,ht,star_one,one_mul,mul_one]

end Bio.glucose_insulin_sdm_global_stability.Touch
