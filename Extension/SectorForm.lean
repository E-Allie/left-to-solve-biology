import Extension.PassTables
import SDM.Lift

/-! A frequency inequality using only two scalar signals. In time
coordinates V=X'/r, F=-V-J(t-τ), P=qJ+J'/r and W=nP'/r. -/
open Set
open scoped ComplexConjugate
namespace Bio.glucose_insulin_sdm_global_stability.Sector
open Spectral

noncomputable def coeff (C μ : ℝ) := (C+2*μ)/4

noncomputable def rows (r q n : ℝ) : Fin 4 → Row (Fin 2) :=
  ![[(1/r,false,0,1)],
    [(-1/r,false,0,1),(-1,true,1,0)],
    [(q,false,1,0),(1/r,false,1,1)],
    [(n*q/r,false,1,1),(n/r^2,false,1,2)]]

noncomputable def matrix (C μ : ℝ) : Fin 4 → Fin 4 → ℝ :=
  let d := coeff C μ
  ![![0,-1,μ-d,-1],![0,0,-d,0],![0,0,d*μ,0],![0,0,0,1]]

noncomputable def Q (C μ : ℝ) (V F P W : ℂ) :=
  let d := coeff C μ;
  -(conj V*F).re + (μ-d)*(conj V*P).re - (conj V*W).re -
    d*(conj F*P).re + d*μ * ‖P‖^2 + ‖W‖^2

lemma Q_eq (C μ : ℝ) (z : Fin 4 → ℂ) :
    complexForm (matrix C μ) z = Q C μ (z 0) (z 1) (z 2) (z 3) := by
  simp [Q,matrix,complexForm,Fin.sum_univ_succ,Complex.sq_norm,Complex.normSq_apply]
  ring

noncomputable def factor (q σ : ℝ) : ℂ := q + Complex.I*σ
noncomputable def lag (σ θ : ℝ) := Complex.exp (-Complex.I*σ*θ)

lemma lag_eq (σ θ : ℝ) : lag σ θ = ↑(Real.cos (σ*θ)) - Complex.I*↑(Real.sin (σ*θ)) := by
  rw [lag,show -Complex.I * (σ:ℂ)*θ = ↑(-(σ*θ):ℝ)*Complex.I by push_cast;ring,
    Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

set_option maxHeartbeats 4000000 in
lemma identity (n C μ q θ σ : ℝ) (V J : ℂ) :
    4*Q C μ V (-V - lag σ θ * J) (factor q σ * J)
      (Complex.I*(n:ℂ)*σ*(factor q σ*J)) =
      ‖2*V + (lag σ θ + (μ-Complex.I*(n:ℂ)*σ)*factor q σ)*J‖^2 +
        form n C μ q θ σ * ‖J‖^2 := by
  simp only [Q,coeff,factor,lag_eq,form,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im,
    Complex.sub_re,Complex.sub_im,Complex.re_ofNat,Complex.im_ofNat,zero_add,add_zero,
    mul_zero,zero_mul,one_mul,zero_sub,sub_zero]
  linear_combination -(J.re^2+J.im^2)*Real.sin_sq_add_cos_sq (σ*θ)

lemma wave_eq {r : ℝ} (hr : 0 < r) (q n τ σ : ℝ) (z : Fin 2 → ℂ) :
    let w := σ/r
    let v := Complex.I*(w:ℂ)*z 0
    let p := factor q w*z 1
    (fun i => symbol (rows r q n i) (wave τ σ z)) =
      ![v,-v-lag w (r*τ)*z 1,p,Complex.I*(n:ℂ)*w*p] := by
  have he : lag (σ/r) (r*τ) = Complex.exp (-Complex.I*σ*τ) := by
    unfold lag
    congr 1
    have h : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    push_cast
    field_simp
  dsimp only
  rw [he]
  funext i
  have h : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  fin_cases i <;> norm_num [symbol,rows,wave,factor] <;> field_simp
  ring

theorem spectral {n C μ q τ r : ℝ} (hr : 0 < r) (h : ∀ w, 0 ≤ form n C μ q (r*τ) w) :
    NonnegativeSymbol τ (rows r q n) (matrix C μ) := by
  intro σ z
  rw [wave_eq hr,Q_eq]
  let w := σ/r
  let v := Complex.I*(w:ℂ)*z 0
  change 0 ≤ Q C μ v (-v-lag w (r*τ)*z 1) (factor q w*z 1)
    (Complex.I*(n:ℂ)*w*(factor q w*z 1))
  apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<4)
  rw [identity]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (h w)
    (sq_nonneg _))

end Bio.glucose_insulin_sdm_global_stability.Sector
