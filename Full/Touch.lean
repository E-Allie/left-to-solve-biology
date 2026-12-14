import SDM.Remaining

/-!
A determinant at a singular Gram matrix. This proof uses a column shear
and a Laplace expansion, so invertibility near the contact is unnecessary.
-/
open Matrix
open scoped Matrix ComplexConjugate

namespace Bio.glucose_insulin_sdm_global_stability.Touch
open Spectral

lemma conj_deriv {f : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivAt f a t) :
    HasDerivAt (fun s => conj (f s)) (conj a) t := by
  have hc := ((hasDerivAt_const t (Complex.conjCLE.toContinuousLinearMap)).clm_apply h)
  rw [_root_.zero_apply,zero_add] at hc
  exact hc

lemma re_deriv {f : ℝ → ℂ} {a : ℂ} {t : ℝ} (h : HasDerivAt f a t) :
    HasDerivAt (fun s => (f s).re) a.re t := by
  have hc := ((hasDerivAt_const t Complex.reCLM).clm_apply h)
  rw [_root_.zero_apply,zero_add] at hc
  exact hc

lemma diff_det {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ) {t : ℝ}
    (h : ∀ i j, DifferentiableAt ℝ (fun x => M x i j) t) :
    DifferentiableAt ℝ (fun x => (M x).det) t := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    differentiableAt_const _ |>.mul (DifferentiableAt.fun_finsetProd fun i _ => h _ _)

lemma zero_deriv_det {n : ℕ} (M : ℝ → Matrix (Fin (n+1)) (Fin (n+1)) ℂ) {t : ℝ}
    (h : ∀ i j, DifferentiableAt ℝ (fun x => M x i j) t)
    (hr : ∀ j, M t 0 j = 0) (hc : ∀ i, M t i 0 = 0)
    (hd : HasDerivAt (fun x => M x 0 0) 0 t) :
    HasDerivAt (fun x => (M x).det) 0 t := by
  simp only [Matrix.det_succ_row_zero]
  have hz : ∑ _j : Fin (n+1), (0:ℂ) = 0 := by simp
  refine HasDerivAt.congr_deriv (HasDerivAt.fun_sum (A' := fun _ => (0:ℂ)) ?_) hz
  intro j _
  let N := fun x => (M x).submatrix Fin.succ j.succAbove
  have hn := (diff_det N fun i k => h _ _).hasDerivAt
  by_cases hj : j = 0
  · subst j
    refine (((hd.const_mul _).fun_mul hn)).congr_deriv ?_
    simp [hr]
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
  have he : (N t).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero k
    intro i
    simp only [N,submatrix_apply,hk,hc]
  refine ((((h 0 j).hasDerivAt.const_mul _).fun_mul hn)).congr_deriv ?_
  simp only [he,hr,mul_zero,zero_mul,zero_add]

noncomputable def pair {n : ℕ} (Q : Fin n → Fin n → ℝ)
    (a b : Fin n → ℂ) : ℂ := ∑ i, ∑ j, conj (a i) * Q i j * b j

lemma pair_flip {n : ℕ} (Q : Fin n → Fin n → ℝ) (h : ∀ i j, Q i j = Q j i)
    (a b : Fin n → ℂ) : pair Q b a = conj (pair Q a b) := by
  simp only [pair,map_sum,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h j i]
  ring

lemma pair_apply {n m : ℕ} (Q : Fin n → Fin n → ℝ)
    (M : Matrix (Fin n) (Fin m) ℂ) (i j : Fin m) :
    (Mᴴ * complexMatrix Q * M) i j = pair Q (fun k => M k i) (fun k => M k j) := by
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,complexMatrix,of_apply,
    pair, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma pair_deriv {n : ℕ} (Q : Fin n → Fin n → ℝ) (h : ∀ i j, Q i j = Q j i)
    {a : ℝ → Fin n → ℂ} {b : Fin n → ℂ} {t : ℝ}
    (ha : ∀ i, HasDerivAt (fun x => a x i) (b i) t)
    (hb : (pair Q (a t) b).re = 0) :
    HasDerivAt (fun x => pair Q (a x) (a x)) 0 t := by
  have hz : pair Q b (a t) + pair Q (a t) b = 0 := by
    rw [pair_flip Q h (a t) b]
    apply Complex.ext <;> simp [hb]
  simp only [pair,← Finset.sum_add_distrib] at hz
  refine HasDerivAt.congr_deriv (HasDerivAt.fun_sum ?_) hz
  intro i _
  exact HasDerivAt.fun_sum fun j _ => ((conj_deriv (ha i)).mul_const _).fun_mul (ha j)

lemma diff_pair {n : ℕ} (Q : Fin n → Fin n → ℝ) {a b : ℝ → Fin n → ℂ} {t : ℝ}
    (ha : ∀ i, DifferentiableAt ℝ (fun x => a x i) t)
    (hb : ∀ i, DifferentiableAt ℝ (fun x => b x i) t) :
    DifferentiableAt ℝ (fun x => pair Q (a x) (b x)) t := by
  unfold pair
  exact DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
    ((conj_deriv (ha i).hasDerivAt).differentiableAt.mul_const _).mul (hb j)

lemma zero_gram {n m : ℕ} (Q : Fin n → Fin n → ℝ)
    (h : ∀ i j, Q i j = Q j i)
    (M : ℝ → Matrix (Fin n) (Fin (m+1)) ℂ) {t : ℝ}
    (hd : ∀ i j, DifferentiableAt ℝ (fun x => M x i j) t)
    (h0 : ∀ j, pair Q (fun i => M t i 0) (fun i => M t i j) = 0)
    {v : Fin n → ℂ} (hv : ∀ i, HasDerivAt (fun x => M x i 0) (v i) t)
    (hz : (pair Q (fun i => M t i 0) v).re = 0) :
    ((M t)ᴴ * complexMatrix Q * M t).det = 0 ∧
    HasDerivAt (fun x => ((M x)ᴴ * complexMatrix Q * M x).det) 0 t := by
  have hr : ∀ j, ((M t)ᴴ * complexMatrix Q * M t) 0 j = 0 := fun j =>
    (pair_apply _ _ _ _).trans (h0 j)
  refine ⟨Matrix.det_eq_zero_of_row_eq_zero 0 hr,?_⟩
  refine zero_deriv_det (fun x => (M x)ᴴ * complexMatrix Q * M x) ?_ hr ?_ ?_
  · intro i j
    simp only [pair_apply]
    exact diff_pair Q (fun k => hd k i) (fun k => hd k j)
  · intro i
    rw [pair_apply,pair_flip Q h,h0,map_zero]
  simp only [pair_apply]
  exact pair_deriv Q h hv hz

end Bio.glucose_insulin_sdm_global_stability.Touch
