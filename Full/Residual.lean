import Full.Two

/-!
An error bound that vanishes at the origin to a specified order.
Every tested coefficient has a unique bivariate index below the width 11.
Both signs are checked, including all coefficients beyond the array.
-/
open Polynomial Finset
namespace Bio.glucose_insulin_sdm_global_stability.Pack

def allowed (q i : ℕ) : Bool := decide (q ≤ i/11+i%11)

def window (q : ℕ) : ℕ → Code
  | 0 => num 0
  | n+1 => add (window q n) (if allowed q n then mon n else num 0)

noncomputable def env (q n : ℕ) : ℝ[X] :=
  ∑ i ∈ range n, if allowed q i then X^i else 0

lemma env_ok (q n : ℕ) : Covers (window q n) (env q n) := by
  induction n with
  | zero => simpa [window,env] using Covers.zero
  | succ n ih =>
    rw [env,Finset.sum_range_succ,window]
    refine ih.plus ?_
    split
    · exact mon_ok _
    exact Covers.zero

lemma env_coeff (q n i : ℕ) : (env q n).coeff i =
    if i < n ∧ q ≤ i/11+i%11 then 1 else 0 := by
  rw [env,finsetSum_coeff]
  by_cases h : i < n
  · rw [Finset.sum_eq_single_of_mem i (mem_range.mpr h)]
    · by_cases h' : q ≤ i/11+i%11 <;> simp [allowed,h,h']
    intro j _ hj
    split <;> simp [coeff_X_pow,Ne.symm hj]
  rw [if_neg (by simp [h])]
  apply Finset.sum_eq_zero
  intro j hj
  have hi : i ≠ j := fun he => h (he ▸ mem_range.mp hj)
  split <;> simp [coeff_X_pow,hi]

def residual (q M : ℕ) (a : Code) : Bool :=
  let e := mul (num M) (window q 352)
  check 768 352 (add e a) && check 768 352 (sub e a)

lemma coeff_bound {q M : ℕ} {a : Code} {p : Poly2} (h : Covers a (flat p))
    (hp : Bounded p 10) (hv : residual q M a = true)
    (i j : ℕ) (hj : j ≤ 10) :
    |(p.coeff i).coeff j| ≤ if i < 32 ∧ q ≤ i+j then (M:ℝ) else 0 := by
  simp only [residual,Bool.and_eq_true] at hv
  have he := (Covers.nat M).times (env_ok q 352)
  have h1 := nonneg (he.plus h) hv.1 (11*i+j)
  have h2 := nonneg (he.diff h) hv.2 (11*i+j)
  have hw : ((C (M:ℝ))*env q 352).coeff (11*i+j) =
      if i < 32 ∧ q ≤ i+j then (M:ℝ) else 0 := by
    rw [coeff_C_mul,env_coeff]
    rw [show (11*i+j)/11 = i by omega,show (11*i+j)%11 = j by omega]
    simp [show 11*i+j < 352 ↔ i<32 by omega]
  rw [coeff_add,hw,flat_coeff hp le_rfl _ _ hj] at h1
  rw [coeff_sub,hw,flat_coeff hp le_rfl _ _ hj] at h2
  rw [abs_le]
  exact ⟨by linarith only [h1],sub_nonneg.mp h2⟩

lemma degree_bound {q M : ℕ} {a : Code} {p : Poly2} (h : Covers a (flat p))
    (hp : Bounded p 10) (hv : residual q M a = true) : p.natDegree ≤ 31 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  ext j
  rw [coeff_zero]
  by_cases hj : j ≤ 10
  · have he := coeff_bound h hp hv i j hj
    simpa [not_lt.mpr (show 32 ≤ i by omega)] using he
  exact coeff_eq_zero_of_natDegree_lt ((hp i).trans_lt (lt_of_not_ge hj))

lemma evaluate_grid {p : Poly2} (hp : Bounded p 10) (hn : p.natDegree ≤ 31)
    (x y : ℝ) : at2 p x y =
    ∑ i ∈ range 32, ∑ j ∈ range 11, (p.coeff i).coeff j * y^j * x^i := by
  rw [at2,eval_eq_sum_range' (show p.natDegree < 32 by omega),eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_pow,eval_C,eval_eq_sum_range' (show (p.coeff i).natDegree < 11
    by have := hp i;omega),Finset.sum_mul]

lemma residual_ok {q M : ℕ} {a : Code} {x y z : ℝ}
    (h : At2 x y 10 a z) (hv : residual q M a = true)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |z| ≤ 352*M*(max |x| |y|)^q := by
  obtain ⟨p,hp,hc,rfl⟩ := h
  let t := max |x| |y|
  have ht : 0 ≤ t := (abs_nonneg x).trans (le_max_left _ _)
  have hh : t ≤ 1 := max_le hx hy
  have he (i j : ℕ) (hj : j < 11) : |(p.coeff i).coeff j * y^j * x^i| ≤ (M:ℝ)*t^q := by
    have hm := coeff_bound hc hp hv i j (by omega)
    split at hm
    next hu =>
      rw [abs_mul,abs_mul,abs_pow,abs_pow,mul_assoc]
      apply mul_le_mul hm _ (by positivity) (by positivity)
      apply le_trans _ (pow_le_pow_of_le_one ht hh hu.2)
      rw [pow_add,mul_comm (t^i)]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _)
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
        (pow_nonneg (abs_nonneg _) _) (pow_nonneg ht _)
    next =>
      rw [abs_nonpos_iff] at hm
      rw [hm,zero_mul,zero_mul,abs_zero]
      positivity
  rw [evaluate_grid hp (degree_bound hc hp hv)]
  calc
    _ ≤ ∑ i ∈ range 32, ∑ j ∈ range 11, (M:ℝ)*t^q := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj =>
        he i j (Finset.mem_range.mp hj))
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul,t];push_cast; ring

end Bio.glucose_insulin_sdm_global_stability.Pack
