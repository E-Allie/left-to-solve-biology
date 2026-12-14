import Full.TrigBound

/-! Normalized exponential remainders with a specified value at zero. -/
open Finset Real
namespace Bio.glucose_insulin_sdm_global_stability.Jet

noncomputable def base (l x : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range j, (l*x)^k/(k.factorial:ℝ)
noncomputable def E (l x : ℝ) (j : ℕ) : ℝ :=
  if x = 0 then l^j/(j.factorial:ℝ) else (Real.exp (l*x)-base l x j)/x^j

lemma base_zero (l : ℝ) (j : ℕ) (h : j ≠ 0) : base l 0 j = 1 := by
  cases j with
  | zero => contradiction
  | succ n => simp [base,Finset.sum_range_succ']

lemma E_id (l x : ℝ) (j : ℕ) : x^j*E l x j = exp (l*x)-base l x j := by
  by_cases hx : x = 0
  · subst x
    rcases eq_or_ne j 0 with hj|hj
    · simp [hj,E,base]
    simp [base_zero l j hj,zero_pow hj]
  rw [E,if_neg hx,mul_div_cancel₀ _ (pow_ne_zero j hx)]

lemma E0 (l x : ℝ) : E l x 0 = exp (l*x) := by
  simpa [base] using E_id l x 0
lemma E1 (l x : ℝ) : x*E l x 1 = exp (l*x)-1 := by
  simpa [base] using E_id l x 1
lemma E2 (l x : ℝ) : x^2*E l x 2 = exp (l*x)-1-l*x := by
  rw [E_id]
  norm_num [base,Finset.sum_range_succ,Nat.factorial]
  ring
lemma E3 (l x : ℝ) : x^3*E l x 3 = exp (l*x)-1-l*x-l^2*x^2/2 := by
  rw [E_id]
  norm_num [base,Finset.sum_range_succ,Nat.factorial]
  ring

lemma exp_bound {l x : ℝ} {n : ℕ} (hl : |l| ≤ 7) (hx : |x| ≤ 55/100) (hn : 36 ≤ n) :
    |exp (l*x)-base l x n| ≤ |l*x|^n/n.factorial*2 := by
  have hv : ‖((l*x:ℝ):ℂ)‖ / (n.succ:ℝ) ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,div_le_iff₀ (by positivity)]
    push_cast
    have h₀ : (36:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h₀,mul_le_mul hl hx (abs_nonneg _) (by norm_num)]
  have ha := Complex.exp_bound' hv
  rw [← Complex.ofReal_exp,show (∑ i ∈ range n, ((l*x:ℝ):ℂ)^i/(i.factorial:ℂ)) =
    (↑(base l x n):ℂ) by simp [base,Complex.ofReal_sum],← Complex.ofReal_sub,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at ha
  exact ha

lemma exp_remainder {l x : ℝ} {n : ℕ} (hl : |l| ≤ 7) (hx : |x| ≤ 55/100) (hn : 36 ≤ n) :
    ∃ r : ℝ, |r| ≤ 2*|l|^n/n.factorial ∧ exp (l*x) = base l x n + r*x^n := by
  by_cases hz : x = 0
  · refine ⟨0,by rw [abs_zero];positivity,?_⟩
    subst x
    simp [base_zero l n (by omega)]
  have he := exp_bound hl hx hn
  refine ⟨(exp (l*x)-base l x n)/x^n,?_,?_⟩
  · rw [abs_div,div_le_iff₀ (abs_pos.mpr (pow_ne_zero _ hz)),abs_pow]
    rw [abs_mul,mul_pow] at he
    exact he.trans_eq (by ring)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hz),add_sub_cancel]

lemma size {j : ℕ} (hj : j ≤ 3) :
    2*(7:ℝ)^(j+36)/(j+36).factorial*(55/100)^36 ≤ 1/(10:ℝ)^19 := by
  interval_cases j <;> norm_num [Nat.factorial]

noncomputable def coeff (l a : ℝ) (j i : ℕ) :=
  (l^(j+i)/(j+i).factorial)*a^i

lemma expand_base (l a u : ℝ) (j n : ℕ) :
    base l (a*u) (j+n) = base l (a*u) j +
      (a*u)^j * ∑ i ∈ range n, coeff l a j i * u^i := by
  rw [base,Finset.sum_range_add,base,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff,mul_pow,pow_add (a*u)]
  ring

theorem analytic {l a u : ℝ} {j : ℕ}
    (hl : |l| ≤ 7) (ha : 0 < a) (ha' : a ≤ 55/100) (hu : |u| ≤ 1) (hj : j ≤ 3) :
    ∃ ε : ℝ, |ε| ≤ 1/(10:ℝ)^19 ∧
      E l (a*u) j = Pack.eval (((List.range 36).map (coeff l a j))++[ε]) u := by
  have hx : |a*u| ≤ 55/100 := by
    rw [abs_mul,abs_of_pos ha]
    exact (mul_le_of_le_one_right ha.le hu).trans ha'
  obtain ⟨r,hr,he⟩ := exp_remainder hl hx (show 36 ≤ j+36 by omega)
  refine ⟨r*a^36,?_,?_⟩
  · rw [abs_mul,abs_pow,abs_of_pos ha]
    refine le_trans ?_ (size hj)
    exact mul_le_mul (hr.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hl _) (by norm_num))
        (Nat.cast_nonneg _))) (pow_le_pow_left₀ ha.le ha' _) (by positivity) (by positivity)
  rw [Trig.polynomial_append,List.length_map,List.length_range,Trig.polynomial_repr]
  by_cases h : u = 0
  · subst u
    rw [mul_zero,E,if_pos rfl]
    rw [Finset.sum_eq_single 0]
    · simp [coeff]
    · intro i _ hi
      rw [zero_pow hi,mul_zero]
    simp
  apply mul_left_cancel₀ (pow_ne_zero j (mul_ne_zero ha.ne' h))
  rw [E_id,he,expand_base,pow_add (a*u) j 36,mul_pow a u 36]
  ring

end Bio.glucose_insulin_sdm_global_stability.Jet
