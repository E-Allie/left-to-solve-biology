import Extension.Peak13

/-!
Bound the exponentially weighted lookback using the delay and clearance
limits. This produces a purely algebraic sufficient test for exclusion.
-/
open Real
namespace Bio.glucose_insulin_sdm_global_stability.UnitOrbit

lemma exp_ratio {x : ℝ} (hx : 0 ≤ x) (hu : x < 2) :
    exp x ≤ (2+x)/(2-x) := by
  have h (y : ℝ) : HasDerivAt (fun t => 2+t-(2-t)*exp t) (1-(1-y)*exp y) y := by
    have hy := hasDerivAt_id' y
    refine ((hy.const_add 2).sub ((hy.const_sub 2).mul hy.exp)).congr_deriv ?_
    ring
  have hd (t : ℝ) (_ : 0 ≤ t) : 0 ≤ 1-(1-t)*exp t := by
    have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← exp_add,neg_add_cancel,exp_zero] at ht
    linarith only [ht]
  have he := Sector.zero_rise (by norm_num) h hd hx
  rw [le_div_iff₀ (sub_pos.mpr hu)]
  linarith only [he]

lemma mult_upper (o : UnitOrbit) {T R : ℝ} (ht : o.r*o.τ ≤ T) (hr : 0 < R)
    (hu : R < 1) (hT : T < 2) :
    o.multiplier R ≤ (2+T*R)/((2-T*R)*(1-R)) := by
  have ht₀ := (mul_nonneg o.hr.le o.ht).trans ht
  have ht₁ : T*R < 2 := (mul_le_of_le_one_right ht₀ hu.le).trans_lt hT
  have he := (exp_le_exp.mpr (show o.r*R*o.τ ≤ T*R from by
    linarith only [mul_le_mul_of_nonneg_right ht hr.le])).trans
      (exp_ratio (mul_nonneg ht₀ hr.le) ht₁)
  have hq : o.q/(o.q-R) ≤ 1/(1-R) := by
    rw [div_le_div_iff₀ (sub_pos.mpr (hu.trans_le o.hq)) (sub_pos.mpr hu)]
    linarith only [mul_le_mul_of_nonneg_right o.hq hr.le]
  rw [multiplier,← div_div,div_eq_mul_one_div _ (1-R)]
  exact mul_le_mul he hq (div_nonneg (zero_le_one.trans o.hq)
    (sub_pos.mpr (hu.trans_le o.hq)).le) ((exp_pos _).le.trans he)

lemma mean_bound (o : UnitOrbit) {T m R a : ℝ} (ht : o.r*o.τ ≤ T) (hr : 0 < R)
    (hu : R < 1) (hm : R ≤ m) (hT : T < 2)
    (h : (m-R)*(2+2*T-T*R) ≤ (1-a)*(2-T*R)*(1-R)) :
    a ≤ m/R + (1-m/R)*o.multiplier R := by
  apply le_trans _ (add_le_add (le_refl (m/R)) (mul_le_mul_of_nonpos_left
    (o.mult_upper ht hr hu hT) (sub_nonpos.mpr ((one_le_div hr).mpr hm))))
  have ht₀ := (mul_nonneg o.hr.le o.ht).trans ht
  have h1 := sub_pos.mpr hu
  have h2 := sub_pos.mpr ((mul_le_of_le_one_right ht₀ hu.le).trans_lt hT)
  have h2' : 0 < 2-R*T := by rwa [mul_comm]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hr.le]

lemma small_supply (o : UnitOrbit) (ht : o.r*o.τ ≤ 59/40) (he : 977/10000 ≤ o.E)
    (hg : o.γ ≤ 38/10) (hh : 18/100 ≤ o.H) : 16/100 < o.M := by
  by_contra! hm
  have hlim : o.Limit (16/100) (977/10000) := by
    intro t
    exact sub_le_sub hm (mul_le_mul_of_nonneg_right
      (he.trans (le_add_of_nonneg_right (o.hy t))) (o.hz t).1.le)
  have hpow : (44/100:ℝ) ≤ (81/100:ℝ)^(38/10:ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (show 10 ≠ (0:ℕ) by decide),← Real.rpow_mul_natCast (by norm_num),
      show (38/10:ℝ)*((10:ℕ):ℝ) = ((38:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  have hl := o.necessary hlim (by norm_num) (by norm_num) (by norm_num) hg hh
    (by norm_num) (by norm_num) (by norm_num) hpow
    (o.mean_bound ht (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  linarith only [hl,hm,he]

end Bio.glucose_insulin_sdm_global_stability.UnitOrbit
