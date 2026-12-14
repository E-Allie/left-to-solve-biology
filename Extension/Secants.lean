import SDM.Squeeze

/-!
A reciprocal secant estimate for a real power, valid on both sides of 1.
The strict sign even for a flat first-order test will include the case
of unit gain in the delay-independent criterion.
-/
open Set Real
namespace Bio.glucose_insulin_sdm_global_stability.Secant

noncomputable def defect (g x : ℝ) :=
  2*g*(x-1)-2*(x^g-1)+(g-1)*(x-1)*(x^g-1)

lemma at_one (g : ℝ) : defect g 1 = 0 := by simp [defect]

lemma slope {x g : ℝ} (hx : 0 < x) :
    HasDerivAt (defect g) ((g+1)*((g-1)*x^g-g*x^g/x+1)) x := by
  have hd := hasDerivAt_id' x
  have hp := hd.rpow_const (p := g) (Or.inl hx.ne')
  simp only [one_mul,Real.rpow_sub_one hx.ne'] at hp
  refine ((((hd.sub_const 1).const_mul (2*g)).sub ((hp.sub_const 1).const_mul 2)).add
    (((hd.sub_const 1).const_mul (g-1)).mul (hp.sub_const 1))).congr_deriv ?_
  field_simp
  ring

lemma slope_pos {x g : ℝ} (hg : 1 < g) (hx : 0 < x) (hn : x ≠ 1) :
    0 < deriv (defect g) x := by
  have hi := inv_pos.mpr hx
  have hs : x⁻¹-1 ≠ 0 := sub_ne_zero.mpr (by simpa using hn)
  have he := one_add_mul_self_lt_rpow_one_add (s := x⁻¹-1) (by linarith only [hi]) hs hg
  rw [add_sub_cancel,Real.inv_rpow hx.le] at he
  have h₁ := Real.rpow_pos_of_pos hx g
  have h₂ := mul_lt_mul_of_pos_right he h₁
  rw [inv_mul_cancel₀ h₁.ne'] at h₂
  rw [(slope hx).deriv]
  apply mul_pos (by linarith only [hg])
  rw [div_eq_mul_inv]
  linarith only [h₂]

lemma below {g x : ℝ} (hg : 1 < g) (hx : 0 < x) (hu : x < 1) :
    g/(x^g-1) < 1/(x-1)-(g-1)/2 := by
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope (defect g) hu
    (fun _ h => (slope (hx.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => (slope (hx.trans h.1)).differentiableAt.differentiableWithinAt)
  have hd := slope_pos hg (hx.trans hy.1) hy.2.ne
  rw [he,at_one] at hd
  rw [lt_div_iff₀ (sub_pos.mpr hu),zero_mul] at hd
  have hn := sub_pos.mp hd
  have hh := Real.rpow_lt_one hx.le hu (zero_lt_one.trans hg)
  have h₁ := sub_pos.mpr hh
  have h₂ := sub_pos.mpr hu
  rw [← neg_sub 1 (x^g),← neg_sub 1 x,div_neg,div_neg]
  field_simp
  unfold defect at hn
  linarith only [hn]

lemma above {g x : ℝ} (hg : 1 < g) (hx : 1 < x) :
    1/(x-1)-(g-1)/2 < g/(x^g-1) := by
  obtain ⟨y,hy,he⟩ := exists_deriv_eq_slope (defect g) hx
    (fun _ h => (slope (zero_lt_one.trans_le h.1)).continuousAt.continuousWithinAt)
    (fun _ h => (slope (zero_lt_one.trans h.1)).differentiableAt.differentiableWithinAt)
  have hd := slope_pos hg (zero_lt_one.trans hy.1) hy.1.ne'
  rw [he,at_one] at hd
  rw [lt_div_iff₀ (sub_pos.mpr hx),zero_mul] at hd
  have hn := sub_pos.mp hd
  have hh := Real.one_lt_rpow hx (zero_lt_one.trans hg)
  have h₁ := sub_pos.mpr hh
  have h₂ := sub_pos.mpr hx
  field_simp
  unfold defect at hn
  linarith only [hn]

end Bio.glucose_insulin_sdm_global_stability.Secant
