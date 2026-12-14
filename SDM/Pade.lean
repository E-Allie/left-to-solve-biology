import SDM.Stretch

/-!
A rational enclosure of fractional powers for kernel evaluation. For
0<b<1 the quotient N(x)/D(x) osculates x^b at x=1 from above. Applying
the same inequality at 1/x yields the lower bound.
-/
open Set
namespace Bio.glucose_insulin_sdm_global_stability.Pade

noncomputable def num (b x : ℝ) :=
  b*(1+b)*x*x+2*(1+b)*(2-b)*x+(1-b)*(2-b)
noncomputable def den (b x : ℝ) := 2*((2-b)*x+(1+b))
noncomputable def normalized (b x : ℝ) := num b x / (den b x * x^b)

lemma den_pos {b x : ℝ} (hb : 0 < b) (hu : b < 1) (hx : 0 < x) :
    0 < den b x := by
  unfold den
  have : 0 < 2-b := by linarith
  positivity

lemma num_pos {b x : ℝ} (hb : 0 < b) (hu : b < 1) (hx : 0 < x) :
    0 < num b x := by
  unfold num
  have h₁ : 0 < 2-b := by linarith
  have h₂ : 0 < 1-b := by linarith
  positivity

lemma at_one (b : ℝ) : normalized b 1 = 1 := by
  unfold normalized num den
  rw [Real.one_rpow]
  apply (div_eq_one_iff_eq (by ring_nf; norm_num)).mpr
  ring

set_option maxHeartbeats 800000 in
lemma derivative {b x : ℝ} (hb : 0 < b) (hu : b < 1) (hx : 0 < x) :
    HasDerivAt (normalized b)
      ((2*b*(2-b)*(1-b)*(1+b)*(x-1)^3)/(x*den b x^2*x^b)) x := by
  have hN : HasDerivAt (num b) (2*b*(1+b)*x+2*(1+b)*(2-b)) x := by
    have h := (hasDerivAt_id' x).const_mul (b*(1+b))
    convert ((h.mul (hasDerivAt_id' x)).add
      ((hasDerivAt_id' x).const_mul (2*(1+b)*(2-b)))).add_const
      ((1-b)*(2-b)) using 1 <;> try rfl
    ring
  have hD : HasDerivAt (den b) (2*(2-b)) x := by
    convert ((((hasDerivAt_id' x).const_mul (2-b)).add_const (1+b)).const_mul 2) using 1 <;> try rfl
    ring
  have hr := (hasDerivAt_id' x).rpow_const (p := b) (Or.inl hx.ne')
  simp only [one_mul,Real.rpow_sub_one hx.ne'] at hr
  have hd := den_pos hb hu hx
  have hpow := Real.rpow_pos_of_pos hx b
  convert hN.div (hD.mul hr) (mul_pos hd hpow).ne' using 1 <;> try rfl
  simp only [Pi.mul_apply]
  field_simp
  unfold den num
  ring

lemma min_one {b x : ℝ} (hb : 0 < b) (hu : b < 1) (hx : 0 < x) :
    1 ≤ normalized b x := by
  have hc : ContinuousOn (normalized b) (Ioi 0) :=
    fun y hy => (derivative hb hu hy).continuousAt.continuousWithinAt
  have h₁ : 0 < 2-b := by linarith
  have h₂ : 0 < 1-b := by linarith
  rcases lt_trichotomy x 1 with h|rfl|h
  · obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope (normalized b) h
      (hc.mono (fun _ hz => hx.trans_le hz.1))
      (fun _ hz => (derivative hb hu (hx.trans hz.1)).differentiableAt.differentiableWithinAt)
    have hp := hx.trans hc'.1
    have hd := den_pos hb hu hp
    have hn : (c-1)^3 < 0 := by
      have hn0 := sub_neg.mpr hc'.2
      rw [pow_succ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn0.ne) hn0
    have hz : deriv (normalized b) c ≤ 0 := by
      rw [(derivative hb hu hp).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) hn.le) (by positivity)
    rw [he,at_one,div_le_iff₀ (sub_pos.mpr h)] at hz
    linarith only [hz]
  · rw [at_one]
  obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope (normalized b) h
    (hc.mono (fun _ hz => one_pos.trans_le hz.1))
    (fun _ hz => (derivative hb hu (one_pos.trans hz.1)).differentiableAt.differentiableWithinAt)
  have hp := one_pos.trans hc'.1
  have hd := den_pos hb hu hp
  have hm := sub_pos.mpr hc'.1
  have hz : 0 ≤ deriv (normalized b) c := by
    rw [(derivative hb hu hp).deriv]
    positivity
  rw [he,at_one,le_div_iff₀ (sub_pos.mpr h)] at hz
  linarith only [hz]

theorem upper {b x : ℝ} (hb : 0 < b) (hu : b < 1) (hx : 0 < x) :
    x^b ≤ num b x / den b x := by
  have hc := den_pos hb hu hx
  have h := min_one hb hu hx
  rw [normalized,le_div_iff₀ (mul_pos hc (Real.rpow_pos_of_pos hx b))] at h
  rw [le_div_iff₀ hc]
  linarith only [h]

theorem lower {b x : ℝ} (hb : 0 < b) (hu : b < 1) (hx : 0 < x) :
    den b x⁻¹ / num b x⁻¹ ≤ x^b := by
  have h := upper hb hu (inv_pos.mpr hx)
  rw [Real.inv_rpow hx.le] at h
  rw [div_le_iff₀ (num_pos hb hu (inv_pos.mpr hx))]
  have hd := den_pos hb hu (inv_pos.mpr hx)
  have hx' := Real.rpow_pos_of_pos hx b
  rw [le_div_iff₀ hd,inv_mul_le_iff₀ hx'] at h
  exact h

end Bio.glucose_insulin_sdm_global_stability.Pade
