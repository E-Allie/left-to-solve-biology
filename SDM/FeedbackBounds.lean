import SDM.ShortPhase

/-! Second-order remainders for both nonlinearities at the basal state. -/
open Real Set
namespace Bio.glucose_insulin_sdm_global_stability.Grid

lemma convex_min {f g h : ℝ → ℝ} {r : ℝ}
    (f₀ : f 0 = 0) (g₀ : g 0 = 0)
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (h x) x)
    (hn : ∀ x, |x| ≤ r → 0 ≤ h x) {x : ℝ} (hx : |x| ≤ r) : 0 ≤ f x := by
  have hm : MonotoneOn g (Icc (-r) r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (dg t).continuousAt.continuousWithinAt)
      (fun t _ => (dg t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(dg t).deriv]
    exact hn _ (abs_le.mpr (show t ∈ Icc (-r) r from interior_subset ht))
  have hr := (abs_nonneg _).trans hx
  have mem : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr,hr⟩
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  rcases lt_trichotomy x 0 with h'|rfl|h'
  · obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h' cf.continuousOn
      (fun t _ => df t)
    have hgt := hm (show t ∈ Icc (-r) r from
      ⟨(abs_le.mp hx).1.trans ht.1.le, ht.2.le.trans hr⟩) mem ht.2.le
    rw [g₀,he,f₀,div_le_iff₀ (sub_pos.mpr h')] at hgt
    linarith only [hgt]
  · exact f₀.ge
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h' cf.continuousOn
    (fun t _ => df t)
  have hgt := hm mem (show t ∈ Icc (-r) r from
    ⟨(neg_nonpos.mpr hr).trans ht.1.le,ht.2.le.trans (abs_le.mp hx).2⟩) ht.1.le
  rw [g₀,he,f₀,le_div_iff₀ (sub_pos.mpr h')] at hgt
  linarith only [hgt]

lemma remainder {f g h : ℝ → ℝ} {r B : ℝ}
    (f₀ : f 0 = 0) (g₀ : g 0 = 0)
    (df : ∀ x, HasDerivAt f (g x) x) (dg : ∀ x, HasDerivAt g (h x) x)
    (hn : ∀ x, |x| ≤ r → |h x| ≤ B) {x : ℝ} (hx : |x| ≤ r) :
    |f x| ≤ B/2*x^2 := by
  have dh (t : ℝ) : HasDerivAt (fun u => B/2*u^2) (B*t) t := by
    convert ((hasDerivAt_id' t).pow 2).const_mul (B/2) using 1 <;> try rfl
    norm_num
    ring
  have dd (t : ℝ) : HasDerivAt (fun u => B*u) B t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul B
  have h₁ := convex_min (f := fun t => B/2*t^2-f t) (g := fun t => B*t-g t)
    (h := fun t => B-h t) (by simp [f₀]) (by simp [g₀])
    (fun t => (dh t).sub (df t)) (fun t => (dd t).sub (dg t))
    (fun t ht => sub_nonneg.mpr ((le_abs_self _).trans (hn t ht))) hx
  have h₂ := convex_min (f := fun t => B/2*t^2+f t) (g := fun t => B*t+g t)
    (h := fun t => B+h t) (by simp [f₀]) (by simp [g₀])
    (fun t => (dh t).add (df t)) (fun t => (dd t).add (dg t))
    (fun t ht => by linarith only [neg_le_abs (h t),hn t ht]) hx
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

lemma exp_cap : Real.exp (116/1000) ≤ 9/8 := by
  apply (Real.exp_bound' (by norm_num) (by norm_num) (by norm_num : 0 < 4)).trans
  norm_num [Finset.sum_range_succ,Nat.factorial]

lemma exp_control {x : ℝ} (h : |x| ≤ 116/1000) :
    885/1000 ≤ Real.exp x ∧ Real.exp x ≤ 9/8 := by
  have hx := abs_le.mp h
  have h' := (Real.exp_le_exp.mpr (show -x ≤ 116/1000 by linarith)).trans exp_cap
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos x)] at h'
  exact ⟨by linarith only [h'], (Real.exp_le_exp.mpr hx.2).trans exp_cap⟩

lemma small_log : -(35/1000:ℝ) ≤ Real.log (966/1000) ∧ Real.log (1034/1000) ≤ 35/1000 := by
  constructor
  · rw [Real.le_log_iff_exp_le (by norm_num)]
    have he := Real.exp_bound (x := -(35/1000)) (by norm_num) (by norm_num : 0 < 2)
    norm_num [Finset.sum_range_succ,Nat.factorial,abs_le] at he
    linarith
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith only [Real.add_one_le_exp (35/1000)]

lemma first_remainder {x : ℝ} (h : |x| ≤ 35/1000) :
    |1-Real.exp (-x)-x| ≤ 18/1000 * |x| := by
  have he := Real.exp_bound (x := -x) (by rw [abs_neg];linarith) (by norm_num : 0 < 3)
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_neg] at he
  rw [abs_le] at he ⊢
  have h₁ := mul_le_mul_of_nonneg_right h (abs_nonneg x)
  have h₄ : |x| * |x| = x^2 := by rw [← sq,sq_abs]
  have h₅ : |x|^3 ≤ 35/1000*x^2 := by
    rw [pow_succ,sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  constructor <;> linarith only [he,h₁,h₄,h₅,abs_nonneg x,sq_nonneg x]

noncomputable def slopeH {m : Model} (s : Scale m) (x : ℝ) :=
  (1+s.ρ)^2 * Real.exp (m.γ*x)/(1+s.ρ*Real.exp (m.γ*x))^2

noncomputable def curvature {m : Model} (s : Scale m) (x : ℝ) :=
  m.γ*(1+s.ρ)^2 * Real.exp (m.γ*x)*(1-s.ρ*Real.exp (m.γ*x))/(1+s.ρ*Real.exp (m.γ*x))^3

lemma derivative_h {m : Model} (s : Scale m) (x : ℝ) :
    HasDerivAt s.feedback (slopeH s x) x := by
  have h := ((hasDerivAt_id' x).const_mul m.γ).exp
  have hp := s.posρ
  have hg := m.hγ
  have he := (h.sub_const 1).const_mul (1+s.ρ)
  have hd := ((h.const_mul s.ρ).const_add 1).const_mul m.γ
  convert he.div hd (by positivity) using 1 <;> try rfl
  unfold slopeH
  field_simp
  ring

lemma derivative_slope {m : Model} (s : Scale m) (x : ℝ) :
    HasDerivAt (slopeH s) (curvature s x) x := by
  have h := ((hasDerivAt_id' x).const_mul m.γ).exp
  have hp := s.posρ
  have he := h.const_mul ((1+s.ρ)^2)
  have hd := ((h.const_mul s.ρ).const_add 1).pow 2
  convert he.div hd (by simp only [Pi.pow_apply]; positivity) using 1 <;> try rfl
  simp only [curvature,Pi.pow_apply,Nat.cast_ofNat]
  field_simp
  ring

lemma gain_remainder {m : Model} (s : Scale m)
    (hc : ∀ t, |t| ≤ 35/1000 → |s.K*curvature s t| ≤ 8)
    {x : ℝ} (h : |x| ≤ 35/1000) :
    |s.K*(s.feedback x-x)| ≤ 4*x^2 := by
  have h₁ (t : ℝ) : HasDerivAt (fun y => s.K*(s.feedback y-y)) (s.K*(slopeH s t-1)) t :=
    ((derivative_h s t).sub (hasDerivAt_id' t)).const_mul s.K
  have h₂ (t : ℝ) : HasDerivAt (fun y => s.K*(slopeH s y-1)) (s.K*curvature s t) t :=
    ((derivative_slope s t).sub_const 1).const_mul s.K
  have hp := s.posρ
  have h₀ : slopeH s 0 = 1 := by
    simp only [slopeH,mul_zero,Real.exp_zero,mul_one]
    exact div_self (by positivity)
  have ht := remainder (by simp [Scale.feedback]) (by simp [h₀]) h₁ h₂ hc h
  rw [show (8:ℝ)/2=4 by norm_num] at ht
  exact ht

end Bio.glucose_insulin_sdm_global_stability.Grid
