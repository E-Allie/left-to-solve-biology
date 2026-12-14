import Extension.Filter13

/-! A one-sided constraint at the glucose supremum. The tangent to a
power function gives a lower bound on the entire past forcing. -/
open Real Set
namespace Bio.glucose_insulin_sdm_global_stability.UnitOrbit

lemma at_peak (o : UnitOrbit) {a k : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k)
    (h : ∀ t, a+k*(o.z t-1) ≤ o.y t) : o.E + a ≤ o.M := by
  let C := o.E+a+k
  have hp : 0 < C := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg o.he ha) hk
  have hz : ∀ t, o.z t ≤ (o.M+k)/C := by
    apply Model.ceiling_on_line (mul_pos o.hr hp) (fun t => (o.hz t).2)
    intro t
    refine ⟨_,o.flow t,?_⟩
    rw [mul_assoc,mul_sub C,mul_div_cancel₀ _ hp.ne']
    apply mul_le_mul_of_nonneg_left _ o.hr.le
    unfold C
    linarith only [mul_le_mul_of_nonneg_right (h t) (o.hz t).1.le,
      mul_nonneg hk (sq_nonneg (1-o.z t))]
  have he := (le_div_iff₀ hp).mp (o.top _ hz)
  unfold C at he
  linarith only [he]

noncomputable def multiplier (o : UnitOrbit) (R : ℝ) :=
  exp (o.r*R*o.τ)*(o.q/(o.q-R))

lemma multiplier_pos (o : UnitOrbit) {R : ℝ} (hr : R < 1) : 0 < o.multiplier R :=
  mul_pos (Real.exp_pos _) (div_pos (zero_lt_one.trans_le o.hq)
    (sub_pos.mpr (hr.trans_le o.hq)))

lemma forced (o : UnitOrbit) {m R a h p w : ℝ}
    (hlim : o.Limit m R) (hR : 0 < R) (hr : R < 1) (hm : R ≤ m)
    (hp : o.γ ≤ p) (hh : h ≤ o.H) (hh' : 0 ≤ h)
    (ha : 0 < a) (hw : 0 ≤ w) (hw' : w ≤ a^p) (t : ℝ) :
    h*w + h*(w*p/a)*(m/R-a) + h*(w*p/a)*(o.z t-m/R)*o.multiplier R ≤ o.y t := by
  let L := h*w+h*(w*p/a)*(m/R-a)
  let D := h*(w*p/a)
  let W := D*(o.z t-m/R)*exp (o.r*R*o.τ)
  have hpp := zero_lt_one.trans_le (o.hg.trans hp)
  have hD : 0 ≤ D := by unfold D;positivity
  have hz : o.z t ≤ m/R := (o.hz t).2.trans ((one_le_div hR).mpr hm)
  have hW : W ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hD (sub_nonpos.mpr hz)) (exp_pos _).le
  unfold multiplier
  rw [← mul_assoc _ (exp _)]
  apply o.response_exp (hr.trans_le o.hq) hW
  intro s hs
  obtain ⟨v,hv,hb⟩ := o.force s
  refine ⟨v,hv,le_trans (mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl)
    (mul_pos o.hr (zero_lt_one.trans_le o.hq)).le) hb⟩
  have h₁ := o.lower_pow hp hh _ (o.hz (s-o.τ))
  have h₂ := mul_le_mul_of_nonneg_left
    (support_power (o.hz (s-o.τ)).1.le ha (o.hg.trans hp) hw' hw) hh'
  have h₃ := o.past_exp hlim hR ((sub_le_self s o.ht).trans hs)
  have he : exp (o.r*R*(t-(s-o.τ))) =
      exp (o.r*R*o.τ)*exp (o.r*R*(t-s)) := by
    rw [← exp_add];congr 1;ring
  rw [he] at h₃
  change L+W*exp _ ≤ _
  have h₄ := mul_le_mul_of_nonneg_left h₃ hD
  unfold L W D at *
  linarith only [h₁,h₂,h₄]

theorem necessary (o : UnitOrbit) {m R a h p w : ℝ}
    (hlim : o.Limit m R) (hR : 0 < R) (hr : R < 1) (hm : R ≤ m)
    (hp : o.γ ≤ p) (hh : h ≤ o.H) (hh' : 0 ≤ h)
    (ha : 0 < a) (hw : 0 ≤ w) (hw' : w ≤ a^p)
    (hb : a ≤ m/R + (1-m/R)*o.multiplier R) :
    o.E+h*w ≤ o.M := by
  have hm' := o.multiplier_pos hr
  have hpp := zero_lt_one.trans_le (o.hg.trans hp)
  have hD : 0 ≤ h*(w*p/a) := by positivity
  apply o.at_peak (k := h*(w*p/a)*o.multiplier R) (by positivity) (by positivity)
  intro t
  apply le_trans _ (o.forced hlim hR hr hm hp hh hh' ha hw hw' t)
  linarith only [mul_le_mul_of_nonneg_left hb hD]

end Bio.glucose_insulin_sdm_global_stability.UnitOrbit
