import Extension.Damping13

/-! Two exact comparisons on the half-line preceding an arbitrary time. -/
open Real Filter Set Topology
namespace Bio.glucose_insulin_sdm_global_stability.UnitOrbit

lemma past_exp (o : UnitOrbit) {m R : ℝ} (h : o.Limit m R) (hR : 0 < R)
    {s t : ℝ} (hs : s ≤ t) :
    m/R+(o.z t-m/R)*exp (o.r*R*(t-s)) ≤ o.z s := by
  let w := fun u => exp (o.r*R*u)*(o.z u - m/R)
  have hp := o.hr
  have hd (u : ℝ) : DifferentiableAt ℝ w u ∧ deriv w u ≤ 0 := by
    have he : HasDerivAt w _ u :=
      (((hasDerivAt_id' u).const_mul (o.r*R)).exp).fun_mul ((o.flow u).sub_const (m/R))
    refine ⟨he.differentiableAt,?_⟩
    rw [he.deriv]
    have h₁ := mul_le_mul_of_nonneg_left (h u) (mul_pos (exp_pos (o.r*R*u)) hp).le
    have h₂ := show exp (o.r*R*u)*o.r*R*(m/R) = exp (o.r*R*u)*o.r*m by field_simp
    linarith only [h₁,h₂]
  have hw := antitone_of_deriv_nonpos (fun u => (hd u).1) (fun u => (hd u).2)
  have hh := hw hs
  unfold w at hh
  have hj := mul_le_mul_of_nonneg_left hh (exp_pos (-(o.r*R*s))).le
  rw [← mul_assoc,← mul_assoc,← exp_add,← exp_add,neg_add_cancel,exp_zero,
    show -(o.r*R*s)+o.r*R*t=o.r*R*(t-s) by ring] at hj
  linarith only [hj]

lemma response_exp (o : UnitOrbit) {L W R t : ℝ} (hr : R < o.q) (hw : W ≤ 0)
    (h : ∀ x ≤ t, ∃ v, HasDerivAt o.y v x ∧
      o.r*o.q*(L+W*exp (o.r*R*(t-x))-o.y x) ≤ v) :
    L+W*(o.q/(o.q-R)) ≤ o.y t := by
  let k := W*(o.q/(o.q-R))
  let f := fun x => L+k*exp (o.r*R*(t-x))
  let g := fun x => exp (o.r*o.q*x)*(o.y x - f x)
  have hq := zero_lt_one.trans_le o.hq
  have hp := mul_pos o.hr hq
  have hk : k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hw (div_pos hq (sub_pos.mpr hr)).le
  have hv : o.q*W = k*(o.q-R) := by
    unfold k
    rw [mul_assoc,div_mul_cancel₀ _ (sub_pos.mpr hr).ne',mul_comm]
  have hder (x : ℝ) (hx : x ≤ t) :
      DifferentiableAt ℝ g x ∧ 0 ≤ deriv g x := by
    obtain ⟨v,hv₀,hl⟩ := h x hx
    have hf : HasDerivAt f _ x :=
      (((((hasDerivAt_id' x).const_sub t).const_mul (o.r*R)).exp).const_mul k).const_add L
    have hg : HasDerivAt g _ x :=
      (((hasDerivAt_id' x).const_mul (o.r*o.q)).exp).fun_mul (hv₀.sub hf)
    refine ⟨hg.differentiableAt,?_⟩
    rw [hg.deriv,show f x = L+k*exp (o.r*R*(t-x)) from rfl]
    apply nonneg_of_mul_nonneg_right _ (exp_pos (-(o.r*o.q*x)))
    rw [mul_add,← mul_assoc,← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul,
      ← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
    have he := congrArg (fun z => o.r*z*exp (o.r*R*(t-x))) hv
    linarith only [hl,he]
  have hm : MonotoneOn g (Iic t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    · exact fun x hx => (hder x hx).1.continuousAt.continuousWithinAt
    · exact fun x hx => (hder x (mem_Iic.mp (interior_subset hx))).1.differentiableWithinAt
    exact fun x hx => (hder x (mem_Iic.mp (interior_subset hx))).2
  have hlim : Tendsto (fun x => exp (o.r*o.q*x)*(-L)) atBot (𝓝 0) := by
    have hl : Tendsto (fun x => o.r*o.q*x) atBot atBot :=
      Tendsto.const_mul_atBot hp tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hl).mul_const (-L)
  have hgt : 0 ≤ g t := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_le_atBot t] with x hx
    refine le_trans ?_ (hm hx (mem_Iic.mpr le_rfl) hx)
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    unfold f
    linarith only [o.hy x,mul_nonpos_of_nonpos_of_nonneg hk (exp_pos (o.r*R*(t-x))).le]
  have ht' : f t ≤ o.y t := sub_nonneg.mp (nonneg_of_mul_nonneg_right hgt (exp_pos _))
  simpa [f,k] using ht'

end Bio.glucose_insulin_sdm_global_stability.UnitOrbit
