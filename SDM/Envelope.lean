import SDM.Criteria

/-!
A continuous-time justification of the finite envelope recursions. We use
a sign e with e = 1 for an upper exclusion and e = -1 for a lower one.
The same minimum argument then handles both directions.
-/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Envelope

/-- A bounded curve on the line cannot have uniformly negative velocity
above a given threshold and nevertheless exceed the threshold. -/
lemma global_barrier {f : ℝ → ℝ} {b B d : ℝ} (hd : 0 < d) (hf : Continuous f)
    (hb : ∀ t, f t ≤ B)
    (h : ∀ t, b < f t → ∃ z, HasDerivAt f z t ∧ z ≤ -d) (t : ℝ) : f t ≤ b := by
  by_contra! he
  have hp (s : ℝ) (hs : s ≤ t) : b < f s := by
    by_contra! hz
    have hc : Continuous (fun r => f (s+r)) := hf.comp (continuous_const.add continuous_id)
    have hu : f (s + (t-s)) ≤ b := by
      apply OrbitLimit.barrier (f := fun r => f (s+r)) (sub_nonneg.mpr hs)
        hc.continuousOn (by simpa using hz)
      intro x _ hx
      obtain ⟨z,hz',hzd⟩ := h (s+x) hx
      exact ⟨z,Model.shift_deriv hz',by linarith⟩
    rw [add_sub_cancel] at hu
    exact he.not_ge hu
  let s := t - (B-b+1)/d
  have hst : s < t := sub_lt_self _ (div_pos (by linarith [hb t]) hd)
  have h' (x : ℝ) (hx : x ∈ Ioo s t) : DifferentiableWithinAt ℝ f (Ioo s t) x := by
    obtain ⟨_,hz,_⟩ := h x (hp x hx.2.le)
    exact hz.differentiableAt.differentiableWithinAt
  obtain ⟨x,hx,hs⟩ := exists_deriv_eq_slope f hst hf.continuousOn h'
  obtain ⟨z,hz,hzd⟩ := h x (hp x hx.2.le)
  rw [hz.deriv] at hs
  have hh := (div_le_iff₀ (sub_pos.mpr hst)).mp (hs.symm.trans_le hzd)
  have hE : (t-s)*d = B-b+1 := by
    dsimp [s]
    rw [sub_sub_cancel,div_mul_cancel₀ _ hd.ne']
  linarith only [hh,hE,he,hb s]

/-- The exponential tail recurrence for the insulin filter in reversed time. -/
lemma filter_step {y z : ℝ → ℝ} {q h p b : ℝ} (hq : 0 < q) (hh : 0 < h)
    (hy : ∀ t, HasDerivAt y (q*(y t-z t)) t)
    (hp : ∀ t ∈ Icc 0 h, p ≤ z t) (hb : b ≤ y h) :
    (1-Real.exp (-q*h))*p + Real.exp (-q*h)*b ≤ y 0 := by
  let f := fun t => Real.exp (-q*t)*(y t-p)
  have hf (t : ℝ) : HasDerivAt f
      (Real.exp (-q*t)*q*(p-z t)) t := by
    convert (((hasDerivAt_id' t).const_mul (-q)).exp.mul ((hy t).sub_const p)) using 1 <;>
      try rfl
    ring
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f _ hh
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => hf t)
  have hx := mul_nonpos_of_nonneg_of_nonpos (mul_pos (Real.exp_pos (-q*c)) hq).le
    (sub_nonpos.mpr (hp c (Ioo_subset_Icc_self hc)))
  rw [he,sub_zero,div_nonpos_iff] at hx
  have hle : f h - f 0 ≤ 0 := by rcases hx with h'|h' <;> linarith
  dsimp [f] at hle
  rw [mul_zero,Real.exp_zero,one_mul] at hle
  linarith only [hle,mul_le_mul_of_nonneg_left hb (Real.exp_pos (-q*h)).le]

/-- If a new running minimum lies below the old certified lower bound,
the mean value theorem controls the drop using the minimum over this
whole cell. No interpolation of a solution is assumed. -/
lemma one_cell {x : ℝ → ℝ} {s h a A e old : ℝ}
    (hh : 0 < h) (hA : 0 < A) (hd : 0 < 1-h*A)
    (hc : Continuous x) (ha : ∀ r, a ≤ x r) (ho : old ≤ x s)
    (hv : ∀ r ∈ Icc s (s+h), ∃ v, HasDerivAt x v r ∧ A*x r-e ≤ v)
    {r : ℝ} (hr : r ∈ Icc s (s+h)) :
    min old (max a ((old-h*e)/(1-h*A))) ≤ x r := by
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show s ≤ s+h by linarith)) hc.continuousOn
  apply le_trans _ (hmin hr)
  by_cases hm : old ≤ x u
  · exact (min_le_left _ _).trans hm
  have hsu : s < u := lt_of_le_of_ne hu.1 (by rintro rfl;exact hm ho)
  have h' (t : ℝ) (ht : t ∈ Ioo s u) : DifferentiableWithinAt ℝ x (Ioo s u) t := by
    obtain ⟨_,h1,_⟩ := hv t ⟨ht.1.le,ht.2.le.trans hu.2⟩
    exact h1.differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,hs⟩ := exists_deriv_eq_slope x hsu hc.continuousOn h'
  have ht' : t ∈ Icc s (s+h) := ⟨ht.1.le,ht.2.le.trans hu.2⟩
  obtain ⟨v,hv',hb⟩ := hv t ht'
  rw [hv'.deriv] at hs
  have h₁ : A*x u-e ≤ (x u-x s)/(u-s) := by
    linarith only [hs,hb,mul_le_mul_of_nonneg_left (hmin ht') hA.le]
  have hn := h₁.trans_lt (div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hsu))
  apply le_trans (min_le_right _ _)
  apply max_le (ha u)
  rw [div_le_iff₀ hd]
  have h₂ := (le_div_iff₀ (sub_pos.mpr hsu)).mp h₁
  have h₃ := mul_le_mul_of_nonpos_left (show u-s ≤ h by linarith [hu.2]) hn.le
  linarith only [ho,h₂,h₃]

/-- Finite data and inequalities to exclude one extremum. Only array
entries in the stated ranges are used. Rounding may weaken each bound. -/
structure Pass (P : ℝ → ℝ) (q T e a b : ℝ) where
  n : ℕ
  rounds : ℕ
  h : ℝ
  L : ℕ → ℕ → ℝ
  Y : ℕ → ℕ → ℝ
  step_pos : 0 < h
  delay : T ≤ n*h
  init : ∀ j, 0 < j → j ≤ 3*n → L 0 j ≤ a
  start : ∀ i, i ≤ rounds → L i 0 ≤ b
  tail : ∀ i j, i ≤ rounds → 2*n ≤ j → j ≤ 3*n → Y i j ≤ e * P (e*a)
  filter : ∀ i j, i ≤ rounds → j < 2*n →
    Y i j ≤ (1-Real.exp (-q*h)) * (e * P (e*L i (j+n+1))) + Real.exp (-q*h) * Y i (j+1)
  pos : ∀ i j, i < rounds → 0 < j → j ≤ 3*n → 0 < 1+e*Y i j
  den : ∀ i j, i < rounds → 0 < j → j ≤ 3*n → 0 < 1-h*(1+e*Y i j)
  refineCell : ∀ i j, i < rounds → j+1 ≤ 3*n →
    L (i+1) (j+1) ≤ min (L (i+1) j) (max a
      ((L (i+1) j-h*e)/(1-h*(1+e*Y i (j+1)))))
  last_pos : 0 < 1+e*Y rounds 0
  exclude : e < (1+e*Y rounds 0)*b

end Bio.glucose_insulin_sdm_global_stability.Envelope
