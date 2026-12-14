import SDM.FrequencyBounds

/-! Explicit rational bounds on the phase. -/
open Set Real
namespace Bio.glucose_insulin_sdm_global_stability.Grid

noncomputable def above (x : ℝ) := x*(15+4*x^2)/(15+9*x^2)
noncomputable def below (x : ℝ) := x*(105+55*x^2)/(105+90*x^2+9*x^4)

lemma above_deriv (x : ℝ) : HasDerivAt (fun t => above t - Real.arctan t)
    (4*x^6/((x^2+1)*(3*x^2+5)^2)) x := by
  have h := hasDerivAt_id' x
  have hx := h.pow 2
  have he := ((h.mul ((hx.const_mul 4).const_add 15)).div
    ((hx.const_mul 9).const_add 15) (by dsimp; positivity)).sub (Real.hasDerivAt_arctan x)
  convert he using 1 <;> try rfl
  simp only [Nat.cast_ofNat,Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

lemma below_deriv (x : ℝ) : HasDerivAt (fun t => Real.arctan t - below t)
    (64*x^8/((x^2+1)*(3*x^4+30*x^2+35)^2)) x := by
  have h := hasDerivAt_id' x
  have hx := h.pow 2
  have hD := ((hx.const_mul 90).const_add 105).add ((h.pow 4).const_mul 9)
  have he := (Real.hasDerivAt_arctan x).sub
    ((h.mul ((hx.const_mul 55).const_add 105)).div hD (by simp only [Pi.add_apply,Pi.pow_apply]; positivity))
  convert he using 1 <;> try rfl
  simp only [Nat.cast_ofNat,Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

lemma angle_upper {x : ℝ} (h : 0 ≤ x) : Real.arctan x ≤ above x := by
  have hm : Monotone (fun t => above t-Real.arctan t) := by
    apply monotone_of_deriv_nonneg (fun t => (above_deriv t).differentiableAt)
    intro t
    rw [(above_deriv t).deriv]
    positivity
  have hx := hm h
  simp only [arctan_zero,sub_zero,above] at hx ⊢
  linarith

lemma angle_lower {x : ℝ} (h : 0 ≤ x) : below x ≤ Real.arctan x := by
  have hm : Monotone (fun t => Real.arctan t-below t) := by
    apply monotone_of_deriv_nonneg (fun t => (below_deriv t).differentiableAt)
    intro t
    rw [(below_deriv t).deriv]
    positivity
  have hx := hm h
  simp only [arctan_zero,below] at hx ⊢
  linarith

lemma Box.phase_bounds {m : Model} {s : Scale m} {a b l u k K : ℝ}
    (h : Box s a b l u k K) (ha : 0 < a) (hl : 0 < l) :
    3.141592/2 + below b⁻¹ - above u ≤ s.phase ∧
    s.phase ≤ 3.141593/2 + above a⁻¹ - below l := by
  have hmin := Real.arctan_mono (one_div_le_one_div_of_le s.hw h.wu)
  have hmax := Real.arctan_mono (one_div_le_one_div_of_le ha h.wl)
  simp only [one_div,Real.arctan_inv_of_pos s.hw] at hmin hmax
  unfold Scale.phase
  constructor
  · linarith only [hmin,angle_lower (inv_pos.mpr (s.hw.trans_le h.wu)).le,
      (Real.arctan_mono h.Wu).trans (angle_upper (hl.le.trans (h.Wl.trans h.Wu))),Real.pi_gt_d6]
  linarith only [hmax,angle_upper (inv_pos.mpr ha).le,
    (angle_lower hl.le).trans (Real.arctan_mono h.Wl),Real.pi_lt_d6]

lemma phase7 : 193346/100000 ≤ critical7.phase ∧ critical7.phase ≤ 1934/1000 := by
  obtain ⟨h,h'⟩ := box7.phase_bounds (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num [below,above]) h,h'.trans (by norm_num [above,below])⟩

lemma phase27 : 186189/100000 ≤ critical27.phase ∧ critical27.phase ≤ 186194/100000 := by
  obtain ⟨h,h'⟩ := box27.phase_bounds (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num [below,above]) h,h'.trans (by norm_num [above,below])⟩

lemma scaled_delay {m : Model} (s : Scale m) (x : ℝ) :
    s.A * (x*s.firstDelay) = x*s.phase/s.w := by
  unfold Scale.firstDelay Scale.speed
  field_simp [s.posA.ne',s.hw.ne']

lemma scaled_phase {m : Model} (s : Scale m) {τ x : ℝ} (h : τ ≤ x*s.firstDelay) :
    s.speed * τ ≤ x*s.phase := by
  apply (mul_le_mul_of_nonneg_left h s.posSpeed.le).trans_eq
  rw [mul_left_comm,Scale.firstDelay,mul_div_cancel₀ _ s.posSpeed.ne']

lemma curveRange7 : critical7.RangeData critical7.firstDelay (59/100) (161/100) := by
  apply range7
  have hh := scaled_delay critical7 1
  rw [one_mul,one_mul] at hh
  rw [hh,div_le_iff₀ critical7.hw]
  linarith only [phase7.2,box7.wl]

lemma curveRange27 : critical27.RangeData critical27.firstDelay (63/100) (1337/1000) := by
  apply range27
  have hh := scaled_delay critical27 1
  rw [one_mul,one_mul] at hh
  rw [hh,div_le_iff₀ critical27.hw]
  linarith only [phase27.2,box27.wl]

lemma midRange27 : critical27.RangeData (90/100*critical27.firstDelay) (78/100)
    (120384/100000) := by
  apply middle27
  rw [scaled_delay,div_le_iff₀ critical27.hw]
  linarith only [phase27.2,box27.wl]

lemma smallRange27 : critical27.RangeData (82/100*critical27.firstDelay) (966/1000)
    (1034/1000) := by
  apply short27
  rw [scaled_delay,div_le_iff₀ critical27.hw]
  linarith only [phase27.2,box27.wl]

end Bio.glucose_insulin_sdm_global_stability.Grid
