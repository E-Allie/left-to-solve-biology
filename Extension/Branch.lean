import Extension.Phase

/-!
An explicit continuous branch of the magnitude equation. The square
root is zero after the positive-frequency branch ends.
-/
open Set Real
namespace Bio.glucose_insulin_sdm_global_stability.Scale

noncomputable def root2 (U V D : ℝ) :=
  Real.sqrt ((Real.sqrt ((U-V)^2+4*D^2)-U-V)/2)

lemma root2_eval {U V D b : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (hb : 0 ≤ b)
    (h : (U+b^2)*(V+b^2) = D^2) : root2 U V D = b := by
  have he : Real.sqrt ((U-V)^2+4*D^2) = U+V+2*b^2 := by
    rw [← h,show (U-V)^2+4*((U+b^2)*(V+b^2)) = (U+V+2*b^2)^2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [root2,he,show (U+V+2*b^2-U-V)/2 = b^2 by ring,Real.sqrt_sq hb]

lemma root2_eq {U V D : ℝ} (h : 0 < root2 U V D) :
    (U+(root2 U V D)^2)*(V+(root2 U V D)^2) = D^2 := by
  have hp : 0 < (Real.sqrt ((U-V)^2+4*D^2)-U-V)/2 := Real.sqrt_pos.mp h
  rw [root2,Real.sq_sqrt hp.le]
  have he := Real.sq_sqrt (show 0 ≤ (U-V)^2+4*D^2 by positivity)
  linear_combination he/4

lemma root2_end {U V D : ℝ} (hu : 0 ≤ U) (hv : 0 ≤ V) (h : D^2 ≤ U*V) :
    root2 U V D = 0 := by
  have hs : Real.sqrt ((U-V)^2+4*D^2) ≤ U+V := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [h]⟩
  exact Real.sqrt_eq_zero_of_nonpos (by linarith only [hs])

noncomputable def branch {m : Model} (s : Scale m) (τ a : ℝ) :=
  root2 ((a+s.A)^2) ((a+m.c)^2) (s.strength * exp (-a*τ))

lemma at_zero {m : Model} (s : Scale m) (hs : s.Balanced) :
    s.length 0 s.speed = s.strength := by
  have hr : s.characteristic s.firstDelay (point 0 s.speed) = 0 := by
    simpa [point] using (s.first_physical hs).2.2.1
  simpa using (s.polar_constraints s.first_pos.le le_rfl s.posSpeed.le hr).1

lemma branch_zero {m : Model} (s : Scale m) (hs : s.Balanced) (τ : ℝ) :
    s.branch τ 0 = s.speed := by
  apply root2_eval (sq_nonneg _) (sq_nonneg _) s.posSpeed.le
  rw [← s.len_sq,s.at_zero hs]
  simp

lemma angle_zero {m : Model} (s : Scale m) : s.turn s.firstDelay 0 s.speed = π := by
  rw [turn,zero_add,zero_add,firstDelay,mul_div_cancel₀ _ s.posSpeed.ne',
    show s.speed/s.A = s.w from mul_div_cancel_right₀ _ s.posA.ne']
  unfold phase W
  ring

lemma fall {m : Model} (s : Scale m) {τ a : ℝ} (ht : 0 ≤ τ) (ha : 0 ≤ a) :
    s.strength * exp (-a*τ) ≤ s.strength :=
  mul_le_of_le_one_right s.strength_pos.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht))

lemma branch_end {m : Model} (s : Scale m) {τ : ℝ} (ht : 0 ≤ τ) :
    s.branch τ (s.strength+1) = 0 := by
  let a := s.strength+1
  have hx := s.strength_pos
  have ha : 0 < a := by unfold a;positivity
  have hc := m.hc
  have hp := s.posA
  have h1 : s.strength ≤ (a+s.A)*(a+m.c) := by
    apply le_trans (b := a*1) (by unfold a;linarith)
    exact mul_le_mul (le_add_of_nonneg_right hp.le)
      (by unfold a;linarith) zero_le_one (by positivity)
  apply root2_end (sq_nonneg _) (sq_nonneg _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((s.fall ht ha.le).trans h1) _

lemma branch_cont {m : Model} (s : Scale m) (τ : ℝ) : Continuous (s.branch τ) := by
  unfold branch root2
  fun_prop

lemma turn_cont {m : Model} (s : Scale m) (τ : ℝ) :
    ContinuousOn (fun a => s.turn τ a (s.branch τ a)) (Icc 0 (s.strength+1)) := by
  have hb := (s.branch_cont τ).continuousOn (s := Icc 0 (s.strength+1))
  have hA := hb.div (continuous_id.add continuous_const).continuousOn
    (fun a ha => (add_pos_of_nonneg_of_pos ha.1 s.posA).ne')
  have hc := hb.div (continuous_id.add continuous_const).continuousOn
    (fun a ha => (add_pos_of_nonneg_of_pos ha.1 m.hc).ne')
  exact ((Real.continuous_arctan.comp_continuousOn hA).add
    (Real.continuous_arctan.comp_continuousOn hc)).add (hb.mul continuousOn_const)

theorem positive_root {m : Model} (s : Scale m) (hs : s.Balanced) {τ : ℝ}
    (ht : s.firstDelay < τ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ s.characteristic τ (point a b) = 0 := by
  have hp := s.strength_pos
  have ht' := (s.first_pos.trans ht).le
  have h0 : π < s.turn τ 0 (s.branch τ 0) := by
    rw [s.branch_zero hs,← s.angle_zero,turn,turn]
    exact add_lt_add_right (mul_lt_mul_of_pos_left ht s.posSpeed) _
  have h1 : s.turn τ (s.strength+1) (s.branch τ (s.strength+1)) ≤ π := by
    rw [s.branch_end ht']
    simpa [turn] using Real.pi_pos.le
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ s.strength+1 by positivity)
    (s.turn_cont τ) (show π ∈ Icc _ _ from ⟨h1,h0.le⟩)
  change s.turn τ a (s.branch τ a) = π at he
  have ha' : 0 < a := lt_of_le_of_ne ha.1 (by rintro rfl; exact h0.ne he.symm)
  have hb : 0 < s.branch τ a := by
    have hn : 0 ≤ s.branch τ a := Real.sqrt_nonneg _
    apply lt_of_le_of_ne hn
    intro h
    rw [← h] at he
    simp [turn] at he
    exact Real.pi_pos.ne he
  refine ⟨a,s.branch τ a,ha',hb,s.at_pi τ ha.1 ?_ he⟩
  rw [← pow_left_inj₀ (s.len_pos ha.1 _).le (by positivity) (show 2 ≠ (0:ℕ) by decide),s.len_sq]
  exact root2_eq hb

end Bio.glucose_insulin_sdm_global_stability.Scale
