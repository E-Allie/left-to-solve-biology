import SDM.Response

/-! Directed integer evaluation of each exponential averaging step. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid

noncomputable def Data.step (d : Data) : ℝ := 1/(d.ticks:ℝ)

structure Valid (d : Data) {m : Model} (s : Scale m) : Prop extends Profile d s where
  tick : 10 < d.ticks
  tail_max : d.μhi ≤ unit
  tail_low : val d.μlo ≤ Real.exp (-(m.c/s.A)*d.step)
  tail_high : Real.exp (-(m.c/s.A)*d.step) ≤ val d.μhi

lemma val_min (x y : ℕ) : val (min x y) = min (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,min_eq_left (val_le.mpr h)]
  rw [min_eq_right h,min_eq_right (val_le.mpr h)]

lemma val_max (x y : ℕ) : val (max x y) = max (val x) (val y) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (val_le.mpr h)]
  rw [max_eq_left h,max_eq_left (val_le.mpr h)]

lemma val_clip (v : ℕ) : val (clip v) = min 10 (max (val 1) (val v)) := by
  rw [clip,val_min,val_max]
  have h : val (unit*10) = 10 := by norm_num [val,unit]
  rw [h]

lemma clip_bounds (v : ℕ) : val 1 ≤ val (clip v) ∧ val (clip v) ≤ 10 := by
  rw [val_clip]
  exact ⟨le_min (by norm_num [val,unit]) (le_max_left _ _),min_le_left _ _⟩

lemma clip_down (v : ℕ) {x : ℝ} (hx : val 1 ≤ x) (hv : val v ≤ x) :
    val (clip v) ≤ x := by
  rw [val_clip]
  exact (min_le_right _ _).trans (max_le hx hv)

lemma clip_up (v : ℕ) {x : ℝ} (hx : x ≤ 10) (hv : x ≤ val v) :
    x ≤ val (clip v) := by
  rw [val_clip]
  exact le_min hx (hv.trans (le_max_right _ _))

lemma weighted_sum (a b z y : ℕ) (ha : a ≤ unit) :
    (↑((unit-a)*z+b*y:ℕ):ℝ)/(unit:ℝ)/(unit:ℝ) =
    (1-val a)*val z+val b*val y := by
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_mul]
  unfold val
  field_simp [unit_pos.ne']

lemma Valid.tick_pos {d : Data} {m : Model} {s : Scale m} (h : Valid d s) :
    0 < d.step := one_div_pos.mpr (Nat.cast_pos.mpr (by have := h.tick; omega))

lemma Valid.mu_bounds {d : Data} {m : Model} {s : Scale m} (h : Valid d s) :
    0 ≤ Real.exp (-(m.c/s.A)*d.step) ∧ Real.exp (-(m.c/s.A)*d.step) ≤ 1 := by
  refine ⟨(Real.exp_pos _).le,h.tail_high.trans ?_⟩
  rw [val,div_le_iff₀ unit_pos,one_mul,Nat.cast_le]
  exact h.tail_max

lemma mix_down (d : Data) (z y : ℕ) (u t : ℝ)
    (hu : 0 ≤ u) (h₁ : 0 ≤ 1-u)
    (hl : val d.μlo ≤ u) (hr : u ≤ val d.μhi) (hmax : d.μhi ≤ unit)
    (ht : val 1 ≤ t) (hz : val z ≤ t) (hy : val 1 ≤ val y) :
    val (d.mix true z y) ≤ (1-u)*t+u*val y := by
  have hlo : val 1 ≤ (1-u)*t+u*val y := by
    linarith only [mul_le_mul_of_nonneg_left ht h₁, mul_le_mul_of_nonneg_left hy hu]
  let a := (unit-d.μhi)*z+d.μlo*y
  have hc : val (a/unit) ≤ (1-val d.μhi)*val z+val d.μlo*val y := by
    rw [← weighted_sum _ _ _ _ hmax]
    exact div_le_div_of_nonneg_right (cast_div_lower a unit (by decide)) unit_pos.le
  have h₀ := mul_le_mul (sub_le_sub (le_refl (1:ℝ)) hr) hz (val_nn z) h₁
  exact clip_down (a/unit) hlo (hc.trans
    (add_le_add h₀ (mul_le_mul_of_nonneg_right hl (val_nn y))))

lemma mix_up (d : Data) (z y : ℕ) (u t : ℝ)
    (hu : 0 ≤ u) (h₁ : 0 ≤ 1-u)
    (hl : val d.μlo ≤ u) (hr : u ≤ val d.μhi) (hmax : d.μhi ≤ unit)
    (ht₀ : 0 ≤ t) (ht : t ≤ 10) (hz : t ≤ val z) (hy : val y ≤ 10) :
    (1-u)*t+u*val y ≤ val (d.mix false z y) := by
  have hhi : (1-u)*t+u*val y ≤ 10 := by
    linarith only [mul_le_mul_of_nonneg_left ht h₁,mul_le_mul_of_nonneg_left hy hu]
  let a := (unit-d.μlo)*z+d.μhi*y
  have ha : d.μlo ≤ unit := (val_le.mp (hl.trans hr)).trans hmax
  have hc : (1-val d.μlo)*val z+val d.μhi*val y ≤ val ((unit+a-1)/unit) := by
    rw [← weighted_sum _ _ _ _ ha]
    exact div_le_div_of_nonneg_right (cast_div_upper a unit (by decide)) unit_pos.le
  have h₂ : 0 ≤ 1-val d.μlo := h₁.trans (sub_le_sub le_rfl hl)
  have h₀ := mul_le_mul (sub_le_sub (le_refl (1:ℝ)) hl) hz ht₀ h₂
  exact clip_up ((unit+a-1)/unit) hhi ((add_le_add h₀
    (mul_le_mul_of_nonneg_right hr (val_nn y))).trans hc)

lemma Valid.mix_lower {d : Data} {m : Model} {s : Scale m} (h : Valid d s)
    (x y : ℕ) (hy : val 1 ≤ val y) :
    val (d.mix true (d.F true x) y) ≤
    (1-Real.exp (-(m.c/s.A)*d.step)) * (1+s.P (val x)) +
       Real.exp (-(m.c/s.A)*d.step)*val y :=
  mix_down d _ y _ _ h.mu_bounds.1 (sub_nonneg.mpr h.mu_bounds.2) h.tail_low h.tail_high
    h.tail_max (h.toProfile.bounded (val_nn x)).1 (h.toProfile.lower_F x) hy

lemma Valid.mix_upper {d : Data} {m : Model} {s : Scale m} (h : Valid d s)
    (x y : ℕ) (hy : val y ≤ 10) :
    (1-Real.exp (-(m.c/s.A)*d.step)) * (1+s.P (val x)) +
       Real.exp (-(m.c/s.A)*d.step)*val y ≤ val (d.mix false (d.F false x) y) :=
  mix_up d _ y _ _ h.mu_bounds.1 (sub_nonneg.mpr h.mu_bounds.2) h.tail_low h.tail_high
    h.tail_max ((val_nn 1).trans (h.toProfile.bounded (val_nn x)).1)
      (h.toProfile.bounded (val_nn x)).2 (h.toProfile.upper_F x) hy

lemma Data.weight_bounds (d : Data) (lo : Bool) (a : ℕ) (x : ℕ → ℕ) (j : ℕ) :
    val 1 ≤ val (d.weight lo a x j) ∧ val (d.weight lo a x j) ≤ 10 := by
  unfold weight
  cases 2*d.n-j with
  | zero => rw [aux]; exact clip_bounds _
  | succ k => rw [aux]; unfold mix; exact clip_bounds _

lemma Data.tail_eq (d : Data) (lo : Bool) (a : ℕ) (x : ℕ → ℕ) {j : ℕ}
    (hj : 2*d.n ≤ j) : d.weight lo a x j = clip (d.F lo a) := by
  rw [weight,Nat.sub_eq_zero_of_le hj,aux]

lemma Data.weight_eq (d : Data) (lo : Bool) (a : ℕ) (x : ℕ → ℕ) {j : ℕ}
    (hj : j < 2*d.n) :
    d.weight lo a x j = d.mix lo (d.F lo (x (j+d.n+1))) (d.weight lo a x (j+1)) := by
  unfold weight
  rw [show 2*d.n-j=2*d.n-(j+1)+1 by omega,aux]
  rw [show 3*d.n-(2*d.n-(j+1))=j+d.n+1 by omega]

end Bio.glucose_insulin_sdm_global_stability.Grid
