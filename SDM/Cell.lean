import SDM.FilterBounds

/-! Integer inequalities for the implicit bound at the end of one cell. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid

lemma Data.den_pos {d : Data} (h : 10 < d.ticks) {a : ℕ} (ha : val a ≤ 10) :
    a < d.ticks*unit ∧ 0 < 1-d.step*val a := by
  have ht : (10:ℝ) < d.ticks := by exact_mod_cast h
  have hc := ha.trans_lt ht
  have h1 : 0 < (d.ticks:ℝ) := by linarith
  constructor
  · have h' : (a:ℝ) < d.ticks*(unit:ℝ) := (div_lt_iff₀ unit_pos).mp hc
    exact_mod_cast h'
  unfold step
  rw [sub_pos,one_div,inv_mul_lt_iff₀ h1,mul_one]
  exact hc

lemma Data.bound_real {d : Data} (h : 10 < d.ticks) {a : ℕ} (ha : val a ≤ 10) (x : ℕ) :
    (val x - d.step)/(1-d.step*val a) =
      (((d.ticks:ℝ)*x-unit)/(↑(d.ticks*unit-a:ℕ):ℝ)) := by
  have hu := unit_pos
  have ht : (10:ℝ) < d.ticks := by exact_mod_cast h
  have ht' : 0 < (d.ticks:ℝ) := by linarith
  have hl := Data.den_pos (d := d) h ha
  rw [Nat.cast_sub hl.1.le,Nat.cast_mul]
  unfold val step
  field_simp

lemma Data.raw_down {d : Data} (h : 10 < d.ticks) {a : ℕ} (ha : val a ≤ 10) (x : ℕ)
    (hx : unit ≤ d.ticks*x) :
    val (divide true ((d.ticks*x-unit)*unit) (d.ticks*unit-a)) ≤
      (val x-d.step)/(1-d.step*val a) := by
  have hl := Data.den_pos (d := d) h ha
  have H := div_lower (d.ticks*x-unit) _ (Nat.sub_pos_of_lt hl.1)
  rw [mul_comm unit,Nat.cast_sub hx,Nat.cast_mul] at H
  rw [Data.bound_real h ha]
  exact H

lemma Data.raw_up {d : Data} (h : 10 < d.ticks) {a : ℕ} (ha : val a ≤ 10) (x : ℕ) :
    (val x-d.step)/(1-d.step*val a) ≤
      val (divide false ((d.ticks*x-unit)*unit) (d.ticks*unit-a)) := by
  have hl := Data.den_pos (d := d) h ha
  have H := div_upper (d.ticks*x-unit) _ (Nat.sub_pos_of_lt hl.1)
  rw [mul_comm unit] at H
  rw [Data.bound_real h ha]
  apply le_trans _ H
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rcases le_total unit (d.ticks*x) with hx|hx
  · rw [Nat.cast_sub hx,Nat.cast_mul]
  exact le_trans (sub_nonpos.mpr (by exact_mod_cast hx)) (Nat.cast_nonneg _)

lemma Data.cell_down {d : Data} (h : 10 < d.ticks) {a : ℕ} (ha : val a ≤ 10) (b x : ℕ) :
    val (d.advance true b x a) ≤
      min (val x) (max (val b) ((val x-d.step)/(1-d.step*val a))) := by
  simp only [advance,ite_true,val_min,val_max]
  apply min_le_min le_rfl
  rcases le_total unit (d.ticks*x) with hx|hx
  · exact max_le_max le_rfl (Data.raw_down h ha x hx)
  rw [Nat.sub_eq_zero_of_le hx,zero_mul]
  have hz : val (divide true 0 (d.ticks*unit-a)) = 0 := by simp [val,divide]
  rw [hz,max_eq_left (val_nn b)]
  exact le_max_left _ _

lemma Data.cell_up {d : Data} (h : 10 < d.ticks) {a : ℕ} (ha : val a ≤ 10) (b x : ℕ) :
    max (val x) (min (val b) ((val x-d.step)/(1-d.step*val a))) ≤
      val (d.advance false b x a) := by
  simp only [advance,Bool.false_eq_true,ite_false,val_max,val_min]
  exact max_le_max le_rfl (min_le_min le_rfl (Data.raw_up h ha x))

end Bio.glucose_insulin_sdm_global_stability.Grid
