import SDM.Cell

/-! A successful integer test constructs the real-valued certificate. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid
open Envelope

lemma Data.start (d : Data) (lo : Bool) (b z k : ℕ) : d.row lo b z k 0 = z := by
  cases k <;> rfl

lemma Data.successor (d : Data) (lo : Bool) (b z i j : ℕ) :
    d.row lo b z (i+1) (j+1) =
      d.advance lo b (d.row lo b z (i+1) j) (d.weight lo b (d.row lo b z i) (j+1)) := by
  rw [row,next]

lemma Data.wpos (d : Data) (lo : Bool) (a : ℕ) (x : ℕ → ℕ) (j : ℕ) :
    0 < val (d.weight lo a x j) :=
  (val_pos Nat.one_pos).trans_le (d.weight_bounds lo a x j).1

lemma acceptance_high {d : Data} {b z k : ℕ} (h : d.accept true b z k = true) :
    1 < val (d.last true b z k) * val z := by
  have hh : unit*unit < d.last true b z k * z := of_decide_eq_true h
  unfold val
  rw [div_mul_div_comm,lt_div_iff₀ (mul_pos unit_pos unit_pos),one_mul]
  exact_mod_cast hh

lemma acceptance_low {d : Data} {b z k : ℕ} (h : d.accept false b z k = true) :
    val (d.last false b z k) * val z < 1 := by
  have hh : d.last false b z k * z < unit*unit := of_decide_eq_true h
  unfold val
  rw [div_mul_div_comm,div_lt_iff₀ (mul_pos unit_pos unit_pos),one_mul]
  exact_mod_cast hh

noncomputable def Valid.high_pass {d : Data} {m : Model} {s : Scale m}
    (hd : Valid d s) {b z k : ℕ} (h : d.accept true b z k = true) :
    Pass s.P (m.c/s.A) (d.n*d.step) 1 (val b) (val z) where
  n := d.n
  rounds := k
  h := d.step
  L i j := val (d.row true b z i j)
  Y i j := val (d.weight true b (d.row true b z i) j) - 1
  step_pos := hd.tick_pos
  delay := le_rfl
  init j hj _ := by simp only [Data.row,if_neg hj.ne',le_refl]
  start i _ := by rw [Data.start]
  tail i j _ hj _ := by
    rw [Data.tail_eq _ _ _ _ hj,one_mul,one_mul,sub_le_iff_le_add,add_comm]
    exact clip_down _ (hd.toProfile.bounded (val_nn b)).1 (hd.toProfile.lower_F b)
  filter i j _ hj := by
    let x := d.row true b z i
    have hy := (d.weight_bounds true b x (j+1)).1
    have h' := hd.mix_lower (x (j+d.n+1)) _ hy
    rw [Data.weight_eq _ _ _ _ hj,one_mul,one_mul]
    dsimp only [x] at h'
    linarith only [h']
  pos i j _ _ _ := by
    rw [one_mul,add_sub_cancel]
    exact d.wpos _ _ _ _
  den i j _ _ _ := by
    rw [one_mul,add_sub_cancel]
    exact (Data.den_pos hd.tick (d.weight_bounds _ _ _ _).2).2
  refineCell i j _ _ := by
    rw [Data.successor,mul_one,one_mul,add_sub_cancel]
    exact Data.cell_down hd.tick (d.weight_bounds _ _ _ _).2 _ _
  last_pos := by
    rw [one_mul,add_sub_cancel]
    exact d.wpos _ _ _ _
  exclude := by
    rw [one_mul,add_sub_cancel]
    exact acceptance_high h

lemma neg_cell {a b x h y z : ℝ} (he : max x (min b ((x-h)/(1-h*y))) ≤ a)
    (hz : z = 1-y) :
    -a ≤ min (-x) (max (-b) ((-x-h*(-1))/(1-h*(1+(-1)*z)))) := by
  rw [hz,neg_one_mul,← sub_eq_add_neg,sub_sub_cancel,mul_neg_one,sub_neg_eq_add,
    show -x+h = -(x-h) by ring,neg_div]
  simp only [le_min_iff, le_max_iff, neg_le_neg_iff]
  simpa only [max_le_iff,min_le_iff] using he

noncomputable def Valid.low_pass {d : Data} {m : Model} {s : Scale m}
    (hd : Valid d s) {b z k : ℕ} (h : d.accept false b z k = true) :
    Pass s.P (m.c/s.A) (d.n*d.step) (-1) (-val b) (-val z) where
  n := d.n
  rounds := k
  h := d.step
  L i j := -val (d.row false b z i j)
  Y i j := 1 - val (d.weight false b (d.row false b z i) j)
  step_pos := hd.tick_pos
  delay := le_rfl
  init j hj _ := by simp only [Data.row,if_neg hj.ne',le_refl]
  start i _ := by rw [Data.start]
  tail i j _ hj _ := by
    have h' := clip_up _ (hd.toProfile.bounded (val_nn b)).2 (hd.toProfile.upper_F b)
    rw [Data.tail_eq _ _ _ _ hj,neg_one_mul,neg_one_mul,neg_neg]
    linarith only [h']
  filter i j _ hj := by
    let x := d.row false b z i
    have hy := (d.weight_bounds false b x (j+1)).2
    have h' := hd.mix_upper (x (j+d.n+1)) _ hy
    rw [Data.weight_eq _ _ _ _ hj,neg_one_mul,neg_one_mul,neg_neg]
    dsimp only [x] at h'
    linarith only [h']
  pos i j _ _ _ := by
    rw [neg_one_mul,← sub_eq_add_neg,sub_sub_cancel]
    exact d.wpos _ _ _ _
  den i j _ _ _ := by
    rw [neg_one_mul,← sub_eq_add_neg,sub_sub_cancel]
    exact (Data.den_pos hd.tick (d.weight_bounds _ _ _ _).2).2
  refineCell i j _ _ := by
    rw [Data.successor]
    exact neg_cell (Data.cell_up hd.tick (d.weight_bounds _ _ _ _).2 _ _) rfl
  last_pos := by
    rw [neg_one_mul,← sub_eq_add_neg,sub_sub_cancel]
    exact d.wpos _ _ _ _
  exclude := by
    rw [neg_one_mul,← sub_eq_add_neg,sub_sub_cancel,mul_neg,neg_lt_neg_iff]
    exact acceptance_low h

end Bio.glucose_insulin_sdm_global_stability.Grid
