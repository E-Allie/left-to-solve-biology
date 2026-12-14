import Full.Calibrate

/-! Verify every entry, including the indices in the two constrained rows. -/
namespace Bio.glucose_insulin_sdm_global_stability.Tight
open Spectral Freq

def Seed.row₀ (t : Seed) (r : Raw) : Fin 17 → Fixed :=
  let a := entry r
  ![Fixed.ct 0,Fixed.ct 0,Fixed.ct 0,Fixed.ct 0,(a 1 3).minus,(a 1 4).minus,
    (a 1 4).minus.plus ((t.C₁ r).div (Fixed.ct 2)),t.C₀ r,a 0 8,
    (t.P r).minus.sub (a 1 11),a 0 10,a 0 11,((a 0 14).sub (a 1 13)).div (Fixed.ct 3),
    a 0 13,a 0 14,(a 1 16).minus.div (Fixed.ct 3),a 0 16]

def Seed.row₁ (t : Seed) (r : Raw) : Fin 17 → Fixed :=
  let a := entry r
  ![Fixed.ct 0,Fixed.ct 0,Fixed.ct 0,a 1 3,a 1 4,Fixed.ct 0,(t.C₀ r).minus.div (Fixed.ct 2),
    t.C₁ r,(a 0 10).sub (t.ZI r),(t.Q r).plus (a 0 11),a 1 10,a 1 11,
    ((a 1 14).plus (a 0 13)).div (Fixed.ct 3),a 1 13,a 1 14,(a 0 16).div (Fixed.ct 3),a 1 16]

lemma Fit.row₀ {t : Seed} {p : Loop} (h : Fit t p) (r : Raw) (i : Fin 17) :
    (t.row₀ r i).Holds (Touch.head₀ p r.real i) := by
  fin_cases i
  · exact const_zero
  · exact const_zero
  · exact const_zero
  · exact const_zero
  · exact (value_ok r 1 3).minus
  · exact (value_ok r 1 4).minus
  · exact (value_ok r 1 4).minus.plus ((h.q17 r).div const_two (by decide))
  · exact h.q07 r
  · exact value_ok r 0 8
  · exact (h.pr r).minus.sub (value_ok r 1 11)
  · exact value_ok r 0 10
  · exact value_ok r 0 11
  · exact ((value_ok r 0 14).sub (value_ok r 1 13)).div const_three (by decide)
  · exact value_ok r 0 13
  · exact value_ok r 0 14
  · exact (value_ok r 1 16).minus.div const_three (by decide)
  · exact value_ok r 0 16

lemma Fit.row₁ {t : Seed} {p : Loop} (h : Fit t p) (r : Raw) (i : Fin 17) :
    (t.row₁ r i).Holds (Touch.head₁ p r.real i) := by
  fin_cases i
  · exact const_zero
  · exact const_zero
  · exact const_zero
  · exact value_ok r 1 3
  · exact value_ok r 1 4
  · exact const_zero
  · exact (h.q07 r).minus.div const_two (by decide)
  · exact h.q17 r
  · exact (value_ok r 0 10).sub (h.zi r)
  · exact (h.pi₁ r).plus (value_ok r 0 11)
  · exact value_ok r 1 10
  · exact value_ok r 1 11
  · exact ((value_ok r 1 14).plus (value_ok r 0 13)).div const_three (by decide)
  · exact value_ok r 1 13
  · exact value_ok r 1 14
  · exact (value_ok r 0 16).div const_three (by decide)
  · exact value_ok r 1 16

def params (t : Seed) (r : Raw) : Bool :=
  t.X.check r.w 2 && t.Y.check r.W 2 && (Fixed.around t.K 10).check r.K 2 && t.H.check r.h 2

def rows (t : Seed) (r : Raw) : Bool :=
  decide (r.coeff 2 2 = -(scale:ℤ)) &&
  decide (∀ j : Fin 17, (t.row₀ r j).check (r.coeff 0 j.val) 2 = true) &&
  decide (∀ j : Fin 17, (t.row₁ r j).check (r.coeff 1 j.val) 2 = true)

lemma atoms_valid {t : Seed} {p : Loop} {r : Raw} (h : Fit t p) (k : params t r = true)
    (j : Atom) : (r.input.atoms j).Holds (scale * atom p j) := by
  simp only [params,Bool.and_eq_true] at k
  cases j
  · simp [Raw.input,Raw.atoms,Pack.Ball.Holds,Pack.Ball.nat,atom]
  · rw [atom,mul_one]; exact Pack.Ball.nat_holds _
  · norm_num [Raw.input,Raw.atoms,Pack.Ball.Holds,Pack.Ball.nat,scale,atom]
  · norm_num [Raw.input,Raw.atoms,Pack.Ball.Holds,Pack.Ball.nat,scale,atom]
  · rw [atom,mul_neg,mul_one]; exact (Pack.Ball.nat_holds _).minus
  · rw [atom,mul_neg]; exact (Fixed.near h.w k.1.1.1).minus
  · exact Fixed.near h.W k.1.1.2
  · rw [atom,mul_neg]; exact (Fixed.near h.K k.1.2).minus
  · rw [atom,mul_neg]; exact (Fixed.near h.H k.2).minus

lemma coeff_sym (r : Raw) (i j : ℕ) : r.coeff i j = r.coeff j i := by
  rw [Raw.coeff,Raw.coeff,min_comm i j,max_comm i j]

lemma outside (i : Fin 17) (h : i ≠ 0) (k : i ≠ 1) : ¬ i.val ≤ 1 := by omega

theorem matrix_valid {t : Seed} {p : Loop} {r : Raw} (h : Fit t p) (k : rows t r = true)
    (i j : Fin 17) :
    (r.input.q i.val j.val).Holds (scale * Touch.witness p r.real i j) := by
  simp only [rows,Bool.and_eq_true,decide_eq_true_eq] at k
  have h₀ (n : Fin 17) :
      (r.body 0 n.val).Holds (scale * Touch.witness p r.real 0 n) := by
    rw [Touch.row₀,Raw.body,if_pos (Or.inl (by decide))]
    exact Fixed.near (h.row₀ r n) (k.1.2 n)
  have h₁ (n : Fin 17) :
      (r.body 1 n.val).Holds (scale * Touch.witness p r.real 1 n) := by
    rw [Touch.row₁,Raw.body,if_pos (Or.inl le_rfl)]
    exact Fixed.near (h.row₁ r n) (k.2 n)
  have hb (x y : ℕ) : r.body x y = r.body y x := by
    simp only [Raw.body,coeff_sym r x y,or_comm]
  change (r.body i.val j.val).Holds _
  by_cases hi : i = 0
  · subst i; exact h₀ j
  by_cases hj : j = 0
  · subst j; rw [hb,Touch.symmetric]; exact h₀ i
  by_cases hi' : i = 1
  · subst i; exact h₁ j
  by_cases hj' : j = 1
  · subst j; rw [hb,Touch.symmetric]; exact h₁ i
  rw [Raw.body,if_neg (not_or.mpr ⟨outside i hi hi',outside j hj hj'⟩)]
  simp only [Touch.witness,hi,hj,hi',hj',ite_false]
  split
  · rename_i hij
    obtain ⟨rfl,rfl⟩ := hij
    have hm : r.coeff (2:Fin 17).val (2:Fin 17).val = -(scale:ℤ) := k.1.1
    rw [hm,mul_neg,mul_one]
    simpa only [Int.cast_neg,Int.cast_natCast] using Pack.Ball.int_holds (-(scale:ℤ))
  have he : r.real (min i j) (max i j) = (r.coeff i.val j.val:ℝ)/scale := by
    simp [Raw.real,Raw.coeff]
  rw [he,mul_div_cancel₀ _ (show (scale:ℝ) ≠ 0 by norm_num [scale])]
  exact Pack.Ball.int_holds _

theorem calibrated {t : Seed} {p : Loop} {r : Raw} (h : Fit t p)
    (hp : params t r = true) (hr : rows t r = true) :
    r.input.Valid scale p (Touch.witness p r.real) :=
  ⟨atoms_valid h hp,matrix_valid h hr⟩

end Bio.glucose_insulin_sdm_global_stability.Tight
