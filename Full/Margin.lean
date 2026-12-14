import Full.Regions

/-! Strict pointwise signs from sums of squares with an error budget. -/
namespace Bio.glucose_insulin_sdm_global_stability.Local
open Pack (Code At2 mul sub add num)

def denom : ℕ := 10000000000
def units : ℕ := F * (10^16)^2

def gap (r : Region) (a m : Code) (s δ : ℕ) (c : Cert) : Code :=
  sub (sub (mul (num (units*denom)) a) (mul (num (s*denom)) (c.total r)))
    (mul (num (δ*units*s)) m)

def sufficient (r : Region) (a m : Code) (q s δ ε : ℕ) (c : Cert) : Bool :=
  decide (352*ε < δ) &&
  Pack.residual q (ε*units*s) (gap r a m s δ c)

lemma gap_positive {x z y s u d a b : ℝ} (hs : 0 < s) (hu : 0 < u) (hd : 0 < d)
    (hz : 0 ≤ z) (hy : 0 < y) (hab : 352*b < a)
    (hr : |u*d*(s*x)-s*d*z-a*u*s*y| ≤ 352*(b*u*s)*y) : 0 < x := by
  have hl := (abs_le.mp hr).1
  have hm := mul_lt_mul_of_pos_right hab (show 0 < u*s*y by positivity)
  have ht : 0 < u*d*(s*x) := by linarith only [hl,hm,show 0 ≤ s*d*z by positivity]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right ht (mul_pos hu hd).le) hs.le

lemma strict {r : Region} {x v u w y g : ℝ} (h : Point r x v u w)
    {a m : Code} {q s δ ε : ℕ} {c : Cert}
    (hs : 0 < s) (ha : At2 u w 10 a (s*g)) (hm : At2 u w 10 m y)
    (hy : 0 < y) (he : max |u| |w| ^ q ≤ y) (hv : sufficient r a m q s δ ε c = true) :
    0 < g := by
  simp only [sufficient,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨z,hz,hc⟩ := c.nonneg h
  have h₁ := (At2.nat u w (units*denom)).times_left ha
  have h₂ := (At2.nat u w (s*denom)).times_left hc
  have h₃ := (At2.nat u w (δ*units*s)).times_left hm
  have hr := Pack.residual_ok ((h₁.diff h₂).diff h₃) hv.2 h.ux h.vw
  have hu : 0 < (units:ℝ) := Nat.cast_pos.mpr (by decide)
  have hd : 0 < (denom:ℝ) := Nat.cast_pos.mpr (by decide)
  simp only [Nat.cast_mul] at hr
  exact gap_positive (a := δ) (b := ε) (Nat.cast_pos.mpr hs) hu hd hz hy
    (by exact_mod_cast hv.1) (hr.trans (mul_le_mul_of_nonneg_left he (by positivity)))

def fourth : Code :=
  let z := add (mul (Pack.mon 11) (Pack.mon 11)) (mul Pack.var Pack.var)
  mul z z

lemma fourth_ok (u w : ℝ) : At2 u w 10 fourth ((u*u+w*w)*(u*u+w*w)) := by
  have hu := At2.x_var u w
  have hw := At2.y_var u w
  have ht := ((hu.times hu).widen (by decide : 0+0 ≤ 1+1)).plus (hw.times hw)
  exact (ht.times ht).widen (by decide)

lemma fourth_large (u w : ℝ) :
    (max |u| |w|)^4 ≤ (u*u+w*w)*(u*u+w*w) := by
  have hh : (max |u| |w|)^2 ≤ u*u+w*w := by
    rcases le_total |u| |w| with h|h
    · rw [max_eq_right h,sq_abs,sq];exact le_add_of_nonneg_left (mul_self_nonneg _)
    rw [max_eq_left h,sq_abs,sq];exact le_add_of_nonneg_right (mul_self_nonneg _)
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,← sq]
  exact pow_le_pow_left₀ (sq_nonneg _) hh _

lemma fourth_pos {r : Region} {x v u w : ℝ} (h : Point r x v u w) (hn : x ≠ 0 ∨ v ≠ 0) :
    0 < (u*u+w*w)*(u*u+w*w) := by
  apply lt_of_lt_of_le _ (fourth_large u w)
  apply pow_pos
  rcases hn with hn|hn
  · exact lt_of_lt_of_le (abs_pos.mpr (show u ≠ 0 from fun hu =>
      hn (by have he := h.xeq;rw [hu,mul_zero] at he;linarith))) (le_max_left _ _)
  exact lt_of_lt_of_le (abs_pos.mpr (show w ≠ 0 from fun hw =>
    hn (by have he := h.veq;rw [hw,mul_zero] at he;linarith))) (le_max_right _ _)

end Bio.glucose_insulin_sdm_global_stability.Local
