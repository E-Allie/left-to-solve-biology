import Full.Residual

/-!
Sparse sums of squares. The coefficient proposals do not carry proofs
of positivity. Each row is interpreted as a real polynomial and squared.
The clipping of exponents in this definition is unconditional, with the
final residual check testing the resulting polynomial.
-/
open Polynomial
namespace Bio.glucose_insulin_sdm_global_stability.Pack

abbrev Row := List (ℕ × ℤ)
abbrev Squares := List Row

def term (d : ℕ) (i : ℕ) (c : ℤ) : Code :=
  if i%11 ≤ d then mul (lit (Ball.int c)) (mon i) else num 0

def row (d : ℕ) : Row → Code
  | [] => num 0
  | (i,c)::l => add (term d i c) (row d l)

def sumsq (d : ℕ) : Squares → Code
  | [] => num 0
  | r::l => add (mul (row d r) (row d r)) (sumsq d l)

lemma mon_two (x y : ℝ) (i : ℕ) :
    At2 x y (i%11) (mon i) (y^(i%11) * x^(i/11)) := by
  let p : Poly2 := C (X^(i%11)) * X^(i/11)
  refine ⟨p,?_,?_,?_⟩
  · intro j
    unfold p
    rw [coeff_C_mul_X_pow]
    split <;> simp
  · unfold p flat
    rw [eval_mul,eval_C,eval_pow,eval_X,← pow_mul,← pow_add,
      Nat.mod_add_div]
    exact mon_ok _
  simp [at2,p]

lemma term_at (d i : ℕ) (c : ℤ) (x y : ℝ) :
    ∃ z, At2 x y d (term d i c) z := by
  rw [term]
  split
  next h => exact ⟨_,(At2.int x y c).times_left ((mon_two x y i).widen h)⟩
  exact ⟨_,At2.zero x y d⟩

lemma row_at (d : ℕ) (r : Row) (x y : ℝ) :
    ∃ z, At2 x y d (row d r) z := by
  induction r with
  | nil => exact ⟨_,At2.zero x y d⟩
  | cons a l ih =>
    obtain ⟨i,c⟩ := a
    obtain ⟨_,h1⟩ := term_at d i c x y
    obtain ⟨_,h2⟩ := ih
    exact ⟨_,h1.plus h2⟩

theorem sumsq_ok (d : ℕ) (r : Squares) (x y : ℝ) :
    ∃ z, 0 ≤ z ∧ At2 x y (d+d) (sumsq d r) z := by
  induction r with
  | nil => exact ⟨0,le_rfl,At2.zero _ _ _⟩
  | cons a l ih =>
    obtain ⟨u,h₁⟩ := row_at d a x y
    obtain ⟨v,hv,h₂⟩ := ih
    exact ⟨_,add_nonneg (mul_self_nonneg u) hv,(h₁.times h₁).plus h₂⟩

def weighted (d : ℕ) (a : Code) (r : Squares) := mul a (sumsq d r)

theorem weighted_ok {x y w : ℝ} {n : ℕ} {a : Code} (h : At2 x y n a w)
    (hw : 0 ≤ w) (d : ℕ) (hd : n+(d+d) ≤ 10) (r : Squares) :
    ∃ z, 0 ≤ z ∧ At2 x y 10 (weighted d a r) z := by
  obtain ⟨v,hv,hv'⟩ := sumsq_ok d r x y
  exact ⟨_,mul_nonneg hw hv,(h.times hv').widen hd⟩

end Bio.glucose_insulin_sdm_global_stability.Pack
