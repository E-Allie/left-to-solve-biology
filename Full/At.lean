import Full.Book

/-! Witnesses for a point in a positive ray. The real polynomial may
depend on the point, allowing a different Taylor remainder at each point. -/
open Polynomial
namespace Bio.glucose_insulin_sdm_global_stability.Pack

def At (t : ℝ) (a : Code) (x : ℝ) : Prop := ∃ p : ℝ[X], Covers a p ∧ p.eval t = x

def power (a : Code) : ℕ → Code
  | 0 => num 1
  | n+1 => mul (power a n) a

def checkPos (b n : ℕ) (a : Code) := check b n (sub a (num 1))

namespace At

lemma const {t x : ℝ} {a : Ball} (h : a.Holds x) : At t (lit a) x :=
  ⟨C x,Covers.const h,eval_C⟩

lemma var (t : ℝ) : At t Pack.var t := ⟨X,Covers.var,eval_X⟩

lemma nat (t : ℝ) (v : ℕ) : At t (num v) v := const (Ball.nat_holds v)
lemma zero (t : ℝ) : At t (num 0) 0 := by simpa using nat t 0
lemma one (t : ℝ) : At t (num 1) 1 := by simpa using nat t 1
lemma two (t : ℝ) : At t (num 2) 2 := by simpa using nat t 2

lemma plus {t x y : ℝ} {a b : Code} (h : At t a x) (k : At t b y) :
    At t (add a b) (x+y) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact ⟨_,hp.plus hq,eval_add⟩

lemma minus {t x : ℝ} {a : Code} (h : At t a x) : At t (neg a) (-x) := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨_,hp.minus,eval_neg _ _⟩

lemma diff {t x y : ℝ} {a b : Code} (h : At t a x) (k : At t b y) :
    At t (sub a b) (x-y) := by
  rw [sub_eq_add_neg]; exact h.plus k.minus

lemma times {t x y : ℝ} {a b : Code} (h : At t a x) (k : At t b y) :
    At t (mul a b) (x*y) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact ⟨_,hp.times hq,eval_mul⟩

lemma pow {t x : ℝ} {a : Code} (h : At t a x) (n : ℕ) : At t (power a n) (x^n) := by
  induction n with
  | zero => rw [power,pow_zero]; exact one t
  | succ n ih => rw [power,pow_succ]; exact ih.times h

lemma nn {t x : ℝ} {a : Code} (h : At t a x) (ht : 0 ≤ t) {b n : ℕ}
    (hv : check b n a = true) : 0 ≤ x := by
  obtain ⟨p,hp,rfl⟩ := h
  rw [eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (nonneg hp hv _) (pow_nonneg ht _)

lemma pos {t x : ℝ} {a : Code} (h : At t a x) (ht : 0 ≤ t) {b n : ℕ}
    (hv : checkPos b n a = true) : 0 < x :=
  lt_of_lt_of_le one_pos (sub_nonneg.mp ((h.diff (one t)).nn ht hv))

end At
end Bio.glucose_insulin_sdm_global_stability.Pack
