import Full.Coeffs

/-! Transcribe a packed computation to a much shorter list of coefficient
bounds. The check includes every coefficient, even beyond the list length. -/
open Polynomial
namespace Bio.glucose_insulin_sdm_global_stability.Pack

abbrev Book := List Ball

def get : Book → ℕ → Ball
  | [],_ => Ball.nat 0
  | a::_,0 => a
  | _::l,i+1 => get l i

def BookOK (l : Book) (s : ℕ) (p : ℝ[X]) : Prop :=
  ∀ i, (get l i).Holds (s * p.coeff i)

def horner (f : Ball → Ball) : Book → Code
  | [] => num 0
  | a::l => add (lit (f a)) (mul var (horner f l))

noncomputable def formal (f : Ball → ℝ) : Book → ℝ[X]
  | [] => 0
  | a::l => C (f a) + X * formal f l

lemma formal_coeff {f : Ball → ℝ} (hf : f (Ball.nat 0) = 0) (l : Book) (i : ℕ) :
    (formal f l).coeff i = f (get l i) := by
  induction l generalizing i with
  | nil => simp [formal,get,hf]
  | cons a l ih =>
    cases i with
    | zero => simp [formal,get]
    | succ i => simp [formal,get,coeff_X_mul,ih]

lemma recovers {f : Ball → Ball} {g : Ball → ℝ} (h : ∀ a, (f a).Holds (g a)) (l : Book) :
    Covers (horner f l) (formal g l) := by
  induction l with
  | nil => rw [horner,formal]; exact Covers.zero
  | cons a l ih =>
    rw [horner,formal]
    exact (Covers.const (h a)).plus (Covers.var.times ih)

def low (a : Ball) := (Ball.nat (2*a.p)).plus (Ball.nat a.z).minus
def high (a : Ball) := (Ball.nat a.z).plus (Ball.nat (2*a.n)).minus
noncomputable def lo (a : Ball) : ℝ := 2*a.p-a.z
noncomputable def hi (a : Ball) : ℝ := a.z-2*a.n

lemma low_ok (a : Ball) : (low a).Holds (lo a) := by
  simpa only [lo,hi,low,high,Nat.cast_mul,Nat.cast_ofNat,sub_eq_add_neg] using
    (Ball.nat_holds (2*a.p)).plus (Ball.nat_holds a.z).minus

lemma high_ok (a : Ball) : (high a).Holds (hi a) := by
  simpa only [lo,hi,low,high,Nat.cast_mul,Nat.cast_ofNat,sub_eq_add_neg] using
    (Ball.nat_holds a.z).plus (Ball.nat_holds (2*a.n)).minus

def transcribe (b n A s : ℕ) (a : Code) (l : Book) : Bool :=
  check b n (sub (mul (num s) a) (mul (num A) (horner low l))) &&
  check b n (sub (mul (num A) (horner high l)) (mul (num s) a))

theorem transcribed {A s b n : ℕ} {a : Code} {x : ℝ[X]} {l : Book}
    (hA : 0 < A) (h : Covers a (C (A:ℝ)*x)) (hv : transcribe b n A s a l = true) :
    BookOK l s x := by
  obtain ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp hv
  intro i
  have hm := (Covers.nat s).times h
  have h1 := lower hm ((Covers.nat A).times (recovers low_ok l)) hl i
  have h2 := lower ((Covers.nat A).times (recovers high_ok l)) hm hu i
  have h₀ : lo (Ball.nat 0) = 0 := by simp [lo,Ball.nat]
  have h₁ : hi (Ball.nat 0) = 0 := by simp [hi,Ball.nat]
  rw [coeff_C_mul,formal_coeff h₀,coeff_C_mul,coeff_C_mul,mul_left_comm (s:ℝ)] at h1
  rw [coeff_C_mul,coeff_C_mul,coeff_C_mul,formal_coeff h₁,mul_left_comm (s:ℝ)] at h2
  have hpos : 0 < (A:ℝ) := Nat.cast_pos.mpr hA
  exact ⟨(mul_le_mul_iff_right₀ hpos).mp h1,(mul_le_mul_iff_right₀ hpos).mp h2⟩

lemma BookOK.cover {s : ℕ} {x : ℝ[X]} {l : Book} (h : BookOK l s x) :
    Covers (horner id l) (C (s:ℝ) * x) := by
  induction l generalizing x with
  | nil =>
    have he : C (s:ℝ)*x = 0 := by
      ext i
      have hf := h i
      simp [get,Ball.nat,Ball.Holds] at hf
      rw [coeff_zero,coeff_C_mul]
      exact le_antisymm hf.2 hf.1
    rw [he,horner]
    exact Covers.zero
  | cons a l ih =>
    have h' : BookOK l s (divX x) := by
      intro i
      rw [coeff_divX]
      exact h (i+1)
    have ha : a.Holds (s*x.coeff 0) := h 0
    rw [horner]
    have hc := (Covers.const ha).plus (Covers.var.times (ih h'))
    rw [map_mul,add_comm,mul_left_comm X,← mul_add,X_mul_divX_add] at hc
    exact hc

end Bio.glucose_insulin_sdm_global_stability.Pack
