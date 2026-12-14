import Full.Ball

/-!
Each word is evaluated once at the radix and once at one. The second
evaluation bounds the contribution of every coefficient, independently
of its degree.
-/
open Polynomial Finset
namespace Bio.glucose_insulin_sdm_global_stability.Pack

abbrev Code := ℕ → Ball

def add (a b : Code) : Code := fun t => (a t).plus (b t)
def neg (a : Code) : Code := fun t => (a t).minus
def sub (a b : Code) : Code := add a (neg b)
def mul (a b : Code) : Code := fun t => (a t).times (b t)
def lit (x : Ball) : Code := fun _ => x
def num (x : ℕ) : Code := lit (Ball.nat x)
def var : Code := fun t => Ball.nat t

def Covers (a : Code) (x : ℝ[X]) : Prop :=
  ∃ u v w : ℕ[X], (∀ t, a t = ⟨u.eval t,v.eval t,w.eval t⟩) ∧
    ∀ i, (Ball.mk (u.coeff i) (v.coeff i) (w.coeff i)).Holds (x.coeff i)

namespace Covers

lemma const {a : Ball} {x : ℝ} (h : a.Holds x) : Covers (lit a) (C x) := by
  refine ⟨C a.p,C a.n,C a.z,fun t => ?_,fun i => ?_⟩
  · simp [lit]
  by_cases hi : i = 0
  · simpa only [hi,coeff_C_zero] using h
  simpa only [coeff_C,if_neg hi] using Ball.zero

lemma nat (x : ℕ) : Covers (num x) (C (x:ℝ)) := const (Ball.nat_holds x)

lemma zero : Covers (num 0) 0 := by simpa using nat 0
lemma one : Covers (num 1) 1 := by simpa using nat 1

lemma var : Covers Pack.var X := by
  refine ⟨X,0,X,fun t => ?_,fun i => ?_⟩
  · simp [Pack.var,Ball.nat]
  by_cases hi : i = 1
  · simpa [hi,coeff_X,Ball.nat] using Ball.nat_holds 1
  simpa [coeff_X,Ne.symm hi] using Ball.zero

lemma plus {a b : Code} {x y : ℝ[X]} (h : Covers a x) (k : Covers b y) :
    Covers (add a b) (x+y) := by
  obtain ⟨p,n,z,h₁,h₂⟩ := h
  obtain ⟨q,m,t,k₁,k₂⟩ := k
  refine ⟨p+q,n+m,z+t,fun r => ?_,fun i => ?_⟩
  · simp [add,h₁,k₁,Ball.plus]
  simp only [coeff_add]
  exact (h₂ i).plus (k₂ i)

lemma minus {a : Code} {x : ℝ[X]} (h : Covers a x) : Covers (neg a) (-x) := by
  obtain ⟨p,n,z,h₁,h₂⟩ := h
  refine ⟨n,p,z,fun r => ?_,fun i => ?_⟩
  · simp [neg,h₁,Ball.minus]
  rw [coeff_neg]
  exact (h₂ i).minus

lemma diff {a b : Code} {x y : ℝ[X]} (h : Covers a x) (k : Covers b y) :
    Covers (sub a b) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.plus k.minus

lemma times {a b : Code} {x y : ℝ[X]} (h : Covers a x) (k : Covers b y) :
    Covers (mul a b) (x*y) := by
  obtain ⟨p,n,z,h₁,h₂⟩ := h
  obtain ⟨q,m,t,k₁,k₂⟩ := k
  refine ⟨p*q+n*m,n*q+p*m,z*t,fun r => ?_,fun i => ?_⟩
  · simp [mul,h₁,k₁,Ball.times]
  simp only [coeff_add,coeff_mul,← Finset.sum_add_distrib]
  exact Ball.sum (fun j _ => (h₂ j.1).times (k₂ j.2))

end Covers

def checkRaw (b n : ℕ) (p m : Ball) : Bool :=
  compareWords b n (2*p.p) p.z (2*m.p) m.z

def check (b n : ℕ) (a : Code) : Bool := checkRaw b n (a (radix b)) (a 1)

theorem nonneg {a : Code} {x : ℝ[X]} (h : Covers a x) {b n : ℕ}
    (hv : check b n a = true) (i : ℕ) : 0 ≤ x.coeff i := by
  obtain ⟨p,m,z,h₁,h₂⟩ := h
  have hi : z.coeff i ≤ (p+p).coeff i := by
    apply compare_sound b n
    simp only [check,checkRaw,h₁,two_mul] at hv
    simpa only [eval_add] using hv
  rw [coeff_add] at hi
  have hm : (z.coeff i:ℝ) ≤ (p.coeff i:ℝ) + (p.coeff i:ℝ) := by exact_mod_cast hi
  exact le_trans (sub_nonneg.mpr (by rw [two_mul]; exact hm)) (h₂ i).1

lemma lower {a b : Code} {x y : ℝ[X]} (h : Covers a x) (k : Covers b y)
    {s n : ℕ} (hv : check s n (sub a b) = true) (i : ℕ) : y.coeff i ≤ x.coeff i := by
  have hc := nonneg (h.diff k) hv i
  rwa [coeff_sub,sub_nonneg] at hc

end Bio.glucose_insulin_sdm_global_stability.Pack
