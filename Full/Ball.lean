import Full.Digits

/-! Enclosures with no division in the inner product or determinant loops. -/
open Polynomial Finset

namespace Bio.glucose_insulin_sdm_global_stability.Pack

/-- The center is p−n, and the radius is z−(p+n). -/
structure Ball where
  p : ℕ
  n : ℕ
  z : ℕ

namespace Ball

def plus (a b : Ball) : Ball := ⟨a.p+b.p,a.n+b.n,a.z+b.z⟩
def minus (a : Ball) : Ball := ⟨a.n,a.p,a.z⟩
def times (a b : Ball) : Ball :=
  ⟨a.p*b.p+a.n*b.n, a.n*b.p+a.p*b.n, a.z*b.z⟩
def nat (x : ℕ) : Ball := ⟨x,0,x⟩
def int (x : ℤ) : Ball := ⟨x.toNat,(-x).toNat,x.natAbs⟩

def Holds (a : Ball) (x : ℝ) : Prop :=
  2*a.p - a.z ≤ x ∧ x ≤ a.z - 2*a.n

lemma abs_iff {a : Ball} {x : ℝ} :
    a.Holds x ↔ |x - (a.p - a.n : ℝ)| ≤ a.z - (a.p+a.n : ℝ) := by
  rw [Holds,abs_le]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

lemma Holds.mag {a : Ball} {x : ℝ} (h : a.Holds x) : |x| ≤ (a.z:ℝ) := by
  obtain ⟨h1,h2⟩ := h
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) a.p],
    by linarith [Nat.cast_nonneg (α := ℝ) a.n]⟩

lemma Holds.plus {a b : Ball} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) :
    (a.plus b).Holds (x+y) := by
  simp only [Holds,Ball.plus,Nat.cast_add] at *
  constructor <;> linarith only [h.1,h.2,k.1,k.2]

lemma Holds.minus {a : Ball} {x : ℝ} (h : a.Holds x) : a.minus.Holds (-x) := by
  simp only [Holds,Ball.minus] at *
  constructor <;> linarith only [h.1,h.2]

lemma Holds.times {a b : Ball} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) :
    (a.times b).Holds (x*y) := by
  have ha : |(a.p:ℝ) - a.n| ≤ a.p + (a.n:ℝ) := by
    simpa using (abs_sub (a.p:ℝ) (a.n:ℝ))
  have hab := abs_add_le ((x-(a.p-a.n:ℝ))*y) (((a.p-a.n:ℝ))*(y-(b.p-b.n:ℝ)))
  rw [abs_mul,abs_mul] at hab
  have h1 := mul_le_mul (abs_iff.mp h) k.mag (abs_nonneg _) ((abs_nonneg _).trans (abs_iff.mp h))
  have h2 := mul_le_mul ha (abs_iff.mp k) (abs_nonneg _) (by positivity)
  rw [abs_iff]
  simp only [Ball.times,Nat.cast_add,Nat.cast_mul]
  refine le_trans ?_ ((hab.trans (add_le_add h1 h2)).trans ?_)
  · exact le_of_eq (congrArg (abs : ℝ → ℝ) (by ring))
  exact le_of_eq (by ring)

lemma nat_holds (x : ℕ) : (nat x).Holds x := by
  simp only [nat,Holds,Nat.cast_zero]; constructor <;> linarith

lemma int_holds (x : ℤ) : (int x).Holds x := by
  rw [abs_iff]
  have h1 : ((x.toNat:ℕ):ℝ) - ((-x).toNat:ℝ) = x := by
    exact_mod_cast Int.toNat_sub_toNat_neg x
  have h2 : (x.natAbs:ℝ) = (x.toNat:ℝ) + ((-x).toNat:ℝ) := by
    exact_mod_cast (show x.natAbs = x.toNat + (-x).toNat by omega)
  simp only [int,h1,h2,sub_self,abs_zero,le_refl]

lemma zero : (Ball.mk 0 0 0).Holds 0 := by simp [Holds]

lemma sum {ι : Type} {s : Finset ι} {p n z : ι → ℕ} {x : ι → ℝ}
    (h : ∀ i ∈ s, (Ball.mk (p i) (n i) (z i)).Holds (x i)) :
    (Ball.mk (∑ i ∈ s, p i) (∑ i ∈ s, n i) (∑ i ∈ s, z i)).Holds (∑ i ∈ s, x i) := by
  simp only [Holds,Nat.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib] at *
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

end Ball
end Bio.glucose_insulin_sdm_global_stability.Pack
