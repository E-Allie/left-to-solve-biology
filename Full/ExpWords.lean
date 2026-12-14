import Full.ExpJet
import Full.Approx
import Full.Bend

/-!
Direct all Taylor and polynomial-vector comparisons to the same ray,
using the denominator 10000 for the interval endpoints.
-/
namespace Bio.glucose_insulin_sdm_global_stability

namespace Fixed
def power (a : Fixed) : ℕ → Fixed
  | 0 => ct 1
  | i+1 => (power a i).times a

lemma Holds.power {a : Fixed} {x : ℝ} (h : a.Holds x) (n : ℕ) :
    (a.power n).Holds (x^n) := by
  induction n with
  | zero => simpa [Fixed.power] using ct_ok 1
  | succ n ih => rw [Fixed.power,pow_succ]; exact ih.times h

end Fixed

namespace Jet
open Pack (At Code Ray num mul)

def coefWord (l a : Fixed) (j i : ℕ) :=
  ((Trig.term l (j+i)).times (a.power i)).ball

def table (l a : Fixed) (j : ℕ) : Pack.Book :=
  (List.range 36).map (coefWord l a j) ++ [Pack.near 0 (6*10^33)]

lemma link {l a : ℝ} {L A : Fixed} (hl : L.Holds l) (ha : A.Holds a) (j : ℕ)
    (ks : List ℕ) :
    Pack.Link Fixed.den (ks.map (coefWord L A j)) (ks.map (coeff l a j)) := by
  induction ks with
  | nil => exact .nil
  | cons i ks ih => exact .cons (((Trig.term_ok hl (j+i)).times (ha.power i)).ball) ih

lemma err {r : ℝ} (h : |r| ≤ 1/(10:ℝ)^19) :
    (Pack.near 0 (6*10^33)).Holds (Fixed.den*r) := by
  rw [Pack.near_iff,Int.cast_zero,sub_zero,abs_mul,abs_of_pos Fixed.den_pos]
  exact (mul_le_mul_of_nonneg_left h Fixed.den_pos.le).trans (by norm_num [Fixed.den])

structure Cell where
  neg : Bool
  ray : Ray

def Cell.a (s : Cell) := if s.neg then Pack.neg s.ray.a else s.ray.a
def Cell.b (s : Cell) := mul (num 100) s.ray.b

def Covers (s : Cell) (u : ℝ) :=
  s.ray.has (if s.neg then -(100*u) else 100*u)

lemma maps {s : Cell} {u : ℝ} (h : Covers s u) :
    ∃ t z, 0 ≤ t ∧ 0 < z ∧ At t s.a (u*z) ∧ At t s.b z := by
  obtain ⟨t,d,ht,hd,ha,hb⟩ := Ray.maps h
  have h₁ : At t (num 100) 100 := by simpa using At.nat t 100
  refine ⟨t,100*d,ht,by positivity,?_,h₁.times hb⟩
  unfold Cell.a
  by_cases hn : s.neg = true
  · rw [if_pos hn] at ha ⊢
    have h₂ := ha.minus
    rwa [show -(-(100*u)*d)=u*(100*d) by ring] at h₂
  rw [if_neg hn] at ha ⊢
  rwa [show 100*u*d=u*(100*d) by ring] at ha

def wave (s : Cell) (l a : Fixed) (j : ℕ) := Pack.hom s.a s.b (table l a j)
def one (s : Cell) := mul Freq.unit (Pack.power s.b 37)
noncomputable def measure (z : ℝ) := Fixed.den*z^37

lemma once {s : Cell} {t z : ℝ} (hb : At t s.b z) :
    At t (one s) (measure z) :=
  (Freq.unit_ok t).times (hb.pow 37)

lemma wave_ok {s : Cell} {t z u : ℝ} (hx : At t s.a (u*z)) (hy : At t s.b z)
    {l a : ℝ} {L A : Fixed} (h₀ : L.Holds l) (h₁ : A.Holds a)
    (hl : |l| ≤ 7) (ha : 0 < a) (ha' : a ≤ 55/100) (hu : |u| ≤ 1)
    (j : ℕ) (hj : j ≤ 3) :
    At t (wave s L A j) (measure z * E l (a*u) j) := by
  obtain ⟨r,hr,he⟩ := analytic hl ha ha' hu hj
  have hcast : Pack.Link Fixed.den (table L A j) (((List.range 36).map (coeff l a j))++[r]) :=
    List.rel_append (link h₀ h₁ j (List.range 36)) (.cons (err hr) .nil)
  have hh := (Pack.hom_ok hcast hx hy).1
  rw [← he,show (table L A j).length = 37 by simp [table]] at hh
  exact hh

def evalInt (s : Cell) (l : List ℤ) := Pack.hom s.a s.b (l.map Pack.Ball.int)

lemma int_link (l : List ℤ) : Pack.Link 1 (l.map Pack.Ball.int) (l.map Int.cast) := by
  induction l with
  | nil => exact .nil
  | cons n l ih => exact .cons (by simpa using Pack.Ball.int_holds n) ih

lemma evalInt_ok {s : Cell} {t z u : ℝ} (hx : At t s.a (u*z)) (hy : At t s.b z)
    (l : List ℤ) :
    At t (evalInt s l) (z^l.length*Local.value l u) := by
  have hh := (Pack.hom_ok (int_link l) hx hy).1
  rw [List.length_map,one_mul] at hh
  exact hh

end Jet
end Bio.glucose_insulin_sdm_global_stability
