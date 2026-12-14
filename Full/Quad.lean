import Full.Margin
import Full.Inputs

/-! Interval evaluation of the symmetric form on polynomial vectors.
The acceleration column is independent of the exponential approximation. -/
namespace Bio.glucose_insulin_sdm_global_stability.Local
open Pack (Code At2 mul num)
open Freq Spectral

abbrev Vec := Fin 17 → ℝ
abbrev Words := Fin 17 → Code

def VectorBound (u w : ℝ) (d k : ℕ) (a : Words) (f : Vec) :=
  ∀ i, At2 u w d (a i) (k * f i)

def word (a : Words) := share (fun i => a (Fin.ofNat 17 i))

lemma at_word (a : Words) (i : Fin 17) : word a i.val = a i := by
  rw [word,share_eq]
  simp

def dotQ (r : Raw) (a b : Words) : Code :=
  Pack.total (fun i => mul (word a i) (Pack.total (fun j =>
    mul (Pack.lit (r.body i j)) (word b j)) 17)) 17

lemma dotQ_sound {r : Raw} {p : Loop} {Q : Touch.Coeff}
    (h : r.input.Valid scale p Q) {u w : ℝ} {d e k l : ℕ} {a b : Words} {f g : Vec}
    (ha : VectorBound u w d k a f) (hb : VectorBound u w e l b g) :
    At2 u w (d+e) (dotQ r a b) (((scale*k*l:ℕ):ℝ)*bilinear Q f g) := by
  unfold dotQ bilinear
  rw [Finset.mul_sum]
  refine At2.total fun i => ?_
  rw [at_word,Finset.mul_sum]
  have hh : (∑ j, (↑(scale*k*l:ℕ):ℝ) * (Q i j * (f i * g j))) =
      k * f i * ∑ j, (scale * Q i j) * (l * g j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hh]
  refine (ha i).times (At2.total fun j => ?_)
  rw [at_word]
  exact (At2.const (h.hq i j)).times_left (hb j)

noncomputable def partV (x v : ℝ) : Vec :=
  ![0,0,0,0,0,0,x,v,0,0,0,0,0,0,x^2,0,v^2]
noncomputable def vecV (x v : ℝ) : Vec :=
  ![0,0,1,0,0,0,x,v,0,0,0,0,0,0,x^2,0,v^2]

def vUnit : ℕ := 1000000
def Region.vectors (r : Region) (e : Bool) : Words :=
  let z := num 0
  let x := r.Xword
  let y := r.Vword
  ![z,z,if e then num vUnit else z,z,z,z,mul x (num 1000),mul y (num 1000),
    z,z,z,z,z,z,mul x x,z,mul y y]

lemma vec_zero (u w : ℝ) (d k : ℕ) : At2 u w d (num 0) ((k:ℝ)*0) := by
  rw [mul_zero]
  exact At2.zero _ _ _

lemma Point.vectors {r : Region} {x v u w : ℝ} (h : Point r x v u w) (e : Bool) :
    VectorBound u w 2 vUnit (r.vectors e) (if e then vecV x v else partV x v) := by
  have hz := vec_zero u w 2 vUnit
  have hu : At2 u w 2 (num vUnit) (vUnit*(1:ℝ)) := by
    rw [mul_one]
    exact (At2.nat u w _).widen (by decide)
  have h₁ : At2 u w 2 (mul r.Xword (num 1000)) (vUnit*x) := by
    convert (h.x.times (At2.nat u w 1000)).widen (show 0+0 ≤ 2 by decide) using 1
    norm_num [vUnit];ring
  have h₂ : At2 u w 2 (mul r.Vword (num 1000)) (vUnit*v) := by
    convert (h.v.times (At2.nat u w 1000)).widen (show 1+0 ≤ 2 by decide) using 1
    norm_num [vUnit];ring
  have h₃ : At2 u w 2 (mul r.Xword r.Xword) (vUnit*x^2) := by
    convert (h.x.times h.x).widen (show 0+0 ≤ 2 by decide) using 1
    norm_num [vUnit];ring
  have h₄ : At2 u w 2 (mul r.Vword r.Vword) (vUnit*v^2) := by
    convert h.v.times h.v using 1
    norm_num [vUnit];ring
  intro i
  cases e <;> fin_cases i
  · exact hz
  · exact hz
  · exact hz
  · exact hz
  · exact hz
  · exact hz
  · exact h₁
  · exact h₂
  · exact hz
  · exact hz
  · exact hz
  · exact hz
  · exact hz
  · exact hz
  · exact h₃
  · exact hz
  · exact h₄
  · exact hz
  · exact hz
  · exact hu
  · exact hz
  · exact hz
  · exact hz
  · exact h₁
  · exact h₂
  · exact hz
  · exact hz
  · exact hz
  · exact hz
  · exact hz
  · exact hz
  · exact h₃
  · exact hz
  · exact h₄

lemma Point.base {r : Region} {x v u w : ℝ} (h : Point r x v u w) :
    VectorBound u w 2 vUnit (r.vectors true) (vecV x v) := h.vectors true
lemma Point.linear {r : Region} {x v u w : ℝ} (h : Point r x v u w) :
    VectorBound u w 2 vUnit (r.vectors false) (partV x v) := h.vectors false

def cScale : ℕ := scale*vUnit*vUnit
def cWord (a : Raw) (r : Region) : Code := Pack.neg (dotQ a (r.vectors true) (r.vectors true))

def cCheck (a : Raw) (r : Region) (δ : ℕ) (c : Cert) :=
  sufficient r (cWord a r) (num 1) 0 cScale δ 1 c

theorem c_negative {a : Raw} {p : Loop} {Q : Touch.Coeff}
    (ha : a.input.Valid scale p Q) {r : Region} {x v u w : ℝ} (h : Point r x v u w)
    {δ : ℕ} {c : Cert} (hv : cCheck a r δ c = true) :
    bilinear Q (vecV x v) (vecV x v) < 0 := by
  have he := ((dotQ_sound ha h.base h.base).minus).widen (by decide : 2+2 ≤ 10)
  rw [← mul_neg] at he
  have hm : At2 u w 10 (num 1) 1 := by
    simpa using (At2.nat u w 1).widen (by decide : 0 ≤ 10)
  exact neg_pos.mp (strict h (by decide : 0 < cScale) he hm one_pos (by rw [pow_zero]) hv)

end Bio.glucose_insulin_sdm_global_stability.Local
