import Full.Rows
import Full.Matrix

/-!
A common coefficient table for the polynomial determinant and the proof
that it evaluates to the Fourier columns. The first argument is the column.
Columns 5 and 6 are combined with the delay factor only after evaluation.
-/
open Polynomial Matrix
open scoped Matrix ComplexConjugate
namespace Bio.glucose_insulin_sdm_global_stability.Freq
open Spectral

inductive Atom where
  | zero | one | half | third | negOne | negW | bigW | negK | negH
  deriving DecidableEq

def shape (j i : ℕ) : Atom × Atom × Atom :=
  if j = 0 then
    if i = 0 then (.one,.zero,.zero) else
    if i = 1 then (.zero,.one,.zero) else
    if i = 2 then (.one,.zero,.one) else
    if i = 8 then (.negOne,.negW,.zero) else
    if i = 9 then (.negOne,.zero,.zero) else
    if i = 10 then (.zero,.negOne,.negW) else
    if i = 11 then (.zero,.negOne,.zero) else
    (.zero,.zero,.zero) else
  if j = 1 then
    if i = 3 then (.one,.zero,.zero) else
    if i = 4 then (.zero,.half,.zero) else
    if i = 6 then (.one,.zero,.half) else
    if i = 7 then (.zero,.half,.zero) else
    if i = 8 then (.half,.zero,.zero) else
    if i = 9 then (.negH,.zero,.zero) else
    if i = 10 then (.zero,.half,.zero) else
    if i = 11 then (.zero,.negH,.zero) else
    (.zero,.zero,.zero) else
  if j = 2 then
    if i = 5 then (.one,.zero,.zero) else
    if i = 6 then (.negOne,.zero,.zero) else
    if i = 7 then (.zero,.half,.zero) else
    (.zero,.zero,.zero) else
  if j = 3 then
    if i = 12 then (.one,.zero,.zero) else
    if i = 13 then (.zero,.third,.zero) else
    if i = 14 then (.zero,.zero,.third) else
    (.zero,.zero,.zero) else
  if j = 4 then
    if i = 15 then (.one,.zero,.zero) else
    if i = 16 then (.zero,.third,.zero) else
    (.zero,.zero,.zero) else
  if j = 5 then
    if i = 9 then (.one,.bigW,.zero) else
    if i = 11 then (.zero,.one,.bigW) else
    (.zero,.zero,.zero) else
  if j = 6 then
    if i = 8 then (.negK,.zero,.zero) else
    if i = 10 then (.zero,.negK,.zero) else
    (.zero,.zero,.zero) else
  (.zero,.zero,.zero)

noncomputable def atom (p : Loop) : Atom → ℝ
  | .zero => 0
  | .one => 1
  | .half => 1/2
  | .third => 1/3
  | .negOne => -1
  | .negW => -p.w
  | .bigW => p.W
  | .negK => -p.K
  | .negH => -p.b₂

def pick (b : Bool) (j : ℕ) : ℕ := if b && j == 5 then 6 else j

noncomputable def entry (p : Loop) (b : Bool) (j i : ℕ) (u : ℂ) : ℂ :=
  let t := shape (pick b j) i
  atom p t.1 + u * (atom p t.2.1 + u * atom p t.2.2)

noncomputable def plane (p : Loop) (b : Bool) (s : ℝ) :
    Matrix (Fin 17) (Fin 6) ℂ := Matrix.of fun i j => entry p b j.val i.val (Complex.I*s)

noncomputable def rot (p : Loop) (s : ℝ) :=
  Complex.exp (-(Complex.I * s)*p.θ)

lemma common (p : Loop) (s : ℝ) (b : Bool) (i : Fin 17) (j : Fin 6) (hj : j ≠ 5) :
    plane p b s i j = plane p false s i j := by
  have hv : j.val ≠ 5 := fun h => hj (Fin.ext h)
  simp [plane,entry,pick,hv]

set_option maxHeartbeats 2400000 in
lemma plane_first (p : Loop) (s : ℝ) (i : Fin 17) (j : Fin 6) (hj : j ≠ 5) :
    p.M s i j = plane p false s i j := by
  fin_cases j <;> try contradiction
  all_goals
    fin_cases i <;>
      simp +decide [Loop.M,Loop.columns,Pi.single_apply,plane,entry,pick,shape,atom] <;> ring_nf <;> simp

set_option maxHeartbeats 1500000 in
lemma plane_last (p : Loop) (s : ℝ) (i : Fin 17) :
    p.M s i 5 = plane p false s i 5 + rot p s * plane p true s i 5 := by
  fin_cases i <;>
    simp +decide [Loop.M,Loop.columns,Pi.single_apply,plane,entry,pick,shape,atom,rot] <;> ring_nf
  simp

lemma rot_unit (p : Loop) (s : ℝ) : conj (rot p s) * rot p s = 1 := by
  rw [Complex.conj_mul',rot,Complex.norm_exp]
  simp

end Bio.glucose_insulin_sdm_global_stability.Freq
