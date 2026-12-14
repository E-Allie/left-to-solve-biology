import Full.Book
import Full.PackGram

/-!
Rounded integer data are proposed, then proved to enclose the exact
witness and the exact polynomial coefficients. The leading minors are
independent of the phase. The last determinant is stored as two real
polynomials of a formal variable, evaluated at an imaginary argument.
-/
open Polynomial Matrix
namespace Bio.glucose_insulin_sdm_global_stability
namespace Pack

def near (x : ℤ) (r : ℕ) : Ball := ⟨x.toNat,(-x).toNat,x.natAbs + r⟩
theorem near_iff {x : ℤ} {y : ℝ} {r : ℕ} :
    (near x r).Holds y ↔ |y - x| ≤ r := by
  have h1 : ((x.toNat:ℕ):ℝ) - ((-x).toNat:ℝ) = x := by
    exact_mod_cast Int.toNat_sub_toNat_neg x
  have h2 : (x.natAbs:ℝ) = (x.toNat:ℝ) + ((-x).toNat:ℝ) := by
    exact_mod_cast (show x.natAbs = x.toNat + (-x).toNat by omega)
  rw [Ball.abs_iff]
  simp only [near,h1,Nat.cast_add,h2,add_sub_cancel_left]

end Pack
namespace Freq
open Spectral
open Pack (Ball Book BookOK Code Covers)

def scale : ℕ := 6 * 10^38
def small : ℕ := 10^10
def bits : ℕ := 2560
def digits : ℕ := 25

structure Raw where
  w : ℕ
  W : ℕ
  K : ℕ
  h : ℕ
  upper : ℕ → ℕ → ℤ

def Raw.coeff (r : Raw) (i j : ℕ) := r.upper (min i j) (max i j)
noncomputable def Raw.real (r : Raw) : Touch.Coeff := fun i j =>
  (r.coeff i.val j.val : ℝ) / scale

def Raw.atoms (r : Raw) : Atom → Ball
  | .zero => Ball.nat 0
  | .one => Ball.nat scale
  | .half => Ball.nat (scale/2)
  | .third => Ball.nat (scale/3)
  | .negOne => (Ball.nat scale).minus
  | .negW => (Pack.near r.w 2).minus
  | .bigW => Pack.near r.W 2
  | .negK => (Pack.near r.K 2).minus
  | .negH => (Pack.near r.h 2).minus

def Raw.body (r : Raw) (i j : ℕ) : Ball :=
  if i ≤ 1 ∨ j ≤ 1 then Pack.near (r.coeff i j) 2 else Ball.int (r.coeff i j)
def Raw.input (r : Raw) : Input := ⟨r.atoms,r.body⟩

def toBook (xs : List ℤ) : Book := xs.map (fun z => Pack.near z 2)

structure Data where
  raw : Raw
  first : ℕ → Book
  A : Book
  B : Book

def Input.diag (a : Input) : Code := Pack.add (a.det false false 6) (a.det true true 6)
def Input.off (a : Input) : Code := Pack.mul (Pack.num 2) (a.det false true 6)

def Data.leadTest (d : Data) (k : ℕ) :=
  Pack.transcribe bits digits (scale^(3*k)) small (d.raw.input.det false false k) (d.first k)
def Data.sumTest (d : Data) := Pack.transcribe bits digits (scale^18) small d.raw.input.diag d.A
def Data.offTest (d : Data) := Pack.transcribe bits digits (scale^18) small d.raw.input.off d.B

noncomputable def diag (p : Loop) (Q : Touch.Coeff) :=
  (pencil p Q false false).det + (pencil p Q true true).det
noncomputable def off (p : Loop) (Q : Touch.Coeff) :=
  C (2:ℝ) * (pencil p Q false true).det

structure Tested (d : Data) : Prop where
  leads : ∀ k : ℕ, 0 < k → k ≤ 5 → d.leadTest k = true
  diag : d.sumTest = true
  off : d.offTest = true

structure Enclosed (d : Data) (p : Loop) (Q : Touch.Coeff) : Prop where
  leads : ∀ k : ℕ, 0 < k → ∀ hk : k ≤ 5,
    BookOK (d.first k) small (take (hk.trans (by decide)) (pencil p Q false false)).det
  diags : BookOK d.A small (diag p Q)
  offs : BookOK d.B small (off p Q)

lemma take_all {R : Type} (M : Matrix (Fin 6) (Fin 6) R) : take le_rfl M = M := by
  ext i j
  rfl

lemma Input.Valid.full {p : Loop} {Q : Touch.Coeff} {a : Input} (h : a.Valid scale p Q)
    (u v : Bool) : Covers (a.det u v 6) (C ((scale^18:ℕ):ℝ) * (pencil p Q u v).det) := by
  rw [Nat.cast_pow]
  have ht := h.det u v le_rfl
  rw [take_all,show (3*6:ℕ) = 18 by decide] at ht
  exact ht

set_option maxRecDepth 4096 in
theorem enclose {d : Data} {p : Loop} {Q : Touch.Coeff}
    (h : d.raw.input.Valid scale p Q) (ht : Tested d) : Enclosed d p Q := by
  have hs : 0 < scale := by decide
  constructor
  · intro k hk h5
    refine Pack.transcribed (pow_pos hs _) ?_ (ht.leads k hk h5)
    rw [Nat.cast_pow]
    exact h.det _ _ _
  · have hg : Covers d.raw.input.diag (C ((scale^18:ℕ):ℝ) * diag p Q) := by
      unfold Input.diag diag
      rw [mul_add]
      exact (h.full false false).plus (h.full true true)
    exact Pack.transcribed (b := bits) (n := digits) (pow_pos hs 18) hg ht.diag
  · have hg : Covers d.raw.input.off (C ((scale^18:ℕ):ℝ) * off p Q) := by
      unfold Input.off off
      rw [mul_left_comm]
      have h' := (Covers.nat 2).times (h.full false true)
      rw [Nat.cast_ofNat] at h'
      exact h'
    exact Pack.transcribed (b := bits) (n := digits) (pow_pos hs 18) hg ht.off

end Freq
end Bio.glucose_insulin_sdm_global_stability
