import Full.Vectors

/-! The packed determinant contains no terms of degree below four.
Linear and mixed terms that cancel are removed before interval evaluation. -/
namespace Bio.glucose_insulin_sdm_global_stability.Local
open Pack (At2 Code add num mul sub)
open Spectral Freq

def aScale := scale*uUnit*uUnit
def bScale := scale*uUnit*vUnit
def dScale := aScale*cScale

def aWord (k : Raw) (r : Region) (b : Polys) : Code :=
  add (dotQ k (uw b r) (uw b r)) (mul (num 2) (dotQ k (lw b r) (nw b r)))

def bWord (k : Raw) (r : Region) (b : Polys) : Code :=
  add (dotQ k (uw b r) (r.vectors true)) (dotQ k (lw b r) (r.vectors false))

def dWord (k : Raw) (r : Region) (b : Polys) : Code :=
  sub (mul (aWord k r b) (dotQ k (r.vectors true) (r.vectors true)))
    (mul (bWord k r b) (bWord k r b))

def dCheck (a : Raw) (r : Region) (b : Polys) (δ ε : ℕ) (c : Cert) :=
  sufficient r (dWord a r b) fourth 4 dScale δ ε c

noncomputable def A (Q : Touch.Coeff) (z : Values) (x v : ℝ) :=
  bilinear Q (R z x v+N z x v) (R z x v+N z x v) + 2*bilinear Q (L z x v) (N z x v)
noncomputable def B (Q : Touch.Coeff) (z : Values) (x v : ℝ) :=
  bilinear Q (R z x v+N z x v) (vecV x v) + bilinear Q (L z x v) (partV x v)
noncomputable def D (Q : Touch.Coeff) (z : Values) (x v : ℝ) :=
  A Q z x v * bilinear Q (vecV x v) (vecV x v) - (B Q z x v)^2

lemma A_ok {k : Raw} {p : Loop} {Q : Touch.Coeff} (hk : k.input.Valid scale p Q)
    {r : Region} {x v u w : ℝ} (h : Point r x v u w)
    {b : Polys} {z : Values} (ha : Approx b u z) :
    At2 u w 6 (aWord k r b) (aScale * A Q z x v) := by
  have h1 := dotQ_sound hk (ha.uw h) (ha.uw h)
  have h2 := (dotQ_sound hk (ha.lw h) (ha.nw h)).widen (by decide : 1+3 ≤ 6)
  have ht : At2 u w 0 (num 2) 2 := by simpa using At2.nat u w 2
  rw [A,mul_add,mul_left_comm (aScale:ℝ) 2]
  exact h1.plus (ht.times_left h2)

lemma B_ok {k : Raw} {p : Loop} {Q : Touch.Coeff} (hk : k.input.Valid scale p Q)
    {r : Region} {x v u w : ℝ} (h : Point r x v u w)
    {b : Polys} {z : Values} (ha : Approx b u z) :
    At2 u w 5 (bWord k r b) (bScale * B Q z x v) := by
  have h1 := dotQ_sound hk (ha.uw h) h.base
  have h2 := (dotQ_sound hk (ha.lw h) h.linear).widen (by decide : 1+2 ≤ 5)
  rw [B,mul_add]
  exact h1.plus h2

lemma unit_id (a b c : ℝ) :
    (aScale:ℝ)*a*(cScale*c) - bScale*b*(bScale*b) = dScale*(a*c-b^2) := by
  have hm : (dScale:ℝ) = aScale*cScale := Nat.cast_mul _ _
  have hn : (dScale:ℝ) = bScale*bScale := by
    rw [← Nat.cast_mul]; congr 1
  rw [mul_sub,hm,show (aScale:ℝ)*cScale*(b^2) = bScale*bScale*(b^2)
    from congrArg (· * b^2) (hm.symm.trans hn)]
  ring

theorem d_positive {k : Raw} {p : Loop} {Q : Touch.Coeff} (hk : k.input.Valid scale p Q)
    {r : Region} {x v u w : ℝ} (h : Point r x v u w) (hn : x ≠ 0 ∨ v ≠ 0)
    {b : Polys} {z : Values} (ha : Approx b u z)
    {δ ε : ℕ} {c : Cert} (hv : dCheck k r b δ ε c = true) :
    0 < D Q z x v := by
  have h1 := A_ok hk h ha
  have h2 := B_ok hk h ha
  have h3 := h1.times (dotQ_sound hk h.base h.base)
  have he := h3.diff (h2.times h2)
  refine strict h (by decide : 0 < dScale) ?_ (fourth_ok u w)
    (fourth_pos h hn) (fourth_large u w) hv
  exact change_value he (unit_id _ _ _)

end Bio.glucose_insulin_sdm_global_stability.Local
