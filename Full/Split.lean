import Full.AtomShape

/-! Reduce the last Gram determinant to one real polynomial plus
a polynomial multiple of each trigonometric function. -/
open Matrix Complex
open scoped Matrix ComplexConjugate
namespace Bio.glucose_insulin_sdm_global_stability.Freq
open Spectral

abbrev Frame := Matrix (Fin 17) (Fin 6) ℂ

noncomputable def D (Q : Touch.Coeff) (L R : Frame) :=
  (Lᴴ * complexMatrix Q * R).det

lemma D_flip {Q : Touch.Coeff} (hq : ∀ i j, Q i j = Q j i) (L R : Frame) :
    conj (D Q L R) = D Q R L := by
  have he : (complexMatrix Q)ᴴ = complexMatrix Q := by
    ext i j
    simp [complexMatrix,hq j i]
  change star (Lᴴ * complexMatrix Q * R).det = _
  rw [← Matrix.det_conjTranspose,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,he,← Matrix.mul_assoc]
  rfl

lemma final_col (p : Loop) (s : ℝ) (L : Matrix (Fin 6) (Fin 17) ℂ)
    (i : Fin 6) :
    (L * p.M s) i 5 = (L * plane p false s) i 5 + rot p s * (L * plane p true s) i 5 := by
  simp only [Matrix.mul_apply,plane_last,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma change_col (p : Loop) (s : ℝ) (L : Matrix (Fin 6) (Fin 17) ℂ) (b : Bool) :
    (L * p.M s).updateCol 5 (fun i => (L * plane p b s) i 5) = L * plane p b s := by
  ext i j
  by_cases hj : j = 5
  · subst j; rw [updateCol_self]
  rw [updateCol_ne hj,Matrix.mul_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (L i k * ·)
    ((plane_first p s k j hj).trans (common p s b k j hj).symm)

lemma D_split (p : Loop) (Q : Touch.Coeff) (s : ℝ) (L : Frame) :
    D Q L (p.M s) =
      D Q L (plane p false s) + rot p s * D Q L (plane p true s) := by
  let V := Lᴴ * complexMatrix Q
  have he : (fun i => (V*p.M s) i 5) =
      (fun i => (V * plane p false s) i 5) + rot p s • (fun i => (V * plane p true s) i 5) :=
    funext (final_col p s V)
  have hc : (V*p.M s).updateCol 5 (fun i => (V*p.M s) i 5) = V*p.M s :=
    Matrix.updateCol_eq_self _ _
  change (V*p.M s).det = _
  conv_lhs => rw [← hc,he,det_updateCol_add,det_updateCol_smul,change_col,change_col]
  rfl

lemma D_split_left (p : Loop) {Q : Touch.Coeff} (hq : ∀ i j, Q i j = Q j i)
    (s : ℝ) (L : Frame) :
    D Q (p.M s) L = D Q (plane p false s) L + conj (rot p s) * D Q (plane p true s) L := by
  rw [← D_flip hq L (p.M s),D_split,map_add,map_mul,D_flip hq,D_flip hq]

noncomputable def mixed (p : Loop) (Q : Touch.Coeff) (s : ℝ) (a b : Bool) :=
  D Q (plane p a s) (plane p b s)

lemma gram_split (p : Loop) {Q : Touch.Coeff} (hq : ∀ i j, Q i j = Q j i) (s : ℝ) :
    (p.gram Q s).det = mixed p Q s false false + mixed p Q s true true +
      (rot p s * mixed p Q s false true + conj (rot p s * mixed p Q s false true)) := by
  change D Q (p.M s) (p.M s) = _
  unfold mixed
  rw [D_split_left p hq,D_split,D_split,map_mul,D_flip hq,
    mul_add (conj _),← mul_assoc (conj _),rot_unit,one_mul]
  ring

lemma gram_re (p : Loop) {Q : Touch.Coeff} (hq : ∀ i j, Q i j = Q j i) (s : ℝ) :
    (p.gram Q s).det.re =
      (mixed p Q s false false).re + (mixed p Q s true true).re +
      2 * (mixed p Q s false true).re * Real.cos (s*p.θ) +
      2 * (mixed p Q s false true).im * Real.sin (s*p.θ) := by
  rw [gram_split p hq]
  simp [rot,Complex.exp_re,Complex.exp_im]
  ring

end Bio.glucose_insulin_sdm_global_stability.Freq
