import Full.Split

/-! Real polynomials in a formal variable to be evaluated at i times
the normalized frequency. The left factor uses the negative variable. -/
open Matrix Polynomial
open scoped Matrix ComplexConjugate
namespace Bio.glucose_insulin_sdm_global_stability.Freq
open Spectral

noncomputable def formal (p : Loop) (b : Bool) (j i : ℕ) (x : ℝ[X]) : ℝ[X] :=
  let t := shape (pick b j) i
  C (atom p t.1) + x * (C (atom p t.2.1) + x * C (atom p t.2.2))

noncomputable def front (p : Loop) (b : Bool) : Matrix (Fin 6) (Fin 17) ℝ[X] :=
  Matrix.of fun j i => formal p b j.val i.val (-X)

noncomputable def back (p : Loop) (b : Bool) : Matrix (Fin 17) (Fin 6) ℝ[X] :=
  Matrix.of fun i j => formal p b j.val i.val X

noncomputable def center (Q : Touch.Coeff) : Matrix (Fin 17) (Fin 17) ℝ[X] :=
  Matrix.of fun i j => C (Q i j)

noncomputable def pencil (p : Loop) (Q : Touch.Coeff) (a b : Bool) :=
  front p a * center Q * back p b

noncomputable def take {n : ℕ} (h : n ≤ 6) {R : Type} (M : Matrix (Fin 6) (Fin 6) R) :=
  M.submatrix (Fin.castLE h) (Fin.castLE h)

noncomputable def ev (s : ℝ) : ℝ[X] →+* ℂ :=
  Polynomial.eval₂RingHom Complex.ofRealHom (Complex.I*s)

lemma back_ev (p : Loop) (b : Bool) (s : ℝ) :
    (back p b).map (ev s) = plane p b s := by
  ext i j
  simp [back,formal,plane,entry,ev]
  exact .inl (mul_comm _ _)

lemma front_ev (p : Loop) (b : Bool) (s : ℝ) :
    (front p b).map (ev s) = (plane p b s)ᴴ := by
  ext i j
  simp [front,formal,plane,entry,ev]
  exact .inl (mul_comm _ _)

lemma center_ev (Q : Touch.Coeff) (s : ℝ) : (center Q).map (ev s) = complexMatrix Q := by
  ext i j
  simp [center,ev,complexMatrix]

lemma pencil_ev (p : Loop) (Q : Touch.Coeff) (a b : Bool) (s : ℝ) :
    (pencil p Q a b).map (ev s) = (plane p a s)ᴴ * complexMatrix Q * plane p b s := by
  rw [pencil,Matrix.map_mul,Matrix.map_mul,front_ev,center_ev,back_ev]

lemma eval_mixed (p : Loop) (Q : Touch.Coeff) (a b : Bool) (s : ℝ) :
    ev s (pencil p Q a b).det = mixed p Q s a b := by
  rw [RingHom.map_det]
  exact congrArg Matrix.det (pencil_ev p Q a b s)

lemma left_small {n : ℕ} (h : n ≤ 5) (h' : n ≤ 6) (i : Fin n) :
    Fin.castLE h' i ≠ 5 := by
  intro he
  have hi : i.val = 5 := congrArg Fin.val he
  omega

lemma eval_leading (p : Loop) (Q : Touch.Coeff) (s : ℝ) {n : ℕ} (h : n ≤ 5) (h' : n ≤ 6) :
    ev s (take h' (pencil p Q false false)).det = (take h' (p.gram Q s)).det := by
  rw [RingHom.map_det]
  have hx : (ev s).mapMatrix (take h' (pencil p Q false false)) =
      take h' ((pencil p Q false false).map (ev s)) := rfl
  rw [hx,pencil_ev]
  congr 1
  ext i j
  have hi := left_small h h' i
  have hj := left_small h h' j
  simp only [take,submatrix_apply,Loop.gram,Matrix.mul_apply,conjTranspose_apply,
    plane_first p s _ _ hi,plane_first p s _ _ hj]

lemma strict_sufficient {M : Matrix (Fin 6) (Fin 6) ℂ}
    (h : ∀ n : ℕ, 0 < n → ∀ h₂ : n ≤ 5,
      0 < (take (h₂.trans (by decide)) M).det.re)
    (k : ℕ) (hk : k ≤ 5) :
    StrictMinors (take (hk.trans (by decide)) M) := by
  induction k with
  | zero => rw [StrictMinors]; trivial
  | succ k ih =>
    rw [StrictMinors]
    exact ⟨h _ (Nat.succ_pos _) hk,ih (by omega)⟩

theorem minor_sufficient (p : Loop) (Q : Touch.Coeff) (s : ℝ)
    (h : ∀ n : ℕ, 0 < n → ∀ h₂ : n ≤ 5,
      0 < (ev s (take (h₂.trans (by decide)) (pencil p Q false false)).det).re)
    (hf : 0 ≤ (p.gram Q s).det.re) :
    MinorTest (p.gram Q s) := by
  refine ⟨hf,?_⟩
  have hh := strict_sufficient (M := p.gram Q s) (fun n hn hn' =>
    (show 0 < (take (hn'.trans (by decide)) (p.gram Q s)).det.re by
      rw [← eval_leading p Q s hn']; exact h n hn hn')) 5 le_rfl
  exact hh

end Bio.glucose_insulin_sdm_global_stability.Freq
