import SDM.Squeeze

/-! A version of the leading principal minor criterion allowing the
last determinant to vanish at a contact frequency. -/
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

def StrictMinors : {n : ℕ} → Matrix (Fin n) (Fin n) ℂ → Prop
  | 0,_ => True
  | _+1,M => 0 < M.det.re ∧ StrictMinors (M.submatrix Fin.castSucc Fin.castSucc)

def MinorTest {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) : Prop :=
  0 ≤ M.det.re ∧ StrictMinors (M.submatrix Fin.castSucc Fin.castSucc)

lemma det_real {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : M.IsHermitian) :
    M.det.im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have hd := congrArg Matrix.det h.eq
  rw [Matrix.det_conjTranspose] at hd
  exact hd

lemma one_by_one {H : Matrix (Fin 1) (Fin 1) ℂ} (h : 0 ≤ H.det) : H.PosSemidef := by
  rw [Matrix.det_fin_one] at h
  have he : H = diagonal (fun _ : Fin 1 => H 0 0) := by
    ext i j
    fin_cases i; fin_cases j
    simp
  rw [he,posSemidef_diagonal_iff]
  exact fun _ => h

lemma add_last_row {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : M.IsHermitian) (hA : (M.submatrix Fin.castSucc Fin.castSucc).PosDef)
    (hd : 0 ≤ M.det.re) : M.PosSemidef := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n+1) := finSumFinEquiv
  let l := fun i : Fin n => e (Sum.inl i)
  let r := fun j : Fin 1 => e (Sum.inr j)
  let A := M.submatrix l l
  let B := M.submatrix l r
  let D := M.submatrix r r
  have hpos : A.PosDef := hA
  let _ : Invertible A := hpos.isUnit.invertible
  have hrep : M.submatrix e e = fromBlocks A B Bᴴ D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rfl
    · rfl
    · exact (h.apply (r i) (l j)).symm
    · rfl
  have hdet : 0 ≤ (fromBlocks A B Bᴴ D).det := by
    rw [← hrep,Matrix.det_submatrix_equiv_self]
    exact Complex.nonneg_iff.mpr ⟨hd,(det_real h).symm⟩
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv] at hdet
  have hx := mul_nonneg (inv_nonneg.mpr hpos.det_pos.le) hdet
  rw [← mul_assoc,inv_mul_cancel₀ hpos.det_pos.ne',one_mul] at hx
  rw [← Matrix.posSemidef_submatrix_equiv e,hrep,Matrix.PosDef.fromBlocks₁₁ B D hpos]
  exact one_by_one hx

lemma by_strict_minors {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (h : M.IsHermitian)
    (hd : StrictMinors M) : M.PosDef := by
  induction n with
  | zero =>
    have he : M = diagonal (fun _ : Fin 0 => (1:ℂ)) := by
      ext i; exact Fin.elim0 i
    rw [he]
    exact PosDef.diagonal (fun _ => one_pos)
  | succ n ih =>
    rw [StrictMinors] at hd
    have ha := ih _ (h.submatrix Fin.castSucc) hd.2
    apply (add_last_row M h ha hd.1.le).posDef_iff_det_ne_zero.mpr
    exact fun hz => hd.1.ne' (by rw [hz,Complex.zero_re])

lemma by_minors {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (h : M.IsHermitian) (hd : MinorTest M) : M.PosSemidef :=
  add_last_row M h (by_strict_minors _ (h.submatrix Fin.castSucc) hd.2) hd.1

noncomputable def complexMatrix {n : ℕ} (Q : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (Q i j : ℂ)

lemma form_as_matrix {n : ℕ} (Q : Fin n → Fin n → ℝ) (x : Fin n → ℂ) :
    complexForm Q x = (star x ⬝ᵥ (complexMatrix Q *ᵥ x)).re := by
  simp only [complexForm, dotProduct,mulVec,complexMatrix,of_apply,Pi.star_apply,
    Complex.star_def,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re,Complex.mul_im]; ring

lemma psd_push {n m : ℕ} (Q : Fin n → Fin n → ℝ) (A : Matrix (Fin n) (Fin m) ℂ)
    (h : (Aᴴ * complexMatrix Q * A).PosSemidef) (z : Fin m → ℂ) :
    0 ≤ complexForm Q (A *ᵥ z) := by
  rw [form_as_matrix, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg z)).1

lemma hermitian_push {n m : ℕ} {Q : Fin n → Fin n → ℝ} (hq : ∀ i j, Q i j = Q j i)
    (A : Matrix (Fin n) (Fin m) ℂ) :
    (Aᴴ * complexMatrix Q * A).IsHermitian := by
  have hh : (complexMatrix Q)ᴴ = complexMatrix Q := by
    ext i j
    simp [complexMatrix,hq j i]
  unfold IsHermitian
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hh,Matrix.mul_assoc]

noncomputable def Loop.M (p : Loop) (σ : ℝ) : Matrix (Fin 17) (Fin 6) ℂ :=
  Matrix.of fun i j => p.columns σ (Pi.single j 1) i

set_option maxHeartbeats 2400000 in
lemma Loop.M_apply (p : Loop) (σ : ℝ) (z : Fin 6 → ℂ) :
    p.M σ *ᵥ z = p.columns σ z := by
  let T : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 17 → ℂ) := {
    toFun := p.columns σ
    map_add' := by
      intro x y
      funext i
      fin_cases i <;> simp [columns] <;> ring
    map_smul' := by
      intro c x
      funext i
      fin_cases i <;> simp [columns] <;> ring
  }
  have heq : z = ∑ j : Fin 6, z j • (Pi.single j (1:ℂ) : Fin 6 → ℂ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  change p.M σ *ᵥ z = T z
  conv_rhs => rw [heq, map_sum]
  funext i
  simp only [mulVec,dotProduct,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

noncomputable def Loop.gram (p : Loop) (Q : Fin 17 → Fin 17 → ℝ) (σ : ℝ) :=
  (p.M σ)ᴴ * complexMatrix Q * p.M σ

theorem Loop.frequency_of_minors (p : Loop) {Q : Fin 17 → Fin 17 → ℝ}
    (hq : ∀ i j, Q i j = Q j i) (hd : ∀ σ, MinorTest (p.gram Q σ)) (σ : ℝ) (z : Fin 6 → ℂ) :
    0 ≤ complexForm Q (p.columns σ z) := by
  rw [← p.M_apply]
  exact psd_push Q (p.M σ) (by_minors _ (hermitian_push hq _) (hd σ)) z

end Bio.glucose_insulin_sdm_global_stability.Spectral
