import Full.Coeffs

/-! Laplace expansion over interval polynomial words. The program uses
only natural indices. The proof connects it to the Fin-indexed matrices. -/
open Polynomial Matrix Finset
namespace Bio.glucose_insulin_sdm_global_stability.Pack

abbrev Table := ℕ → ℕ → Code

def total (f : ℕ → Code) : ℕ → Code
  | 0 => num 0
  | n+1 => add (total f n) (f n)

lemma sum_cover {n : ℕ} {f : ℕ → Code} {x : Fin n → ℝ[X]}
    (h : ∀ i : Fin n, Covers (f i.val) (x i)) :
    Covers (total f n) (∑ i, x i) := by
  induction n with
  | zero => simpa [total] using Covers.zero
  | succ n ih =>
    rw [total,Fin.sum_univ_castSucc]
    exact (ih (x := fun i => x i.castSucc) (fun i => h i.castSucc)).plus (h (Fin.last n))

def parity (i : ℕ) (c : Code) := if i % 2 = 0 then c else neg c

lemma parity_cover {a : Code} {x : ℝ[X]} (i : ℕ) (h : Covers a x) :
    Covers (parity i a) ((-1)^i*x) := by
  simp only [neg_one_pow_eq_ite,Nat.even_iff]
  unfold parity
  split <;> simp only [one_mul,neg_mul]
  · exact h
  exact h.minus

def skip (j k : ℕ) := if k < j then k else k+1

lemma skip_eq {n : ℕ} (j : Fin (n+1)) (k : Fin n) :
    skip j.val k.val = (j.succAbove k).val := by
  by_cases h : k.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,skip,if_pos (show k.val < j.val from h)]
    rfl
  rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),skip,if_neg (show ¬k.val < j.val from h)]
  rfl

def minor : ℕ → Table → Code
  | 0,_ => num 1
  | n+1,M => total (fun j => mul (parity j (M 0 j))
      (minor n (fun i k => M (i+1) (skip j k)))) (n+1)

theorem minor_cover {n : ℕ} {M : Table} {A : Matrix (Fin n) (Fin n) ℝ[X]}
    (h : ∀ i j, Covers (M i.val j.val) (A i j)) :
    Covers (minor n M) A.det := by
  induction n generalizing M with
  | zero => rw [minor,Matrix.det_fin_zero]; exact Covers.one
  | succ n ih =>
    rw [minor,Matrix.det_succ_row_zero]
    refine sum_cover fun j => (parity_cover j.val (h 0 j)).times (ih ?_)
    intro i k
    simp only [skip_eq,submatrix_apply]
    exact h i.succ (j.succAbove k)

def product (n : ℕ) (A B : Table) : Table := fun i j =>
  total (fun k => mul (A i k) (B k j)) n

lemma product_cover {m n d : ℕ} {u v : Table}
    {A : Matrix (Fin m) (Fin n) ℝ[X]} {B : Matrix (Fin n) (Fin d) ℝ[X]}
    (ha : ∀ i j, Covers (u i.val j.val) (A i j))
    (hb : ∀ i j, Covers (v i.val j.val) (B i j)) (i : Fin m) (j : Fin d) :
    Covers (product n u v i.val j.val) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  exact sum_cover fun k => (ha i k).times (hb k j)

end Bio.glucose_insulin_sdm_global_stability.Pack
