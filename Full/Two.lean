import Full.Matrix

/-! Two variables in one packed polynomial. The inner variable is the
rescaled velocity. A bound of ten on its degree makes the base-eleven
index mapping injective. -/
open Polynomial Finset
namespace Bio.glucose_insulin_sdm_global_stability.Pack

abbrev Poly2 := Polynomial (Polynomial ℝ)

def Bounded (p : Poly2) (n : ℕ) := ∀ i, (p.coeff i).natDegree ≤ n

noncomputable def flat (p : Poly2) := p.eval (X^11)
noncomputable def at2 (p : Poly2) (x y : ℝ) := (p.eval (C x)).eval y

def At2 (x y : ℝ) (n : ℕ) (a : Code) (z : ℝ) : Prop :=
  ∃ p : Poly2, Bounded p n ∧ Covers a (flat p) ∧ at2 p x y = z

def mon (n : ℕ) : Code := fun t => Ball.nat (t^n)

lemma mon_ok (n : ℕ) : Covers (mon n) (X^n) := by
  refine ⟨X^n,0,X^n,fun t => ?_,fun i => ?_⟩
  · simp [mon,Ball.nat]
  by_cases hi : i = n
  · subst i
    simpa [Ball.nat] using Ball.nat_holds 1
  simpa [coeff_X_pow,hi] using Ball.zero

lemma Bounded.mul {p q : Poly2} {m n : ℕ} (h : Bounded p m) (k : Bounded q n) :
    Bounded (p*q) (m+n) := by
  intro i
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun j _ => natDegree_mul_le_of_le (h _) (k _)

lemma Bounded.const {p : ℝ[X]} {n : ℕ} (h : p.natDegree ≤ n) : Bounded (C p) n := by
  intro i
  rw [coeff_C]
  split
  · exact h
  simp

lemma flat_coeff {p : Poly2} {n : ℕ} (h : Bounded p n) (hn : n ≤ 10)
    (i j : ℕ) (hj : j ≤ 10) :
    (flat p).coeff (11*i+j) = (p.coeff i).coeff j := by
  rw [flat,eval_eq_sum_range,finsetSum_coeff]
  rw [Finset.sum_eq_single i]
  · rw [← pow_mul,add_comm (11*i) j,coeff_mul_X_pow]
  · intro k _ hk
    rw [← pow_mul,coeff_mul_X_pow']
    split
    · apply coeff_eq_zero_of_natDegree_lt
      have hh := h k
      omega
    rfl
  intro hi
  have hd := Nat.lt_of_not_ge (show ¬i ≤ p.natDegree by simpa using hi)
  rw [coeff_eq_zero_of_natDegree_lt hd,zero_mul,coeff_zero]

namespace At2

lemma widen {x y z : ℝ} {d e : ℕ} {a : Code} (h : At2 x y d a z) (hd : d ≤ e) :
    At2 x y e a z := by
  obtain ⟨p,hp,hc,he⟩ := h
  exact ⟨p,fun i => (hp i).trans hd,hc,he⟩

lemma const {x y z : ℝ} {c : Ball} (h : c.Holds z) : At2 x y 0 (lit c) z :=
  ⟨C (C z),Bounded.const (by simp),by rw [flat,eval_C];exact Covers.const h,
    by simp [at2]⟩

lemma nat (x y : ℝ) (n : ℕ) : At2 x y 0 (num n) n := const (Ball.nat_holds _)
lemma int (x y : ℝ) (n : ℤ) : At2 x y 0 (lit (Ball.int n)) n := const (Ball.int_holds _)
lemma zero (x y : ℝ) (n : ℕ) : At2 x y n (num 0) 0 := by
  simpa using (nat x y 0).widen (Nat.zero_le n)

lemma x_var (x y : ℝ) : At2 x y 0 (mon 11) x := by
  refine ⟨X,?_,by rw [flat,eval_X];exact mon_ok _,by simp [at2]⟩
  intro i
  rw [coeff_X]
  split <;> simp

lemma y_var (x y : ℝ) : At2 x y 1 var y :=
  ⟨C X,Bounded.const (by simp),by rw [flat,eval_C];exact Covers.var,by simp [at2]⟩

lemma plus {x y u v : ℝ} {a b : Code} {d : ℕ}
    (h : At2 x y d a u) (k : At2 x y d b v) : At2 x y d (add a b) (u+v) := by
  obtain ⟨p,hp,h₁,rfl⟩ := h
  obtain ⟨q,hq,h₂,rfl⟩ := k
  refine ⟨p+q,?_,by rw [flat,eval_add];exact h₁.plus h₂,by simp [at2]⟩
  intro i
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hp i) (hq i)

lemma minus {x y u : ℝ} {a : Code} {d : ℕ}
    (h : At2 x y d a u) : At2 x y d (neg a) (-u) := by
  obtain ⟨p,hp,h₁,rfl⟩ := h
  refine ⟨-p,?_,by rw [flat,Polynomial.eval_neg];exact h₁.minus,by simp [at2]⟩
  intro i
  rw [coeff_neg,natDegree_neg]
  exact hp i

lemma diff {x y u v : ℝ} {a b : Code} {d : ℕ}
    (h : At2 x y d a u) (k : At2 x y d b v) : At2 x y d (sub a b) (u-v) := by
  rw [sub_eq_add_neg]
  exact h.plus k.minus

lemma times {x y u v : ℝ} {a b : Code} {d e : ℕ}
    (h : At2 x y d a u) (k : At2 x y e b v) : At2 x y (d+e) (mul a b) (u*v) := by
  obtain ⟨p,hp,h₁,rfl⟩ := h
  obtain ⟨q,hq,h₂,rfl⟩ := k
  exact ⟨p*q,hp.mul hq,by rw [flat,eval_mul]; exact h₁.times h₂,by simp [at2]⟩

lemma times_left {x y u v : ℝ} {a b : Code} {d : ℕ}
    (h : At2 x y 0 a u) (k : At2 x y d b v) : At2 x y d (mul a b) (u*v) := by
  simpa only [zero_add] using h.times k

lemma total {x y : ℝ} {n d : ℕ} {f : ℕ → Code} {g : Fin n → ℝ}
    (h : ∀ i, At2 x y d (f i.val) (g i)) :
    At2 x y d (Pack.total f n) (∑ i, g i) := by
  induction n with
  | zero => simpa [Pack.total] using At2.zero x y d
  | succ n ih =>
    rw [Pack.total,Fin.sum_univ_castSucc]
    exact (ih (g := fun i => g i.castSucc) (fun i => h i.castSucc)).plus (h (Fin.last n))

end At2
end Bio.glucose_insulin_sdm_global_stability.Pack
