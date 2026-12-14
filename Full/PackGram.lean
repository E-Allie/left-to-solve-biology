import Full.Pencil

/-!
Generate the polynomial words from enclosures of the real constants.
All entries use a single integer scale. A minor of order k therefore
uses the positive scale S^(3k).
-/
open Matrix Polynomial
namespace Bio.glucose_insulin_sdm_global_stability.Freq
open Spectral
open Pack (Ball Code Table Covers)

structure Input where
  atoms : Atom → Ball
  q : ℕ → ℕ → Ball

structure Input.Valid (a : Input) (S : ℕ) (p : Loop) (Q : Touch.Coeff) : Prop where
  ha : ∀ j, (a.atoms j).Holds (S * atom p j)
  hq : ∀ i j : Fin 17, (a.q i.val j.val).Holds (S * Q i j)

/-- Make the index passed to a common subexpression a literal in kernel reduction. -/
def share {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | k+1 => f (k+1)

lemma share_eq {α : Type} (f : ℕ → α) (k : ℕ) : share f k = f k := by cases k <;> rfl

def memo (M : Table) : Table := share (fun i => share (M i))

lemma memo_eq (M : Table) : memo M = M := by
  funext i j
  rw [memo,share_eq,share_eq]

def Input.item (a : Input) (b : Bool) (j i : ℕ) (x : Code) : Code :=
  let t := shape (pick b j) i
  Pack.add (Pack.lit (a.atoms t.1)) (Pack.mul x
    (Pack.add (Pack.lit (a.atoms t.2.1)) (Pack.mul x (Pack.lit (a.atoms t.2.2)))))

def Input.left (a : Input) (b : Bool) : Table :=
  memo (fun j i => a.item b j i (Pack.neg Pack.var))
def Input.right (a : Input) (b : Bool) : Table :=
  memo (fun i j => a.item b j i Pack.var)
def Input.middle (a : Input) : Table := memo (fun i j => Pack.lit (a.q i j))

def Input.matrix (a : Input) (u v : Bool) : Table :=
  memo (Pack.product 17 (memo (Pack.product 17 (a.left u) a.middle)) (a.right v))

def Input.det (a : Input) (u v : Bool) (n : ℕ) : Code := Pack.minor n (a.matrix u v)

lemma Input.Valid.item {a : Input} {S : ℕ} {p : Loop} {Q : Touch.Coeff}
    (h : a.Valid S p Q) (b : Bool) (j i : ℕ) {x : Code} {u : ℝ[X]} (hx : Covers x u) :
    Covers (a.item b j i x) (C (S:ℝ) * formal p b j i u) := by
  let t := shape (pick b j) i
  have hg := (Covers.const (h.ha t.1)).plus (hx.times ((Covers.const
    (h.ha t.2.1)).plus (hx.times (Covers.const (h.ha t.2.2)))))
  simp only [map_mul] at hg
  unfold formal
  convert hg using 1 <;> first | rfl | (dsimp only [t]; ring)

theorem Input.Valid.mat {a : Input} {S : ℕ} {p : Loop} {Q : Touch.Coeff}
    (h : a.Valid S p Q) (u v : Bool) (i j : Fin 6) :
    Covers (a.matrix u v i.val j.val) ((C (S:ℝ))^3 * pencil p Q u v i j) := by
  have hl (r : Fin 6) (c : Fin 17) :
      Covers (a.left u r.val c.val) ((C (S:ℝ) • front p u) r c) := by
    rw [left,memo_eq]
    exact h.item u r.val c.val Covers.var.minus
  have hr (r : Fin 17) (c : Fin 6) :
      Covers (a.right v r.val c.val) ((C (S:ℝ) • back p v) r c) := by
    rw [right,memo_eq]
    exact h.item v c.val r.val Covers.var
  have hm (r c : Fin 17) :
      Covers (a.middle r.val c.val) ((C (S:ℝ) • center Q) r c) := by
    rw [middle,memo_eq]
    show Covers (Pack.lit (a.q r.val c.val)) (C (S:ℝ) * C (Q r c))
    rw [← map_mul]
    exact Covers.const (h.hq _ _)
  rw [matrix,memo_eq,memo_eq]
  have he := Pack.product_cover (Pack.product_cover hl hm) hr i j
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul] at he
  unfold pencil
  convert he using 1
  ring

theorem Input.Valid.det {a : Input} {S : ℕ} {p : Loop} {Q : Touch.Coeff}
    (h : a.Valid S p Q) (u v : Bool) {n : ℕ} (hn : n ≤ 6) :
    Covers (a.det u v n)
      (C ((S:ℝ)^(3*n)) * (take hn (pencil p Q u v)).det) := by
  let W := take hn (pencil p Q u v)
  have hh (i j : Fin n) :
      Covers (a.matrix u v i.val j.val) ((C (S:ℝ)^3 • W) i j) :=
    h.mat u v (Fin.castLE hn i) (Fin.castLE hn j)
  have h1 := Pack.minor_cover hh
  rw [Matrix.det_smul,Fintype.card_fin,← pow_mul,← map_pow] at h1
  exact h1

end Bio.glucose_insulin_sdm_global_stability.Freq
