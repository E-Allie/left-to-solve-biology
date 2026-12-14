import Full.Ray
import Full.Tables

/-! Real coefficient lists and positive-ray evaluation with two derivatives. -/
namespace Bio.glucose_insulin_sdm_global_stability.Pack

def Link (s : ℝ) (l : Book) (r : List ℝ) := List.Forall₂ (fun b x => b.Holds (s*x)) l r

lemma Link.length {s : ℝ} {l : Book} {r : List ℝ} (h : Link s l r) :
    l.length = r.length := List.Forall₂.length_eq h

lemma Link.minus {s : ℝ} {l : Book} {r : List ℝ} (h : Link s l r) :
    Link s (l.map Ball.minus) (r.map Neg.neg) := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    rw [List.map_cons,List.map_cons]
    exact .cons (by rw [mul_neg];exact h.minus) ih

noncomputable def eval : List ℝ → ℝ → ℝ
  | [],_ => 0
  | c::r,x => c+x*eval r x
noncomputable def d1 : List ℝ → ℝ → ℝ
  | [],_ => 0
  | _::r,x => eval r x+x*d1 r x
noncomputable def d2 : List ℝ → ℝ → ℝ
  | [],_ => 0
  | _::r,x => 2*d1 r x+x*d2 r x

lemma eval_neg (r : List ℝ) (x : ℝ) : eval (r.map Neg.neg) x = -eval r x := by
  induction r with
  | nil => simp [eval]
  | cons c r ih => simp only [List.map_cons,eval,ih];ring

lemma derivatives (r : List ℝ) (x : ℝ) :
    HasDerivAt (eval r) (d1 r x) x ∧ HasDerivAt (d1 r) (d2 r x) x := by
  induction r with
  | nil =>
    simp only [show eval [] = fun _ => 0 from funext fun t => eval.eq_1 t,
      show d1 [] = fun _ => 0 from funext fun t => d1.eq_1 t,d2]
    exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | cons c r ih =>
    rw [show eval (c::r) = fun t => c+t*eval r t from by funext t; rw [eval],
      show d1 (c::r) = fun t => eval r t+t*d1 r t from by funext t; rw [d1],d2]
    constructor
    · simpa only [one_mul] using (((hasDerivAt_id' x).fun_mul ih.1).const_add c)
    refine (ih.1.add ((hasDerivAt_id' x).fun_mul ih.2)).congr_deriv ?_
    ring

def hom (a b : Code) : Book → Code
  | [] => num 0
  | c::l => add (mul (lit c) (power b (l.length+1))) (mul a (hom a b l))
def hom1 (a b : Code) : Book → Code
  | [] => num 0
  | _::l => add (mul b (hom a b l)) (mul a (hom1 a b l))
def hom2 (a b : Code) : Book → Code
  | [] => num 0
  | _::l => add (mul (mul (num 2) b) (hom1 a b l)) (mul a (hom2 a b l))

theorem hom_ok {s x d t : ℝ} {a b : Code} {l : Book} {r : List ℝ}
    (h : Link s l r) (ha : At t a (x*d)) (hb : At t b d) :
    At t (hom a b l) (s*d^l.length*eval r x) ∧
    At t (hom1 a b l) (s*d^l.length*d1 r x) ∧
    At t (hom2 a b l) (s*d^l.length*d2 r x) := by
  induction h with
  | nil => simp only [hom,hom1,hom2,eval,d1,d2,mul_zero]; exact ⟨At.zero _,At.zero _,At.zero _⟩
  | @cons c v l r h _ ih =>
    rw [hom,hom1,hom2,List.length_cons,eval,d1,d2]
    refine ⟨?_,?_,?_⟩
    · have ht : At t (lit c) (s*v) := At.const h
      convert (ht.times (hb.pow (l.length+1))).plus (ha.times ih.1) using 1
      rw [pow_succ]; ring
    · convert (hb.times ih.1).plus (ha.times ih.2.1) using 1
      rw [pow_succ]; ring
    convert (((At.two t).times hb).times ih.2.1).plus (ha.times ih.2.2) using 1
    rw [pow_succ]; ring

end Bio.glucose_insulin_sdm_global_stability.Pack
