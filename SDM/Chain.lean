import SDM.Grids

/-!
A sequence stores the next bound and number of refinement rounds at each
step. After the initial upper bound, the directions strictly alternate.
-/
namespace Bio.glucose_insulin_sdm_global_stability.Grid
open Envelope

abbrev Schedule := List (ℕ × ℕ)

def Data.steps (d : Data) : Bool → ℕ → Schedule → Bool
  | _,_,[] => true
  | high,b,(z,k)::xs => d.accept high b z k && d.steps (!high) z xs

def endpoints : Bool → ℕ → ℕ → Schedule → ℕ × ℕ
  | _,l,u,[] => (l,u)
  | true,l,_,(z,_)::xs => endpoints false l z xs
  | false,_,u,(z,_)::xs => endpoints true z u xs

lemma Valid.run {d : Data} {m : Model} {s : Scale m} (hd : Valid d s)
    {b l u : ℕ} (h : Squeeze s.P (m.c/s.A) (d.n*d.step) (val b) (val l) (val u))
    (high : Bool) (xs : Schedule)
    (ht : d.steps high (if high then l else u) xs = true) :
    Squeeze s.P (m.c/s.A) (d.n*d.step) (val b) (val (endpoints high l u xs).1)
      (val (endpoints high l u xs).2) := by
  induction xs generalizing l u high with
  | nil => cases high <;> exact h
  | cons e xs ih =>
    obtain ⟨z,k⟩ := e
    rw [Data.steps,Bool.and_eq_true] at ht
    cases high
    · exact ih (Squeeze.lower h (hd.low_pass ht.1)) true ht.2
    exact ih (Squeeze.upper h (hd.high_pass ht.1)) false ht.2

lemma Valid.chain {d : Data} {m : Model} {s : Scale m} (hd : Valid d s)
    (b z k : ℕ) (xs : Schedule) (h : d.steps true b ((z,k)::xs) = true) :
    Squeeze s.P (m.c/s.A) (d.n*d.step) (val b)
      (val (endpoints false b z xs).1) (val (endpoints false b z xs).2) := by
  rw [Data.steps,Bool.and_eq_true] at h
  exact hd.run (Squeeze.first (hd.high_pass h.1)) false xs h.2

end Bio.glucose_insulin_sdm_global_stability.Grid
