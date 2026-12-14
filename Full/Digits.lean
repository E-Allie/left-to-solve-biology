import Mathlib

/-!
Kronecker substitution for the natural-number kernel. Separate the two
sides of every inequality before encoding. Each digit is smaller than
half the radix because its entire polynomial has bounded mass. Adding a
half-radix to each digit makes the high bits detect all comparisons with
one AND. No native computation is trusted.
-/
open Polynomial Finset
namespace Bio.glucose_insulin_sdm_global_stability.Pack

def half (b : ℕ) := 2^b
def radix (b : ℕ) := 2^(b+1)
def mask (b n : ℕ) := ((radix b)^n - 1)/(radix b - 1) * half b

lemma base (b : ℕ) : radix b = half b + half b := by
  rw [radix,pow_succ,half]; omega

lemma half_pos (b : ℕ) : 0 < half b := by unfold half; positivity
lemma rad_pos (b : ℕ) : 0 < radix b := by unfold radix; positivity
lemma rad_large (b : ℕ) : 1 < radix b := by rw [base]; have := half_pos b; omega

lemma mask_eq (b n : ℕ) : mask b n = (∑ i ∈ range n, (radix b)^i)*half b := by
  unfold mask
  have h := rad_large b
  rw [← geom_sum_mul_of_one_le h.le, Nat.mul_div_cancel _ (by omega)]

lemma mask_succ (b n : ℕ) :
    mask b (n+1) = half b + radix b * mask b n := by
  rw [mask_eq,mask_eq,Finset.sum_range_succ',pow_zero]
  simp only [pow_succ',← Finset.mul_sum]
  ring

lemma peel (p : ℕ[X]) (r : ℕ) :
    p.eval r = p.coeff 0 + r * (divX p).eval r := by
  have h := congrArg (Polynomial.eval r) (X_mul_divX_add p)
  rw [eval_add,eval_mul,eval_X,eval_C,add_comm] at h
  exact h.symm

lemma vanishes (p : ℕ[X]) (r : ℕ) (hr : 0 < r) (h : p.eval r = 0) (i : ℕ) :
    p.coeff i = 0 := by
  induction i generalizing p with
  | zero => rw [peel] at h; omega
  | succ i ih =>
    rw [peel] at h
    rw [← coeff_divX]
    exact ih _ ((mul_eq_zero.mp (show r * (divX p).eval r = 0 by omega)).resolve_left hr.ne')

lemma peel_mod {a m r : ℕ} (h : a < r) : (a+r*m)%r = a := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

lemma peel_div {a m r : ℕ} (h : a < r) : (a+r*m)/r = m := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h,zero_add]

def compareWords (b n x y mx my : ℕ) : Bool :=
  decide (mx < half b) && decide (my < half b) && decide (y ≤ mask b n) &&
    decide ((x + mask b n - y) &&& mask b n = mask b n)

lemma digits (b n : ℕ) (p q : ℕ[X])
    (hp : p.eval 1 < half b) (hq : q.eval 1 < half b)
    (hy : q.eval (radix b) ≤ mask b n)
    (hw : (p.eval (radix b) + mask b n - q.eval (radix b)) &&& mask b n = mask b n)
    (i : ℕ) : q.coeff i ≤ p.coeff i := by
  induction n generalizing p q i with
  | zero =>
    have hz : q.eval (radix b) = 0 := by simpa [mask] using hy
    rw [vanishes q _ (rad_pos _) hz]
    exact Nat.zero_le _
  | succ n ih =>
    rw [peel p] at hp
    rw [peel q] at hq
    simp only [one_mul] at hp hq
    have hm : half b < radix b := by rw [base];have := half_pos b;omega
    have hq' : q.coeff 0 < radix b := by omega
    have hy' : (divX q).eval (radix b) ≤ mask b n := by
      have ha : q.eval (radix b) / radix b ≤ mask b (n+1) / radix b := Nat.div_le_div_right hy
      rw [peel q,mask_succ,peel_div hq',peel_div hm] at ha
      exact ha
    let z := (divX p).eval (radix b) + mask b n - (divX q).eval (radix b)
    let u := p.coeff 0 + half b - q.coeff 0
    have hu : u < radix b := by unfold u; rw [base]; omega
    have hf : p.eval (radix b) + mask b (n+1) - q.eval (radix b) =
        u + radix b * z := by
      change _ = p.coeff 0 + half b - q.coeff 0 +
        radix b * ((divX p).eval (radix b) + mask b n - (divX q).eval (radix b))
      rw [peel p,peel q,mask_succ,Nat.mul_sub,Nat.mul_add]
      have hh := Nat.mul_le_mul_left (radix b) hy'
      omega
    rw [hf,mask_succ] at hw
    cases i with
    | zero =>
      have h := congrArg (fun a => a % radix b) hw
      change (_ &&& _) % radix b = _ % radix b at h
      rw [show ∀ a c, (a &&& c)%radix b = a%radix b &&& c%radix b from
        fun _ _ => Nat.and_mod_two_pow,peel_mod hu,peel_mod hm] at h
      have ht := (Nat.and_le_left (n := u) (m := half b))
      rw [h] at ht
      unfold u at ht
      omega
    | succ i =>
      have h := congrArg (fun a => a / radix b) hw
      change (_ &&& _) / radix b = _ / radix b at h
      rw [show ∀ a c, (a &&& c)/radix b = a/radix b &&& c/radix b from
        fun _ _ => Nat.and_div_two_pow,peel_div hu,peel_div hm] at h
      rw [← coeff_divX,← coeff_divX]
      exact ih _ _ (by omega) (by omega) hy' h i

theorem compare_sound (b n : ℕ) (p q : ℕ[X])
    (h : compareWords b n (p.eval (radix b)) (q.eval (radix b)) (p.eval 1) (q.eval 1) = true)
    (i : ℕ) : q.coeff i ≤ p.coeff i := by
  simp only [compareWords,Bool.and_eq_true,decide_eq_true_eq] at h
  exact digits b n p q h.1.1.1 h.1.1.2 h.1.2 h.2 i

end Bio.glucose_insulin_sdm_global_stability.Pack
