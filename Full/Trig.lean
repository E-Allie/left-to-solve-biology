import Mathlib

/-!
A kernel-reducible enclosure of sine and cosine at a nonnegative rational.
Both numerators use the same denominator n! d^n and the same remainder.
-/
open Complex Finset
namespace Bio.glucose_insulin_sdm_global_stability.Trig

def sign (s : Bool) (k : ℕ) : ℤ :=
  let j := if s then 1 else 0
  if k%4 = j then 1 else if k%4 = j+2 then -1 else 0

lemma ipow (k : ℕ) : (sign false k : ℂ) + (sign true k : ℂ)*I = I^k := by
  rw [Complex.I_pow_eq_pow_mod]
  have h : k%4 < 4 := Nat.mod_lt _ (by decide)
  unfold sign
  generalize (k%4) = j at *
  interval_cases j <;> norm_num [Complex.I_sq,Complex.I_pow_three]

def num (s : Bool) (a d : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => ((n+1:ℕ)*d:ℕ) * (num s a d n + sign s n * (a^n:ℕ))

def den (d n : ℕ) := n.factorial*d^n

noncomputable def value (a d n : ℕ) : ℂ :=
  (num false a d n : ℂ) + (num true a d n:ℂ)*I

lemma den_pos (d n : ℕ) (h : 0 < d) : 0 < den d n :=
  Nat.mul_pos (Nat.factorial_pos _) (pow_pos h _)

lemma num_succ (a d k : ℕ) :
    value a d (k+1) = ((k:ℂ)+1)*d*(value a d k + (a:ℂ)^k*I^k) := by
  unfold value
  rw [num,num,← ipow]
  push_cast
  ring

theorem sum_scaled (a d n : ℕ) (h : 0 < d) :
    value a d n = den d n * ∑ i ∈ range n, (↑((a:ℝ)/d)*I)^i/(i.factorial:ℂ) := by
  induction n with
  | zero => simp [value,num]
  | succ n ih =>
    have hd : (d:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    rw [num_succ,ih,Finset.sum_range_succ,den,den,Nat.factorial_succ]
    push_cast
    rw [pow_succ (d:ℂ), mul_pow ((a:ℂ)/d) I n, div_pow]
    field_simp

theorem both (a d n : ℕ) (hd : 0 < d) (ha : 2*a ≤ (n+1)*d) :
    |(den d n:ℝ)*Real.cos ((a:ℝ)/d) - (num false a d n:ℝ)| ≤ 2*(a:ℝ)^n ∧
    |(den d n:ℝ)*Real.sin ((a:ℝ)/d) - (num true a d n:ℝ)| ≤ 2*(a:ℝ)^n := by
  let z : ℂ := ↑((a:ℝ)/d)*I
  have hz : ‖z‖ = (a:ℝ)/d := by
    simp [z]
  have hs : ‖z‖ / (n.succ:ℝ) ≤ 1/2 := by
    rw [hz,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2*(a:ℝ) ≤ ((n:ℝ)+1)*d := by exact_mod_cast ha
    push_cast
    linarith
  have hu := Complex.exp_bound' hs
  have hb : ‖(den d n:ℂ)*Complex.exp z-value a d n‖ ≤ 2*(a:ℝ)^n := by
    rw [sum_scaled _ _ _ hd,← mul_sub,norm_mul,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
    rw [hz,den,Nat.cast_mul,Nat.cast_pow,div_pow]
    have hf : 0 < (n.factorial:ℝ) := by positivity
    exact le_of_eq (by field_simp)
  have hr := (Complex.abs_re_le_norm _).trans hb
  have hi := (Complex.abs_im_le_norm _).trans hb
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,z,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,value,
    Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,Complex.intCast_re,Complex.intCast_im,
    mul_zero,zero_mul,mul_one,sub_zero,add_zero,zero_add] at hr hi
  exact ⟨hr,hi⟩


def bounds (s : Bool) (a d n : ℕ) (l u : ℤ) (m : ℕ) : Bool :=
  decide (2*a ≤ (n+1)*d) &&
    decide (l*den d n ≤ (num s a d n - 2*(a^n:ℕ))*m) &&
    decide ((num s a d n + 2*(a^n:ℕ))*m ≤ u*den d n)

theorem bound_sound {s : Bool} {a d n m : ℕ} {l u : ℤ}
    (hd : 0 < d) (hm : 0 < m) (h : bounds s a d n l u m = true) :
    let f := if s then Real.sin else Real.cos
    (l:ℝ)/m ≤ f ((a:ℝ)/d) ∧ f ((a:ℝ)/d) ≤ (u:ℝ)/m := by
  simp only [bounds,Bool.and_eq_true,decide_eq_true_eq] at h
  let f := if s then Real.sin else Real.cos
  let x := f ((a:ℝ)/d)
  have he : |(den d n:ℝ)*x - (num s a d n:ℝ)| ≤ 2*(a:ℝ)^n := by
    cases s
    · exact (both a d n hd h.1.1).1
    · exact (both a d n hd h.1.1).2
  have ha : (l:ℝ)*den d n ≤ ((num s a d n:ℝ) - 2*(a:ℝ)^n)*m := by exact_mod_cast h.1.2
  have hb : ((num s a d n:ℝ) + 2*(a:ℝ)^n)*m ≤ (u:ℝ)*den d n := by exact_mod_cast h.2
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have hp : 0 < (den d n:ℝ) := Nat.cast_pos.mpr (den_pos _ _ hd)
  have hq : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  change (l:ℝ)/m ≤ x ∧ x ≤ (u:ℝ)/m
  rw [div_le_iff₀ hq,le_div_iff₀ hq]
  constructor
  · apply le_of_mul_le_mul_right _ hp
    linarith only [ha,mul_le_mul_of_nonneg_right h₁ hq.le]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hb,mul_le_mul_of_nonneg_right h₂ hq.le]

end Bio.glucose_insulin_sdm_global_stability.Trig
