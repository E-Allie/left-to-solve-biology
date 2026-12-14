import Full.Lists
import Full.Trig

/-! A real coefficient list for each projection of exp(i d x). The
remainder is a single coefficient bounded uniformly for the whole arc. -/
open Finset Complex
namespace Bio.glucose_insulin_sdm_global_stability.Trig

def order : ℕ := 54
noncomputable def fn (s : Bool) : ℝ → ℝ := if s then Real.sin else Real.cos
noncomputable def projection (s : Bool) : ℂ → ℝ := if s then Complex.im else Complex.re

noncomputable def coeff (s : Bool) (d : ℝ) (k : ℕ) :=
  (sign s k:ℝ)*(d^k/(k.factorial:ℝ))

lemma term_proj (s : Bool) (d x : ℝ) (k : ℕ) :
    projection s ((↑(x*d)*I)^k/(k.factorial:ℂ)) = coeff s d k*x^k := by
  have h₀ : (↑(x*d)*I)^k/(k.factorial:ℂ) =
      (↑((x*d)^k/k.factorial:ℝ):ℂ)*(↑(sign false k)+↑(sign true k)*I) := by
    rw [ipow,mul_pow]
    push_cast
    ring
  rw [h₀]
  have hx (y : ℝ) : projection s ((y:ℂ)*(↑(sign false k)+↑(sign true k)*I)) = y * sign s k := by
    cases s <;> simp [projection]
  rw [hx,coeff,mul_pow]
  ring

lemma partial_proj (s : Bool) (d x : ℝ) (n : ℕ) :
    projection s (∑ k ∈ range n, (↑(x*d)*I)^k/(k.factorial:ℂ)) =
      ∑ k ∈ range n, coeff s d k*x^k := by
  simp_rw [← term_proj]
  cases s <;> simp [projection]

lemma proj_bound (s : Bool) (x : ℝ) (z : ℂ) :
    |fn s x - projection s z| ≤ ‖Complex.exp ((x:ℂ)*I) - z‖ := by
  cases s
  · simpa only [fn,projection,if_false,Bool.false_eq_true,Complex.sub_re,
      Complex.exp_ofReal_mul_I_re] using Complex.abs_re_le_norm (Complex.exp ((x:ℂ)*I) - z)
  simpa only [fn,projection,if_true,Complex.sub_im,Complex.exp_ofReal_mul_I_im] using
    Complex.abs_im_le_norm (Complex.exp ((x:ℂ)*I) - z)

lemma polynomial_append (l : List ℝ) (c x : ℝ) :
    Pack.eval (l++[c]) x = Pack.eval l x + c*x^l.length := by
  induction l with
  | nil => simp [Pack.eval]
  | cons a l ih =>
    simp only [List.cons_append,Pack.eval,ih,List.length_cons,pow_succ]
    ring

lemma polynomial_repr (f : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    Pack.eval ((List.range n).map f) x = ∑ k ∈ range n, f k*x^k := by
  induction n with
  | zero => simp [Pack.eval]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,polynomial_append,ih,
      List.length_map,List.length_range,Finset.sum_range_succ]

theorem projection_remainder {d x : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 2)
    (hx : 0 ≤ x) (hx' : x ≤ 5) (s : Bool) :
    ∃ r : ℝ, |r| ≤ 2*(2:ℝ)^order/order.factorial ∧
      fn s (x*d) = Pack.eval (((List.range order).map (coeff s d))++[r]) x := by
  have hz : ‖(↑(x*d):ℂ)*I‖ = x*d := by simp [abs_of_nonneg hx,abs_of_nonneg hd]
  have hb : ‖(↑(x*d):ℂ)*I‖ / (order.succ:ℝ) ≤ 1/2 := by
    rw [hz,div_le_iff₀ (by positivity)]
    have hh := mul_le_mul hx' hd' hd (by norm_num)
    norm_num [order]
    linarith only [hh]
  have h1 := (proj_bound s _ _).trans (Complex.exp_bound' hb)
  rw [partial_proj,hz,mul_pow] at h1
  let y := fn s (x*d) - ∑ k ∈ range order, coeff s d k * x^k
  let M := 2*(2:ℝ)^order/order.factorial
  have h2 : |y| ≤ M*x^order := by
    refine h1.trans ?_
    have he := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
       (pow_le_pow_left₀ hd hd' order) (pow_nonneg hx order))
        (Nat.cast_nonneg (α := ℝ) order.factorial)) (by norm_num : (0:ℝ) ≤ 2)
    unfold M
    exact he.trans_eq (by ring)
  have h3 : ∃ r : ℝ, |r| ≤ M ∧ y = r*x^order := by
    by_cases he : x^order = 0
    · rw [he,mul_zero,abs_nonpos_iff] at h2
      exact ⟨0,by rw [abs_zero];unfold M;positivity,by simp [h2]⟩
    refine ⟨y/x^order,?_,(div_mul_cancel₀ _ he).symm⟩
    rw [abs_div,abs_of_nonneg (pow_nonneg hx _),div_le_iff₀
      (lt_of_le_of_ne (pow_nonneg hx _) (Ne.symm he))]
    exact h2
  obtain ⟨r,hr,he⟩ := h3
  refine ⟨r,hr,?_⟩
  rw [polynomial_append,List.length_map,List.length_range,polynomial_repr]
  unfold y at he
  linarith only [he]

end Bio.glucose_insulin_sdm_global_stability.Trig
