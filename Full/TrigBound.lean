import Full.Taylor
import Full.Fixed

/-! Enclose all coefficients in the two real Taylor expansions. -/
namespace Bio.glucose_insulin_sdm_global_stability
namespace Fixed

def ball (a : Fixed) := Pack.near a.l (a.u-a.l).toNat

lemma Holds.ball {a : Fixed} {x : ℝ} (h : a.Holds x) : a.ball.Holds (den*x) := by
  rw [Fixed.ball,Pack.near_iff,abs_of_nonneg (sub_nonneg.mpr h.1)]
  have he : a.l ≤ a.u := by exact_mod_cast h.1.trans h.2
  rw [← Int.cast_natCast,Int.toNat_sub_of_le he,Int.cast_sub]
  linarith only [h.2]

lemma ofNat (i : ℕ) : (Fixed.ct i).Holds i := by simpa using ct_ok i
lemma ofNat_pos (i : ℕ) : 0 < (Fixed.ct (i+1:ℕ)).l := by
  unfold Fixed.ct den
  simp only
  positivity

end Fixed
namespace Trig
open Pack (At Code Book Link Ball)

def term (a : Fixed) : ℕ → Fixed
  | 0 => Fixed.ct 1
  | i+1 => ((term a i).times a).div (Fixed.ct (i+1:ℕ))

def approx (a : Fixed) (s : Bool) (i : ℕ) :=
  ((Fixed.ct (sign s i)).times (term a i)).ball

def table (a : Fixed) (s : Bool) : Book :=
  (List.range order).map (approx a s) ++ [Pack.near 0 1]

lemma term_ok {d : ℝ} {a : Fixed} (h : a.Holds d) (i : ℕ) :
    (term a i).Holds (d^i/(i.factorial:ℝ)) := by
  induction i with
  | zero => simpa [term] using Fixed.ct_ok 1
  | succ i ih =>
    rw [term,pow_succ,Nat.factorial_succ,Nat.cast_mul]
    have he := ((ih.times h).div (Fixed.ofNat (i+1)) (Fixed.ofNat_pos i))
    rw [div_mul_eq_mul_div,div_div,mul_comm (i.factorial:ℝ)] at he
    exact he

lemma approx_ok {d : ℝ} {a : Fixed} (h : a.Holds d) (s : Bool) (i : ℕ) :
    (approx a s i).Holds (Fixed.den * coeff s d i) :=
  ((Fixed.ct_ok _).times (term_ok h i)).ball

lemma term_links {d : ℝ} {a : Fixed} (h : a.Holds d) (s : Bool) (l : List ℕ) :
    Link Fixed.den (l.map (approx a s)) (l.map (coeff s d)) := by
  induction l with
  | nil => exact .nil
  | cons i l ih => exact .cons (approx_ok h s i) ih

lemma error_ok {x : ℝ} (h : |x| ≤ 2*(2:ℝ)^order/order.factorial) :
    (Pack.near 0 1).Holds (Fixed.den*x) := by
  rw [Pack.near_iff,Int.cast_zero,sub_zero,abs_mul,abs_of_pos Fixed.den_pos,Nat.cast_one]
  apply (mul_le_mul_of_nonneg_left h Fixed.den_pos.le).trans
  norm_num [order,Fixed.den,Nat.factorial]

lemma table_ok {d x : ℝ} {a : Fixed} (h : a.Holds d) (hd : 0 ≤ d) (hd' : d ≤ 2)
    (hx : 0 ≤ x) (hx' : x ≤ 5) (s : Bool) :
    ∃ u : List ℝ, Link Fixed.den (table a s) u ∧ fn s (x*d) = Pack.eval u x := by
  obtain ⟨r,hr,he⟩ := projection_remainder hd hd' hx hx' s
  exact ⟨_,List.rel_append (term_links h s (List.range order)) (.cons (error_ok hr) .nil),he⟩

def wave (a : Fixed) (s : Bool) (r : Pack.Ray) : Code :=
  Pack.hom r.a r.b (table a s)

noncomputable def size (z : ℝ) := (Fixed.den:ℝ)*z^(order+1)
lemma size_pos {z : ℝ} (hz : 0 < z) : 0 < size z := mul_pos Fixed.den_pos (pow_pos hz _)

theorem wave_ok {t x z d : ℝ} {a : Fixed} {r : Pack.Ray} (h : a.Holds d)
    (hd : 0 ≤ d) (hd' : d ≤ 2) (hx : 0 ≤ x) (hx' : x ≤ 5)
    (ha : At t r.a (x*z)) (hb : At t r.b z) (s : Bool) :
    At t (wave a s r) (size z * fn s (x*d)) := by
  obtain ⟨u,hu,he⟩ := table_ok h hd hd' hx hx' s
  have ht := (Pack.hom_ok hu ha hb).1
  have hl : (table a s).length = order+1 := by simp [table]
  rw [hl,← he] at ht
  exact ht

end Trig
end Bio.glucose_insulin_sdm_global_stability
