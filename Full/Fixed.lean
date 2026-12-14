import Full.Anchor

/-! Directed integer arithmetic for the small number of scalar expressions
that construct constrained entries. Denominators are required to be positive. -/
namespace Bio.glucose_insulin_sdm_global_stability

structure Fixed where
  l : ℤ
  u : ℤ

namespace Fixed

def den : ℤ := 6*10^52
def factor : ℤ := 10^14
def ct (x : ℤ) : Fixed := ⟨den*x,den*x⟩
def scaled (x : ℤ) : Fixed := ⟨factor*x,factor*x⟩
def around (x r : ℕ) : Fixed := ⟨6*((x-r:ℕ):ℤ),6*((x+r:ℕ):ℤ)⟩
def plus (a b : Fixed) := Fixed.mk (a.l+b.l) (a.u+b.u)
def minus (a : Fixed) := Fixed.mk (-a.u) (-a.l)
def sub (a b : Fixed) := plus a b.minus
def times (a b : Fixed) : Fixed :=
  let ll := a.l*b.l
  let lu := a.l*b.u
  let ul := a.u*b.l
  let uu := a.u*b.u
  ⟨min (min ll lu) (min ul uu) / den,
    - ((-max (max ll lu) (max ul uu)) / den)⟩
def inv (a : Fixed) : Fixed :=
  ⟨(den*den)/a.u,- ((-(den*den))/a.l)⟩
def div (a b : Fixed) := a.times b.inv
def check (a : Fixed) (z : ℤ) (r : ℕ) : Bool :=
  decide (factor*(z-r) ≤ a.l) && decide (a.u ≤ factor*(z+r))

def Holds (a : Fixed) (x : ℝ) : Prop := (a.l:ℝ) ≤ den*x ∧ den*x ≤ (a.u:ℝ)

lemma den_pos : (0:ℝ) < den := by norm_num [den]

lemma near {a : Fixed} {x : ℝ} {z : ℤ} {r : ℕ}
    (h : a.Holds x) (k : a.check z r = true) : (Pack.near z r).Holds (Freq.scale*x) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at k
  have ha : (factor:ℝ)*((z:ℝ)-r) ≤ (a.l:ℝ) := by exact_mod_cast k.1
  have hb : (a.u:ℝ) ≤ (factor:ℝ)*((z:ℝ)+r) := by exact_mod_cast k.2
  have h0 := ha.trans h.1
  have h1 := h.2.trans hb
  rw [Pack.near_iff,abs_le]
  norm_num [factor,den,Freq.scale] at h0 h1 ⊢
  constructor <;> linarith only [h0,h1]

lemma ct_ok (x : ℤ) : (ct x).Holds x := by simp [ct,Holds]

lemma around_ok {x r : ℕ} {y : ℝ} (h : Tight.Close x r y) : (around x r).Holds y := by
  have hu : 0 < (Tight.unit:ℝ) := by norm_num [Tight.unit]
  unfold Tight.Close Tight.low Tight.high at h
  rw [div_le_iff₀ hu,le_div_iff₀ hu] at h
  simp only [around,Holds,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
  rw [show (den:ℝ)=6*Tight.unit by norm_num [den,Tight.unit]]
  constructor <;> linarith only [h.1,h.2]

lemma scaled_ok (x : ℤ) : (scaled x).Holds ((x:ℝ)/Freq.scale) := by
  norm_num [scaled,factor,Holds,den,Freq.scale]
  constructor <;> linarith

lemma Holds.plus {a b : Fixed} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) :
    (a.plus b).Holds (x+y) := by
  simp only [Holds,Fixed.plus,Int.cast_add,mul_add]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

lemma Holds.minus {a : Fixed} {x : ℝ} (h : a.Holds x) :
    a.minus.Holds (-x) := by
  simp only [Holds,Fixed.minus,Int.cast_neg,mul_neg]
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩

lemma Holds.sub {a b : Fixed} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) :
    (a.sub b).Holds (x-y) := by rw [sub_eq_add_neg]; exact h.plus k.minus

lemma lower {a b : ℤ} (hb : 0 < b) : ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (by exact_mod_cast hb : (0:ℝ) < b)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

lemma upper {a b : ℤ} (hb : 0 < b) : (a:ℝ)/b ≤ ((-((-a)/b):ℤ):ℝ) := by
  have h := lower (a := -a) hb
  rw [Int.cast_neg,neg_div] at h
  rw [Int.cast_neg]
  linarith only [h]

lemma product1 {x y a b : ℝ} (h : a ≤ x) (k : x ≤ b) :
    min (a*y) (b*y) ≤ x*y ∧ x*y ≤ max (a*y) (b*y) := by
  rcases le_total 0 y with hy|hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h hy),
      (mul_le_mul_of_nonneg_right k hy).trans (le_max_right _ _)⟩
  exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right k hy),
    (mul_le_mul_of_nonpos_right h hy).trans (le_max_left _ _)⟩

lemma product {x y a b c d : ℝ} (h : a ≤ x ∧ x ≤ b) (k : c ≤ y ∧ y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
    x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  have h1 := product1 (y := y) h.1 h.2
  have h2 := product1 (y := a) k.1 k.2
  have h3 := product1 (y := b) k.1 k.2
  rw [mul_comm c,mul_comm d,mul_comm y] at h2 h3
  exact ⟨(min_le_min h2.1 h3.1).trans h1.1,h1.2.trans (max_le_max h2.2 h3.2)⟩

lemma Holds.times {a b : Fixed} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) :
    (a.times b).Holds (x*y) := by
  have hd : 0 < den := by decide
  obtain ⟨h1,h2⟩ := product h k
  have he : (den:ℝ)*x*(den*y) = den*(x*y)*den := by ring
  rw [he] at h1 h2
  refine ⟨(lower hd).trans ?_,le_trans ?_ (upper hd)⟩
  · rw [div_le_iff₀ den_pos]
    exact_mod_cast h1
  rw [le_div_iff₀ den_pos]
  exact_mod_cast h2

lemma Holds.inv {a : Fixed} {x : ℝ} (h : a.Holds x) (hp : 0 < a.l) :
    a.inv.Holds x⁻¹ := by
  have hl : (0:ℝ) < a.l := by exact_mod_cast hp
  have hu := hl.trans_le (h.1.trans h.2)
  have hx := pos_of_mul_pos_right (hl.trans_le h.1) den_pos.le
  have hn := den_pos
  have he : (den:ℝ)*x⁻¹ = (den:ℝ)*den/(den*x) := by field_simp
  unfold Holds Fixed.inv
  rw [he]
  refine ⟨(lower (by exact_mod_cast hu : 0 < a.u)).trans ?_,le_trans ?_ (upper hp)⟩
  · rw [Int.cast_mul]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h.2
  rw [Int.cast_mul]
  exact div_le_div_of_nonneg_left (by positivity) hl h.1

lemma Holds.div {a b : Fixed} {x y : ℝ} (h : a.Holds x) (k : b.Holds y) (hp : 0 < b.l) :
    (a.div b).Holds (x/y) := by rw [div_eq_mul_inv]; exact h.times (k.inv hp)

end Fixed
end Bio.glucose_insulin_sdm_global_stability
