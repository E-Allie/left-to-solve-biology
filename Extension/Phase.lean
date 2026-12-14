import Extension.Threshold

/-! Magnitude and phase in the closed right half of the physical
characteristic plane. The phase accumulated by a root is at least π. -/
open Real Complex
open scoped ComplexConjugate
namespace Bio.glucose_insulin_sdm_global_stability.Scale

noncomputable def turn {m : Model} (s : Scale m) (τ a b : ℝ) :=
  Real.arctan (b/(a+s.A)) + Real.arctan (b/(a+m.c)) + b*τ

noncomputable def length {m : Model} (s : Scale m) (a b : ℝ) :=
  Real.sqrt ((a+s.A)^2+b^2) * Real.sqrt ((a+m.c)^2+b^2)

noncomputable def point (a b : ℝ) : ℂ := (a:ℂ)+I*b

lemma polar_one {a b : ℝ} (ha : 0 < a) :
    (a:ℂ) + I*b =
      ↑(Real.sqrt (a^2+b^2)) * Complex.exp (↑(Real.arctan (b/a))*I) := by
  have he : Real.sqrt (a^2+b^2) = a*Real.sqrt (1+(b/a)^2) := by
    rw [show a^2+b^2 = a^2*(1+(b/a)^2) by field_simp,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
  rw [he,angle_identity]
  push_cast
  have h0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h1 : (Real.sqrt (1+(b/a)^2):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  generalize (Real.sqrt (1+(b/a)^2):ℂ) = D at h1 ⊢
  field_simp

lemma len_pos {m : Model} (s : Scale m) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    0 < s.length a b := by
  have hA := s.posA
  have hc := m.hc
  unfold length
  positivity

lemma len_sq {m : Model} (s : Scale m) (a b : ℝ) :
    (s.length a b)^2 = ((a+s.A)^2+b^2)*((a+m.c)^2+b^2) := by
  rw [length,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

lemma polar {m : Model} (s : Scale m) (τ : ℝ) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    s.characteristic τ (point a b) * Complex.exp (↑(b*τ)*I) =
      ↑(s.length a b)*Complex.exp (↑(s.turn τ a b)*I) +
        ↑(s.strength * Real.exp (-a*τ)) := by
  have h1 : point a b + s.A = ↑(a+s.A) + I*b := by unfold point;push_cast;ring
  have h2 : point a b + m.c = ↑(a+m.c) + I*b := by unfold point;push_cast;ring
  have h3 : -point a b*τ+↑(b*τ) * I = ↑(-a*τ) := by unfold point;push_cast;ring
  have h4 : (↑(s.turn τ a b):ℂ)*I = ↑(Real.arctan (b/(a+s.A)))*I +
      ↑(Real.arctan (b/(a+m.c)))*I + ↑(b*τ)*I := by unfold turn;push_cast;ring
  rw [s.char_eq,add_mul,mul_assoc (s.strength:ℂ),← Complex.exp_add,h3,
    h1,h2,polar_one (add_pos_of_nonneg_of_pos ha s.posA),
    polar_one (add_pos_of_nonneg_of_pos ha m.hc),h4,Complex.exp_add,Complex.exp_add,
    length]
  simp only [Complex.ofReal_mul,Complex.ofReal_exp]
  ring

lemma at_pi {m : Model} (s : Scale m) (τ : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (h1 : s.length a b = s.strength*Real.exp (-a*τ)) (h2 : s.turn τ a b = Real.pi) :
    s.characteristic τ (point a b) = 0 := by
  have he := s.polar τ ha b
  rw [h1,h2,Complex.exp_pi_mul_I,mul_neg_one,neg_add_cancel] at he
  exact (mul_eq_zero.mp he).resolve_right (Complex.exp_ne_zero _)

lemma polar_constraints {m : Model} (s : Scale m) {τ a b : ℝ} (ht : 0 ≤ τ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : s.characteristic τ (point a b) = 0) :
    s.length a b = s.strength * Real.exp (-a*τ) ∧ Real.pi ≤ s.turn τ a b := by
  have he := s.polar τ ha b
  rw [h,zero_mul,eq_comm,add_eq_zero_iff_eq_neg] at he
  have hl := s.len_pos ha b
  have hp := s.strength_pos
  have hm := congrArg norm he
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,
    norm_neg,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hl,
    abs_of_pos (by positivity)] at hm
  refine ⟨hm,?_⟩
  rw [← hm] at he
  have hn : (s.length a b:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hz : Complex.exp (↑(s.turn τ a b)*I) = -1 :=
    mul_left_cancel₀ hn (he.trans (mul_neg_one _).symm)
  have hθ : 0 ≤ s.turn τ a b :=
    add_nonneg (add_nonneg (Real.arctan_nonneg.mpr
      (div_nonneg hb (add_nonneg ha s.posA.le))) (Real.arctan_nonneg.mpr
        (div_nonneg hb (add_nonneg ha m.hc.le)))) (mul_nonneg hb ht)
  have hc := congrArg Complex.re hz
  rw [Complex.exp_ofReal_mul_I_re,Complex.neg_re,Complex.one_re] at hc
  by_contra! hlt
  exact (Real.strictAntiOn_cos (show s.turn τ a b ∈ Set.Icc 0 Real.pi from ⟨hθ,hlt.le⟩)
    (Set.right_mem_Icc.mpr Real.pi_pos.le) hlt).ne
    (Real.cos_pi.trans hc.symm)

end Bio.glucose_insulin_sdm_global_stability.Scale
