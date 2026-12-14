import SDM.Critical
import SDM.Fits

/-! Existence of the two first crossings with exactly the positive
frequency formula used by the interval computations. -/
open Real
namespace Bio.glucose_insulin_sdm_global_stability

lemma Model.half_secretion (m : Model) : m.secretion m.α = m.d/2 := by
  rw [m.ratio_secretion m.hα,div_self m.hα.ne',Real.one_rpow]
  ring

lemma Model.basal_bound (m : Model) (h : m.b < m.α * (m.e+m.a*(m.d/2/m.c)))
    {E : ℝ × ℝ} (hE : m.Eqm E) : E.1 < m.α := by
  by_contra! hle
  have h1 := m.secretion_mono hle
  rw [m.half_secretion] at h1
  have h2 : m.secretion E.1 = m.c*E.2 := sub_eq_zero.mp hE.2.2.2
  rw [h2] at h1
  have h3 : m.d/2/m.c ≤ E.2 := (div_le_iff₀ m.hc).mpr (by linarith only [h1])
  have h4 := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl m.e) (mul_le_mul_of_nonneg_left h3 m.ha.le)) m.hα.le
  have h5 := mul_le_mul_of_nonneg_right hle
    (add_pos m.he (mul_pos m.ha hE.2.1)).le
  linarith only [h,h4,h5,hE.2.2.1]

namespace Scale

lemma strong {m : Model} (s : Scale m) (h : m.b < m.α * (m.e+m.a*(m.d/2/m.c)))
    (h' : 2 < (1-m.e*m.α/m.b)*m.γ) : 1 < s.K := by
  have hu := m.basal_bound h s.eqm
  have hr : s.ρ < 1 := Real.rpow_lt_one (div_pos s.eqm.1 m.hα).le
    ((div_lt_one m.hα).mpr hu) m.hγ
  have he : m.e/s.A < m.e*m.α/m.b := by
    unfold A
    rw [div_div_eq_mul_div]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hu m.he) m.hb
  unfold K
  rw [one_lt_div (add_pos one_pos s.posρ)]
  linarith only [hr,h',mul_lt_mul_of_pos_right he m.hγ]

noncomputable def root (K a : ℝ) : ℝ :=
  Real.sqrt (2*(K^2-1)/(1+a+Real.sqrt ((1-a)^2+4*a*K^2)))

lemma root_pos {K a : ℝ} (h : 1 < K) (ha : 0 < a) : 0 < root K a := by
  have hp : 0 < K^2-1 := by nlinarith
  unfold root
  positivity

lemma root_sq {K a : ℝ} (h : 1 < K) (ha : 0 < a) :
    (1+(root K a)^2)*(1+a*(root K a)^2) = K^2 := by
  let b := Real.sqrt ((1-a)^2+4*a*K^2)
  have h₁ : 0 < K^2-1 := by nlinarith
  have h₂ : 0 < 1+a+b := add_pos_of_pos_of_nonneg (by positivity) (Real.sqrt_nonneg _)
  have h₃ : b^2 = (1-a)^2+4*a*K^2 := Real.sq_sqrt (by positivity)
  have he : (root K a)^2 = 2*(K^2-1)/(1+a+b) :=
    Real.sq_sqrt (div_pos (by positivity) h₂).le
  rw [he]
  field_simp
  linear_combination -(K^2-1)*h₃

noncomputable def critical {m : Model} (s : Scale m) (h : 1 < s.K) : Scale m :=
  ⟨s.E,s.eqm,root s.K ((s.A/m.c)^2),root_pos h (sq_pos_of_pos (div_pos s.posA m.hc))⟩

theorem critical_balanced {m : Model} (s : Scale m) (h : 1 < s.K) :
    (s.critical h).Balanced := by
  let w := root s.K ((s.A/m.c)^2)
  change (1+w^2)*(1+(w*s.A/m.c)^2) = s.K^2
  rw [show w*s.A/m.c = s.A/m.c*w by ring,mul_pow]
  exact root_sq h (sq_pos_of_pos (div_pos s.posA m.hc))

end Scale

noncomputable def baseScale (m : Model) : Scale m :=
  ⟨m.equilibrium.exists.choose,m.equilibrium.exists.choose_spec,1,one_pos⟩

noncomputable def critical7 : Scale subject7 :=
  (baseScale subject7).critical ((baseScale subject7).strong
    (by norm_num [subject7]) (by norm_num [subject7]))

noncomputable def critical27 : Scale subject27 :=
  (baseScale subject27).critical ((baseScale subject27).strong
    (by norm_num [subject27]) (by norm_num [subject27]))

theorem balanced7 : critical7.Balanced := Scale.critical_balanced _ _
theorem balanced27 : critical27.Balanced := Scale.critical_balanced _ _

theorem crossings (m : Model) (s : Scale m) (h : s.Balanced) :
    0 < s.firstDelay ∧ s.Imaginary s.firstDelay s.w ∧
    ∀ τ r : ℝ, 0 ≤ τ → 0 < r → s.Imaginary τ r → r = s.w ∧ s.firstDelay ≤ τ :=
  ⟨s.first_pos,s.at_critical h,fun _ _ ht hr hz =>
    ⟨s.only_frequency h hr hz,s.first_crossing h ht hr hz⟩⟩

end Bio.glucose_insulin_sdm_global_stability
