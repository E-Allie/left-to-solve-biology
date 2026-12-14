import SDM.Brackets

/-! Rational and exponential parameter bounds for the grid computations. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid

lemma profile_of_bracket {m : Model} (s : Scale m) (d : Data)
    {l u : ℝ} (hl : 0 < l) (h : l ≤ s.E.1 ∧ s.E.1 ≤ u)
    (ex : Exponent d m.γ)
    (r₁ : m.a*m.d*(val d.rlo/(1+val d.rlo)) ≤ (m.b/u-m.e)*m.c)
    (r₂ : (m.b/l-m.e)*m.c ≤ m.a*m.d*(val d.rhi/(1+val d.rhi)))
    (d₁ : val d.dlo ≤ m.e*l/m.b) (d₂ : m.e*u/m.b ≤ val d.dhi)
    (h₁ : d.dhi ≤ unit) (h₂ : 1 ≤ d.dlo) (h₃ : 1/9 ≤ val d.rlo) :
    Profile d s := by
  have hr := s.rho_bounds hl h (val_nn _) (val_nn _) r₁ r₂
  refine ⟨ex,hr.1,hr.2,?_,?_,h₁,h₂,h₃⟩
  · rw [Scale.A,div_div_eq_mul_div]
    exact d₁.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.1 m.he.le) m.hb.le)
  rw [Scale.A,div_div_eq_mul_div]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 m.he.le) m.hb.le).trans d₂

noncomputable def series (x : ℝ) : ℝ := ∑ i ∈ Finset.range 14, x^i/(i.factorial:ℝ)
noncomputable def err (x : ℝ) : ℝ :=
  |x|^14 * (((14:ℕ).succ:ℝ)/(((14:ℕ).factorial:ℝ)*14))

lemma series_bound {x : ℝ} (h : |x| ≤ 1) :
    series x - err x ≤ Real.exp x ∧ Real.exp x ≤ series x + err x := by
  have he : |Real.exp x-series x| ≤ err x :=
    Real.exp_bound h (show 0 < (14:ℕ) by decide)
  rw [abs_le] at he
  constructor <;> linarith

lemma valid_of_exp {m : Model} {s : Scale m} {d : Data} (hp : Profile d s)
    (h₁ : 10 < d.ticks) (h₂ : d.μhi ≤ unit)
    {l u : ℝ} (h : l ≤ s.E.1 ∧ s.E.1 ≤ u)
    {x y : ℝ} (hx : x = -(m.c*u/m.b)*d.step) (hy : y = -(m.c*l/m.b)*d.step)
    (hxl : |x| ≤ 1) (hyl : |y| ≤ 1)
    (hl : val d.μlo ≤ series x - err x) (hu : series y + err y ≤ val d.μhi) :
    Valid d s := by
  have he : m.c/s.A = m.c*s.E.1/m.b := div_div_eq_mul_div _ _ _
  have hn : 0 ≤ d.step := by unfold Data.step; positivity
  refine ⟨hp,h₁,h₂,?_,?_⟩
  · apply (hl.trans (series_bound hxl).1).trans
    rw [Real.exp_le_exp,hx,he]
    exact mul_le_mul_of_nonneg_right
      (neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h.2 m.hc.le) m.hb.le)) hn
  apply le_trans _ ((series_bound hyl).2.trans hu)
  rw [Real.exp_le_exp,hy,he]
  exact mul_le_mul_of_nonneg_right
    (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.1 m.hc.le) m.hb.le)) hn

lemma profile7 (s : Scale subject7) : Profile gridG7 s := by
  apply profile_of_bracket s gridG7 (by norm_num) (basal7 s)
  · constructor <;> norm_num [gridG7,Data.beta,subject7]
  all_goals norm_num [gridG7,subject7,val,unit]

lemma profile27 (s : Scale subject27) : Profile gridG27 s := by
  apply profile_of_bracket s gridG27 (by norm_num) (basal27 s)
  · constructor <;> norm_num [gridG27,Data.beta,subject27]
  all_goals norm_num [gridG27,subject27,val,unit]

end Bio.glucose_insulin_sdm_global_stability.Grid
