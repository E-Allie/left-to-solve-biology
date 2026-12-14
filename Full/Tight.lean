import Full.Tables

/-!
Tight constants for the frequency certificate. The large exponent in fit
7 is handled by two exact integer comparisons, avoiding logarithm rounding.
-/
open Polynomial Matrix
namespace Bio.glucose_insulin_sdm_global_stability.Tight
open Grid Freq Spectral

lemma rational_power {a b c d p q : ℕ} {g : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hq : 0 < q) (he : g*q = (p:ℝ)) :
    (((a:ℝ)/b)^g ≤ (c:ℝ)/d ↔ a^p*d^q ≤ c^q*b^p) ∧
    ((c:ℝ)/d ≤ ((a:ℝ)/b)^g ↔ c^q*b^p ≤ a^p*d^q) := by
  have ha : 0 ≤ (a:ℝ)/b := by positivity
  have hc : 0 ≤ (c:ℝ)/d := by positivity
  have hpow : (((a:ℝ)/b)^g)^q = (a:ℝ)^p/b^p := by
    rw [← Real.rpow_mul_natCast ha,he,Real.rpow_natCast,div_pow]
  constructor
  · rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg ha _) hc hq.ne',hpow,div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
  rw [← pow_le_pow_iff_left₀ hc (Real.rpow_nonneg ha _) hq.ne',hpow,div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

lemma basal {m : Model} (s : Scale m) {x y r : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
    (h : (x/m.α)^m.γ ≤ r) (k : r ≤ (y/m.α)^m.γ)
    (h1 : x*(m.e+m.a*(m.d*(r/(1+r))/m.c)) ≤ m.b)
    (h2 : m.b ≤ y*(m.e+m.a*(m.d*(r/(1+r))/m.c))) :
    x ≤ s.E.1 ∧ s.E.1 ≤ y := by
  apply s.bracket
  · rw [Model.H,le_div_iff₀ (m.drain_pos x)]
    apply le_trans _ h1
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (m.secretion_upper hx h) m.hc.le) m.ha.le)) hx.le
  rw [Model.H,div_le_iff₀ (m.drain_pos y)]
  exact h2.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (m.secretion_lower hy hr k) m.hc.le) m.ha.le)) hy.le)

noncomputable def h2 {m : Model} (s : Scale m) := m.γ*(1-s.ρ)/(2*(1+s.ρ))

lemma scaled {m : Model} (s : Scale m) {l u r R k K h H : ℝ}
    (_hl : 0 < l) (hg : l ≤ s.E.1 ∧ s.E.1 ≤ u) (hr : 0 < r) (hr' : R < 1)
    (hb : r ≤ s.ρ ∧ s.ρ ≤ R)
    (hu : 0 ≤ 1-m.e*u/m.b)
    (hk : k ≤ (1-m.e*u/m.b)*m.γ/(1+R))
    (hK : (1-m.e*l/m.b)*m.γ/(1+r) ≤ K)
    (hh : h ≤ m.γ*(1-R)/(2*(1+R)))
    (hH : m.γ*(1-r)/(2*(1+r)) ≤ H) :
    (k ≤ s.K ∧ s.K ≤ K) ∧ (h ≤ h2 s ∧ h2 s ≤ H) := by
  have hr0 := hr.trans_le hb.1
  have hR := hr0.trans_le hb.2
  have h₁ : 0 ≤ 1-s.ρ := sub_nonneg.mpr (hb.2.trans hr'.le)
  have h₂ : 0 ≤ 1-R := sub_nonneg.mpr hr'.le
  have h₃ : m.e*s.E.1/m.b ≤ m.e*u/m.b :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg.2 m.he.le) m.hb.le
  have h₄ : m.e*l/m.b ≤ m.e*s.E.1/m.b :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg.1 m.he.le) m.hb.le
  have h₅ := hu.trans (sub_le_sub le_rfl h₃)
  have h₆ := h₅.trans (sub_le_sub le_rfl h₄)
  have h₇ := h₁.trans (sub_le_sub le_rfl hb.1)
  have hp := m.hγ
  unfold Scale.K Scale.A h2
  rw [div_div_eq_mul_div]
  refine ⟨⟨hk.trans ?_,le_trans ?_ hK⟩,⟨hh.trans ?_,le_trans ?_ hH⟩⟩
  · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl h₃) hp.le) (by positivity) (add_le_add le_rfl hb.2)
  · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl h₄) hp.le) (by positivity) (add_le_add le_rfl hb.1)
  · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
      (sub_le_sub le_rfl hb.2) hp.le) (by positivity)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb.2) (by norm_num))
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl hb.1) hp.le) (by positivity)
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hb.1) (by norm_num))

end Bio.glucose_insulin_sdm_global_stability.Tight
