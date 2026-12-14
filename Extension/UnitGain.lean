import Extension.Secants
import SDM.Brackets

/-!
Normalized glucose oscillation across the equilibrium would force
gain strictly greater than one. The two reciprocal inequalities have
opposite constant terms, so no estimate of the equilibrium power is needed.
-/
open Set Real
namespace Bio.glucose_insulin_sdm_global_stability.Scale
variable {m : Model} (s : Scale m)

lemma reciprocal_P {z : ℝ} (hz : 0 < z) (hn : z^m.γ ≠ 1) :
    s.K/s.P z = m.γ/(z^m.γ-1)+m.γ*s.ρ/(1+s.ρ) := by
  have h : m.e < s.A := by
    rw [s.rest]
    exact lt_add_of_pos_right _ (mul_pos m.ha s.eqm.2.1)
  have h1 := sub_pos.mpr ((div_lt_one s.posA).mpr h)
  have h2 := sub_ne_zero.mpr hn
  have h3 := s.posρ
  have h4 := rpow_pos_of_pos hz m.γ
  rw [s.P_formula hz,K]
  field_simp
  ring

lemma oscillation {l u : ℝ} (hg : 1 < m.γ)
    (hl : 0 < l) (hl' : l < 1) (hu : 1 < u)
    (h1 : 1-l ≤ l*s.P u) (h2 : u-1 ≤ u*(-s.P l)) : 1 < s.K := by
  have hp := zero_lt_one.trans hu
  have h₁ := sub_pos.mpr hl'
  have h₂ := sub_pos.mpr hu
  have h₃ := pos_of_mul_pos_right (h₁.trans_le h1) hl.le
  have h₄ := pos_of_mul_pos_right (h₂.trans_le h2) hp.le
  have hA : s.K/s.P u ≤ s.K*(l/(1-l)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ h₃ h₁]
    linarith only [mul_le_mul_of_nonneg_left h1 s.posK.le]
  have hB : s.K/(-s.P l) ≤ s.K*(u/(u-1)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ h₄ h₂]
    linarith only [mul_le_mul_of_nonneg_left h2 s.posK.le]
  rw [s.reciprocal_P hp (Real.one_lt_rpow hu m.hγ).ne'] at hA
  rw [div_neg,s.reciprocal_P hl (Real.rpow_lt_one hl.le hl' m.hγ).ne] at hB
  have hC := Secant.below hg hl hl'
  rw [← neg_sub 1 l,div_neg] at hC
  have hD := Secant.above hg hu
  have he : l/(1-l) + u/(u-1) = 1/(1-l) + 1/(u-1) := by field_simp;ring
  by_contra! hle
  have hf := mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ l/(1-l)+u/(u-1)) hle
  linarith only [hA,hB,hC,hD,he,hf]

lemma balance (x y : ℝ) :
    y/s.E.1 * (1+s.P (x/s.E.1)) = y*m.drain x/m.b := by
  have ha := s.posA
  have hb := m.hb
  have he := s.eqm.1
  have hz : 1+s.P (x/s.E.1) = m.drain x/s.A := by
    rw [P,mul_div_cancel₀ _ he.ne',Model.drain]
    field_simp
    linarith only [s.rest]
  rw [hz,A]
  field_simp

lemma collapse {l u : ℝ} (hg : 1 < m.γ) (hk : s.K ≤ 1)
    (h : l ≤ u) (h1 : m.H u ≤ l) (h2 : u ≤ m.H l) : l = u := by
  apply h.eq_or_lt.resolve_right
  intro hlt
  have hl := (m.Hpos u).trans_le h1
  have hE := s.eqm.1
  have h₁ : l < s.E.1 := by
    by_contra! hr
    exact hlt.not_ge ((h2.trans (m.Hanti hr)).trans (s.fixed_scalar.le.trans hr))
  have h₂ : s.E.1 < u := by
    by_contra! hr
    exact hlt.not_ge ((hr.trans s.fixed_scalar.ge).trans ((m.Hanti hr).trans h1))
  have hA : 1 ≤ l/s.E.1 * (1+s.P (u/s.E.1)) := by
    rw [s.balance,one_le_div m.hb]
    exact (div_le_iff₀ (m.drain_pos u)).mp h1
  have hB : u/s.E.1 * (1+s.P (l/s.E.1)) ≤ 1 := by
    rw [s.balance,div_le_one m.hb]
    exact (le_div_iff₀ (m.drain_pos l)).mp h2
  exact hk.not_gt (s.oscillation hg (div_pos hl hE) ((div_lt_one hE).mpr h₁)
    ((one_lt_div hE).mpr h₂) (by linarith only [hA]) (by linarith only [hB]))

end Bio.glucose_insulin_sdm_global_stability.Scale
