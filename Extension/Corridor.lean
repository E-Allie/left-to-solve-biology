import Extension.RangeSlope

/-!
A dimensionless corridor covering a box of parameters around fit 13.
This is a sufficient condition for the equation. Times are in minutes.
-/
open Set Real Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

structure Corridor (m : Model) : Prop where
  aL : 105/1000000 ≤ m.a
  aH : m.a ≤ 13/100000
  bH : m.b ≤ (288/100000)*m.α
  cL : 81/1000 ≤ m.c
  cH : m.c ≤ 1/10
  dL : 202 ≤ m.d
  dH : m.d ≤ 248
  eL : 79/10000 ≤ m.e
  gL : 13/5 ≤ m.γ
  gH : m.γ ≤ 16/5

noncomputable def ceiling (m : Model) := (29/100)*m.α

lemma Corridor.lower {m : Model} (h : Corridor m) :
    7/3 ≤ m.secretion (m.α/4) := by
  have hp := m.hα
  have hx : (m.α/4/m.α) = 1/4 := by field_simp
  have he : (117/10000:ℝ) ≤ ((1/4:ℝ)^(16/5:ℝ)) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num) _)
      (show 5 ≠ (0:ℕ) by decide),← Real.rpow_mul_natCast (by norm_num),
      show (16/5:ℝ)*((5:ℕ):ℝ) = ((16:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  have hl : 117/10000 ≤ (m.α/4/m.α)^m.γ := by
    rw [hx]
    exact he.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h.gH)
  apply le_trans _ (m.secretion_lower (by positivity) (by norm_num) hl)
  apply le_trans _ (mul_le_mul_of_nonneg_right h.dL (by norm_num))
  norm_num

lemma Corridor.upper {m : Model} (h : Corridor m) : m.secretion m.ceiling ≤ 96/10 := by
  have hp := m.hα
  have hx : m.ceiling/m.α = 29/100 := by unfold ceiling;field_simp
  have he : ((29/100:ℝ)^(13/5:ℝ)) ≤ (401/10000:ℝ) := by
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (show 5 ≠ (0:ℕ) by decide),← Real.rpow_mul_natCast (by norm_num),
      show (13/5:ℝ)*((5:ℕ):ℝ) = ((13:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    norm_num
  have hu : (m.ceiling/m.α)^m.γ ≤ 401/10000 := by
    rw [hx]
    exact (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h.gL).trans he
  apply (m.secretion_upper (by unfold ceiling;positivity) hu).trans
  exact (mul_le_mul_of_nonneg_right h.dH (by norm_num)).trans (by norm_num)

lemma Corridor.gain {m : Model} (h : Corridor m) {τ : ℝ} (hτ : 0 ≤ τ) (hu : τ ≤ 20) :
    m.γ*m.a*m.secretion m.ceiling*τ < m.c := by
  have ha := mul_le_mul h.gH h.aH m.ha.le (by norm_num)
  have hb := mul_le_mul ha h.upper (m.secretion_nn _) (by norm_num)
  exact (mul_le_mul hb hu hτ (by norm_num)).trans_lt (lt_of_lt_of_le (by norm_num) h.cL)

lemma Corridor.negative {m : Model} (h : Corridor m) {g i : ℝ} (hg : m.ceiling ≤ g)
    (hi : 20 ≤ i) : m.b-m.e*g-m.a*g*i ≤ -(m.α/50000) := by
  have hA := m.hα
  unfold ceiling at hg
  have h0 : 0 ≤ g := le_trans (by positivity) hg
  have h1 := mul_le_mul h.eL hg (by positivity) m.he.le
  have h2 := mul_le_mul (mul_le_mul h.aL hg (by positivity) m.ha.le)
    hi (by norm_num) (mul_nonneg m.ha.le h0)
  linarith only [h1,h2,h.bH]

lemma Corridor.basal {m : Model} (h : Corridor m) (E : ℝ × ℝ) (hE : m.Eqm E) :
    E.1 < m.ceiling := by
  by_contra! hg
  have he : m.α/4 ≤ E.1 :=
    le_trans (by unfold ceiling;linarith only [m.hα]) hg
  have hs : m.secretion E.1 = m.c * E.2 := sub_eq_zero.mp hE.2.2.2
  have h1 := (h.lower.trans (m.secretion_mono he)).trans_eq hs
  have h2 := mul_le_mul_of_nonneg_right h.cH hE.2.1.le
  have hn := h.negative hg (show 20 ≤ E.2 by linarith only [h1,h2])
  linarith only [hn,hE.2.2.1,m.hα]

end Bio.glucose_insulin_sdm_global_stability.Model
