import SDM.Grids

/-! Narrow equilibrium bounds from direct comparison with the feedback map.
All divisions here and below are real unless an integer type is shown. -/
namespace Bio.glucose_insulin_sdm_global_stability

lemma Scale.fixed_scalar {m : Model} (s : Scale m) : m.H s.E.1 = s.E.1 := by
  have h : m.secretion s.E.1 = m.c*s.E.2 := sub_eq_zero.mp s.eqm.2.2.2
  rw [Model.H,Model.drain,Model.J,h,mul_div_cancel_left₀ _ m.hc.ne',← s.rest,Scale.A,
    div_div_cancel₀ m.hb.ne']

lemma Scale.bracket {m : Model} (s : Scale m) {lo hi : ℝ}
    (hl : lo ≤ m.H lo) (hh : m.H hi ≤ hi) :
    lo ≤ s.E.1 ∧ s.E.1 ≤ hi := by
  constructor
  · by_contra! h
    exact h.not_ge (hl.trans ((m.Hanti h.le).trans_eq s.fixed_scalar))
  by_contra! h
  exact h.not_ge (s.fixed_scalar.symm.trans_le ((m.Hanti h.le).trans hh))

lemma Scale.rho_relation {m : Model} (s : Scale m) :
    (s.A-m.e)*m.c = (m.a*m.d)*(s.ρ/(1+s.ρ)) := by
  have h : m.secretion s.E.1 = m.c*s.E.2 := sub_eq_zero.mp s.eqm.2.2.2
  rw [m.ratio_secretion s.eqm.1] at h
  rw [s.rest]
  unfold Scale.ρ
  linarith only [congrArg (fun x => m.a*x) h]

lemma Scale.rho_bounds {m : Model} (s : Scale m) {l u r R : ℝ}
    (hlo : 0 < l) (h : l ≤ s.E.1 ∧ s.E.1 ≤ u) (hr : 0 ≤ r) (hR : 0 ≤ R)
    (h₁ : m.a*m.d*(r/(1+r)) ≤ (m.b/u-m.e)*m.c)
    (h₂ : (m.b/l-m.e)*m.c ≤ m.a*m.d*(R/(1+R))) :
    r ≤ s.ρ ∧ s.ρ ≤ R := by
  have hmin : m.b/u ≤ s.A := div_le_div_of_nonneg_left m.hb.le s.eqm.1 h.2
  have hmax : s.A ≤ m.b/l := div_le_div_of_nonneg_left m.hb.le hlo h.1
  have hlow := h₁.trans (mul_le_mul_of_nonneg_right
    (sub_le_sub hmin (le_refl m.e)) m.hc.le)
  have hhigh := (mul_le_mul_of_nonneg_right (sub_le_sub hmax (le_refl m.e)) m.hc.le).trans h₂
  have hp := s.posρ
  rw [s.rho_relation,mul_le_mul_iff_right₀ (mul_pos m.ha m.hd),
    div_le_div_iff₀ (by positivity) (by positivity)] at hlow hhigh
  constructor <;> linarith only [hlow,hhigh]

namespace Grid

lemma basal7 (s : Scale subject7) :
    872117/10000 ≤ s.E.1 ∧ s.E.1 ≤ 872119/10000 := by
  have h1 : ((872117/10000:ℝ)/subject7.α)^subject7.γ ≤ 583335/1000000 := by
    let x := (872117/10000:ℝ)/subject7.α
    have hx : 0 < x := by norm_num [x,subject7]
    have hh := Pade.upper (b := 31137/100000) (by norm_num) (by norm_num) hx
    rw [show subject7.γ = 3+(31137/100000:ℝ) by norm_num [subject7],
      Real.rpow_add hx,Real.rpow_ofNat]
    apply (mul_le_mul_of_nonneg_left hh (pow_nonneg hx.le 3)).trans
    norm_num [x,subject7,Pade.num,Pade.den]
  have h2 : 5833332/10000000 ≤ ((872119/10000:ℝ)/subject7.α)^subject7.γ := by
    let x := (872119/10000:ℝ)/subject7.α
    have hx : 0 < x := by norm_num [x,subject7]
    have hh := Pade.lower (b := 31137/100000) (by norm_num) (by norm_num) hx
    rw [show subject7.γ = 3+(31137/100000:ℝ) by norm_num [subject7],
      Real.rpow_add hx,Real.rpow_ofNat]
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (pow_nonneg hx.le 3))
    norm_num [x,subject7,Pade.num,Pade.den]
  apply s.bracket
  · have h := subject7.secretion_upper (by norm_num) h1
    rw [Model.H,le_div_iff₀ (subject7.drain_pos _)]
    dsimp only [Model.drain,Model.J,subject7] at h ⊢
    linarith only [h]
  have h := subject7.secretion_lower (by norm_num) (by norm_num) h2
  rw [Model.H,div_le_iff₀ (subject7.drain_pos _)]
  dsimp only [Model.drain,Model.J,subject7] at h ⊢
  linarith only [h]

lemma fifth_power {z : ℝ} (hz : 0 < z) : (z^subject27.γ)^5 = z^16 := by
  rw [← Real.rpow_mul_natCast hz.le,show subject27.γ * ((5:ℕ):ℝ) = ((16:ℕ):ℝ)
    by norm_num [subject27],Real.rpow_natCast]

lemma basal27 (s : Scale subject27) :
    86470013/1000000 ≤ s.E.1 ∧ s.E.1 ≤ 86470014/1000000 := by
  have h1 : ((86470013/1000000:ℝ)/subject27.α)^subject27.γ ≤ 139567962/1000000000 := by
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num [subject27]) _) (by norm_num)
      (show 5 ≠ (0:ℕ) by norm_num),fifth_power (by norm_num [subject27])]
    norm_num [subject27]
  have h2 : 139567961/1000000000 ≤ ((86470014/1000000:ℝ)/subject27.α)^subject27.γ := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) (Real.rpow_nonneg (by norm_num [subject27]) _)
      (show 5 ≠ (0:ℕ) by norm_num),fifth_power (by norm_num [subject27])]
    norm_num [subject27]
  apply s.bracket
  · have h := subject27.secretion_upper (by norm_num) h1
    rw [Model.H,le_div_iff₀ (subject27.drain_pos _)]
    dsimp only [Model.drain,Model.J,subject27] at h ⊢
    linarith only [h]
  have h := subject27.secretion_lower (by norm_num) (by norm_num) h2
  rw [Model.H,div_le_iff₀ (subject27.drain_pos _)]
  dsimp only [Model.drain,Model.J,subject27] at h ⊢
  linarith only [h]

end Grid
end Bio.glucose_insulin_sdm_global_stability
