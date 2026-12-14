import SDM.Angles

/-! A fully rational frequency margin for the shorter delay intervals. -/
open Real
namespace Bio.glucose_insulin_sdm_global_stability.Grid
open Spectral

noncomputable def factor (w σ : ℝ) : ℂ := 1+(w:ℂ)*(Complex.I*σ)

lemma factor_sq (w σ : ℝ) : ‖factor w σ‖^2 = 1 + (w*|σ|)^2 := by
  have he : factor w σ = 1+Complex.I*(w*σ : ℝ) := by
    unfold factor
    push_cast
    ring
  rw [he,Scale.norm_factor,mul_pow,mul_pow,sq_abs]

lemma small_factor {w σ l u b : ℝ} (hw : 0 ≤ w) (hwu : w ≤ u) (hs : |σ| ≤ l)
    (hb : 0 < b) (h : 1+(u*l)^2 ≤ b^2) : ‖factor w σ‖ ≤ b := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hb.le (by decide : 2 ≠ (0:ℕ)),factor_sq]
  have hl := (abs_nonneg _).trans hs
  exact le_trans (add_le_add le_rfl (pow_le_pow_left₀ (mul_nonneg hw (abs_nonneg _))
    (mul_le_mul hwu hs (abs_nonneg _) (hw.trans hwu)) 2)) h

lemma large_factor {w σ l u b : ℝ} (hw : 0 ≤ u) (hwu : u ≤ w) (hl : 0 ≤ l)
    (hs : l ≤ |σ|) (hb : 0 < b) (h : b^2 ≤ 1+(u*l)^2) : b ≤ ‖factor w σ‖ := by
  rw [← pow_le_pow_iff_left₀ hb.le (norm_nonneg _) (by decide : 2 ≠ (0:ℕ)),factor_sq]
  exact h.trans (add_le_add le_rfl (pow_le_pow_left₀ (mul_nonneg hw hl)
    (mul_le_mul hwu hs hl (hw.trans hwu)) 2))

lemma cos_floor {x : ℝ} (h : |x| ≤ 1741/1000) : -(171/1000) ≤ Real.cos x := by
  have he : Real.cos |x| = Real.cos x := by
    rcases le_total 0 x with h'|h'
    · rw [abs_of_nonneg h']
    rw [abs_of_nonpos h',Real.cos_neg]
  rw [← he]
  rcases le_total |x| (π/2) with h1|h1
  · exact le_trans (by norm_num) (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [abs_nonneg x,Real.pi_pos]) h1)
  have h2 : |Real.sin (π/2-|x|)| ≤ abs (π/2-|x|) := Real.abs_sin_le_abs
  rw [Real.sin_pi_div_two_sub,abs_of_nonpos (sub_nonpos.mpr h1)] at h2
  linarith only [h,h2,neg_le_abs (Real.cos |x|),Real.pi_gt_d6]

lemma gain_norm (p : Loop) (σ : ℝ) : ‖p.filterGain σ‖ * ‖factor p.W σ‖ = p.K := by
  have hd : 0 < ‖factor p.W σ‖ := one_pos.trans_le (p.denom_bound σ)
  change ‖(p.K:ℂ) * Complex.exp (-Complex.I * σ * p.θ) / factor p.W σ‖ * _ = _
  have he : (-Complex.I * (σ:ℂ)*p.θ).re = 0 := by simp
  rw [norm_div,div_mul_cancel₀ _ hd.ne',norm_mul,Complex.norm_exp,he,
    Real.exp_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p.hK]

lemma projection (p : Loop) (σ : ℝ) :
    1-p.w*p.W*σ^2 + p.K*Real.cos (σ*p.θ) ≤ ‖p.char σ‖ * ‖factor p.W σ‖ := by
  rw [← norm_mul]
  apply le_trans _ (Complex.re_le_norm _)
  have hd : factor p.W σ ≠ 0 := norm_pos_iff.mp (one_pos.trans_le (p.denom_bound σ))
  have he : p.char σ * factor p.W σ =
      factor p.w σ * factor p.W σ + p.K * Complex.exp (-Complex.I * σ * p.θ) := by
    change (factor p.w σ + ((p.K:ℂ)*Complex.exp _ / factor p.W σ)) * _ = _
    rw [add_mul,div_mul_cancel₀ _ hd]
  rw [he]
  simp [factor,Complex.exp_re,neg_mul]
  linarith

lemma short_margin (p : Loop) {a b l u k K L H z : ℝ}
    (hθ : p.θ ≤ 1527/1000)
    (ha : 0 < a) (hl : 0 < l) (hL : 0 < L) (hH : 1/5 < H) (hz : 0 < z)
    (hw : a ≤ p.w) (hw' : p.w ≤ b) (hW : l ≤ p.W) (hW' : p.W ≤ u)
    (hk : k ≤ p.K) (hK : p.K ≤ K)
    (l₁ : 1+(b*(86/100))^2 ≤ L^2) (l₂ : 1+(u*(86/100))^2 ≤ (101/100:ℝ)^2)
    (l₃ : (L+1/5)* (101/100) ≤ k)
    (h₁ : H^2 ≤ 1+(a*(114/100))^2) (h₂ : z^2 ≤ 1+(l*(114/100))^2)
    (h₃ : K ≤ (H-1/5)*z)
    (m₁ : 1+(u*(114/100))^2 ≤ (11/10:ℝ)^2)
    (m₂ : 1-b*u*(114/100)^2-K*(171/1000) ≥ (11/10)*(1/5)) :
    ∀ σ, 1/5 ≤ ‖p.char σ‖ := by
  intro σ
  have hden : 0 < ‖factor p.W σ‖ := one_pos.trans_le (p.denom_bound σ)
  have hH0 : 0 < H := lt_trans (by norm_num) hH
  have hh := gain_norm p σ
  have hsum : p.char σ = factor p.w σ + p.filterGain σ := rfl
  rcases le_total |σ| (86/100) with h|h
  · have hx := small_factor p.hw.le hw' h hL l₁
    have hy := small_factor p.hW.le hW' h (by norm_num) l₂
    have hsub : ‖p.filterGain σ‖ ≤ ‖p.char σ‖ + ‖factor p.w σ‖ := by
      simpa only [hsum,add_sub_cancel_left] using norm_sub_le (p.char σ) (factor p.w σ)
    apply le_of_mul_le_mul_right _ hden
    have he := mul_le_mul_of_nonneg_right (hsub.trans (add_le_add le_rfl hx)) hden.le
    linarith only [he,hh,hk,l₃,mul_le_mul_of_nonneg_left hy
      (show 0 ≤ L+1/5 by positivity)]
  rcases le_total (114/100) |σ| with h'|h'
  · have hx := large_factor ha.le hw (by norm_num) h' hH0 h₁
    have hy := large_factor hl.le hW (by norm_num) h' hz h₂
    have hsub : ‖factor p.w σ‖ ≤ ‖p.char σ‖ + ‖p.filterGain σ‖ := by
      simpa only [hsum,add_sub_cancel_right] using norm_sub_le (p.char σ) (p.filterGain σ)
    apply le_of_mul_le_mul_right _ hden
    have he := mul_le_mul_of_nonneg_right (hx.trans hsub) hden.le
    linarith only [he,hh,hK,h₃,mul_le_mul_of_nonneg_left hy (sub_pos.mpr hH).le]
  have hy := small_factor p.hW.le hW' h' (by norm_num) m₁
  have hangle : |σ*p.θ| ≤ 1741/1000 := by
    rw [abs_mul,abs_of_nonneg p.hθ]
    exact (mul_le_mul h' hθ p.hθ (by norm_num)).trans (by norm_num)
  have hx : p.w*p.W*σ^2 ≤ b*u*(114/100)^2 := by
    rw [← sq_abs]
    have w := p.hw
    have W := p.hW
    have hb := w.trans_le hw'
    have hu := W.trans_le hW'
    gcongr
  apply le_of_mul_le_mul_right _ hden
  linarith only [projection p σ,hy,hx,m₂,hK,
    mul_le_mul_of_nonneg_left (cos_floor hangle) p.hK.le]

end Bio.glucose_insulin_sdm_global_stability.Grid
