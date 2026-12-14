import SDM.FeedbackBounds

/-!
Independent short-delay bounds for the first interval of fit 27.
-/
open Real
namespace Bio.glucose_insulin_sdm_global_stability.Grid

lemma curvature_bound {m : Model} {s : Scale m} {a b k : ℝ}
    (ha : 0 ≤ a) (hl : a ≤ s.ρ) (hu : s.ρ ≤ b) (hk : s.K ≤ k)
    (hγ : m.γ*(35/1000) ≤ 116/1000) (hb : b*(9/8) ≤ 1)
    (hc : k*(m.γ*(1+b)^2*(9/8)*(1-a*(885/1000)))/(1+a*(885/1000))^3 ≤ 8)
    (t : ℝ) (ht : |t| ≤ 35/1000) : |s.K*curvature s t| ≤ 8 := by
  have h : |m.γ*t| ≤ 116/1000 := by
    rw [abs_mul,abs_of_pos m.hγ]
    exact (mul_le_mul_of_nonneg_left ht m.hγ.le).trans hγ
  obtain ⟨he,he'⟩ := exp_control h
  have hρ := s.posρ
  have hE := Real.exp_pos (m.γ*t)
  have hT : a*(885/1000) ≤ s.ρ*Real.exp (m.γ*t) := mul_le_mul hl he (by norm_num) hρ.le
  have hT' := (mul_le_mul hu he' hE.le (hρ.le.trans hu)).trans hb
  have hn := sub_nonneg.mpr hT'
  have hn' := sub_nonneg.mpr (hT.trans hT')
  have hp := m.hγ
  have hK := s.posK
  have hK' := hK.trans_le hk
  have hB := hρ.trans_le hu
  unfold curvature
  rw [abs_of_nonneg (by positivity),← mul_div_assoc]
  apply le_trans _ hc
  gcongr

lemma local_loss {m : Model} (s : Scale m) (hc : ∀ t, |t| ≤ 35/1000 → |s.K*curvature s t| ≤ 8)
    (x : ℝ) (hx : |x| ≤ 35/1000) (hn : x ≠ 0) :
    2 * (((1-Real.exp (-x))-x)^2 + s.K^2 * (s.feedback x-x)^2) < (1/5:ℝ)^2*x^2 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (first_remainder hx) 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) (gain_remainder s hc hx) 2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,mul_pow,sq_abs] at h1
  rw [sq_abs,mul_pow] at h2
  rw [sq_abs] at h3
  linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 (sq_nonneg x),sq_pos_of_ne_zero hn]

theorem short_data27 :
    critical27.ShortData (82/100*critical27.firstDelay) (966/1000) (1034/1000) (35/1000) := by
  have h := profile27 critical27
  refine ⟨by norm_num,by norm_num,smallRange27,small_log,?_,?_⟩
  · apply local_loss
    apply curvature_bound (val_nn _) h.rmin h.rmax box27.Ku
    all_goals norm_num [subject27,val,unit,gridG27]
  intro τ ht hu
  have hθ : (critical27.loop ht).θ ≤ 1527/1000 := by
    apply (scaled_phase critical27 hu).trans
    linarith only [phase27.2]
  apply short_margin (L := 243/100) (H := 306/100) (z := 1) _ hθ
    _ _ _ _ _ box27.wl box27.wu box27.Wl box27.Wu box27.Kl box27.Ku
  all_goals norm_num

end Bio.glucose_insulin_sdm_global_stability.Grid
