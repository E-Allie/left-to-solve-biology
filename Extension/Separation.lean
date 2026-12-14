import Extension.Potential

/-! Separation with an exact derivative removed before estimating the strips. -/
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

theorem separation_with_primitive {ι κ : Type} [Fintype ι] [Fintype κ]
    {θ : ℝ} (hθ : 0 ≤ θ) {A : κ → Row ι} {Q : κ → κ → ℝ}
    (hs : NonnegativeSymbol θ A Q) {H : ℝ → ℝ} (hH : Continuous H) (j : ι)
    {g : ι → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hb : ∃ b > 0, ∀ t i k, |takeD k (g i) t| ≤ b)
    {f : ℝ → ℝ} (he : ∀ t, augmented A Q H j (sample θ g t) = f t)
    (hu : UniformContinuous f) (hl : ∀ t, f t ≤ 0)
    (hd : Decays (fun t => -f t) →
      ∀ b > 0, ∃ r ≥ (0:ℝ), ∀ t, r ≤ |t| → ∀ i k, |takeD k (g i) t| ≤ b) :
    ∀ t, f t = 0 := by
  have htest (T : ℝ) (ht : 0 ≤ T) (i : ι) : Test (cut θ g T i) :=
    mask_test (hg i) (add_nonneg ht hθ)
  let F := fun T => fun t => augmented A Q H j (sample θ (cut θ g T) t)
  obtain ⟨B,hB,hb'⟩ := mask_bounds
  have he : ∀ t, -f t = 0 := by
    apply window_vanish (D := 2*θ+3) (by positivity) hu.neg
      (fun t => neg_nonneg.mpr (hl t)) F
    · intro T hT
      exact (augmented_cont A Q hH j).comp (sample_cont θ (fun i => (htest T hT i).1))
    · exact fun T hT => augmented_integral hs (htest T hT) hH j
    · intro T _ t ht
      change augmented A Q H j (sample θ (cut θ g T) t) = - -f t
      rw [cut_core hθ _ ht,neg_neg,he]
    · intro T hT t ht
      change augmented A Q H j (sample θ (cut θ g T) t) = 0
      rw [cut_zero hθ _ hT ht,augmented_zero]
    · obtain ⟨b,hpos,hbound⟩ := hb
      obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Key ι → ℝ) (4*B*b)).exists_bound_of_continuousOn
        (augmented_cont A Q hH j).continuousOn
      refine ⟨C,?_⟩
      intro T _ t _
      have hcut : ‖sample θ (cut θ g T) t‖ ≤ 4*B*b :=
        cut_bound hθ hg hB hb' hpos (r := -θ) (fun s _ => hbound s)
          (by linarith [abs_nonneg t])
      have hall := hC _ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hcut))
      rw [Real.norm_eq_abs] at hall
      exact (le_abs_self _).trans hall
    · intro h ε hε
      obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp
        ((augmented_cont A Q hH j).continuousAt (x := 0)) ε hε
      let b := δ/2/(4*B)
      have hpos : 0 < b := by dsimp [b]; positivity
      obtain ⟨r,hr,hr'⟩ := hd h b hpos
      refine ⟨r+θ,add_nonneg hr hθ,?_⟩
      intro T ht t ht'
      have hcut := cut_bound (T := T) hθ hg hB hb' hpos hr' (ht.trans ht')
      have heq : 4*B*b = δ/2 := mul_div_cancel₀ _ (by positivity)
      rw [heq] at hcut
      have H := hc (show dist (sample θ (cut θ g T) t) 0 < δ by
        rw [dist_zero_right]; exact hcut.trans_lt (half_lt_self hδ))
      rw [augmented_zero, Real.dist_eq,sub_zero] at H
      exact (le_abs_self _).trans H.le
  exact fun t => neg_eq_zero.mp (he t)

end Bio.glucose_insulin_sdm_global_stability.Spectral
