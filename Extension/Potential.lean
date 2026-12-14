import SDM.Tracked
import SDM.Linear

/-!
Allow a total derivative in a separation argument. On truncated signals
this derivative integrates to zero exactly, including the two boundary
strips. It only involves the signal and its first derivative.
-/
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability.Spectral
open Steps

lemma primitive_zero {x f : ℝ → ℝ} (hx : Test x) (hf : Continuous f) :
    Integrable (fun t => f (x t) * deriv x t) ∧
    (∫ t, f (x t) * deriv x t) = 0 := by
  have hg : Integrable (fun t => f (x t) * deriv x t) :=
    ((hf.comp hx.1.continuous).mul hx.derivative.1.continuous).integrable_of_hasCompactSupport
      hx.derivative.2.mul_left
  have he (t : ℝ) : HasDerivAt (prim f ∘ x) (f (x t) * deriv x t) t :=
    (prim_deriv hf _).comp _ (diff_smooth hx.1 t).hasDerivAt
  have hs : HasCompactSupport (prim f ∘ x) := hx.2.comp_left (by simp [prim])
  rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hs
  have h0 : Tendsto (prim f ∘ x) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (hs.filter_mono le_sup_left).symm
  have h1 : Tendsto (prim f ∘ x) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hs.filter_mono le_sup_right).symm
  exact ⟨hg,(integral_of_hasDerivAt_of_tendsto he hg h0 h1).trans (sub_self _)⟩

noncomputable def augmented {ι κ : Type} [Fintype κ] (A : κ → Row ι)
    (Q : κ → κ → ℝ) (f : ℝ → ℝ) (i : ι) (z : Key ι → ℝ) :=
  form A Q z - f (z (false,i,0)) * z (false,i,1)

lemma augmented_zero {ι κ : Type} [Fintype κ] (A : κ → Row ι)
    (Q : κ → κ → ℝ) (f : ℝ → ℝ) (i : ι) : augmented A Q f i 0 = 0 := by
  simp [augmented,form_zero]

lemma augmented_cont {ι κ : Type} [Fintype κ] (A : κ → Row ι)
    (Q : κ → κ → ℝ) {f : ℝ → ℝ} (hf : Continuous f) (i : ι) :
    Continuous (augmented A Q f i) :=
  (form_cont A Q).sub ((hf.comp (continuous_apply _)).mul (continuous_apply _))

lemma augmented_integral {ι κ : Type} [Fintype κ] {θ : ℝ} {A : κ → Row ι}
    {Q : κ → κ → ℝ} (h : NonnegativeSymbol θ A Q)
    {g : ι → ℝ → ℝ} (hg : ∀ i, Test (g i)) {f : ℝ → ℝ} (hf : Continuous f) (i : ι) :
    0 ≤ ∫ t, augmented A Q f i (sample θ g t) := by
  have hi : Integrable (density θ A Q g) := by
    let u := fun j t => observe (A j) (sample θ g t)
    have ht (j) : Test (u j) := (observe_fourier (A j) hg θ).1
    unfold density realForm
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      ((((ht j).1.continuous.mul (ht k).1.continuous).integrable_of_hasCompactSupport
        ((ht j).2.mul_right))).const_mul _
  have he (t : ℝ) : augmented A Q f i (sample θ g t) =
      density θ A Q g t - f (g i t) * deriv (g i) t := by
    unfold augmented
    rw [show sample θ g t (false,i,0) = g i t by norm_num [sample,takeD],
      show sample θ g t (false,i,1) = deriv (g i) t by norm_num [sample,takeD]]
    rfl
  obtain ⟨hj,hz⟩ := primitive_zero (hg i) hf
  simp_rw [he]
  rw [integral_sub hi hj,hz,sub_zero]
  exact integrated h hg

end Bio.glucose_insulin_sdm_global_stability.Spectral
