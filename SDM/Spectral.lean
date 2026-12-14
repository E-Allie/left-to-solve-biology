import Mathlib

/-! A real quadratic integral inequality via the scalar Plancherel identity. -/
open Set Filter Topology MeasureTheory FourierTransform
open scoped ContDiff SchwartzMap FourierTransform ComplexConjugate InnerProductSpace
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

def Test (f : ℝ → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f
noncomputable def ft (f : ℝ → ℝ) := 𝓕 (fun x => (f x : ℂ))

lemma Test.derivative {f : ℝ → ℝ} (hf : Test f) : Test (deriv f) :=
  ⟨ContDiff.deriv' (by simpa using hf.1), hf.2.deriv⟩

lemma Test.shift {f : ℝ → ℝ} (hf : Test f) (a : ℝ) : Test (fun t => f (t-a)) :=
  ⟨hf.1.comp (contDiff_id.sub contDiff_const),hf.2.comp_homeomorph (Homeomorph.subRight a)⟩

lemma Test.complexify {f : ℝ → ℝ} (hf : Test f) :
    ContDiff ℝ ∞ (fun t => (f t : ℂ)) ∧ HasCompactSupport (fun t => (f t : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp hf.1,hf.2.comp_left (g := Complex.ofReal) Complex.ofReal_zero⟩

noncomputable def Test.schwartz {f : ℝ → ℝ} (hf : Test f) : 𝓢(ℝ,ℂ) :=
  hf.complexify.2.toSchwartzMap hf.complexify.1

lemma Test.ft_eq {f : ℝ → ℝ} (hf : Test f) : ft f = (fun ξ => (𝓕 hf.schwartz : 𝓢(ℝ,ℂ)) ξ) := rfl

lemma ft_deriv {f : ℝ → ℝ} (hf : Test f) (ξ : ℝ) :
    ft (deriv f) ξ = Complex.I * ↑(2 * Real.pi * ξ) * ft f ξ := by
  let g : ℝ → ℂ := fun t => (f t : ℂ)
  have hd : deriv g = fun t => Complex.ofReal (deriv f t) := by
    funext t
    exact ((hf.1.differentiable (by simp) t).hasDerivAt.ofReal_comp).deriv
  have h1 : Integrable g := hf.schwartz.integrable
  have h2 : Integrable (deriv g) := by rw [hd]; exact hf.derivative.schwartz.integrable
  have h := congrFun (Real.fourier_deriv h1 (hf.complexify.1.differentiable (by simp)) h2) ξ
  rw [hd,smul_eq_mul] at h
  unfold ft
  rw [h]
  dsimp [g]
  push_cast
  ring

lemma ft_shift (f : ℝ → ℝ) (a ξ : ℝ) :
    ft (fun t => f (t-a)) ξ =
      Complex.exp (-Complex.I * ↑(2*Real.pi*ξ) * a) * ft f ξ := by
  have h := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (fun x => (f x : ℂ)) (-a)) ξ
  simp only [Fourier.fourierIntegral_def,Function.comp_apply,← sub_eq_add_neg] at h
  unfold ft
  rw [Real.fourier_real_eq,Real.fourier_real_eq,h]
  rw [Circle.smul_def, Real.fourierChar_apply,smul_eq_mul]
  congr 2
  push_cast
  ring

lemma schwartz_product (f g : 𝓢(ℝ,ℂ)) :
    Integrable (fun t => inner ℂ (f t) (g t)) := by
  simp only [RCLike.inner_apply]
  exact (g.memLp 2).integrable_mul (f.memLp 2).star

lemma parseval_pair {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) :
    Integrable (fun ξ => (conj (ft f ξ) * ft g ξ).re) ∧
    (∫ ξ, (conj (ft f ξ) * ft g ξ).re) = ∫ t, f t * g t := by
  rw [hf.ft_eq,hg.ft_eq]
  have h₁ := schwartz_product (𝓕 hf.schwartz) (𝓕 hg.schwartz)
  have h₂ := schwartz_product hf.schwartz hg.schwartz
  have heq := SchwartzMap.integral_inner_fourier_fourier hf.schwartz hg.schwartz
  have hh := ((integral_re h₁).trans (congrArg RCLike.re heq)).trans (integral_re h₂).symm
  simp only [RCLike.inner_apply'] at h₁ hh
  refine ⟨h₁.re,hh.trans ?_⟩
  apply integral_congr_ae
  filter_upwards with t
  change (conj (f t : ℂ) * (g t : ℂ)).re = _
  simp

noncomputable def realForm {κ : Type} [Fintype κ] (Q : κ → κ → ℝ) (z : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, Q i j * (z i * z j)

noncomputable def complexForm {κ : Type} [Fintype κ] (Q : κ → κ → ℝ) (z : κ → ℂ) : ℝ :=
  ∑ i, ∑ j, Q i j * (conj (z i) * z j).re

lemma integral_double {κ : Type} [Fintype κ] (f : κ → κ → ℝ → ℝ)
    (hf : ∀ i j, Integrable (f i j)) :
    (∫ t, ∑ i, ∑ j, f i j t) = ∑ i, ∑ j, ∫ t, f i j t := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact integral_finsetSum _ (fun j _ => hf i j)

lemma parseval {κ : Type} [Fintype κ] (Q : κ → κ → ℝ) (F : κ → ℝ → ℝ)
    (hf : ∀ i, Test (F i)) :
    (∫ ξ, complexForm Q (fun i => ft (F i) ξ)) = ∫ t, realForm Q (fun i => F i t) := by
  unfold complexForm realForm
  let g := fun i j ξ => Q i j * (conj (ft (F i) ξ) * ft (F j) ξ).re
  let f := fun i j t => Q i j * (F i t * F j t)
  have hg (i j) : Integrable (g i j) := (parseval_pair (hf i) (hf j)).1.const_mul _
  have he (i j) : Integrable (f i j) :=
    ((((hf i).1.continuous.mul (hf j).1.continuous).integrable_of_hasCompactSupport
      ((hf i).2.mul_right))).const_mul _
  rw [integral_double g hg,integral_double f he]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [g,f]
  rw [integral_const_mul,integral_const_mul,(parseval_pair (hf i) (hf j)).2]

end Bio.glucose_insulin_sdm_global_stability.Spectral
