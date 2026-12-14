import SDM.Spectral

/-! Finite linear combinations of translated functions and their first
two derivatives. Frequencies in the symbol are angular frequencies. -/
open MeasureTheory Set Topology FourierTransform
open scoped ContDiff FourierTransform SchwartzMap
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

lemma Test.plus {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) : Test (fun t => f t + g t) :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

lemma Test.scale {f : ℝ → ℝ} (hf : Test f) (c : ℝ) : Test (fun t => c*f t) :=
  ⟨contDiff_const.mul hf.1, hf.2.comp_left (g := fun x => c*x) (mul_zero _)⟩

lemma ft_plus {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) (ξ : ℝ) :
    ft (fun t => f t + g t) ξ = ft f ξ + ft g ξ := by
  have he : (fun t => ((f t + g t : ℝ) : ℂ)) =
      ⇑(hf.schwartz + hg.schwartz) := by
    funext t
    exact Complex.ofReal_add _ _
  unfold ft
  rw [he,← SchwartzMap.fourier_coe,FourierTransform.fourier_add]
  rfl

lemma ft_scale (f : ℝ → ℝ) (c ξ : ℝ) :
    ft (fun t => c * f t) ξ = (c:ℂ) * ft f ξ := by
  unfold ft
  rw [Real.fourier_real_eq,Real.fourier_real_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [Circle.smul_def,smul_eq_mul, Complex.ofReal_mul]
  ring

abbrev Key (ι : Type) := Bool × ι × Fin 3
abbrev Row (ι : Type) := List (ℝ × Key ι)

noncomputable def takeD (k : Fin 3) (f : ℝ → ℝ) : ℝ → ℝ :=
  (deriv (𝕜 := ℝ) (F := ℝ))^[k.val] f

lemma takeD_test {f : ℝ → ℝ} (hf : Test f) (k : Fin 3) : Test (takeD k f) := by
  fin_cases k
  · exact hf
  · exact hf.derivative
  · exact hf.derivative.derivative

lemma ft_takeD {f : ℝ → ℝ} (hf : Test f) (k : Fin 3) (ξ : ℝ) :
    ft (takeD k f) ξ = (Complex.I * ↑(2*Real.pi*ξ)) ^ (k.val) * ft f ξ := by
  fin_cases k
  · change ft f ξ = _ ^ (0:ℕ) * _
    rw [pow_zero, one_mul]
  · change ft (deriv f) ξ = _ ^ (1:ℕ) * _
    rw [pow_one, ft_deriv hf]
  · change ft (deriv (deriv f)) ξ = _ ^ (2:ℕ) * _
    simp only [ft_deriv hf.derivative, ft_deriv hf, sq, mul_assoc]

noncomputable def sample {ι : Type} (θ : ℝ) (g : ι → ℝ → ℝ) (t : ℝ) (k : Key ι) : ℝ :=
  takeD k.2.2 (g k.2.1) (t - if k.1 then θ else 0)

noncomputable def wave {ι : Type} (θ σ : ℝ) (z : ι → ℂ) (k : Key ι) : ℂ :=
  Complex.exp (-Complex.I * σ * ↑(if k.1 then θ else (0:ℝ))) *
    ((Complex.I * σ) ^ k.2.2.val * z k.2.1)

noncomputable def observe {ι : Type} (r : Row ι) (a : Key ι → ℝ) : ℝ :=
  (r.map fun z => z.1 * a z.2).sum

noncomputable def symbol {ι : Type} (r : Row ι) (a : Key ι → ℂ) : ℂ :=
  (r.map fun z => (z.1:ℂ) * a z.2).sum

lemma observe_fourier {ι : Type} (r : Row ι) {g : ι → ℝ → ℝ} (hg : ∀ i, Test (g i))
    (θ : ℝ) :
    Test (fun t => observe r (sample θ g t)) ∧
    ∀ ξ, ft (fun t => observe r (sample θ g t)) ξ =
      symbol r (wave θ (2*Real.pi*ξ) (fun i => ft (g i) ξ)) := by
  induction r with
  | nil =>
    have hz : Test (fun _ : ℝ => (0:ℝ)) := ⟨contDiff_const,HasCompactSupport.zero⟩
    simp only [observe, symbol, List.map_nil, List.sum_nil]
    refine ⟨hz,?_⟩
    intro ξ
    rw [ft,Real.fourier_real_eq]
    simp
  | cons z r ih =>
    obtain ⟨c,k⟩ := z
    have hf := ((takeD_test (hg k.2.1) k.2.2).shift (if k.1 then θ else 0)).scale c
    have hobs (a : Key ι → ℝ) : observe ((c,k)::r) a = c*a k + observe r a := by
      simp [observe]
    have hs (a : Key ι → ℂ) : symbol ((c,k)::r) a = (c:ℂ)*a k + symbol r a := by
      simp [symbol]
    simp only [hobs,hs]
    refine ⟨hf.plus ih.1,?_⟩
    intro ξ
    change Test (fun t => c * sample θ g t k) at hf
    rw [ft_plus hf ih.1,ft_scale,ih.2]
    simp only [sample,ft_shift,ft_takeD (hg k.2.1),wave]

def NonnegativeSymbol {ι κ : Type} [Fintype κ] (θ : ℝ) (A : κ → Row ι)
    (Q : κ → κ → ℝ) : Prop :=
  ∀ (σ : ℝ) (z : ι → ℂ), 0 ≤ complexForm Q (fun i => symbol (A i) (wave θ σ z))

noncomputable def density {ι κ : Type} [Fintype κ] (θ : ℝ) (A : κ → Row ι)
    (Q : κ → κ → ℝ) (g : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  realForm Q (fun i => observe (A i) (sample θ g t))

theorem integrated {ι κ : Type} [Fintype κ] {θ : ℝ} {A : κ → Row ι}
    {Q : κ → κ → ℝ} (h : NonnegativeSymbol θ A Q)
    {g : ι → ℝ → ℝ} (hg : ∀ i, Test (g i)) :
    0 ≤ ∫ t, density θ A Q g t := by
  let f := fun i t => observe (A i) (sample θ g t)
  have hf (i) : Test (f i) := (observe_fourier (A i) hg θ).1
  change 0 ≤ ∫ t, realForm Q (fun i => f i t)
  rw [← parseval Q f hf]
  apply integral_nonneg
  intro ξ
  have he (i) : ft (f i) ξ = symbol (A i) (wave θ (2*Real.pi*ξ) (fun j => ft (g j) ξ)) :=
    (observe_fourier (A i) hg θ).2 ξ
  simp_rw [he]
  exact h _ _

end Bio.glucose_insulin_sdm_global_stability.Spectral
