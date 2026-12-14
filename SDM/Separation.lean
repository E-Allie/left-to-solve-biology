import SDM.Cutoff

/-! The frequency condition rules out a strictly negative local density. -/
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

lemma observe_cont {ι : Type} (r : Row ι) : Continuous (observe r) := by
  induction r with
  | nil => exact continuous_const
  | cons a r ih =>
    exact (continuous_const.mul (continuous_apply a.2)).add ih

noncomputable def form {ι κ : Type} [Fintype κ] (A : κ → Row ι)
    (Q : κ → κ → ℝ) (z : Key ι → ℝ) : ℝ :=
  realForm Q (fun i => observe (A i) z)

lemma form_cont {ι κ : Type} [Fintype κ] (A : κ → Row ι) (Q : κ → κ → ℝ) :
    Continuous (form A Q) := by
  unfold form realForm
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((observe_cont (A i)).mul (observe_cont (A j)))

lemma form_zero {ι κ : Type} [Fintype κ] (A : κ → Row ι) (Q : κ → κ → ℝ) :
    form A Q 0 = 0 := by
  have h (r : Row ι) : observe r 0 = 0 := by
    induction r with
    | nil => rfl
    | cons a r ih => change a.1 * 0 + observe r 0 = 0; rw [mul_zero,ih,add_zero]
  simp [form, realForm, h]

lemma sample_cont {ι : Type} (θ : ℝ) {g : ι → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    Continuous (sample θ g) := by
  apply continuous_pi
  intro k
  exact (smooth_takeD (hg k.2.1) k.2.2).continuous.comp (continuous_id.sub continuous_const)

noncomputable def cut {ι : Type} (θ : ℝ) (g : ι → ℝ → ℝ) (T : ℝ) (i : ι) (x : ℝ) :=
  mask (T+θ) x * g i x

lemma offset_bounds (θ : ℝ) (hθ : 0 ≤ θ) (t : ℝ) (b : Bool) :
    |t| - θ ≤ |t - if b then θ else 0| ∧ |t - if b then θ else 0| ≤ |t|+θ := by
  cases b
  · simp [hθ]
  · simp only [if_true]
    have h := abs_sub_abs_le_abs_sub t θ
    rw [abs_of_nonneg hθ] at h
    exact ⟨h,(abs_sub t θ).trans_eq (by rw [abs_of_nonneg hθ])⟩

lemma cut_core {ι : Type} {θ : ℝ} (hθ : 0 ≤ θ) (g : ι → ℝ → ℝ) {t T : ℝ} (ht : |t| ≤ T) :
    sample θ (cut θ g T) t = sample θ g t := by
  funext k
  have h := mask_inside ((offset_bounds θ hθ t k.1).2.trans (add_le_add ht le_rfl))
  apply takeD_local
  filter_upwards [h] with s hs
  rw [cut, hs, one_mul]

lemma cut_zero {ι : Type} {θ : ℝ} (hθ : 0 ≤ θ) (g : ι → ℝ → ℝ) {t T : ℝ} (hT : 0 ≤ T)
    (ht : T+(2*θ+3) ≤ |t|) : sample θ (cut θ g T) t = 0 := by
  funext k
  let x := t - if k.1 then θ else 0
  have hx : T+θ+3 ≤ |x| := le_trans (by linarith) (offset_bounds θ hθ t k.1).1
  have h := mask_outside (add_nonneg hT hθ) hx
  have he : cut θ g T k.2.1 =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [h] with s hs
    rw [cut,hs,zero_mul]
  exact (takeD_local he k.2.2).trans (takeD_zero _ _)

lemma cut_bound {ι : Type} [Fintype ι] {θ : ℝ} (hθ : 0 ≤ θ)
    {g : ι → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    {B : ℝ} (hB : 0 < B) (hc : ∀ R x : ℝ, ∀ k : Fin 3, |takeD k (mask R) x| ≤ B)
    {b r : ℝ} (hb : 0 < b) (h : ∀ t, r ≤ |t| → ∀ i k, |takeD k (g i) t| ≤ b)
    {T t : ℝ} (ht : r+θ ≤ |t|) :
    ‖sample θ (cut θ g T) t‖ ≤ 4 * B * b := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 4 * B * b)).mpr
  intro k
  rw [Real.norm_eq_abs]
  have hy := (offset_bounds θ hθ t k.1).1
  exact product_takeD (mask_smooth (T+θ)) (hg k.2.1) (hc _ _) (h _ (by linarith) k.2.1) _

/-- An inequality for arbitrary complex amplitudes at every real frequency
and a strict state inequality are incompatible on a nonzero bounded motion.
The decay hypothesis only has to be checked when the loss tends to zero. -/
theorem separation {ι κ : Type} [Fintype ι] [Fintype κ] {θ : ℝ} (hθ : 0 ≤ θ)
    {A : κ → Row ι} {Q : κ → κ → ℝ} (hs : NonnegativeSymbol θ A Q)
    {g : ι → ℝ → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hb : ∃ b > 0, ∀ t i k, |takeD k (g i) t| ≤ b)
    (hu : UniformContinuous (density θ A Q g))
    (hl : ∀ t, density θ A Q g t ≤ 0)
    (hd : Decays (fun t => -density θ A Q g t) →
      ∀ b > 0, ∃ r ≥ (0:ℝ), ∀ t, r ≤ |t| → ∀ i k, |takeD k (g i) t| ≤ b) :
    ∀ t, density θ A Q g t = 0 := by
  have htest (T : ℝ) (ht : 0 ≤ T) (i : ι) : Test (cut θ g T i) :=
    mask_test (hg i) (add_nonneg ht hθ)
  let F := fun T => density θ A Q (cut θ g T)
  obtain ⟨B,hB,hb'⟩ := mask_bounds
  have he : ∀ t, -density θ A Q g t = 0 := by
    apply window_vanish (D := 2*θ+3) (by positivity) hu.neg
      (fun t => neg_nonneg.mpr (hl t)) F
    · intro T hT
      exact (form_cont A Q).comp (sample_cont θ (fun i => (htest T hT i).1))
    · exact fun T hT => integrated hs (htest T hT)
    · intro T _ t ht
      change form A Q (sample θ (cut θ g T) t) = - -form A Q (sample θ g t)
      rw [cut_core hθ _ ht,neg_neg]
    · intro T hT t ht
      change form A Q (sample θ (cut θ g T) t) = 0
      rw [cut_zero hθ _ hT ht,form_zero]
    · obtain ⟨b,hpos,hbound⟩ := hb
      obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Key ι → ℝ) (4*B*b)).exists_bound_of_continuousOn
        (form_cont A Q).continuousOn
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
        ((form_cont A Q).continuousAt (x := 0)) ε hε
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
      rw [form_zero, Real.dist_eq,sub_zero] at H
      exact (le_abs_self _).trans H.le
  exact fun t => neg_eq_zero.mp (he t)

end Bio.glucose_insulin_sdm_global_stability.Spectral
