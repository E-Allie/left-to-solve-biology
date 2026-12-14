import SDM.Oscillator

/-! Integrals of velocity over the moving delay interval. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Oscillator.Motion
open Steps

lemma cv2 {o : Oscillator} {τ : ℝ} (u : o.Motion τ) : Continuous (fun s => u.v s ^ 2) := u.cv.pow 2
lemma cwv {o : Oscillator} {τ : ℝ} (u : o.Motion τ) : Continuous (fun s => s * u.v s ^ 2) := continuous_id.mul u.cv2

noncomputable def cost {o : Oscillator} {τ : ℝ} (u : o.Motion τ) (t : ℝ) : ℝ :=
  prim (fun s => u.v s ^ 2) t - prim (fun s => u.v s ^ 2) (t - τ)

noncomputable def memory {o : Oscillator} {τ : ℝ} (u : o.Motion τ) (t : ℝ) : ℝ :=
  prim (fun s => s * u.v s ^ 2) t - prim (fun s => s * u.v s ^ 2) (t - τ)
    - (t - τ) * u.cost t

lemma prim_sub {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    prim g b - prim g a = ∫ s in a..b, g s := by
  unfold prim
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 a) (hg.intervalIntegrable a b), add_sub_cancel_left]

lemma cost_eq {o : Oscillator} {τ : ℝ} (u : o.Motion τ) (t : ℝ) : u.cost t = ∫ s in (t - τ)..t, u.v s ^ 2 :=
  prim_sub u.cv2 _ _

lemma cost_nn {o : Oscillator} {τ : ℝ} (u : o.Motion τ) (hτ : 0 ≤ τ) (t : ℝ) : 0 ≤ u.cost t := by
  rw [u.cost_eq]
  exact intervalIntegral.integral_nonneg (by linarith) (fun s _ => sq_nonneg (u.v s))

lemma memory_eq {o : Oscillator} {τ : ℝ} (u : o.Motion τ) (t : ℝ) :
    u.memory t = ∫ s in (t - τ)..t, (s - (t - τ)) * u.v s ^ 2 := by
  have hv := u.cv2.intervalIntegrable (μ := MeasureTheory.volume) (t - τ) t
  have hv' := u.cwv.intervalIntegrable
    (μ := MeasureTheory.volume) (t - τ) t
  unfold memory
  rw [prim_sub u.cwv, u.cost_eq, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hv' (hv.const_mul (t - τ))]
  apply intervalIntegral.integral_congr
  intro s _
  ring

lemma memory_bounds {o : Oscillator} {τ : ℝ} (u : o.Motion τ) (hτ : 0 ≤ τ) (t : ℝ) :
    0 ≤ u.memory t ∧ u.memory t ≤ τ * u.cost t := by
  rw [u.memory_eq, u.cost_eq, ← intervalIntegral.integral_const_mul]
  have ht : t - τ ≤ t := by linarith
  constructor
  · exact intervalIntegral.integral_nonneg ht fun s hs =>
      mul_nonneg (sub_nonneg.mpr hs.1) (sq_nonneg _)
  · apply intervalIntegral.integral_mono_on ht
      (((continuous_id.sub continuous_const).mul u.cv2).intervalIntegrable _ _)
      ((continuous_const.mul u.cv2).intervalIntegrable _ _)
    intro s hs
    change (s - (t - τ)) * u.v s ^ 2 ≤ τ * u.v s ^ 2
    exact mul_le_mul_of_nonneg_right (by linarith [hs.2]) (sq_nonneg _)

lemma cost_upper {o : Oscillator} {τ : ℝ} (u : o.Motion τ) (hτ : 0 ≤ τ) {r : ℝ} (h : ∀ s ∈ Icc 0 τ, |u.v s| < r) :
    u.cost τ ≤ τ * r ^ 2 := by
  rw [u.cost_eq, sub_self]
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hτ
    (u.cv2.intervalIntegrable 0 τ)
    (intervalIntegrable_const (c := r ^ 2)) (fun s hs => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h s hs).le 2)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle

lemma memory_deriv {o : Oscillator} {τ : ℝ} (u : o.Motion τ) (t : ℝ) :
    HasDerivAt u.memory (τ * u.v t ^ 2 - u.cost t) t := by
  have hd : HasDerivAt (fun s => s - τ) 1 t := (hasDerivAt_id' t).sub_const τ
  have hv := prim_deriv u.cv2
  have hw := prim_deriv u.cwv
  have hc := (hv t).sub ((hv (t - τ)).comp t hd)
  have hm := ((hw t).sub ((hw (t - τ)).comp t hd)).sub (hd.mul hc)
  convert hm using 1 <;> try rfl
  simp only [cost, Pi.sub_apply, Function.comp_apply]
  ring

lemma increment {o : Oscillator} {τ : ℝ} (u : o.Motion τ) (hτ : 0 ≤ τ) {t : ℝ} (ht : τ < t) :
    (u.x t - u.x (t - τ)) ^ 2 ≤ τ * u.cost t := by
  rcases hτ.eq_or_lt with rfl | hτ
  · simp
  have ha : t - τ ≤ t := by linarith
  have hv := u.cv.intervalIntegrable (μ := MeasureTheory.volume) (t - τ) t
  have hi := u.cv2.intervalIntegrable (μ := MeasureTheory.volume) (t - τ) t
  have ft : (∫ s in (t - τ)..t, u.v s) = u.x t - u.x (t - τ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => u.dx s (by
      rw [uIcc_of_le ha] at hs; linarith [hs.1])) hv
  let b := u.x t - u.x (t - τ)
  have sq : 0 ≤ ∫ s in (t - τ)..t, τ ^ 2 * u.v s ^ 2 - (2 * τ * b) * u.v s + b ^ 2 := by
    apply intervalIntegral.integral_nonneg ha
    intro s _
    nlinarith only [sq_nonneg (τ * u.v s - b)]
  rw [intervalIntegral.integral_add ((hi.const_mul (τ^2)).sub (hv.const_mul (2 * τ * b)))
      intervalIntegrable_const,
    intervalIntegral.integral_sub (hi.const_mul (τ^2)) (hv.const_mul (2 * τ * b)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← u.cost_eq, ft, intervalIntegral.integral_const, smul_eq_mul] at sq
  apply le_of_mul_le_mul_left _ hτ
  dsimp [b] at sq
  linarith only [sq]

lemma delayed_increment {o : Oscillator} {τ : ℝ} (u : o.Motion τ) (hτ : 0 ≤ τ) {t : ℝ} (ht : τ < t) :
    (o.p (u.x t) - o.p (u.x (t - τ))) ^ 2 ≤ o.L ^ 2 * τ * u.cost t :=
  (o.lip _ _).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (u.increment hτ ht) (sq_nonneg _))

end Bio.glucose_insulin_sdm_global_stability.Oscillator.Motion
