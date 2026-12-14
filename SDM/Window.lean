import SDM.Observations

/-! From integrals of compact tests to vanishing of an entire signal. -/
open Set Filter Topology MeasureTheory
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

def Decays (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R ≥ (0:ℝ), ∀ t : ℝ, R ≤ |t| → |f t| < ε

lemma bounded_mass_decay {f : ℝ → ℝ} (hf : UniformContinuous f) (hn : ∀ t, 0 ≤ f t)
    {C : ℝ} (hc : ∀ T : ℝ, 0 ≤ T → (∫ s in -T..T, f s) ≤ C) : Decays f := by
  intro ε he
  obtain ⟨δ,hδ,hcont⟩ := Metric.uniformContinuous_iff.mp hf (ε/2) (half_pos he)
  let M := {r : ℝ | ∃ a b : ℝ, a ≤ b ∧ r = ∫ t in a..b, f t}
  have hM : M.Nonempty := ⟨0,0,0,le_rfl,by simp⟩
  have hb : BddAbove M := by
    refine ⟨C,?_⟩
    rintro r ⟨a,b,hab,rfl⟩
    let R := |a|+|b|
    exact (intervalIntegral.integral_mono_interval
      (by dsimp [R];linarith [neg_le_abs a,abs_nonneg b] : -R ≤ a)
      hab (by dsimp [R];linarith [le_abs_self b,abs_nonneg a] : b ≤ R)
      (Eventually.of_forall hn) (hf.continuous.intervalIntegrable _ _)).trans
        (hc R (by dsimp [R];positivity))
  have hpos := mul_pos (half_pos hδ) (half_pos he)
  obtain ⟨z,⟨a,b,hab,rfl⟩,hz⟩ := exists_lt_of_lt_csSup hM
    (sub_lt_self (sSup M) hpos)
  have bd (u v : ℝ) (huv : u ≤ v) : (∫ t in u..v, f t) ≤ sSup M :=
    le_csSup hb ⟨u,v,huv,rfl⟩
  have int := hf.continuous.intervalIntegrable (μ := volume)
  refine ⟨|a|+|b|,by positivity,?_⟩
  intro t ht
  rw [abs_of_nonneg (hn t)]
  by_contra! ht'
  have low {u v : ℝ} (huv : u ≤ v) (hl : t-δ/2 ≤ u) (hr : v ≤ t+δ/2) :
      (v-u)*(ε/2) ≤ ∫ x in u..v, f x := by
    have hle : (∫ _x in u..v, ε/2) ≤ ∫ x in u..v, f x := by
      apply intervalIntegral.integral_mono_on huv intervalIntegrable_const (int u v)
      intro x hx
      have hh := hcont (show dist x t < δ by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1,hx.2])
      rw [Real.dist_eq, abs_lt] at hh
      linarith [hh.1]
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using hle
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at ht
    have hbt : b ≤ t := by linarith [le_abs_self b,abs_nonneg a]
    have h1 := intervalIntegral.integral_nonneg (μ := volume) hbt (fun x _ => hn x)
    have h2 := low (u := t) (v := t+δ/2) (by linarith) (by linarith) le_rfl
    have h3 := bd a (t+δ/2) (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals (int a t) (int t (t+δ/2)),
      ← intervalIntegral.integral_add_adjacent_intervals (int a b) (int b t)] at h3
    linarith only [h1,h2,h3,hz]
  · rw [abs_of_nonpos h] at ht
    have hta : t ≤ a := by linarith [neg_le_abs a,abs_nonneg b]
    have h1 := intervalIntegral.integral_nonneg (μ := volume) hta (fun x _ => hn x)
    have h2 := low (u := t-δ/2) (v := t) (by linarith) le_rfl (by linarith)
    have h3 := bd (t-δ/2) b (by linarith)
    rw [← intervalIntegral.integral_add_adjacent_intervals (int (t-δ/2) t) (int t b),
      ← intervalIntegral.integral_add_adjacent_intervals (int t a) (int a b)] at h3
    linarith only [h1,h2,h3,hz]

lemma strip_bound {f g : ℝ → ℝ} {D T r : ℝ} (hD : 0 < D) (hT : 0 ≤ T)
    (hg : Continuous g) (hpos : 0 ≤ ∫ t, g t)
    (hcore : ∀ t, |t| ≤ T → g t = -f t)
    (hzero : ∀ t, T+D ≤ |t| → g t = 0)
    (hbd : ∀ t, T ≤ |t| → g t ≤ r) :
    (∫ t in -T..T, f t) ≤ 2*D*r := by
  have gi := hg.intervalIntegrable (μ := volume)
  have houter : (∫ t in -(T+D)..T+D, g t) = ∫ t, g t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    apply hzero
    by_contra! H
    exact ht ⟨(abs_lt.mp H).1,(abs_lt.mp H).2.le⟩
  have hmid : (∫ t in -T..T, g t) = -(∫ t in -T..T, f t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    exact hcore t (abs_le.mpr ht)
  have hl : (∫ t in -(T+D)..-T, g t) ≤ D*r := by
    have h := intervalIntegral.integral_mono_on (show -(T+D) ≤ -T by linarith)
      (gi _ _) (intervalIntegrable_const (c := r)) (fun x hx => hbd x (by
        linarith [neg_le_abs x,hx.2]))
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    linarith only [h]
  have hr : (∫ t in T..T+D, g t) ≤ D*r := by
    have h := intervalIntegral.integral_mono_on (show T ≤ T+D by linarith)
      (gi _ _) (intervalIntegrable_const (c := r)) (fun x hx =>
        hbd x (hx.1.trans (le_abs_self x)))
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    linarith only [h]
  rw [← houter,← intervalIntegral.integral_add_adjacent_intervals (gi (-(T+D)) T) (gi T (T+D)),
    ← intervalIntegral.integral_add_adjacent_intervals (gi (-(T+D)) (-T)) (gi (-T) T),hmid] at hpos
  linarith only [hl,hr,hpos]

theorem window_vanish {D : ℝ} {f : ℝ → ℝ} (hD : 0 < D) (hf : UniformContinuous f)
    (hn : ∀ t, 0 ≤ f t) (g : ℝ → ℝ → ℝ)
    (hg : ∀ T ≥ 0, Continuous (g T))
    (hpos : ∀ T ≥ 0, 0 ≤ ∫ t, g T t)
    (hcore : ∀ T ≥ 0, ∀ t, |t| ≤ T → g T t = -f t)
    (hzero : ∀ T ≥ 0, ∀ t, T+D ≤ |t| → g T t = 0)
    (hbd : ∃ C, ∀ T ≥ 0, ∀ t, T ≤ |t| → g T t ≤ C)
    (hsmall : Decays f → ∀ ε : ℝ, 0 < ε →
      ∃ T₀ ≥ (0:ℝ), ∀ T ≥ T₀, ∀ t, T ≤ |t| → g T t ≤ ε) :
    ∀ t, f t = 0 := by
  obtain ⟨C,hC⟩ := hbd
  have hd := bounded_mass_decay hf hn (C := 2*D*C) (fun T ht =>
    strip_bound hD ht (hg T ht) (hpos T ht) (hcore T ht) (hzero T ht) (hC T ht))
  intro t
  apply le_antisymm _ (hn t)
  by_contra! h
  let b := |t|+1
  let M := ∫ x in -b..b, f x
  have hb : 0 < b := by dsimp [b]; positivity
  have hM : 0 < M := intervalIntegral.integral_pos (by linarith)
    hf.continuous.continuousOn (fun s _ => hn s)
    ⟨t,abs_le.mp (by dsimp [b]; linarith),h⟩
  obtain ⟨T₀,h₀,h'⟩ := hsmall hd (M/(4*D)) (by positivity)
  let T := max T₀ b
  have ht : 0 ≤ T := h₀.trans (le_max_left _ _)
  have h1 : b ≤ T := le_max_right _ _
  have h2 : M ≤ ∫ x in -T..T, f x := intervalIntegral.integral_mono_interval
    (neg_le_neg h1) (by linarith) h1 (Eventually.of_forall hn) (hf.continuous.intervalIntegrable _ _)
  have h3 := strip_bound hD ht (hg T ht) (hpos T ht) (hcore T ht) (hzero T ht)
    (h' T (le_max_left _ _))
  have h4 := h2.trans h3
  field_simp at h4
  linarith

end Bio.glucose_insulin_sdm_global_stability.Spectral
