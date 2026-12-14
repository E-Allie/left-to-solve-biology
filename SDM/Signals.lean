import SDM.Separation

/-! Bounded uniformly continuous signals, and limits on both tails. -/
open Set Filter Topology
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

structure Reg {E : Type} [NormedAddCommGroup E] (f : ℝ → E) : Prop where
  uc : UniformContinuous f
  bd : ∃ C > (0:ℝ), ∀ t, ‖f t‖ ≤ C

lemma Reg.pair {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℝ → E} {g : ℝ → F} (hf : Reg f) (hg : Reg g) :
    Reg (fun t => (f t,g t)) := by
  obtain ⟨a,ha,h1⟩ := hf.bd
  obtain ⟨b,hb,h2⟩ := hg.bd
  refine ⟨hf.uc.prodMk hg.uc, max a b,lt_of_lt_of_le ha (le_max_left _ _),?_⟩
  intro t
  rw [Prod.norm_def]
  exact max_le_max (h1 t) (h2 t)

lemma uniform_compact {E F : Type} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {K : Set E} {f : ℝ → E} {g : E → F} (hk : IsCompact K) (hf : UniformContinuous f)
    (hm : ∀ t, f t ∈ K) (hg : ContinuousOn g K) :
    UniformContinuous (fun t => g (f t)) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp (hk.uniformContinuousOn_of_continuous hg) ε he
  obtain ⟨r,hr,h'⟩ := Metric.uniformContinuous_iff.mp hf δ hδ
  exact ⟨r,hr,fun {a b} hab => h _ (hm a) _ (hm b) (h' hab)⟩

lemma Reg.compose {E F : Type} [NormedAddCommGroup E] [ProperSpace E] [NormedAddCommGroup F]
    {f : ℝ → E} (hf : Reg f) {g : E → F} (hg : Continuous g) :
    Reg (fun t => g (f t)) := by
  obtain ⟨a,_,ha⟩ := hf.bd
  have hk := isCompact_closedBall (0:E) a
  have hm (t : ℝ) : f t ∈ Metric.closedBall (0:E) a := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ha t
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨uniform_compact hk hf.uc hm hg.continuousOn,
    max 1 b,lt_of_lt_of_le one_pos (le_max_left _ _), fun t => (hb _ (hm t)).trans (le_max_right _ _)⟩

lemma Reg.add {f g : ℝ → ℝ} (hf : Reg f) (hg : Reg g) : Reg (fun t => f t + g t) :=
  (hf.pair hg).compose (continuous_fst.add continuous_snd)

lemma Reg.mul {f g : ℝ → ℝ} (hf : Reg f) (hg : Reg g) : Reg (fun t => f t * g t) :=
  (hf.pair hg).compose (continuous_fst.mul continuous_snd)

lemma Reg.shift {f : ℝ → ℝ} (hf : Reg f) (a : ℝ) : Reg (fun t => f (t-a)) := by
  obtain ⟨b,hb,h⟩ := hf.bd
  exact ⟨hf.uc.comp (uniformContinuous_id.sub uniformContinuous_const), b,hb,fun _ => h _⟩

lemma uc_of_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ x, |deriv f x| ≤ B) : UniformContinuous f := by
  apply LipschitzWith.uniformContinuous (K := ⟨B,hb⟩)
  apply lipschitzWith_of_nnnorm_deriv_le hf
  intro x
  change ‖deriv f x‖ ≤ B
  rw [Real.norm_eq_abs]
  exact h x

noncomputable def tails := Filter.comap (fun x : ℝ => |x|) atTop

lemma eventually_tails {p : ℝ → Prop} : (∀ᶠ t in tails, p t) ↔
    ∃ b ≥ (0:ℝ), ∀ t, b ≤ |t| → p t := by
  rw [tails, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨max 0 b,le_max_left _ _,fun t ht => h _ ((le_max_right _ _).trans ht) t rfl⟩
  rintro ⟨b,_,h⟩
  exact ⟨b,fun y hy t ht => h t (ht.symm ▸ hy)⟩

lemma decays_iff {f : ℝ → ℝ} : Decays f ↔ Tendsto f tails (𝓝 0) := by
  simp only [Decays,Metric.tendsto_nhds, eventually_tails, Real.dist_eq, sub_zero]

lemma tails_shift (a : ℝ) : Tendsto (fun t => t+a) tails tails := by
  change Tendsto _ _ (Filter.comap (fun x : ℝ => |x|) atTop)
  rw [tendsto_comap_iff,tendsto_atTop]
  intro b
  refine eventually_tails.mpr ⟨|b|+|a|,by positivity,?_⟩
  intro t ht
  dsimp
  linarith [abs_sub_abs_le_abs_sub t (-a),abs_neg a,le_abs_self b,
    show |t - -a| = |t+a| by rw [sub_neg_eq_add]]

lemma decay_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hu : UniformContinuous (deriv f))
    (h : Tendsto f tails (𝓝 0)) : Tendsto (deriv f) tails (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu (ε/2) (half_pos he)
  let a := δ/2
  have ha : 0 < a := half_pos hδ
  have hs : Tendsto (fun x => (f (x+a)-f x)/a) tails (𝓝 0) := by
    simpa only [Function.comp_def,sub_zero,zero_div] using
      (((h.comp (tails_shift a)).sub h).div_const a)
  filter_upwards [Metric.tendsto_nhds.mp hs _ (half_pos he)] with t ht
  obtain ⟨s,hm,hc⟩ := exists_deriv_eq_slope f (lt_add_of_pos_right t ha)
    hf.continuous.continuousOn hf.differentiableOn
  rw [add_sub_cancel_left] at hc
  have hh := hd (show dist t s < δ by
    rw [Real.dist_eq,abs_lt]; dsimp [a] at hm; constructor <;> linarith [hm.1,hm.2])
  rw [← hc] at ht
  exact (dist_triangle _ (deriv f s) _).trans_lt (by linarith only [hh,ht])

lemma vanishes_on_compact {E : Type} [NormedAddCommGroup E]
    {K : Set E} (hk : IsCompact K) {f g : E → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hz : ∀ x ∈ K, f x = 0 → g x = 0) {y : ℝ → E}
    (hy : ∀ t, y t ∈ K) (ht : Tendsto (fun t => f (y t)) tails (𝓝 0)) :
    Tendsto (fun t => g (y t)) tails (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let S := K ∩ {z | ε ≤ |g z|}
  by_cases hne : S.Nonempty
  · have hsc : IsCompact S := hk.inter_right (isClosed_le continuous_const hg.abs)
    obtain ⟨z,hz',hmin⟩ := hsc.exists_isMinOn hne hf.abs.continuousOn
    have hpos : 0 < |f z| := abs_pos.mpr (by
      intro h
      have hgt : ε ≤ |g z| := hz'.2
      rw [hz z hz'.1 h, abs_zero] at hgt
      exact he.not_ge hgt)
    filter_upwards [Metric.tendsto_nhds.mp ht _ hpos] with t ht'
    rw [Real.dist_eq,sub_zero] at ht' ⊢
    exact lt_of_not_ge fun h => ht'.not_ge (hmin (show y t ∈ S from ⟨hy _,h⟩))
  refine Eventually.of_forall fun t => ?_
  rw [Real.dist_eq,sub_zero]
  exact lt_of_not_ge fun h => hne ⟨y t,hy t,h⟩

end Bio.glucose_insulin_sdm_global_stability.Spectral
