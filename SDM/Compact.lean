import SDM.Basics

/-!
Time translation on bounded families. We use a single ultrafilter to
extract pointwise limits at every real time. Uniform derivative bounds
give convergence also when the evaluation time varies. The scalar mean
value theorem passes the equations to the limit.
-/
open Filter Set Topology
namespace Bio.glucose_insulin_sdm_global_stability.OrbitLimit

lemma barrier {f : ℝ → ℝ} {b T : ℝ} (ht : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (h0 : f 0 ≤ b)
    (hd : ∀ t ∈ Ioc 0 T, b < f t → ∃ d, HasDerivAt f d t ∧ d < 0) :
    f T ≤ b := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht) hc
  by_contra! h
  have hbs := lt_of_lt_of_le h (hmax (right_mem_Icc.mpr ht))
  have hpos : 0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; exact hbs.not_ge h0)
  obtain ⟨d, hd', hneg⟩ := hd s ⟨hpos,hs.2⟩ hbs
  have hsl : Tendsto (slope f s) (𝓝[<] s) (𝓝 d) :=
    hd'.tendsto_slope.mono_left (nhdsWithin_mono _ (fun _ hx => ne_of_lt hx))
  have hnn : 0 ≤ d := by
    apply ge_of_tendsto hsl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos)]
      with t ht' htp
    rw [slope_comm, slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmax ⟨le_of_lt htp,(le_of_lt ht').trans hs.2⟩))
      (sub_nonneg.mpr (le_of_lt ht'))
  exact hneg.not_ge hnn

lemma floor {f : ℝ → ℝ} {b T : ℝ} (ht : 0 ≤ T)
    (hc : ContinuousOn f (Icc 0 T)) (h0 : b ≤ f 0)
    (hd : ∀ t ∈ Ioc 0 T, f t < b → ∃ d, HasDerivAt f d t ∧ 0 < d) :
    b ≤ f T := by
  apply le_of_neg_le_neg
  apply barrier ht hc.neg (neg_le_neg h0)
  intro t ht' h
  obtain ⟨d,hder,hpos⟩ := hd t ht' (neg_lt_neg_iff.mp h)
  exact ⟨-d,hder.neg,neg_neg_of_pos hpos⟩

/-- The interval is compact, so convergence holds along the chosen ultrafilter
even when the initial part of the sequence is unbounded. -/
lemma bounded_limit {B : ℝ} (U : Ultrafilter ℕ) {g : ℕ → ℝ}
    (h : ∀ᶠ n in (U : Filter ℕ), g n ∈ Icc 0 B) :
    ∃ z ∈ Icc 0 B, Tendsto g (U : Filter ℕ) (𝓝 z) := by
  have hm : (Ultrafilter.map g U : Filter ℝ) ≤ 𝓟 (Icc 0 B) := by
    rw [Ultrafilter.coe_map, le_principal_iff]
    exact h
  obtain ⟨z,hz,t⟩ := isCompact_Icc.ultrafilter_le_nhds _ hm
  exact ⟨z,hz, by rw [Ultrafilter.coe_map] at t; exact t⟩

lemma joint {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {l : Filter ℕ} {C : ℝ}
    (hC : 0 < C) (hp : ∀ x, Tendsto (fun n => f n x) l (𝓝 (g x)))
    (hlip : ∀ x : ℝ, ∀ᶠ n in l, ∀ y : ℝ, dist y x < 1 →
      dist (f n y) (f n x) ≤ C * dist y x) (x : ℝ) :
    Tendsto (fun a : ℕ × ℝ => f a.1 a.2) (l ×ˢ 𝓝 x) (𝓝 (g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have h₁ : ∀ᶠ n in l, dist (f n x) (g x) < ε/2 :=
    Metric.tendsto_nhds.mp (hp x) _ (half_pos he)
  have h₂ : ∀ᶠ y in 𝓝 x, dist y x < min 1 (ε/2/C) :=
    Metric.ball_mem_nhds x (by positivity)
  filter_upwards [tendsto_fst.eventually (hlip x), tendsto_fst.eventually h₁,
    tendsto_snd.eventually h₂] with a ha hb hc
  have h₃ := ha a.2 (lt_min_iff.mp hc).1
  have h₄ := (lt_div_iff₀ hC).mp (lt_min_iff.mp hc).2
  exact lt_of_le_of_lt (dist_triangle (f a.1 a.2) (f a.1 x) (g x)) (by
    linarith only [h₃,h₄,hb])

lemma slope_close {f f' : ℝ → ℝ} {x y v ε δ : ℝ}
    (hne : y ≠ x) (hy : dist y x < δ)
    (hd : ∀ t : ℝ, dist t x < δ → HasDerivAt f (f' t) t ∧ dist (f' t) v < ε) :
    dist (slope f x y) v < ε := by
  have H {a b : ℝ} (hab : a < b) (hm : ∀ t ∈ Icc a b, dist t x < δ) :
      dist (slope f a b) v < ε := by
    obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope f f' hab
      (fun t ht => (hd t (hm t ht)).1.continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hm t (Ioo_subset_Icc_self ht))).1)
    rw [slope_def_field, ← h]
    exact (hd c (hm c (Ioo_subset_Icc_self hc))).2
  rw [Real.dist_eq] at hy
  rcases lt_or_gt_of_ne hne with h|h
  · rw [slope_comm]
    apply H h
    intro t ht
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith [ht.1,neg_le_abs (y-x)]
  apply H h
  intro t ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  linarith [ht.2,le_abs_self (y-x)]

lemma limit_deriv {f f' : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {x v : ℝ} {l : Filter ℕ} [l.NeBot]
    (hp : ∀ s, Tendsto (fun n => f n s) l (𝓝 (g s)))
    (hd : ∀ᶠ a : ℕ × ℝ in l ×ˢ 𝓝 x, HasDerivAt (f a.1) (f' a.1 a.2) a.2)
    (hv : Tendsto (fun a : ℕ × ℝ => f' a.1 a.2) (l ×ˢ 𝓝 x) (𝓝 v)) :
    HasDerivAt g v x := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h := hd.and (Metric.tendsto_nhds.mp hv _ (half_pos hε))
  obtain ⟨s,hs,u,hu,sub⟩ := mem_prod_iff.mp h
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨δ,hδ,?_⟩
  intro y hy hyx
  have hc : Tendsto (fun n => slope (f n) x y) l (𝓝 (slope g x y)) := by
    simp only [slope_def_field]
    exact ((hp y).sub (hp x)).div_const _
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto (hc.dist tendsto_const_nhds)
  filter_upwards [hs] with n hn
  apply le_of_lt
  exact slope_close (f' := f' n) (show y ≠ x from hy) hyx (fun t ht => sub
    (show (n,t) ∈ s ×ˢ u from ⟨hn,hsub ht⟩))

end Bio.glucose_insulin_sdm_global_stability.OrbitLimit
