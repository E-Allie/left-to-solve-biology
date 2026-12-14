import Extension.Rigidity

/-!
Pass approximate differential equations to a limit even if the history
is only continuous at one joining time, which may vary with the solution.
-/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.OneBreak

lemma bound {f : ℝ → ℝ} (hf : Continuous f) {a b v ε c : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Ioo a b, t ≠ c → ∃ r, HasDerivAt f r t ∧ |r-v| ≤ ε) :
    |f b - f a - v * (b-a)| ≤ ε * (b-a) := by
  have step {x y : ℝ} (h₁ : a ≤ x) (h₂ : x ≤ y) (h₃ : y ≤ b)
      (h : c ≤ x ∨ y ≤ c) :
      |f y - f x - v*(y-x)| ≤ ε*(y-x) := by
    rcases h₂.eq_or_lt with rfl|hlt
    · simp
    have H (t : ℝ) (ht : t ∈ Ioo x y) : HasDerivAt f (deriv f t) t ∧ |deriv f t-v| ≤ ε := by
      have hn : t ≠ c := by rcases h with h|h <;> linarith only [h,ht.1,ht.2]
      obtain ⟨r,h1,h2⟩ := hd t ⟨h₁.trans_lt ht.1,ht.2.trans_le h₃⟩ hn
      rw [h1.deriv]
      exact ⟨h1,h2⟩
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt hf.continuousOn
      (fun t ht => (H t ht).1)
    have hbound := mul_le_mul_of_nonneg_right (H t ht).2 (sub_nonneg.mpr hlt.le)
    rwa [← abs_of_pos (sub_pos.mpr hlt),← abs_mul,sub_mul,he,
      div_mul_cancel₀ _ (sub_pos.mpr hlt).ne',abs_of_pos (sub_pos.mpr hlt)] at hbound
  rcases le_or_gt c a with h|h
  · exact step le_rfl hab le_rfl (.inl h)
  rcases le_or_gt b c with k|k
  · exact step le_rfl hab le_rfl (.inr k)
  have h1 := step le_rfl h.le k.le (.inr le_rfl)
  have h2 := step h.le k.le le_rfl (.inl le_rfl)
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

lemma lipschitz {f : ℝ → ℝ} (hf : Continuous f) {c B : ℝ}
    (hd : ∀ t, t ≠ c → ∃ r, HasDerivAt f r t ∧ |r| ≤ B) (x y : ℝ) :
    dist (f y) (f x) ≤ B * dist y x := by
  have H {a b : ℝ} (h : a ≤ b) : dist (f b) (f a) ≤ B * dist b a := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    have hh := bound (v := 0) (c := c) (ε := B) hf h
      (fun t _ ht => by simpa only [sub_zero] using hd _ ht)
    simpa using hh
  rcases le_total x y with h|h
  · exact H h
  rw [dist_comm,dist_comm y x]
  exact H h

lemma slope_close {f : ℝ → ℝ} (hf : Continuous f) {c x y ε v δ : ℝ}
    (hne : y ≠ x) (hy : dist y x < δ)
    (hd : ∀ t : ℝ, dist t x < δ → t ≠ c → ∃ r, HasDerivAt f r t ∧ dist r v ≤ ε) :
    dist (slope f x y) v ≤ ε := by
  have H {a b : ℝ} (h : a < b) (hm : ∀ t ∈ Ioo a b, dist t x < δ) :
      dist (slope f a b) v ≤ ε := by
    rw [Real.dist_eq,slope_def_field,div_sub' (sub_pos.mpr h).ne',mul_comm (b-a) v,abs_div,
      abs_of_pos (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)]
    exact bound (c := c) hf h.le (fun t ht hn => by simpa [Real.dist_eq] using hd _ (hm t ht) hn)
  rw [Real.dist_eq] at hy
  rcases lt_or_gt_of_ne hne with h|h
  · rw [slope_comm]
    apply H h
    intro t ht
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
    linarith [ht.1,neg_le_abs (y-x)]
  apply H h
  intro t ht
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
  linarith [ht.2,le_abs_self (y-x)]

lemma limit {f p : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {x v : ℝ} {l : Filter ℕ} [l.NeBot]
    {c e : ℕ → ℝ} (hf : ∀ n, Continuous (f n))
    (hp : ∀ t, Tendsto (fun n => f n t) l (𝓝 (g t)))
    (hd : ∀ n t, t ≠ c n → ∃ r, HasDerivAt (f n) r t ∧ |r-p n t| ≤ e n)
    (hv : Tendsto (fun a : ℕ × ℝ => p a.1 a.2) (l ×ˢ 𝓝 x) (𝓝 v))
    (he : Tendsto e l (𝓝 0)) :
    HasDerivAt g v x := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h1 := Metric.tendsto_nhds.mp hv _ (show 0 < ε/4 by positivity)
  have h2 : ∀ᶠ a : ℕ × ℝ in l ×ˢ 𝓝 x, e a.1 < ε/4 :=
    tendsto_fst.eventually (he.eventually (gt_mem_nhds (by positivity)))
  obtain ⟨s,hs,u,hu,hsub⟩ := mem_prod_iff.mp (h1.and h2)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨δ,hδ,?_⟩
  intro y hy hyx
  have hc : Tendsto (fun n => slope (f n) x y) l (𝓝 (slope g x y)) := by
    simp only [slope_def_field]
    exact ((hp y).sub (hp x)).div_const _
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto (hc.dist tendsto_const_nhds)
  filter_upwards [hs] with n hn
  apply slope_close (c := c n) (hf n) (show y ≠ x from hy) hyx
  intro t ht ht'
  obtain ⟨r,hr,hc'⟩ := hd n t ht'
  refine ⟨_,hr,(dist_triangle r (p n t) v).trans ?_⟩
  have h := hsub (show (n,t) ∈ s ×ˢ u from ⟨hn,hb ht⟩)
  rw [← Real.dist_eq] at hc'
  linarith only [hc',h.1,h.2]

end Bio.glucose_insulin_sdm_global_stability.OneBreak
