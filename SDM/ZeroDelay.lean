import SDM.Reduction

/-! A global positive solution at zero delay by compactness as positive
delays decrease to zero. Only constant histories are used in this limit. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model
open OrbitLimit

lemma forward_lip {f d : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ContinuousOn f (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt f (d t) t)
    (hb : ∀ t, 0 < t → |d t| ≤ L) (u v : ℝ) :
    dist (f (max 0 u)) (f (max 0 v)) ≤ L * dist u v := by
  have H (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
      dist (f x) (f y) ≤ L * dist x y := by
    rcases hy.eq_or_lt with rfl|h
    · simp
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f d h
      (hf.mono (fun _ h' => hx.trans h'.1)) (fun _ h' => hd _ (hx.trans_lt h'.1))
    rw [dist_comm,dist_comm x,Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr h)]
    have hm := hb t (hx.trans_lt ht.1)
    rw [he,abs_div,abs_of_pos (sub_pos.mpr h)] at hm
    exact (div_le_iff₀ (sub_pos.mpr h)).mp hm
  have hxy : dist (max 0 u) (max 0 v) ≤ dist u v := by
    rw [Real.dist_eq,Real.dist_eq]
    rw [max_comm (0:ℝ) u,max_comm (0:ℝ) v]
    exact abs_max_sub_max_le_abs u v 0
  apply le_trans _ (mul_le_mul_of_nonneg_left hxy hL.le)
  rcases le_total (max 0 u) (max 0 v) with h|h
  · exact H _ _ (le_max_left _ _) h
  rw [dist_comm,dist_comm (max 0 u)]
  exact H _ _ (le_max_left _ _) h

lemma bounded_sequence_limit {L B : ℝ} (hL : 0 < L) (U : Ultrafilter ℕ)
    {F : ℕ → ℝ → ℝ}
    (hF : ∀ n t, F n t ∈ Icc 0 B)
    (hl : ∀ n s t, dist (F n s) (F n t) ≤ L * dist s t) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, Tendsto (fun n => F n t) (U : Filter ℕ) (𝓝 (f t))) ∧
    (∀ t, Tendsto (fun z : ℕ × ℝ => F z.1 z.2) ((U : Filter ℕ) ×ˢ 𝓝 t) (𝓝 (f t))) := by
  choose f _ hp using fun t => bounded_limit U (Eventually.of_forall fun n => hF n t)
  have h (s t : ℝ) : dist (f s) (f t) ≤ L*dist s t :=
    le_of_tendsto ((hp s).dist (hp t)) (Eventually.of_forall fun n => hl n s t)
  have hc : LipschitzWith ⟨L,hL.le⟩ f := LipschitzWith.of_dist_le_mul h
  exact ⟨f,hc.continuous,hp,joint hL hp
    (fun s => Eventually.of_forall fun n t _ => hl n t s)⟩

lemma zero_solution (m : Model) {g i : ℝ} (hg : 0 < g) (hi : 0 < i) :
    ∃ G I, m.Sol 0 G I ∧ G 0 = g ∧ I 0 = i := by
  let δ := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hδ (n) : 0 < δ n := by dsimp [δ]; positivity
  choose G I hs hG hI using fun n =>
    m.exists_solution (g := fun _ => g) (i := fun _ => i)
      (hδ n) continuousOn_const continuousOn_const (fun _ _ => ⟨hg,hi⟩)
  have h0 (n) : (0:ℝ) ∈ Icc (-δ n) 0 := ⟨neg_nonpos.mpr (hδ n).le,le_rfl⟩
  obtain ⟨B,hB,hb⟩ := m.common_bounds (add_pos hg hi)
  have H (n : ℕ) := hb _ (hδ n).le _ _ (hs n)
    ((hG n (h0 n)).trans_le (le_add_of_nonneg_right hi.le))
    ((hI n (h0 n)).trans_le (le_add_of_nonneg_left hg.le))
  let X := fun n t => G n (max 0 t)
  let Y := fun n t => I n (max 0 t)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let l : Filter ℕ := U
  have htδ : Tendsto δ l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have h₁ := add_pos (add_pos m.hb (mul_pos m.he hB)) (mul_pos (mul_pos m.ha hB) hB)
  have h₂ := add_pos m.hd (mul_pos m.hc hB)
  obtain ⟨x,hx,tx,jx⟩ := bounded_sequence_limit (F := X) h₁ U
    (fun n t => (H n _ (le_max_left 0 t)).1) (by
      intro n
      apply forward_lip h₁ ((hs n).1.mono (Ici_subset_Ici.mpr (h0 n).1)) (hs n).2.2.2.1
      intro t ht
      obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := H n t ht.le
      rw [abs_le]
      constructor <;> linarith only [m.hb, mul_nonneg m.he.le a,
        mul_nonneg (mul_nonneg m.ha.le a) c, mul_le_mul_of_nonneg_left b m.he.le,
        mul_le_mul_of_nonneg_left (mul_le_mul b d c hB.le) m.ha.le])
  obtain ⟨y,hy,ty,jy⟩ := bounded_sequence_limit (F := Y) h₂ U
    (fun n t => (H n _ (le_max_left 0 t)).2) (by
      intro n
      apply forward_lip h₂ ((hs n).2.1.mono (Ici_subset_Ici.mpr (h0 n).1)) (hs n).2.2.2.2
      intro t ht
      obtain ⟨a,b⟩ := (H n t ht.le).2
      change |m.secretion (G n (t-δ n)) - m.c * I n t| ≤ _
      apply abs_le.mpr
      have y₀ := m.secretion_nn (G n (t-δ n))
      have y₁ := m.secretion_le (G n (t-δ n))
      constructor <;> linarith only [mul_nonneg m.hc.le a, mul_le_mul_of_nonneg_left b m.hc.le,y₀,y₁])
  have x0 : x 0 = g := tendsto_nhds_unique (tx 0)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      simpa only [X,max_self] using (hG n (h0 n)).symm))
  have y0 : y 0 = i := tendsto_nhds_unique (ty 0)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
      simpa only [Y,max_self] using (hI n (h0 n)).symm))
  refine ⟨x,y,⟨hx.continuousOn,hy.continuousOn,?_,?_,?_⟩,x0,y0⟩
  · intro t ht
    have : t = 0 := by simpa using ht
    rw [this,x0,y0]
    exact ⟨hg,hi⟩
  · intro t ht
    apply limit_deriv (l := l) (f := X) (f' := fun n s =>
      m.b - m.e*X n s - m.a*X n s*Y n s) tx
    · filter_upwards [tendsto_snd.eventually (show ∀ᶠ s in 𝓝 t, 0 < s from Ioi_mem_nhds ht)]
        with z hz
      simpa only [X,Y,max_eq_right hz.le] using clamp_deriv hz ((hs z.1).2.2.2.1 _ hz)
    exact (tendsto_const_nhds.sub ((jx t).const_mul m.e)).sub
      (((jx t).const_mul m.a).mul (jy t))
  intro t ht
  rw [sub_zero]
  apply limit_deriv (l := l) (f := Y) (f' := fun n s =>
    m.secretion (X n (s-δ n))-m.c*Y n s) ty
  · filter_upwards [tendsto_snd.eventually (show ∀ᶠ s in 𝓝 t, 0 < s from Ioi_mem_nhds ht)]
      with z hz
    have he : X z.1 (z.2-δ z.1) = G z.1 (z.2-δ z.1) := by
      rcases le_total 0 (z.2-δ z.1) with hl|hl
      · simp only [X,max_eq_right hl]
      dsimp [X]
      rw [max_eq_left hl]
      exact (hG z.1 (h0 _)).trans ((hG z.1) ⟨by linarith,hl⟩).symm
    rw [he]
    simpa only [Y,secretion,max_eq_right hz.le] using
      clamp_deriv hz ((hs z.1).2.2.2.2 _ hz)
  have hdel : Tendsto (fun a : ℕ × ℝ => a.2-δ a.1) (l ×ˢ 𝓝 t) (𝓝 t) := by
    simpa only [sub_zero,Function.comp_def] using
      (tendsto_snd (f := l) (g := 𝓝 t)).sub (htδ.comp tendsto_fst)
  have h₃ : Tendsto (fun a : ℕ × ℝ => X a.1 (a.2-δ a.1)) (l ×ˢ 𝓝 t) (𝓝 (x t)) :=
    (jx t).comp (tendsto_fst.prodMk hdel)
  exact (m.secretion_cont.continuousAt.tendsto.comp h₃).sub ((jy t).const_mul m.c)

end Bio.glucose_insulin_sdm_global_stability.Model
