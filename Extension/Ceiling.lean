import Extension.LocalSlope

/-!
A uniform negative drift above a ceiling implies eventual confinement.
Finite-time continuity provides confinement from the start for histories
close to equilibrium.
-/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

structure Inward (m : Model) (τ U : ℝ) : Prop where
  basal : ∀ E, m.Eqm E → E.1 < U
  drift : ∃ T ≥ 0, ∃ k > 0, ∀ G I, m.Sol τ G I → ∀ t, T < t → U < G t →
    m.b-m.e*G t-m.a*G t*I t ≤ -k

lemma no_escape {G : ℝ → ℝ} {U T : ℝ} (hc : ContinuousOn G (Ici T))
    (h : ∀ t, T < t → U < G t → ∃ d < 0, HasDerivAt G d t)
    (h0 : G T ≤ U) (t : ℝ) (ht : T ≤ t) : G t ≤ U := by
  let f := fun x => G (T+x)
  have h1 : ContinuousOn f (Icc 0 (t-T)) := hc.comp
    (continuous_const.add continuous_id).continuousOn (fun _ hu => le_add_of_nonneg_right hu.1)
  have h2 : f (t-T) ≤ U := by
    apply OrbitLimit.barrier (sub_nonneg.mpr ht) h1 (by simpa [f])
    intro x hx hx'
    obtain ⟨d,hd,hd'⟩ := h _ (lt_add_of_pos_right T hx.1) hx'
    exact ⟨_,shift_deriv hd',hd⟩
  simpa [f] using h2

lemma reach {G : ℝ → ℝ} {U T k : ℝ} (hc : ContinuousOn G (Ici T)) (hp : 0 < k)
    (h : ∀ t, T < t → U < G t → ∃ d ≤ -k, HasDerivAt G d t) :
    ∃ S ≥ T, ∀ t ≥ S, G t ≤ U := by
  have h0 : ∃ S ≥ T, G S ≤ U := by
    by_contra! hu
    let f := fun x => G x + k*x
    have hd (t : ℝ) (ht : t ∈ interior (Ici T)) :
        DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
      rw [interior_Ici,mem_Ioi] at ht
      obtain ⟨d,hle,hh⟩ := h t ht (hu t ht.le)
      have he : HasDerivAt f (d + k * 1) t := hh.add ((hasDerivAt_id' t).const_mul k)
      exact ⟨he.differentiableAt,by rw [he.deriv];linarith⟩
    have hm : AntitoneOn f (Ici T) := antitoneOn_of_deriv_nonpos (convex_Ici T)
      (hc.add (continuous_const.mul continuous_id).continuousOn)
      (fun t ht => (hd t ht).1.differentiableWithinAt) (fun t ht => (hd t ht).2)
    obtain ⟨s,hs⟩ := exists_gt (max T ((f T-U)/k))
    obtain ⟨hT,hh⟩ := max_lt_iff.mp hs
    have hx := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT.le) hT.le
    have hy := (div_lt_iff₀ hp).mp hh
    unfold f at hx hy
    linarith only [hx,hy,hu s hT.le]
  obtain ⟨S,hS,hg⟩ := h0
  refine ⟨S,hS,no_escape (hc.mono (Ici_subset_Ici.mpr hS)) ?_ hg⟩
  intro t ht hu
  obtain ⟨d,hle,hd⟩ := h _ (hS.trans_lt ht) hu
  exact ⟨d,hle.trans_lt (neg_neg_of_pos hp),hd⟩

lemma Inward.eventual {m : Model} {τ U : ℝ} (h : m.Inward τ U) (hτ : 0 ≤ τ)
    {G I : ℝ → ℝ} (hs : m.Sol τ G I) : ∃ S ≥ 0, ∀ t ≥ S, G t ≤ U := by
  obtain ⟨T,hT,k,hk,hd⟩ := h.drift
  have hc := hs.1.mono (Ici_subset_Ici.mpr ((neg_nonpos.mpr hτ).trans hT))
  obtain ⟨S,hS,hg⟩ := reach (U := U) hc hk (fun t ht hg =>
    ⟨_,hd _ _ hs t ht hg,hs.2.2.2.1 t (hT.trans_lt ht)⟩)
  exact ⟨S,hT.trans hS,hg⟩

lemma Inward.close {m : Model} {τ U : ℝ} (h : m.Inward τ U) (hτ : 0 ≤ τ)
    {E : ℝ × ℝ} (hE : m.Eqm E) :
    ∃ δ > 0, ∀ G I, m.Sol τ G I →
      (∀ t ∈ Icc (-τ) 0, |G t-E.1| < δ ∧ |I t-E.2| < δ) →
        ∀ t ≥ -τ, G t ≤ U := by
  obtain ⟨T,hT,k,hk,hd⟩ := h.drift
  have hr := sub_pos.mpr (h.basal E hE)
  obtain ⟨n,hn⟩ := exists_nat_gt T
  obtain ⟨δ,hδ,hf⟩ := m.finite_time hτ hE n hr
  refine ⟨min δ (U-E.1),lt_min hδ hr,?_⟩
  intro G I hs hh t ht
  have h0 (s : ℝ) (hs₀ : 0 ≤ s) (hs₁ : s ≤ T) : G s ≤ U := by
    have he := hf _ _ hs (fun x hx =>
      ⟨(lt_min_iff.mp (hh _ hx).1).1,(lt_min_iff.mp (hh _ hx).2).1⟩) s
      ⟨hs₀,hs₁.trans hn.le⟩
    linarith only [(abs_lt.mp he.1).2]
  rcases le_total t 0 with hle|hge
  · have hh' := (lt_min_iff.mp (hh t ⟨ht,hle⟩).1).2
    linarith only [(abs_lt.mp hh').2]
  rcases le_total t T with hle|hge'
  · exact h0 _ hge hle
  have hc := hs.1.mono (Ici_subset_Ici.mpr ((neg_nonpos.mpr hτ).trans hT))
  apply no_escape hc _ (h0 T hT le_rfl) t hge'
  intro s hs' hg
  exact ⟨_,(hd _ _ hs _ hs' hg).trans_lt (neg_neg_of_pos hk),hs.2.2.2.1 s (hT.trans_lt hs')⟩

end Bio.glucose_insulin_sdm_global_stability.Model
