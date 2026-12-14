import Extension.Corridor

/-!
If glucose exceeds 0.29 α at a late time, it must have exceeded 0.25 α
over the preceding forty minutes. The insulin equation then forces a
negative glucose drift. This gives the smaller range for the slope test.
-/
open Set Real Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

lemma Corridor.history {m : Model} (h : Corridor m) {τ : ℝ} (hτ : 0 ≤ τ)
    {G I : ℝ → ℝ} (hs : m.Sol τ G I) {t : ℝ} (ht : 40 < t) (hg : m.ceiling < G t)
    (s : ℝ) (hz : s ∈ Icc (t-40) t) : m.α/4 ≤ G s := by
  by_contra! hu
  let f := fun z => G (s+z) - (m.α/1000)*z
  have hT := sub_nonneg.mpr hz.2
  have h₀ : 0 < s := lt_of_lt_of_le (sub_pos.mpr ht) hz.1
  have hc : ContinuousOn f (Icc 0 (t-s)) := by
    have hmem : MapsTo (fun z => s+z) (Icc 0 (t-s)) (Ici (-τ)) := by
      intro z h'
      exact (neg_nonpos.mpr hτ).trans (add_nonneg h₀.le h'.1)
    exact (hs.1.comp (continuous_const.add continuous_id).continuousOn hmem).sub
      (continuous_const.mul continuous_id).continuousOn
  have hA := m.hα
  have hf : f (t-s) ≤ m.α/4 := by
    apply OrbitLimit.barrier hT hc (by simpa [f] using hu.le)
    intro z hz' high
    have h1 := add_pos h₀ hz'.1
    have h2 := (m.solution_pos hτ hs ((neg_nonpos.mpr hτ).trans h1.le)).2
    have hd := (shift_deriv (hs.2.2.2.1 (s+z) h1)).sub ((hasDerivAt_id' z).const_mul (m.α/1000))
    refine ⟨_,hd,?_⟩
    have h3 : m.α/4 ≤ G (s+z) := by
      unfold f at high
      linarith only [high,mul_pos (show 0 < m.α/1000 by positivity) hz'.1]
    have h4 := mul_le_mul h.eL h3 (by positivity) m.he.le
    have h5 := mul_pos (mul_pos m.ha (lt_of_lt_of_le (by positivity) h3)) h2
    linarith only [hA,h.bH,h4,h5]
  rw [show f (t-s) = G t-m.α/1000*(t-s) by unfold f;rw [add_sub_cancel]] at hf
  have h6 := mul_le_mul_of_nonneg_left (show t-s ≤ 40 by linarith [hz.1])
    (show 0 ≤ m.α/1000 by positivity)
  unfold ceiling at hg
  linarith only [hf,h6,hg]

lemma Corridor.insulin {m : Model} (h : Corridor m) {τ : ℝ} (hτ : 0 ≤ τ) (htau : τ ≤ 20)
    {G I : ℝ → ℝ} (hs : m.Sol τ G I) {t : ℝ} (ht : 40 < t) (hg : m.ceiling < G t) :
    20 ≤ I t := by
  let b := t-20
  let W := fun z => exp ((z-b)/10)*(I z-70/3)
  have hb : 0 < b := by unfold b;linarith
  have hbt : b ≤ t := by unfold b;linarith
  have hc : ContinuousOn W (Icc b t) :=
    (Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const 10)).continuousOn.mul
      ((hs.2.1.mono (show Icc b t ⊆ Ici (-τ) from fun _ hx =>
        (neg_nonpos.mpr hτ).trans (hb.le.trans hx.1))).sub continuousOn_const)
  have hW (z : ℝ) (hz : z ∈ interior (Icc b t)) :
      DifferentiableAt ℝ W z ∧ 0 ≤ deriv W z := by
    have hmem := interior_subset hz
    have hpos := hb.trans_le hmem.1
    have hI := (m.solution_pos hτ hs ((neg_nonpos.mpr hτ).trans hpos.le)).2
    have hi : m.α/4 ≤ G (z-τ) := by
      apply h.history hτ hs ht hg
      constructor
      · have := hmem.1;unfold b at this;linarith
      exact (sub_le_self z hτ).trans hmem.2
    have h1 := h.lower.trans (m.secretion_mono hi)
    have h2 := mul_le_mul_of_nonneg_right h.cH hI.le
    have hd := ((((hasDerivAt_id' z).sub_const b).div_const 10).exp).fun_mul
      ((hs.2.2.2.2 z hpos).sub_const (70/3))
    refine ⟨hd.differentiableAt,?_⟩
    have hder := hd.deriv
    change deriv W z = _ at hder
    rw [hder]
    unfold secretion at h1
    linarith only [mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((z-b)/10)).le,
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos ((z-b)/10)).le]
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc b t) hc
    (fun z hz => (hW z hz).1.differentiableWithinAt) (fun z hz => (hW z hz).2)
  have h1 := hm (left_mem_Icc.mpr hbt) (right_mem_Icc.mpr hbt) hbt
  have h2 := (m.solution_pos hτ hs ((neg_nonpos.mpr hτ).trans hb.le)).2
  unfold W at h1
  rw [sub_self,zero_div,exp_zero,one_mul,show (t-b)/10=2 by unfold b;ring] at h1
  have h3 : 7 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_gt_d9]
  by_contra! hneg
  linarith only [h1,h2,mul_le_mul_of_nonpos_right h3 (show I t-70/3 ≤ 0 by linarith),hneg]

theorem Corridor.inward {m : Model} (h : Corridor m) {τ : ℝ} (hτ : 0 ≤ τ)
    (htau : τ ≤ 20) : m.Inward τ m.ceiling := by
  refine ⟨h.basal,40,by norm_num,m.α/50000,div_pos m.hα (by norm_num),?_⟩
  intro G I hs t ht hg
  exact h.negative hg.le (h.insulin hτ htau hs ht hg)

theorem Corridor.stable {m : Model} (h : Corridor m) {τ : ℝ} (hτ : 0 ≤ τ)
    (htau : τ ≤ 20) : m.CompleteGAS τ :=
  m.complete_nonneg hτ (m.gas_of_ceiling hτ (h.inward hτ htau) (h.gain hτ htau))

end Bio.glucose_insulin_sdm_global_stability.Model
