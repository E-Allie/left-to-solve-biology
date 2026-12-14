import Mathlib

/-! Two continuous reductions needed for the spectral sign tests. -/
open Set Filter Topology Real
namespace Bio.glucose_insulin_sdm_global_stability.Freq

/-- On a phase arc of length at most π it suffices to check the endpoints
if the angular derivative at the far end is nonpositive. -/
lemma arc {A B C a b y : ℝ} (hy : y ∈ Icc a b) (hlen : b-a ≤ π)
    (ha : 0 ≤ A+B*cos a+C*sin a) (hb : 0 ≤ A+B*cos b+C*sin b)
    (hd : 0 ≤ B*sin b-C*cos b) :
    0 ≤ A+B*cos y+C*sin y := by
  let f := fun x : ℝ => A+B*cos x+C*sin x
  have hc : Continuous f := by unfold f;fun_prop
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn ⟨y,hy⟩ hc.continuousOn
  apply le_trans _ (hm hy)
  by_contra! hn
  have h₁ : a < u := lt_of_le_of_ne hu.1 (by rintro rfl;exact hn.not_ge ha)
  have h₂ : u < b := lt_of_le_of_ne hu.2 (by rintro rfl;exact hn.not_ge hb)
  have hm' : IsLocalMin f u := by
    filter_upwards [Icc_mem_nhds h₁ h₂] with x hx
    exact hm hx
  have hz : B*(-sin u)+C*cos u = 0 := hm'.hasDerivAt_eq_zero
    ((((Real.hasDerivAt_cos u).const_mul B).const_add A).add ((Real.hasDerivAt_sin u).const_mul C))
  have he : B*sin b-C*cos b = (B*cos u+C*sin u)*sin (b-u) := by
    conv_lhs => rw [show b = b-u+u by ring,Real.sin_add,Real.cos_add]
    linear_combination -cos (b-u)*hz
  have hs := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h₂) (show b-u < π by linarith)
  rw [he] at hd
  have hp := nonneg_of_mul_nonneg_left hd hs
  have hf : B*cos b+C*sin b = (B*cos u+C*sin u)*cos (b-u) := by
    conv_lhs => rw [show b = b-u+u by ring,Real.cos_add,Real.sin_add]
    linear_combination sin (b-u)*hz
  have hle := mul_le_of_le_one_right hp (Real.cos_le_one (b-u))
  unfold f at hn
  linarith only [hf,hle,hn,hb]

lemma all_angles {A B C x : ℝ} (ha : 0 ≤ A) (hm : 0 ≤ A*A-(B*B+C*C)) :
    0 ≤ A+B*cos x+C*sin x := by
  by_contra! hn
  have he : (B*cos x+C*sin x)^2 + (B*sin x-C*cos x)^2 = B*B+C*C := by
    linear_combination (B^2+C^2)*(Real.sin_sq_add_cos_sq x)
  have hh := mul_neg_of_neg_of_pos hn
    (show 0 < A-(B*cos x+C*sin x) by linarith only [ha,hn])
  linarith only [he,hh,sq_nonneg (B*sin x-C*cos x),hm]

lemma double_min {f f' f'' : ℝ → ℝ} {l u t : ℝ} (hone : (1:ℝ) ∈ Icc l u)
    (ht : t ∈ Icc l u) (h : ∀ x, HasDerivAt f (f' x) x)
    (hd : ∀ x, HasDerivAt f' (f'' x) x) (h0 : f 1 = 0) (h1 : HasDerivAt f 0 1)
    (hpp : ∀ x ∈ Ioo l u, 0 ≤ f'' x) : 0 ≤ f t := by
  have hc : Differentiable ℝ f := fun x => (h x).differentiableAt
  have hc' : Differentiable ℝ f' := fun x => (hd x).differentiableAt
  have hm : MonotoneOn f' (Icc l u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc l u)
      hc'.continuous.continuousOn hc'.differentiableOn ?_
    rw [interior_Icc]
    intro x hx
    rw [(hd x).deriv]
    exact hpp x hx
  have h₁ : f' 1 = 0 := (h 1).unique h1
  rw [← h0]
  rcases le_total t 1 with hle|hge
  · have hn : AntitoneOn f (Icc l 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuous.continuousOn
        hc.differentiableOn ?_
      rw [interior_Icc]
      intro x hx
      rw [(h x).deriv,← h₁]
      exact hm ⟨hx.1.le,hx.2.le.trans hone.2⟩ hone hx.2.le
    exact hn ⟨ht.1,hle⟩ ⟨hone.1,le_rfl⟩ hle
  have hn : MonotoneOn f (Icc 1 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuous.continuousOn
      hc.differentiableOn ?_
    rw [interior_Icc]
    intro x hx
    rw [(h x).deriv,← h₁]
    exact hm hone ⟨hone.1.trans hx.1.le,hx.2.le⟩ hx.1.le
  exact hn ⟨le_rfl,hone.2⟩ ⟨hge,ht.2⟩ hge

end Bio.glucose_insulin_sdm_global_stability.Freq
