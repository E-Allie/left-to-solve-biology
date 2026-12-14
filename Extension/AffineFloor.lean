import Extension.Tangents
import Extension.Ceiling

/-!
A lower affine bound on the secretion forcing in the past can be filtered
exactly. At high glucose values this gives a uniform negative drift.
-/
open Set Real Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Sector

lemma affine_filter {Y : ℝ → ℝ} {r A Q u v t : ℝ} (hr : 0 < r) (hA : 0 < A)
    (hQ : 0 < Q) (hv : 0 < v) (hc : Continuous Y) (hy : ∀ s, 0 ≤ Y s)
    (h : ∀ s ≤ t, ∃ d, HasDerivAt Y d s ∧
      r*(A*(u+v*r*(s-t))-Q*Y s) ≤ d) :
    A/Q*(u-v/Q) ≤ Y t := by
  let W := fun s => A/Q*(u+v*r*(s-t)-v/Q)
  let R := (|u|+1)/(v*r)
  have hR : 0 ≤ R := by unfold R;positivity
  have h₀ : W (t-R) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ A/Q)
    have he : v*r*R = |u|+1 := mul_div_cancel₀ _ (by positivity)
    linarith only [he,le_abs_self u,div_pos hv hQ]
  let f := fun x => Y (t-R+x) - W (t-R+x)
  have h₁ : 0 ≤ f R := by
    have hcont : Continuous f := by unfold f W;fun_prop
    refine OrbitLimit.floor hR hcont.continuousOn ?_ ?_
    · simp only [f,add_zero,sub_nonneg]
      exact h₀.trans (hy _)
    intro x hx hneg
    let s := t-R+x
    obtain ⟨d,hd,hp⟩ := h s (by unfold s;linarith only [hx.2])
    have dw : HasDerivAt W (A/Q*(v*r)) s := by
      simpa using (((((hasDerivAt_id' s).sub_const t).const_mul (v*r)).const_add u).sub_const
        (v/Q)).const_mul (A/Q)
    refine ⟨_,Model.shift_deriv (hd.sub dw),?_⟩
    have hw : A/Q*(v*r) = r*(A*(u+v*r*(s-t))-Q*W s) := by
      unfold W
      field_simp
      ring
    have hle : Y s < W s := sub_neg.mp hneg
    rw [hw]
    exact sub_pos.mpr (lt_of_lt_of_le (mul_lt_mul_of_pos_left
      (sub_lt_sub_left (mul_lt_mul_of_pos_left hle hQ) _) hr) hp)
  simpa [f,W] using h₁

lemma upper_drift {G : ℝ → ℝ} {B U k : ℝ} (hc : Continuous G) (hb : ∀ t, G t ≤ B)
    (hk : 0 < k) (hd : ∀ t, U < G t → ∃ d, HasDerivAt G d t ∧ d ≤ -k)
    (t : ℝ) : G t ≤ U := by
  by_contra! ht
  have hall (s : ℝ) (hs : s ≤ t) : U < G s := by
    by_contra! h0
    refine ht.not_ge (Model.no_escape hc.continuousOn ?_ h0 t hs)
    intro z _ hz
    obtain ⟨d,h1,h2⟩ := hd z hz
    exact ⟨d,h2.trans_lt (neg_neg_of_pos hk),h1⟩
  let R := (B-U+1)/k
  have hR : 0 < R := div_pos (by linarith only [ht,hb t]) hk
  have h1 : t-R < t := sub_lt_self _ hR
  have hf (s : ℝ) (hs : s ∈ Ioo (t-R) t) : HasDerivAt G (deriv G s) s ∧ deriv G s ≤ -k := by
    obtain ⟨d,h1,h2⟩ := hd _ (hall s hs.2.le)
    rw [h1.deriv]
    exact ⟨h1,h2⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope G (deriv G) h1
    hc.continuousOn (fun s hs => (hf _ hs).1)
  have hh := (hf z hz).2
  rw [he,div_le_iff₀ (sub_pos.mpr h1),sub_sub_cancel] at hh
  have hr : k*R = B-U+1 := mul_div_cancel₀ _ hk.ne'
  linarith only [hh,hb (t-R),ht,hr]

end Bio.glucose_insulin_sdm_global_stability.Sector
