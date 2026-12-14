import Extension.Linearize

/-! Attach an eigenmode to the left of the joining time. -/
open Set Real Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability

noncomputable def splice (f g : ℝ → ℝ) (t : ℝ) := if t ≤ 0 then f t else g t

lemma join_time {f g : ℝ → ℝ} (h : Continuous f) (k : ContinuousOn g (Ici 0))
    (he : f 0 = g 0) : Continuous (splice f g) := by
  have h₁ : ContinuousOn (splice f g) (Iic 0) := h.continuousOn.congr
    (fun x hx => if_pos (mem_Iic.mp hx))
  have h₂ : ContinuousOn (splice f g) (Ici 0) := k.congr (by
    intro x hx
    unfold splice
    split
    next hle => rw [le_antisymm hle (mem_Ici.mp hx),he]
    rfl)
  rw [← continuousOn_univ,← Iic_union_Ici (a := (0:ℝ))]
  exact h₁.union_of_isClosed h₂ isClosed_Iic isClosed_Ici

lemma left_deriv {f g : ℝ → ℝ} {t z : ℝ} (ht : t < 0) (h : HasDerivAt f z t) :
    HasDerivAt (splice f g) z t := by
  apply h.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact if_pos (mem_Iio.mp hs).le

lemma right_deriv {f g : ℝ → ℝ} {t z : ℝ} (ht : 0 < t) (h : HasDerivAt g z t) :
    HasDerivAt (splice f g) z t := by
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact if_neg (not_le.mpr (mem_Ioi.mp hs))

namespace Scale

def Stable {m : Model} (s : Scale m) (τ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ G I, m.Sol τ G I →
    (∀ t ∈ Icc (-τ) 0, |G t-s.E.1| < δ ∧ |I t-s.E.2| < δ) →
      ∀ t ≥ 0, |G t-s.E.1| < ε ∧ |I t-s.E.2| < ε

structure CloseSolution {m : Model} (s : Scale m) {τ β : ℝ} (ht : 0 ≤ τ) (hb : 0 < β)
    (r : (s.weighted ht hb).Mode) (δ k : ℝ) (G I : ℝ → ℝ) : Prop where
  pos : 0 < k
  sol : m.Sol τ G I
  near : ∀ t ≥ -τ, |G t-s.E.1| < δ ∧ |I t-s.E.2| < δ
  x : ∀ t ∈ Icc (-τ) 0, s.wx β G t = k*r.f t
  y : ∀ t ∈ Icc (-τ) 0, s.wy β I t = k*r.g t

lemma close_of_stable {m : Model} {s : Scale m} {τ β δ : ℝ} (hs : s.Stable τ)
    (ht : 0 < τ) (hb : 0 < β) (r : (s.weighted ht.le hb).Mode) (hd : 0 < δ) :
    ∃ k G I, s.CloseSolution ht.le hb r δ k G I := by
  obtain ⟨η,hη,keep⟩ := hs δ hd
  obtain ⟨B,hB,hr⟩ := r.left
  let D := s.coupling
  have hD : 0 < D := s.coupling_pos
  let ε := min (min η δ) (min s.E.1 s.E.2)
  have he : 0 < ε := lt_min (lt_min hη hd) (lt_min s.eqm.1 s.eqm.2.1)
  let α := ε/(2*((1+D)*B))
  have hα : 0 < α := by unfold α;positivity
  let g := fun t => s.E.1 + D*α*exp (β*t)*r.f t
  let i := fun t => s.E.2 + α*exp (β*t)*r.g t
  have cf : Continuous r.f := continuous_iff_continuousAt.mpr (fun t => (r.df t).continuousAt)
  have cg : Continuous r.g := continuous_iff_continuousAt.mpr (fun t => (r.dg t).continuousAt)
  have hc : Continuous g := by unfold g;fun_prop
  have hci : Continuous i := by unfold i;fun_prop
  have ha : (1+D)*α*B < ε := by
    apply lt_of_eq_of_lt _ (half_lt_self he)
    unfold α
    field_simp
  have hnear (t : ℝ) (h : t ≤ 0) : |g t-s.E.1| < ε ∧ |i t-s.E.2| < ε := by
    have h0 : exp (β*t) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb.le h)
    have h₁ := mul_le_of_le_one_right (show 0 ≤ D*α by positivity) h0
    have h₂ := mul_le_of_le_one_right hα.le h0
    have h₃ : D*α ≤ (1+D)*α := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hα.le
    have h₄ : α ≤ (1+D)*α := le_mul_of_one_le_left hα.le (le_add_of_nonneg_right hD.le)
    unfold g i
    rw [add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < D*α*exp _),
      abs_mul (α*exp _),abs_of_pos (by positivity : 0 < α*exp _)]
    exact ⟨(mul_le_mul (h₁.trans h₃) (hr t h).1 (abs_nonneg _) (by positivity)).trans_lt ha,
      (mul_le_mul (h₂.trans h₄) (hr t h).2 (abs_nonneg _) (by positivity)).trans_lt ha⟩
  have hp (t : ℝ) (hm : t ∈ Icc (-τ) 0) : 0 < g t ∧ 0 < i t := by
    have h1 := (lt_min_iff.mp (lt_min_iff.mp (hnear t hm.2).1).2).1
    have h2 := (lt_min_iff.mp (lt_min_iff.mp (hnear t hm.2).2).2).2
    constructor <;> linarith only [(abs_lt.mp h1).1,(abs_lt.mp h2).1]
  obtain ⟨G,I,hsol,hG,hI⟩ := m.exists_solution ht hc.continuousOn hci.continuousOn hp
  have h0 (t : ℝ) (hm : t ∈ Icc (-τ) 0) : |G t-s.E.1| < min η δ ∧ |I t-s.E.2| < min η δ := by
    rw [hG hm,hI hm]
    exact ⟨(lt_min_iff.mp (hnear t hm.2).1).1,(lt_min_iff.mp (hnear t hm.2).2).1⟩
  refine ⟨D*α,G,I,mul_pos hD hα,hsol,?_,?_,?_⟩
  · intro t htt
    rcases le_total t 0 with h|h
    · exact ⟨(lt_min_iff.mp (h0 t ⟨htt,h⟩).1).2,(lt_min_iff.mp (h0 t ⟨htt,h⟩).2).2⟩
    exact keep G I hsol (fun a hm =>
      ⟨(lt_min_iff.mp (h0 a hm).1).1,(lt_min_iff.mp (h0 a hm).2).1⟩) t h
  · intro t hm
    rw [wx,hG hm]
    unfold g
    rw [add_sub_cancel_left,neg_mul,exp_neg]
    field_simp
  intro t hm
  rw [wy,hI hm]
  unfold i D
  rw [add_sub_cancel_left,neg_mul,exp_neg]
  field_simp

end Scale
end Bio.glucose_insulin_sdm_global_stability
