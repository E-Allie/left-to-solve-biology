import SDM.Scalar

/-! Trajectories and energy in log coordinates. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability
open Steps
namespace Oscillator

/-- Values outside the physical domain can be extended by constants. -/
structure Motion (o : Oscillator) (τ : ℝ) where
  x : ℝ → ℝ
  v : ℝ → ℝ
  cx : Continuous x
  cv : Continuous v
  dx : ∀ t : ℝ, 0 < t → HasDerivAt x (v t) t
  dv : ∀ t : ℝ, 0 < t → HasDerivAt v
    (-(o.c + o.k (x t)) * v t - o.c * o.f (x t) - o.p (x (t - τ))) t

end Oscillator

/-- Convert continuity at the origin into a rectangular bound. -/
lemma small_pair {F : ℝ × ℝ → ℝ} (hc : ContinuousAt F (0,0)) (h0 : F (0,0) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : ℝ, |x| < δ → |y| < δ → |F (x,y)| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun x y hx hy => ?_⟩
  have hp : dist (x,y) ((0,0) : ℝ × ℝ) < δ := by
    simpa only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] using And.intro hx hy
  simpa only [Real.dist_eq, h0, sub_zero] using h hp

lemma small_one {f : ℝ → ℝ} (hc : ContinuousAt f 0) (h0 : f 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : ℝ, |x| < δ → |f x| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, fun x hx => ?_⟩
  simpa only [Real.dist_eq, h0, sub_zero] using h (show dist x 0 < δ by simpa [Real.dist_eq] using hx)

lemma gap_of_increasing {f : ℝ → ℝ} (hm : StrictMono f) (h0 : f 0 = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x : ℝ, |f x| < δ → |x| < ε := by
  have hl := hm (neg_lt_zero.mpr hε)
  have hr := hm hε
  rw [h0] at hl hr
  refine ⟨min (-f (-ε)) (f ε), lt_min (neg_pos.mpr hl) hr, fun x hx => ?_⟩
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hx
  exact abs_lt.mpr ⟨hm.lt_iff_lt.mp (by linarith [neg_le_abs (f x)]),
    hm.lt_iff_lt.mp ((le_abs_self _).trans_lt h₂)⟩

/-- A restoring force and a velocity shift specify a nonnegative energy.
The force need not have a uniform strictly positive derivative. -/
structure Well where
  force : ℝ → ℝ
  shift : ℝ → ℝ
  fc : Continuous force
  sc : Continuous shift
  s0 : shift 0 = 0
  left : ∀ x, x < 0 → force x < 0
  right : ∀ x, 0 < x → 0 < force x

namespace Well

noncomputable def energy (w : Well) (x v : ℝ) : ℝ := prim w.force x + (v + w.shift x)^2 / 2

lemma increasing (w : Well) : StrictMonoOn (prim w.force) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (prim_cont w.fc).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(prim_deriv w.fc x).deriv]
  exact w.right x hx

lemma decreasing (w : Well) : StrictAntiOn (prim w.force) (Iic 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic _) (prim_cont w.fc).continuousOn
  intro x hx
  rw [interior_Iic] at hx
  rw [(prim_deriv w.fc x).deriv]
  exact w.left x hx

lemma floor_zero (w : Well) : prim w.force 0 = 0 := by simp [prim]

lemma floor_nn (w : Well) (x : ℝ) : 0 ≤ prim w.force x := by
  conv_lhs => rw [← w.floor_zero]
  rcases le_total 0 x with hx | hx
  · exact w.increasing.monotoneOn (mem_Ici.mpr le_rfl) hx hx
  exact w.decreasing.antitoneOn hx (mem_Iic.mpr le_rfl) hx

lemma nonneg (w : Well) (x v : ℝ) : 0 ≤ w.energy x v :=
  add_nonneg (w.floor_nn x) (div_nonneg (sq_nonneg _) (by norm_num))

lemma continuous (w : Well) : Continuous (fun z : ℝ × ℝ => w.energy z.1 z.2) :=
  ((prim_cont w.fc).comp continuous_fst).add
    (((continuous_snd.add (w.sc.comp continuous_fst)).pow 2).div_const 2)

lemma small (w : Well) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x v : ℝ, |x| < δ → |v| < δ → w.energy x v < ε := by
  obtain ⟨δ, hδ, h⟩ := small_pair w.continuous.continuousAt (by simp [energy, w.s0, w.floor_zero]) hε
  exact ⟨δ, hδ, fun x v hx hv => (le_abs_self _).trans_lt (h x v hx hv)⟩

lemma gap (w : Well) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x v : ℝ, w.energy x v < δ → |x| < ε ∧ |v| < ε := by
  obtain ⟨r, hr, hs⟩ := small_one w.sc.continuousAt w.s0 (half_pos hε)
  let b := min r ε
  have hb : 0 < b := lt_min hr hε
  have hl := w.decreasing (show -b ∈ Iic (0 : ℝ) from (neg_nonpos.mpr hb.le))
    (mem_Iic.mpr le_rfl) (neg_lt_zero.mpr hb)
  have hu := w.increasing (mem_Ici.mpr le_rfl) (mem_Ici.mpr hb.le) hb
  rw [w.floor_zero] at hl hu
  refine ⟨min (min (prim w.force (-b)) (prim w.force b)) ((ε/2)^2 / 2),
    lt_min (lt_min hl hu) (by positivity), ?_⟩
  intro x v h
  obtain ⟨hp, hv⟩ := lt_min_iff.mp h
  have hpx : prim w.force x < min (prim w.force (-b)) (prim w.force b) :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity : 0 ≤ (v + w.shift x)^2 / 2)) hp
  have hx : |x| < b := by
    rw [abs_lt]
    constructor
    · by_contra! hk
      exact (lt_min_iff.mp hpx).1.not_ge (w.decreasing.antitoneOn
        (hk.trans (neg_nonpos.mpr hb.le)) (neg_nonpos.mpr hb.le) hk)
    · by_contra! hk
      exact (lt_min_iff.mp hpx).2.not_ge (w.increasing.monotoneOn hb.le (hb.le.trans hk) hk)
  have hy := abs_lt.mp (hs x (lt_min_iff.mp hx).1)
  have hsq : (v + w.shift x)^2 < (ε/2)^2 := by
    unfold energy at hv
    linarith [w.floor_nn x]
  have hz := abs_lt_of_sq_lt_sq' hsq (half_pos hε).le
  exact ⟨(lt_min_iff.mp hx).2, abs_lt.mpr ⟨by linarith [hz.1,hy.2], by linarith [hz.2,hy.1]⟩⟩

end Well
end Bio.glucose_insulin_sdm_global_stability
