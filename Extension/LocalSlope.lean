import SDM.Global
import SDM.Uniqueness
import SDM.Transfer

/-!
A feedback slope bound on a restricted glucose range. Extend the delayed
force by its tangent at the upper cutoff. Inside the range the original
motion still solves the extended equation.
-/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Oscillator

noncomputable def tangent (o : Oscillator) (h x : ℝ) :=
  o.p (min x h) + o.l h * (x - min x h)

lemma tangent_left (o : Oscillator) {h x : ℝ} (hx : x ≤ h) :
    o.tangent h x = o.p x := by simp [tangent,min_eq_left hx]

lemma tangent_right (o : Oscillator) {h x : ℝ} (hx : h ≤ x) :
    o.tangent h x = o.p h + o.l h * (x-h) := by rw [tangent,min_eq_right hx]

lemma tangent_deriv (o : Oscillator) (h x : ℝ) :
    HasDerivAt (o.tangent h) (o.l (min x h)) x := by
  have hr (y : ℝ) :
      HasDerivAt (fun t => o.p h + o.l h*(t-h)) (o.l h) y := by
    simpa using (((hasDerivAt_id' y).sub_const h).const_mul (o.l h)).const_add (o.p h)
  rcases lt_trichotomy x h with hx | rfl | hx
  · rw [min_eq_left hx.le]
    apply (o.dp x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact o.tangent_left (mem_Iio.mp ht).le
  · rw [min_self,← hasDerivWithinAt_univ,← Iic_union_Ici (a := x)]
    exact ((o.dp x).hasDerivWithinAt.congr (fun _ ht => o.tangent_left ht)
      (o.tangent_left le_rfl)).union
        ((hr x).hasDerivWithinAt.congr (fun _ ht => o.tangent_right ht)
          (o.tangent_right le_rfl))
  rw [min_eq_right hx.le]
  apply (hr x).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact o.tangent_right (mem_Ioi.mp ht).le

noncomputable def cut (o : Oscillator) {h B : ℝ} (hh : 0 ≤ h) (hb : 0 < B)
    (hl : ∀ t, t ≤ h → o.l t ≤ B) : Oscillator where
  c := o.c
  L := B
  f := o.f
  k := o.k
  p := o.tangent h
  l x := o.l (min x h)
  hc := o.hc
  hL := hb
  f0 := o.f0
  p0 := (o.tangent_left hh).trans o.p0
  df := o.df
  dp := o.tangent_deriv h
  ck := o.ck
  cl := o.cl.comp (continuous_id.min continuous_const)
  hk := o.hk
  hl x := o.hl (min x h)
  hmax x := hl (min x h) (min_le_right _ _)

noncomputable def shiftCut {o : Oscillator} {τ : ℝ} (u : o.Motion τ)
    {h B T : ℝ} (hh : 0 ≤ h) (hb : 0 < B)
    (hl : ∀ t, t ≤ h → o.l t ≤ B) (ht : 0 ≤ T)
    (hu : ∀ t, -τ ≤ t → u.x (T+t) ≤ h) : (o.cut hh hb hl).Motion τ where
  x t := u.x (T+t)
  v t := u.v (T+t)
  cx := u.cx.comp (continuous_const.add continuous_id)
  cv := u.cv.comp (continuous_const.add continuous_id)
  dx t h' := Model.shift_deriv (u.dx _ (add_pos_of_nonneg_of_pos ht h'))
  dv t h' := by
    have he := hu (t-τ) (by linarith)
    rw [← add_sub_assoc] at he
    simp only [cut,← add_sub_assoc,o.tangent_left he]
    exact Model.shift_deriv (u.dv _ (add_pos_of_nonneg_of_pos ht h'))

end Bio.glucose_insulin_sdm_global_stability.Oscillator
