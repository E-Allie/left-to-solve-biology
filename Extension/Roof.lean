import Extension.AffineFloor

/-! A parameter-uniform roof for complete glucose trajectories. -/
open Set Real
namespace Bio.glucose_insulin_sdm_global_stability.Model
open Sector

noncomputable def amplitude (m : Model) (r : ℝ) := m.a*m.d/r^2
noncomputable def supply (m : Model) (r : ℝ) := m.b/(m.α*r)

lemma amplitude_pos (m : Model) {r : ℝ} (hr : 0 < r) : 0 < m.amplitude r :=
  div_pos (mul_pos m.ha m.hd) (sq_pos_of_pos hr)
lemma supply_pos (m : Model) {r : ℝ} (hr : 0 < r) : 0 < m.supply r :=
  div_pos m.hb (mul_pos m.hα hr)

lemma glucose_rise {m : Model} {G I : ℝ → ℝ} {τ s t : ℝ} (h : m.Entire τ G I)
    (hs : s ≤ t) : G t-G s ≤ m.b*(t-s) := by
  rcases hs.eq_or_lt with rfl|h'
  · simp
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun t => (h.2.1 t).continuousAt
  obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope G
    (fun x => m.b-m.e*G x-m.a*G x*I x) h' hc.continuousOn (fun x _ => h.2.1 x)
  obtain ⟨hg,hi⟩ := m.entire_pos h x
  rw [← div_le_iff₀ (sub_pos.mpr h'),← hx]
  linarith only [mul_pos m.he hg,mul_pos (mul_pos m.ha hg) hi]

lemma lower_line {B b U u R z : ℝ} (hB : 0 < B) (hb : 0 < b) (hR : 0 ≤ R)
    (hu : u ≤ U) (h : B*u ≤ b*U) (hz : 0 < z) (hs : U-B*R ≤ z) :
    u-b*R ≤ z := by
  rcases le_total B b with hle|hle
  · linarith only [hu,hs,mul_le_mul_of_nonneg_right hle hR]
  apply le_of_mul_le_mul_left _ hB
  linarith only [h,mul_le_mul_of_nonneg_right hle hz.le,
    mul_le_mul_of_nonneg_left hs hb.le]

lemma production {m : Model} {τ r U u b T p d A Q : ℝ}
    (hr : 0 < r) (ht : 0 ≤ τ) (ht' : r*τ ≤ T)
    (hb : 0 < b) (hu : u ≤ U) (hu' : u ≤ 1) (hl : m.supply r*u ≤ b*U)
    (hp : 0 < p) (htan : Sector.Tangent m.γ p d)
    (hA : 0 < A) (ha : A ≤ m.amplitude r) (hQ : 0 < Q) (hq : m.c/r ≤ Q)
    {G I : ℝ → ℝ} (h : m.Entire τ G I) (t : ℝ) (hg : m.α*U < G t) :
    A/Q*(p*(u-b*T)-d-p*b/Q) ≤ (m.a/r)*I t := by
  let Y := fun x => m.a/r*I x
  have hc : Continuous Y := continuous_const.mul
    (continuous_iff_continuousAt.mpr (fun t => (h.2.2 t).continuousAt))
  have hY (x) : 0 ≤ Y x := (mul_pos (div_pos m.ha hr) (m.entire_pos h x).2).le
  apply affine_filter hr hA hQ (mul_pos hp hb) hc hY
  intro s hs
  let R := T+r*(t-s)
  have hR : 0 ≤ R := add_nonneg ((mul_nonneg hr.le ht).trans ht')
    (mul_nonneg hr.le (sub_nonneg.mpr hs))
  have hα := m.hα
  have hx := (m.entire_pos h (s-τ)).1
  let z := G (s-τ)/m.α
  have hz : 0 < z := div_pos hx hα
  have h1 : U-m.supply r*R ≤ z := by
    have hl₁ : r*(t-(s-τ)) ≤ R := by unfold R;linarith only [ht']
    have h2 := mul_le_mul_of_nonneg_left hl₁ (m.supply_pos hr).le
    have h3 : m.supply r*(r*(t-(s-τ))) = m.b*(t-(s-τ))/m.α := by
      unfold supply
      field_simp
    rw [h3] at h2
    have h4 := div_le_div_of_nonneg_right (glucose_rise h ((sub_le_self _ ht).trans hs)) hα.le
    have h5 := (lt_div_iff₀ hα).mpr (show U*m.α < G t by rwa [mul_comm])
    unfold z
    rw [sub_div] at h4
    linarith only [h2,h4,h5]
  have h2 := lower_line (m.supply_pos hr) hb hR hu hl hz h1
  have ha' := htan z (u-b*R) hz
    ((sub_le_self _ (mul_nonneg hb.le hR)).trans hu') h2
  have hf : 0 ≤ Sector.hill m.γ z := by unfold Sector.hill; positivity
  have hh : A*(p*(u-b*T)-d+p*b*r*(s-t)) ≤ m.amplitude r*Sector.hill m.γ z := by
    apply le_trans _ (mul_le_mul_of_nonneg_right ha hf)
    apply mul_le_mul_of_nonneg_left _ hA.le
    exact le_trans (le_of_eq (by unfold R;ring)) ha'
  have hb' := mul_le_mul_of_nonneg_right hq (hY s)
  refine ⟨_,(h.2.2 s).const_mul (m.a/r),?_⟩
  apply (mul_le_mul_of_nonneg_left (sub_le_sub hh hb') hr.le).trans_eq
  rw [m.ratio_secretion hx]
  unfold amplitude Sector.hill Y z
  field_simp

theorem affine_roof {m : Model} {τ r U u b T p d A Q : ℝ}
    (hr : 0 < r) (ht : 0 ≤ τ) (ht' : r*τ ≤ T)
    (hb : 0 < b) (hu : u ≤ U) (hu' : u ≤ 1) (hU : 0 < U) (hl : m.supply r*u ≤ b*U)
    (hp : 0 < p) (htan : Sector.Tangent m.γ p d)
    (hA : 0 < A) (ha : A ≤ m.amplitude r) (hQ : 0 < Q) (hq : m.c/r ≤ Q)
    (hneg : m.supply r < U * (A/Q*(p*(u-b*T)-d-p*b/Q))) :
    m.Roof τ (m.α*U) := by
  intro G I h
  obtain ⟨B,_,hB⟩ := h.1
  let L := A/Q*(p*(u-b*T)-d-p*b/Q)
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun t => (h.2.1 t).continuousAt
  have hα := m.hα
  let k := m.α*r*(U*L-m.supply r)
  have hk : 0 < k := mul_pos (mul_pos hα hr) (sub_pos.mpr hneg)
  apply upper_drift hc (fun t => (hB t).1.2) hk
  intro t hg
  have hi : L ≤ (m.a/r)*I t :=
    production hr ht ht' hb hu hu' hl hp htan hA ha hQ hq h t hg
  have hhi := mul_le_mul_of_nonneg_left hi hr.le
  rw [← mul_assoc r (m.a/r),mul_div_cancel₀ _ hr.ne'] at hhi
  have he := mul_le_mul_of_nonneg_left hhi (mul_pos hα hU).le
  have he' := mul_le_mul_of_nonneg_right hg.le (mul_pos m.ha (m.entire_pos h t).2).le
  have he'' : m.α*r*m.supply r = m.b := mul_div_cancel₀ _ (mul_pos hα hr).ne'
  refine ⟨_,h.2.1 t,?_⟩
  unfold k
  linarith only [he,he',he'',mul_pos m.he (m.entire_pos h t).1]

end Bio.glucose_insulin_sdm_global_stability.Model
