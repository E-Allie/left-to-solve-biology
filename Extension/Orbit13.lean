import Extension.Wider

/-! Normalize a bounded complete trajectory by the supremum of glucose
on that very trajectory. The upper endpoint need not be attained. -/
open Set Real
namespace Bio.glucose_insulin_sdm_global_stability

structure UnitOrbit where
  r : ℝ
  τ : ℝ
  q : ℝ
  E : ℝ
  M : ℝ
  H : ℝ
  γ : ℝ
  z : ℝ → ℝ
  y : ℝ → ℝ
  hr : 0 < r
  ht : 0 ≤ τ
  hq : 1 ≤ q
  he : 0 < E
  hm : 0 < M
  hh : 0 < H
  hg : 1 ≤ γ
  hz : ∀ t, z t ∈ Ioc (0:ℝ) 1
  hy : ∀ t, 0 ≤ y t
  low : ∀ t, M/(E+H) ≤ z t
  top : ∀ b, (∀ t, z t ≤ b) → 1 ≤ b
  flow : ∀ t, HasDerivAt z (r*(M-(E+y t)*z t)) t
  force : ∀ t, ∃ v, HasDerivAt y v t ∧
    r*q*(H*(z (t-τ))^γ-y t) ≤ v

namespace Model
noncomputable def level (m : Model) (r U : ℝ) := m.a*m.secretion U/(r*m.c)
noncomputable def recharge (m : Model) (r U : ℝ) := m.b/(r*U)
noncomputable def budget (m : Model) (r : ℝ) := m.a*m.d/(r*m.c)

lemma level_pos (m : Model) {r U : ℝ} (hr : 0 < r) (hu : 0 < U) : 0 < m.level r U :=
  div_pos (mul_pos m.ha (m.secretion_pos hu)) (mul_pos hr m.hc)

lemma level_value (m : Model) {U : ℝ} (r : ℝ) (hu : 0 < U) :
    m.level r U = m.budget r * Sector.hill m.γ (U/m.α) := by
  rw [level,m.ratio_secretion hu,budget,Sector.hill]
  ring

lemma hit_lower (m : Model) {x U : ℝ} (hx : 0 < x) (hu : x ≤ U) :
    m.secretion U*(x/U)^m.γ ≤ m.secretion x := by
  have hU := hx.trans_le hu
  have h1 := Real.rpow_pos_of_pos hx m.γ
  have h2 := Real.rpow_pos_of_pos hU m.γ
  have h3 := Real.rpow_pos_of_pos m.hα m.γ
  have h4 := Real.rpow_le_rpow hx.le hu m.hγ.le
  simp only [secretion,hill,max_eq_left hU.le,max_eq_left hx.le,
    Real.div_rpow hx.le hU.le]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ m.hd.le
  have he : U^m.γ / (m.α^m.γ+U^m.γ) * (x^m.γ/U^m.γ) =
      x^m.γ/(m.α^m.γ+U^m.γ) := by field_simp
  rw [he]
  exact div_le_div_of_nonneg_left h1.le (by positivity) (add_le_add le_rfl h4)

lemma recharge_floor (m : Model) {r U : ℝ} (hr : 0 < r) (hu : 0 < U) :
    m.recharge r U/(m.e/r+m.level r U) = m.H U/U := by
  have hp := m.drain_pos U
  have hc := m.hc
  have he : m.e/r+m.level r U = m.drain U/r := by
    unfold level drain J
    field_simp
  rw [he,recharge,H]
  field_simp

noncomputable def orbit {m : Model} {τ U r : ℝ} (hr : 0 < r) (ht : 0 ≤ τ)
    (hq : 1 ≤ m.c/r) (hg : 1 ≤ m.γ)
    {G I : ℝ → ℝ} (h : m.Entire τ G I)
    (hu : IsLUB (range G) U) : UnitOrbit := by
  have hU := (m.entire_pos h 0).1.trans_le (hu.1 (mem_range_self 0))
  have hm (t : ℝ) : 0 < G t ∧ G t ≤ U :=
    ⟨(m.entire_pos h t).1,hu.1 (mem_range_self t)⟩
  have hGL := (m.range_map (l := 0) (u := U) h fun t => ⟨(hm t).1.le,(hm t).2⟩).2
  refine ⟨r,τ,m.c/r,m.e/r,m.recharge r U,m.level r U,m.γ,fun t => G t/U,
    fun t => m.a/r*I t,hr,ht,hq,div_pos m.he hr,div_pos m.hb (mul_pos hr hU),
    m.level_pos hr hU,hg,?_,?_,?_,?_,?_,?_⟩
  · intro t
    exact ⟨div_pos (hm _).1 hU,(div_le_one hU).mpr (hm t).2⟩
  · exact fun t => (mul_pos (div_pos m.ha hr) (m.entire_pos h t).2).le
  · intro t
    rw [m.recharge_floor hr hU]
    exact div_le_div_of_nonneg_right (hGL t).1 hU.le
  · intro b hb
    apply le_of_mul_le_mul_right _ hU
    rw [one_mul]
    apply hu.2
    rintro _ ⟨t,rfl⟩
    exact (div_le_iff₀ hU).mp (hb t)
  · intro t
    refine ((h.2.1 t).div_const U).congr_deriv ?_
    unfold recharge
    field_simp
    ring
  intro t
  refine ⟨_,(h.2.2 t).const_mul (m.a/r),?_⟩
  have h' := m.hit_lower (hm (t-τ)).1 (hm (t-τ)).2
  have hc := m.hc
  apply le_trans (b := m.a/r*(m.secretion U*(G (t-τ)/U)^m.γ - m.c*I t))
  · unfold level
    exact le_of_eq (by field_simp)
  exact mul_le_mul_of_nonneg_left (sub_le_sub h' le_rfl) (div_pos m.ha hr).le

lemma peak {m : Model} {τ : ℝ} {G I : ℝ → ℝ} (h : m.Entire τ G I) :
    ∃ U, IsLUB (range G) U ∧ 0 < U ∧ (baseScale m).E.1 ≤ U := by
  obtain ⟨B,_,hb⟩ := h.1
  let U := sSup (range G)
  have hu : IsLUB (range G) U := isLUB_csSup (range_nonempty G)
    ⟨B,by rintro _ ⟨t,rfl⟩;exact (hb t).1.2⟩
  have h1 := (m.entire_pos h 0).1.trans_le (hu.1 (mem_range_self 0))
  have hh := (m.range_map (l:=0) (u:=U) h
    (fun t => ⟨(hb t).1.1,hu.1 (mem_range_self t)⟩)).2
  refine ⟨U,hu,h1,?_⟩
  have hle := (hh 0).1.trans (hu.1 (mem_range_self 0))
  by_contra! hgt
  exact hgt.not_ge (((baseScale m).fixed_scalar.symm.trans_le (m.Hanti hgt.le)).trans hle)

end Model
end Bio.glucose_insulin_sdm_global_stability
