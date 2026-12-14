import Extension.Orbit13

/-! The upper glucose drift can be improved using the minimum insulin
forced by the same complete glucose trajectory. -/
open Real Set
namespace Bio.glucose_insulin_sdm_global_stability.UnitOrbit

lemma support_power {x t p w : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hp : 1 ≤ p)
    (hw : w ≤ t^p) (h0 : 0 ≤ w) :
    w + w*p/t*(x-t) ≤ x^p := by
  have h1 := one_add_mul_self_le_rpow_one_add
    (s := x/t-1) (by linarith only [div_nonneg hx ht.le]) hp
  rw [add_sub_cancel,Real.div_rpow hx ht.le,le_div_iff₀ (Real.rpow_pos_of_pos ht _)] at h1
  have he : w + w*p/t*(x-t) = (1+p*(x/t-1))*w := by field_simp
  rw [he]
  rcases le_total 0 (1+p*(x/t-1)) with h|h
  · exact (mul_le_mul_of_nonneg_left hw h).trans h1
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg h h0) (Real.rpow_nonneg hx _)

def Limit (o : UnitOrbit) (m R : ℝ) : Prop :=
  ∀ t, o.M-(o.E+o.y t)*o.z t ≤ m-R*o.z t

noncomputable def floor (o : UnitOrbit) := o.M/(o.E+o.H)
lemma floor_pos (o : UnitOrbit) : 0 < o.floor := div_pos o.hm (add_pos o.he o.hh)
lemma floor_le (o : UnitOrbit) : o.floor ≤ 1 := (o.low 0).trans (o.hz 0).2
lemma from_floor (o : UnitOrbit) : o.floor*(o.E+o.H) = o.M :=
  div_mul_cancel₀ _ (add_pos o.he o.hh).ne'

lemma insulin_floor (o : UnitOrbit) (t : ℝ) : o.H*o.floor^o.γ ≤ o.y t := by
  have hq := zero_lt_one.trans_le o.hq
  apply Model.floor_on_line (mul_pos o.hr hq) o.hy _ t
  intro x
  obtain ⟨v,hv,h⟩ := o.force x
  exact ⟨v,hv,le_trans (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow o.floor_pos.le (o.low _) (zero_le_one.trans o.hg))
      o.hh.le) le_rfl) (mul_pos o.hr hq).le) h⟩

lemma lower_pow (o : UnitOrbit) {p h : ℝ} (hp : o.γ ≤ p) (hh : h ≤ o.H)
    (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    h*x^p ≤ o.H*x^o.γ :=
  mul_le_mul hh (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 hp)
    (Real.rpow_nonneg hx.1.le _) o.hh.le

lemma reserve (o : UnitOrbit) {m h H e p t w R : ℝ}
    (hm : o.M ≤ m) (he : e ≤ o.E) (hh : h ≤ o.H) (hH : o.H ≤ H)
    (hp : o.γ ≤ p) (hpos : 0 < h) (ht : 0 < t) (hw : w ≤ t^p) (hw' : 0 ≤ w)
    (hm' : (e+H)*t ≤ m) (hk : h*w*p ≤ t*(e+H)) (hR : R ≤ e+h*w)
    (s : ℝ) : o.M-o.E-o.y s ≤ m-R := by
  have hy := (o.lower_pow hp hh _ ⟨o.floor_pos,o.floor_le⟩).trans (o.insulin_floor s)
  rcases le_total t o.floor with hle|hle
  · have hy' := (mul_le_mul_of_nonneg_left (hw.trans
      (Real.rpow_le_rpow ht.le hle (zero_le_one.trans (o.hg.trans hp)))) hpos.le).trans hy
    linarith only [hm,he,hy',hR]
  have h1 := (mul_le_mul_of_nonneg_left
    (support_power o.floor_pos.le ht (o.hg.trans hp) hw hw') hpos.le).trans hy
  have h2 : h*(w*p/t) ≤ e+H := by
    rw [← mul_div_assoc,div_le_iff₀ ht]
    linarith only [hk]
  have h3 := mul_le_mul_of_nonpos_right h2 (sub_nonpos.mpr hle)
  have h4 := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr o.floor_le)
  have h5 := mul_le_mul_of_nonneg_left hH o.floor_pos.le
  linarith only [h1,h3,h4,h5,hm',hR,o.from_floor]

lemma improved (o : UnitOrbit) {m h H e p t w R : ℝ}
    (hm : o.M ≤ m) (he : e ≤ o.E) (hh : h ≤ o.H) (hH : o.H ≤ H)
    (hp : o.γ ≤ p) (hpos : 0 < h) (ht : 0 < t) (hw : w ≤ t^p) (hw' : 0 ≤ w)
    (hm' : (e+H)*t ≤ m) (hk : h*w*p ≤ t*(e+H)) (hR : R ≤ e+h*w) :
    o.Limit m R := by
  intro s
  have h₀ := o.reserve hm he hh hH hp hpos ht hw hw' hm' hk hR s
  linarith only [mul_le_mul_of_nonneg_right h₀ (o.hz s).1.le,
    mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (o.hz s).2)]

end Bio.glucose_insulin_sdm_global_stability.UnitOrbit
