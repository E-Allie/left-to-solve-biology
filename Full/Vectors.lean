import Full.Approx

/-! Kernel verification of the scales and monomials in the polynomial vectors. -/
namespace Bio.glucose_insulin_sdm_global_stability.Local
open Pack (At2)

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

lemma unitCast : (uUnit:ℝ) = (M:ℝ)*1000^3 := by
  exact (Nat.cast_mul M (1000^3)).trans (congrArg ((M:ℝ)*·) (by norm_num))

lemma change_value {x y u v : ℝ} {a : Pack.Code} {n : ℕ}
    (h : At2 x y n a u) (he : u = v) : At2 x y n a v := he ▸ h

lemma Approx.lw {b : Polys} {z : Values} {r : Region} {x v u w : ℝ}
    (h : Approx b u z) (p : Point r x v u w) :
    VectorBound u w 1 uUnit (lw b r) (L z x v) := by
  have k := (h.den w).times (At2.nat u w 1000000)
  intro i
  fin_cases i
  · refine change_value ((k.times p.x).widen (show 0 ≤ 1 by decide)) ?_
    simp only [unitCast]
    simp [L]
    ring
  · refine change_value ((k.times p.v).widen (show 1 ≤ 1 by decide)) ?_
    simp only [unitCast]
    simp [L]
    ring
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit
  · exact vec_zero u w 1 uUnit

lemma Approx.rw2 {b : Polys} {z : Values} {r : Region} {x v u w : ℝ}
    (h : Approx b u z) (p : Point r x v u w) :
    VectorBound u w 3 uUnit (rw2 b r) (R z x v) := by
  have k := (h.den w).times (At2.nat u w 1000)
  intro i
  fin_cases i
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · refine change_value ((k.times (p.x.times p.x)).widen (show 0 ≤ 3 by decide)) ?_
    simp only [unitCast]
    simp [R]
    ring
  · refine change_value ((k.times (p.x.times p.v)).widen (show 1 ≤ 3 by decide)) ?_
    simp only [unitCast]
    simp [R]
    ring
  · refine change_value ((k.times (p.v.times p.v)).widen (show 2 ≤ 3 by decide)) ?_
    simp only [unitCast]
    simp [R]
    ring
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit

lemma Approx.nw {b : Polys} {z : Values} {r : Region} {x v u w : ℝ}
    (h : Approx b u z) (p : Point r x v u w) :
    VectorBound u w 3 uUnit (nw b r) (N z x v) := by
  have k := h.den w
  have a := (p.x.times p.x).times p.x
  have c := (p.x.times p.x).times p.v
  have e := p.x.times (p.v.times p.v)
  have two : At2 u w 0 (Pack.num 2) 2 := by simpa using At2.nat u w 2
  intro i
  fin_cases i
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · exact vec_zero u w 3 uUnit
  · refine change_value ((a.times (err_ok h.f w)).widen (show 0 ≤ 3 by decide)) ?_
    simp only [unitCast]
    simp [N]
    ring
  · refine change_value ((a.times (err_ok h.g w)).widen (show 0 ≤ 3 by decide)) ?_
    simp only [unitCast]
    simp [N]
    ring
  · refine change_value ((c.times (err_ok h.df w)).widen (show 1 ≤ 3 by decide)) ?_
    simp only [unitCast]
    simp [N]
    ring
  · refine change_value ((c.times (err_ok h.dg w)).widen (show 1 ≤ 3 by decide)) ?_
    simp only [unitCast]
    simp [N]
    ring
  · refine change_value ((k.times a).widen (show 0 ≤ 3 by decide)) ?_
    simp only [unitCast]
    simp [N]
    ring
  · refine change_value ((k.times c).widen (show 1 ≤ 3 by decide)) ?_
    simp only [unitCast]
    simp [N]
    ring
  · refine change_value ((k.times ((two.times e).diff (a.widen (by decide : 0 ≤ 2)))).widen (show 2 ≤ 3 by decide)) ?_
    simp only [unitCast]
    simp [N]
    ring
  · refine change_value ((k.times (p.v.times (p.v.times p.v))).widen (show 3 ≤ 3 by decide)) ?_
    simp only [unitCast]
    simp [N]
    ring
  · refine change_value ((k.minus.times e).widen (show 2 ≤ 3 by decide)) ?_
    simp only [unitCast]
    simp [N]
    ring

lemma Approx.uw {b : Polys} {z : Values} {r : Region} {x v u w : ℝ}
    (h : Approx b u z) (p : Point r x v u w) :
    VectorBound u w 3 uUnit (Local.uw b r) (R z x v + N z x v) := by
  intro i
  rw [Pi.add_apply,mul_add]
  exact (h.rw2 p i).plus (h.nw p i)

end Bio.glucose_insulin_sdm_global_stability.Local
