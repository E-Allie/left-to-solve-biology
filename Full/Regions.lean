import Full.Squares

/-! Polynomial region constraints. The third and fourth weights of the
large fit-27 band encode the delayed insulin restriction. -/
namespace Bio.glucose_insulin_sdm_global_stability.Local
open Pack (Code At2 Squares weighted weighted_ok num mul add sub)

structure Region where
  X : ℕ
  V : ℕ
  H : ℕ
  clip : Bool

noncomputable def insulin (x v : ℝ) := -x+x^2/2-x^3/6+x^4/24-(256157/100000)*v

structure Point (r : Region) (x v u w : ℝ) : Prop where
  xeq : r.X*u = 1000*x
  veq : r.V*w = 1000*v
  ux : |u| ≤ 1
  vw : |w| ≤ 1
  xlo : -(r.X:ℝ)/1000 ≤ x
  xhi : x ≤ r.H/1000
  cut : r.clip = true → -(7358/10000) ≤ insulin x v ∧ insulin x v ≤ 11134/10000

def F : ℕ := 24000000000000
def Region.Xword (r : Region) := mul (num r.X) (Pack.mon 11)
def Region.Vword (r : Region) := mul (num r.V) Pack.var
def Region.gx (r : Region) :=
  mul (num 24000000) (mul (add r.Xword (num r.X)) (sub (num r.H) r.Xword))
def gv := mul (num F) (sub (num 1) (mul Pack.var Pack.var))
def Region.poly (r : Region) : Code :=
  let x := r.Xword
  let y := mul x x
  let z := mul y x
  let a := sub (mul (num 12000000) y) (mul (num 24000000000) x)
  let b := sub (mul y y) (mul (num 4000) z)
  sub (add a b) (mul (num 61477680000) r.Vword)

def Region.clipL (r : Region) :=
  if r.clip then add r.poly (num (7358*2400000000)) else num 0
def Region.clipH (r : Region) :=
  if r.clip then sub (num (11134*2400000000)) r.poly else num 0

lemma Point.x {r : Region} {x v u w : ℝ} (h : Point r x v u w) :
    At2 u w 0 r.Xword (1000*x) := by
  rw [← h.xeq]
  exact (At2.nat u w r.X).times (At2.x_var u w)

lemma Point.v {r : Region} {x v u w : ℝ} (h : Point r x v u w) :
    At2 u w 1 r.Vword (1000*v) := by
  rw [← h.veq]
  exact (At2.nat u w r.V).times (At2.y_var u w)

lemma Point.gx {r : Region} {x v u w : ℝ} (h : Point r x v u w) :
    ∃ z, 0 ≤ z ∧ At2 u w 0 r.gx z := by
  have hx : 0 ≤ 1000*x+r.X := by linarith only [h.xlo]
  have hh : 0 ≤ r.H-1000*x := by linarith only [h.xhi]
  exact ⟨_,mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hx hh),
    (At2.nat u w 24000000).times ((h.x.plus (At2.nat _ _ _)).times
      ((At2.nat _ _ _).diff h.x))⟩

lemma Point.gv {r : Region} {x v u w : ℝ} (h : Point r x v u w) :
    ∃ z, 0 ≤ z ∧ At2 u w 2 Local.gv z := by
  have hw := h.vw
  have he : w*w ≤ (↑(1:ℕ):ℝ) := by
    rw [Nat.cast_one,← sq,← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hh := (At2.y_var u w).times (At2.y_var u w)
  exact ⟨_,mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr he),
    (At2.nat u w F).times_left (((At2.nat u w 1).widen (by decide : 0 ≤ 2)).diff hh)⟩

lemma Point.y {r : Region} {x v u w : ℝ} (h : Point r x v u w) :
    At2 u w 1 r.poly (F * insulin x v) := by
  have yy := h.x.times h.x
  have zz := yy.times h.x
  have ha := ((At2.nat u w 12000000).times yy).diff ((At2.nat u w 24000000000).times h.x)
  have hb := (yy.times yy).diff ((At2.nat u w 4000).times zz)
  have hc := (At2.nat u w 61477680000).times h.v
  have hv := ((ha.plus hb).widen (by decide : 0 ≤ 1)).diff hc
  unfold Region.poly
  convert hv using 1
  norm_num [F,insulin]
  ring

lemma Point.clipL {r : Region} {x v u w : ℝ} (h : Point r x v u w) :
    ∃ z, 0 ≤ z ∧ At2 u w 1 r.clipL z := by
  unfold Region.clipL
  split
  next hc =>
    refine ⟨_,?_,h.y.plus ((At2.nat _ _ _).widen (by decide : 0 ≤ 1))⟩
    norm_num [F]
    linarith only [(h.cut hc).1]
  exact ⟨_,le_rfl,At2.zero _ _ _⟩

lemma Point.clipH {r : Region} {x v u w : ℝ} (h : Point r x v u w) :
    ∃ z, 0 ≤ z ∧ At2 u w 1 r.clipH z := by
  unfold Region.clipH
  split
  next hc =>
    refine ⟨_,?_,((At2.nat _ _ _).widen (by decide : 0 ≤ 1)).diff h.y⟩
    norm_num [F]
    linarith only [(h.cut hc).2]
  exact ⟨_,le_rfl,At2.zero _ _ _⟩

structure Cert where
  base : Squares
  glucose : Squares
  velocity : Squares
  lower : Squares
  upper : Squares

def Cert.total (c : Cert) (r : Region) : Code :=
  add (add (add (add (weighted 5 (num F) c.base)
    (weighted 5 r.gx c.glucose)) (weighted 4 gv c.velocity))
    (weighted 4 r.clipL c.lower)) (weighted 4 r.clipH c.upper)

lemma Cert.nonneg (c : Cert) {r : Region} {x v u w : ℝ} (h : Point r x v u w) :
    ∃ z, 0 ≤ z ∧ At2 u w 10 (c.total r) z := by
  obtain ⟨_,hn1,h1⟩ := h.gx
  obtain ⟨_,hn2,h2⟩ := h.gv
  obtain ⟨_,hn3,h3⟩ := h.clipL
  obtain ⟨_,hn4,h4⟩ := h.clipH
  obtain ⟨_,b0,g0⟩ := weighted_ok (At2.nat u w F) (Nat.cast_nonneg _) 5 (by decide) c.base
  obtain ⟨_,b1,g1⟩ := weighted_ok h1 hn1 5 (by decide) c.glucose
  obtain ⟨_,b2,g2⟩ := weighted_ok h2 hn2 4 (by decide) c.velocity
  obtain ⟨_,b3,g3⟩ := weighted_ok h3 hn3 4 (by decide) c.lower
  obtain ⟨_,b4,g4⟩ := weighted_ok h4 hn4 4 (by decide) c.upper
  exact ⟨_,add_nonneg (add_nonneg (add_nonneg (add_nonneg b0 b1) b2) b3) b4,
    (((g0.plus g1).plus g2).plus g3).plus g4⟩

end Bio.glucose_insulin_sdm_global_stability.Local
