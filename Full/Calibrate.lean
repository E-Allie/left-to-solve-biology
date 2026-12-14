import Full.Fixed

/-! Enclose the eleven real entries defined by contact. -/
namespace Bio.glucose_insulin_sdm_global_stability.Tight
open Spectral Freq

def Seed.X (t : Seed) := Fixed.around t.w 100
def Seed.Y (t : Seed) := Fixed.around t.W 20
def Seed.D (t : Seed) := Fixed.around t.θ 500
def Seed.H (t : Seed) := Fixed.around t.h 10
def Seed.E (t : Seed) := (Fixed.ct 1).plus (t.Y.times t.Y)
def Seed.C (t : Seed) := (t.Y.times t.Y).div t.E
def Seed.F (t : Seed) := t.D.plus (t.Y.div t.E)
def Seed.G₀ (t : Seed) := (t.X.plus t.F).plus (t.X.times t.C)
def Seed.G₁ (t : Seed) := t.C.sub (t.X.times t.F)
def entry (r : Raw) (i j : ℕ) := Fixed.scaled (r.coeff i j)
def ZR (r : Raw) := (entry r 0 8).plus (entry r 1 10)
def Seed.ZI (t : Seed) (r : Raw) := ((ZR r).times t.G₁).div t.G₀
def Seed.P (t : Seed) (r : Raw) := (ZR r).sub (t.X.times (t.ZI r))
def Seed.Q (t : Seed) (r : Raw) := (t.ZI r).plus (t.X.times (ZR r))
def Seed.C₀ (t : Seed) (r : Raw) :=
  let a := (entry r 1 3).minus.sub ((entry r 1 3).div (Fixed.ct 2))
  let b := (a.plus ((t.ZI r).div (Fixed.ct 2))).plus (t.H.times (t.Q r))
  ((Fixed.ct 4).minus.times b).div (Fixed.ct 3)
def Seed.C₁ (t : Seed) (r : Raw) :=
  let b := ((ZR r).div (Fixed.ct 2)).plus (t.H.times (t.P r))
  ((Fixed.ct 4).minus.times b).div (Fixed.ct 3)

structure Fit (t : Seed) (p : Loop) : Prop where
  w : t.X.Holds p.w
  W : t.Y.Holds p.W
  K : (Fixed.around t.K 10).Holds p.K
  H : t.H.Holds p.b₂
  θ : t.D.Holds p.θ
  epos : 0 < t.E.l
  gpos : 0 < t.G₀.l

lemma fit {t : Seed} {m : Model} {s : Scale m} (v : Valid t s) (h₁ : 0 < t.E.l)
    (h₂ : 0 < t.G₀.l) : Fit t (s.loop s.first_pos.le) := by
  refine ⟨Fixed.around_ok ⟨v.box.wl,v.box.wu⟩,Fixed.around_ok ⟨v.box.Wl,v.box.Wu⟩,
    Fixed.around_ok ⟨v.box.Kl,v.box.Ku⟩,Fixed.around_ok v.h2,?_,h₁,h₂⟩
  change Fixed.Holds _ (s.speed*s.firstDelay)
  rw [Scale.firstDelay,mul_div_cancel₀ _ s.posSpeed.ne']
  exact Fixed.around_ok v.phase

lemma value_ok (r : Raw) (i j : Fin 17) :
    (entry r i.val j.val).Holds (r.real i j) := Fixed.scaled_ok _

lemma const_zero : (Fixed.ct 0).Holds 0 := by simpa using Fixed.ct_ok 0
lemma const_one : (Fixed.ct 1).Holds 1 := by simpa using Fixed.ct_ok 1
lemma const_two : (Fixed.ct 2).Holds 2 := by simpa using Fixed.ct_ok 2
lemma const_three : (Fixed.ct 3).Holds 3 := by simpa using Fixed.ct_ok 3
lemma const_four : (Fixed.ct 4).Holds 4 := by simpa using Fixed.ct_ok 4

lemma Fit.E {t : Seed} {p : Loop} (h : Fit t p) : t.E.Holds (1+p.W^2) := by
  rw [sq]
  exact const_one.plus (h.W.times h.W)

lemma Fit.C {t : Seed} {p : Loop} (h : Fit t p) : t.C.Holds (Touch.c p) := by
  unfold Touch.c
  rw [sq]
  have he := h.E
  rw [sq] at he
  exact (h.W.times h.W).div he h.epos

lemma Fit.F {t : Seed} {p : Loop} (h : Fit t p) : t.F.Holds (Touch.d p) :=
  h.θ.plus (h.W.div h.E h.epos)

lemma zr_ok (r : Raw) : (ZR r).Holds (Touch.zr r.real) :=
  (value_ok r 0 8).plus (value_ok r 1 10)

lemma Fit.zi {t : Seed} {p : Loop} (h : Fit t p) (r : Raw) :
    (t.ZI r).Holds (Touch.zi p r.real) :=
  ((zr_ok r).times (h.C.sub (h.w.times h.F))).div
    ((h.w.plus h.F).plus (h.w.times h.C)) h.gpos

lemma Fit.pr {t : Seed} {p : Loop} (h : Fit t p) (r : Raw) :
    (t.P r).Holds (Touch.pr p r.real) :=
  (zr_ok r).sub (h.w.times (h.zi r))

lemma Fit.pi₁ {t : Seed} {p : Loop} (h : Fit t p) (r : Raw) :
    (t.Q r).Holds (Touch.pi' p r.real) :=
  (h.zi r).plus (h.w.times (zr_ok r))

lemma Fit.q07 {t : Seed} {p : Loop} (h : Fit t p) (r : Raw) :
    (t.C₀ r).Holds (Touch.q07 p r.real) :=
  (const_four.minus.times ((((value_ok r 1 3).minus.sub
    ((value_ok r 1 3).div const_two (by decide))).plus ((h.zi r).div const_two
      (by decide))).plus (h.H.times (h.pi₁ r)))).div const_three (by decide)

lemma Fit.q17 {t : Seed} {p : Loop} (h : Fit t p) (r : Raw) :
    (t.C₁ r).Holds (Touch.q17 p r.real) :=
  (const_four.minus.times (((zr_ok r).div const_two (by decide)).plus
    (h.H.times (h.pr r)))).div const_three (by decide)

end Bio.glucose_insulin_sdm_global_stability.Tight
