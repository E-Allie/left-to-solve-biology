import Full.Functions

/-! Coefficientwise interval programs for the four numerators and the
two positive Hill denominators. All six use a common scale. -/
namespace Bio.glucose_insulin_sdm_global_stability.Jet
open Pack (Code At num mul add sub)
open Tight (Seed const_one const_two const_four)
open Local (Region)

structure Params where
  γ : Fixed
  ρ : Fixed
  b : Fixed
  A : Fixed

def params (t : Seed) (r : Region) (n : ℕ) : Params :=
  ⟨(Fixed.ct n).div (Fixed.ct 100000),Fixed.around t.ρ 1,t.H,
    (Fixed.ct r.X).div (Fixed.ct 1000)⟩

noncomputable def radius (r : Region) : ℝ := r.X/1000

structure Valid (p : Params) {m : Model} (s : Scale m) (r : Region) : Prop where
  g : p.γ.Holds m.γ
  rho : p.ρ.Holds s.ρ
  b : p.b.Holds (Tight.h2 s)
  A : p.A.Holds (radius r)
  gp : 0 < p.γ.l
  gmax : m.γ ≤ 7/2
  ap : 0 < radius r
  am : radius r ≤ 55/100

lemma valid_params {m : Model} {s : Scale m} {t : Seed} {r : Region} {n : ℕ}
    (h : Tight.Valid t s) (hg : m.γ = n/100000) (hh : m.γ ≤ 7/2)
    (ha : 0 < radius r) (ha' : radius r ≤ 55/100)
    (hp : 0 < (params t r n).γ.l) : Valid (params t r n) s r := by
  refine ⟨?_,Fixed.around_ok h.rho,Fixed.around_ok h.h2,?_,hp,hh,ha,ha'⟩
  · have hl : (Fixed.ct 100000).Holds 100000 := by simpa using Fixed.ct_ok 100000
    rw [hg]
    exact (Fixed.ofNat n).div hl (by decide)
  have hl : (Fixed.ct 1000).Holds 1000 := by simpa using Fixed.ct_ok 1000
  exact (Fixed.ofNat r.X).div hl (by decide)

def times (c : Fixed) (u : Code) := mul (Pack.lit c.ball) u
def unit (c : Cell) := mul Freq.unit (one c)
def Params.e (p : Params) (c : Cell) (n : ℕ) := wave c p.γ p.A n
def Params.d (p : Params) (c : Cell) (n : ℕ) := wave c ((Fixed.ct 2).times p.γ) p.A n

def Params.J (p : Params) (c : Cell) := add (unit c) (times p.ρ (p.e c 0))
def Params.J₂ (p : Params) (c : Cell) :=
  add (add (unit c) (times ((Fixed.ct 2).times p.ρ) (p.e c 0)))
    (times (p.ρ.times p.ρ) (p.d c 0))

def Params.H (p : Params) (c : Cell) :=
  let a := ((Fixed.ct 1).plus p.ρ).div p.γ
  sub (sub (times a (p.e c 3)) (times p.ρ (p.e c 2)))
    (times (p.ρ.times p.b) (p.e c 1))

def Params.H₂ (p : Params) (c : Cell) :=
  let r := p.ρ.times p.ρ
  let f := (Fixed.ct 4).times (p.b.times p.ρ)
  let g := (Fixed.ct 2).times (p.b.times r)
  sub (sub (sub (times ((Fixed.ct 1).plus r) (p.e c 2))
    (times r (p.d c 2))) (times f (p.e c 1))) (times g (p.d c 1))

def Params.F (p : Params) (c : Cell) (n : ℕ) :=
  mul Freq.unit (wave c (Fixed.ct (-1)) p.A n)

noncomputable def unitSize (z : ℝ) := Fixed.den * measure z

lemma unit_pos {z : ℝ} (hz : 0 < z) : 0 < unitSize z :=
  mul_pos Fixed.den_pos (mul_pos Fixed.den_pos (pow_pos hz _))

lemma unit_ok {c : Cell} {t z : ℝ} (hb : At t c.b z) :
    At t (unit c) (unitSize z * 1) := by
  rw [mul_one];exact (Freq.unit_ok t).times (once hb)

lemma scaled {t z x y : ℝ} {a : Fixed} {b : Code} (ha : a.Holds x)
    (hb : At t b (measure z*y)) : At t (times a b) (unitSize z*(x*y)) := by
  have h := (At.const ha.ball).times hb
  rw [show (Fixed.den:ℝ)*x*(measure z*y) = unitSize z*(x*y) by unfold unitSize;ring] at h
  exact h

structure Chart (p : Params) {m : Model} (s : Scale m) (r : Region) (c : Cell)
    (t z x u : ℝ) : Prop where
  valid : Valid p s r
  norm : |u| ≤ 1
  link : radius r * u = x
  a : At t c.a (u*z)
  b : At t c.b z

namespace Chart

lemma e {p : Params} {m : Model} {s : Scale m} {r : Region} {c : Cell} {t z x u : ℝ}
    (k : Chart p s r c t z x u) (j : ℕ) (hj : j ≤ 3) :
    At t (p.e c j) (measure z*E m.γ x j) := by
  rw [← k.link]
  have hmax : |m.γ| ≤ 7 := by rw [abs_of_pos m.hγ]; linarith only [k.valid.gmax]
  exact wave_ok k.a k.b k.valid.g k.valid.A hmax k.valid.ap k.valid.am k.norm j hj

lemma d {p : Params} {m : Model} {s : Scale m} {r : Region} {c : Cell} {t z x u : ℝ}
    (k : Chart p s r c t z x u) (j : ℕ) (hj : j ≤ 3) :
    At t (p.d c j) (measure z*E (2*m.γ) x j) := by
  rw [← k.link]
  have hmax : |2*m.γ| ≤ 7 := by
    rw [abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) m.hγ)];linarith only [k.valid.gmax]
  exact wave_ok k.a k.b (const_two.times k.valid.g) k.valid.A
    hmax k.valid.ap k.valid.am k.norm j hj

lemma simple {p : Params} {m : Model} {s : Scale m} {r : Region} {c : Cell} {t z x u : ℝ}
    (k : Chart p s r c t z x u) (j : ℕ) (hj : j ≤ 3) :
    At t (p.F c j) (unitSize z*E (-1) x j) := by
  rw [← k.link,unitSize,mul_assoc]
  have hn : (Fixed.ct (-1)).Holds (-1) := by simpa using Fixed.ct_ok (-1)
  exact (Freq.unit_ok _).times (wave_ok k.a k.b hn k.valid.A (by norm_num)
    k.valid.ap k.valid.am k.norm j hj)

lemma J_ok {p : Params} {m : Model} {s : Scale m} {r : Region} {c : Cell} {t z x u : ℝ}
    (k : Chart p s r c t z x u) :
    At t (p.J c) (unitSize z * J m.γ s.ρ x) := by
  rw [J,mul_add]
  exact (unit_ok k.b).plus (scaled k.valid.rho (k.e 0 (by decide)))

lemma J₂_ok {p : Params} {m : Model} {s : Scale m} {r : Region} {c : Cell} {t z x u : ℝ}
    (k : Chart p s r c t z x u) :
    At t (p.J₂ c) (unitSize z * J₂ m.γ s.ρ x) := by
  rw [J₂,mul_add,mul_add]
  have h := k.valid.rho
  exact ((unit_ok k.b).plus (scaled (const_two.times h) (k.e 0 (by decide)))).plus
    (scaled (h.times h) (k.d 0 (by decide)))

lemma H_ok {p : Params} {m : Model} {s : Scale m} {r : Region} {c : Cell} {t z x u : ℝ}
    (k : Chart p s r c t z x u) :
    At t (p.H c) (unitSize z * H m.γ s.ρ (Tight.h2 s) x) := by
  rw [H,mul_sub,mul_sub]
  have h := k.valid.rho
  have ha := (const_one.plus h).div k.valid.g k.valid.gp
  exact ((scaled ha (k.e 3 le_rfl)).diff (scaled h (k.e 2 (by decide)))).diff
    (scaled (h.times k.valid.b) (k.e 1 (by decide)))

lemma H₂_ok {p : Params} {m : Model} {s : Scale m} {r : Region} {c : Cell} {t z x u : ℝ}
    (k : Chart p s r c t z x u) :
    At t (p.H₂ c) (unitSize z * H₂ m.γ s.ρ (Tight.h2 s) x) := by
  rw [H₂,mul_sub,mul_sub,mul_sub]
  have h := k.valid.rho
  have hh := h.times h
  have h1 := scaled (const_one.plus hh) (k.e 2 (by decide))
  have h2 := scaled hh (k.d 2 (by decide))
  have h3 := scaled (const_four.times (k.valid.b.times h)) (k.e 1 (by decide))
  have h4 := scaled (const_two.times (k.valid.b.times hh)) (k.d 1 (by decide))
  exact ((h1.diff h2).diff h3).diff h4

end Chart
end Bio.glucose_insulin_sdm_global_stability.Jet
