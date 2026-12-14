import Full.Tail
import Full.TrigBound

/-! Check the two endpoints in the delay variable and the sign of the
angular derivative. All tests are univariate in normalized frequency. -/
namespace Bio.glucose_insulin_sdm_global_stability.Freq
open Pack (Ray Code At)
open Real

def mag (r : Ray) := Pack.mul (Pack.num Fixed.den.toNat) (Pack.power r.b (Trig.order+1))

lemma mag_ok {r : Ray} {z t : ℝ} (hb : At t r.b z) :
    At t (mag r) (Trig.size z) := by
  have hn : At t (Pack.num Fixed.den.toNat) Fixed.den := by
    have he : ((Fixed.den.toNat:ℕ):ℝ) = Fixed.den := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by decide)]
    exact he ▸ At.nat t Fixed.den.toNat
  exact hn.times (hb.pow _)

def edge (d : Data) (a : Fixed) (r : Ray) : Code :=
  Pack.add (Pack.add (Pack.mul (valA d r) (mag r)) (Pack.mul (valB d r) (Trig.wave a false r)))
    (Pack.mul (valC d r) (Trig.wave a true r))

def angle (d : Data) (a : Fixed) (r : Ray) : Code :=
  Pack.sub (Pack.mul (valB d r) (Trig.wave a true r)) (Pack.mul (valC d r) (Trig.wave a false r))

def positive (f : Ray → Code) (r : Ray) := Pack.check 2048 80 (f r)

noncomputable def Series.angle (g : Series) (θ x : ℝ) :=
  Pack.eval g.b x*sin (x*θ)-Pack.eval g.c x*cos (x*θ)

structure Small (a : Fixed) (θ : ℝ) : Prop where
  encloses : a.Holds θ
  nn : 0 ≤ θ
  hi : θ ≤ 2

lemma edge_ok {d : Data} {g : Series} (h : Tracks d g) (hl : d.lengthOK = true)
    {θ x : ℝ} {a : Fixed} (hs : Small a θ) (hx : 0 ≤ x) (hx' : x ≤ 5)
    {r : Ray} (hr : r.has x) (hv : positive (edge d a) r = true) :
    0 ≤ g.f θ x := by
  obtain ⟨t,z,ht,hz,ha,hb⟩ := Ray.maps hr
  obtain ⟨A,B,C⟩ := values h hl ha hb
  have hc := Trig.wave_ok hs.encloses hs.nn hs.hi hx hx' ha hb false
  have hi := Trig.wave_ok hs.encloses hs.nn hs.hi hx hx' ha hb true
  have hh := (((A.times (mag_ok hb)).plus (B.times hc)).plus (C.times hi)).nn ht
    (b := 2048) (n := 80) hv
  apply nonneg_of_mul_nonneg_right _ (mul_pos (size_pos d hz) (Trig.size_pos hz))
  simp only [Trig.fn,Bool.false_eq_true,ite_false,ite_true] at hh
  unfold Series.f
  exact hh.trans_eq (by ring)

lemma angle_ok {d : Data} {g : Series} (h : Tracks d g) (hl : d.lengthOK = true)
    {θ x : ℝ} {a : Fixed} (hs : Small a θ) (hx : 0 ≤ x) (hx' : x ≤ 5)
    {r : Ray} (hr : r.has x) (hv : positive (angle d a) r = true) :
    0 ≤ g.angle θ x := by
  obtain ⟨t,z,ht,hz,ha,hb⟩ := Ray.maps hr
  obtain ⟨_,B,C⟩ := values h hl ha hb
  have hc := Trig.wave_ok hs.encloses hs.nn hs.hi hx hx' ha hb false
  have hi := Trig.wave_ok hs.encloses hs.nn hs.hi hx hx' ha hb true
  have hh := ((B.times hi).diff (C.times hc)).nn ht (b := 2048) (n := 80) hv
  apply nonneg_of_mul_nonneg_right _ (mul_pos (size_pos d hz) (Trig.size_pos hz))
  simp only [Trig.fn,Bool.false_eq_true,ite_false,ite_true] at hh
  unfold Series.angle
  exact hh.trans_eq (by ring)

noncomputable def Series.gradient (g : Series) (θ x : ℝ) :=
  Pack.d1 g.a x + (Pack.d1 g.b x + θ*Pack.eval g.c x)*cos (x*θ) +
    (Pack.d1 g.c x - θ*Pack.eval g.b x)*sin (x*θ)

noncomputable def Series.curvature (g : Series) (θ x : ℝ) :=
  Pack.d2 g.a x + (Pack.d2 g.b x + 2*θ*Pack.d1 g.c x - θ*θ*Pack.eval g.b x)*cos (x*θ) +
    (Pack.d2 g.c x - 2*θ*Pack.d1 g.b x - θ*θ*Pack.eval g.c x)*sin (x*θ)

lemma Series.grad (g : Series) (θ x : ℝ) : HasDerivAt (g.f θ) (g.gradient θ x) x := by
  have hw := (hasDerivAt_id' x).mul_const θ
  have hb := (Pack.derivatives g.b x).1.fun_mul hw.cos
  have hc := (Pack.derivatives g.c x).1.fun_mul hw.sin
  refine (((Pack.derivatives g.a x).1.add hb).add hc).congr_deriv ?_
  simp only [gradient]
  ring

lemma Series.curve (g : Series) (θ x : ℝ) :
    HasDerivAt (g.gradient θ) (g.curvature θ x) x := by
  have hw := (hasDerivAt_id' x).mul_const θ
  obtain ⟨hb,hb'⟩ := Pack.derivatives g.b x
  obtain ⟨hc,hc'⟩ := Pack.derivatives g.c x
  have h1 := (hb'.add (hc.const_mul θ)).fun_mul hw.cos
  have h2 := (hc'.sub (hb.const_mul θ)).fun_mul hw.sin
  refine (((Pack.derivatives g.a x).2.add h1).add h2).congr_deriv ?_
  simp only [curvature,Pi.add_apply,Pi.sub_apply]
  ring

end Bio.glucose_insulin_sdm_global_stability.Freq
