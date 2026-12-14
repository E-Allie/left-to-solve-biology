import Full.Edge

/-! Check the second frequency derivative at the critical delay. -/
namespace Bio.glucose_insulin_sdm_global_stability.Freq
open Pack (Ray Code At Book mul add sub)
open Real

def unit := Pack.num Fixed.den.toNat
lemma unit_ok (t : ℝ) : At t unit Fixed.den := by
  have he : ((Fixed.den.toNat:ℕ):ℝ) = Fixed.den := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by decide)]
  exact he ▸ At.nat t Fixed.den.toNat

def val1 (l : Book) (r : Ray) := mul r.b (Pack.hom1 r.a r.b l)
def val2 (l : Book) (r : Ray) := mul r.b (Pack.hom2 r.a r.b l)

def bend (l m : Book) (f : Code) (r : Ray) : Code :=
  let p := mul (val2 l r) (mul unit unit)
  let q := mul (mul (mul (Pack.num 2) f) (val1 m r)) unit
  let h := mul (mul f f) (mul r.b (Pack.hom r.a r.b l))
  sub (add p q) h

def bendCell (d : Data) (a : Fixed) (r : Ray) : Code :=
  let f := Pack.lit a.ball
  let A := mul (mul (Pack.hom2 r.a r.b d.r) (mul unit unit)) (mag r)
  let B := mul (bend d.u d.v f r) (Trig.wave a false r)
  let C := mul (bend d.v d.u (Pack.neg f) r) (Trig.wave a true r)
  add (add A B) C

noncomputable def curvePart (u v : List ℝ) (x θ : ℝ) :=
  Pack.d2 u x + 2*θ*Pack.d1 v x - θ*θ*Pack.eval u x

lemma bend_ok {l m : Book} {u v : List ℝ} (l₁ : Pack.Link small l u)
    (l₂ : Pack.Link small m v) (hl : l.length = m.length)
    {r : Ray} {x t z θ : ℝ} (ha : At t r.a (x*z)) (hb : At t r.b z)
    {f : Code} (hf : At t f (Fixed.den * θ)) :
    At t (bend l m f r)
      (small*z^(l.length+1)*(Fixed.den:ℝ)^2*curvePart u v x θ) := by
  obtain ⟨h₁,_,h₂⟩ := Pack.hom_ok l₁ ha hb
  have h₃ := (Pack.hom_ok l₂ ha hb).2.1
  rw [← hl] at h₃
  have h0 := unit_ok t
  have h4 := (hb.times h₂).times (h0.times h0)
  have h5 := (((At.two t).times hf).times (hb.times h₃)).times h0
  have h6 := (hf.times hf).times (hb.times h₁)
  have hv := (h4.plus h5).diff h6
  unfold bend val1 val2
  convert hv using 1
  rw [curvePart,pow_succ]
  ring

lemma bend_sound {d : Data} {g : Series} (h : Tracks d g) (hl : d.lengthOK = true)
    {θ x : ℝ} {a : Fixed} (hs : Small a θ) (hx : 0 ≤ x) (hx' : x ≤ 5)
    {r : Ray} (hr : r.has x) (hv : positive (bendCell d a) r = true) :
    0 ≤ g.curvature θ x := by
  obtain ⟨t,z,ht,hz,ha,hb⟩ := Ray.maps hr
  have hc := Trig.wave_ok hs.encloses hs.nn hs.hi hx hx' ha hb false
  have hi := Trig.wave_ok hs.encloses hs.nn hs.hi hx hx' ha hb true
  have hf : At t (Pack.lit a.ball) (Fixed.den*θ) := At.const hs.encloses.ball
  have hg := hf.minus
  rw [← mul_neg] at hg
  have hlen : d.A.length = d.B.length+1 := of_decide_eq_true hl
  have h₁ : d.u.length+1 = d.A.length := (congrArg Nat.succ (sizes d.B).1).trans hlen.symm
  have h₂ : d.v.length+1 = d.A.length := (congrArg Nat.succ (sizes d.B).2).trans hlen.symm
  have he : d.u.length = d.v.length := (sizes d.B).1.trans (sizes d.B).2.symm
  have hA := (Pack.hom_ok h.a ha hb).2.2
  rw [show d.r.length = d.A.length from (sizes _).1] at hA
  have hB := bend_ok h.b h.c he ha hb hf
  have hC := bend_ok h.c h.b he.symm ha hb hg
  rw [h₁] at hB
  rw [h₂] at hC
  have hone := unit_ok t
  have h₀ := (hA.times (hone.times hone)).times (mag_ok hb)
  have hm := ((h₀.plus (hB.times hc)).plus (hC.times hi)).nn ht (b := 2048) (n := 80) hv
  apply nonneg_of_mul_nonneg_right _ (mul_pos (mul_pos (size_pos d hz)
      (sq_pos_of_pos Fixed.den_pos)) (Trig.size_pos hz))
  simp only [curvePart,Trig.fn,Bool.false_eq_true,ite_false,ite_true] at hm
  unfold size Series.curvature
  exact hm.trans_eq (by ring)

end Bio.glucose_insulin_sdm_global_stability.Freq
