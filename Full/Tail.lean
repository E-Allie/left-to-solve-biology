import Full.Project
import Full.Arc

/-! Positive leading minors and the phase-independent tail, from interval
polynomials on the positive ray. -/
namespace Bio.glucose_insulin_sdm_global_stability.Freq
open Pack (Code Book Link Ray At)
open Spectral

lemma s_pos : 0 < (small:ℝ) := by norm_num [small]

def leadCell (l : Book) (r : Ray) : Bool :=
  Pack.checkPos 768 48 (Pack.hom r.a r.b (project l).1)

def leadPass (l : Book) := Pack.chain (leadCell l) 0 0 [100,200]

lemma pos_poly {l : Book} {p : Polynomial ℝ} (h : Pack.BookOK l small p)
    (hv : leadPass l = true) (s : ℝ) : 0 < (ev s p).re := by
  suffices hh : ∀ x : ℝ, 0 ≤ x → 0 < (ev x p).re by
    rcases le_total 0 s with hs|hs
    · exact hh s hs
    have hz := hh (-s) (neg_nonneg.mpr hs)
    rwa [ev_neg,Complex.conj_re] at hz
  obtain ⟨a,_,ha,_,he,_⟩ := project_ok h
  intro x hx
  rw [he]
  have hr : (Ray.mk 0 0).has x := ⟨by simpa [Pack.at100],Or.inl rfl⟩
  refine Pack.chain_sound hv ?_ hr
  intro r h1 h2
  obtain ⟨t,d,ht,hd,hx',hd'⟩ := Ray.maps h1
  have hp := (Pack.hom_ok ha hx' hd').1.pos ht (b := 768) (n := 48) h2
  exact pos_of_mul_pos_right hp (mul_pos s_pos (pow_pos hd _)).le

theorem leads {d : Data} {p : Loop} {Q : Touch.Coeff} (h : Enclosed d p Q)
    (hv : ∀ k, 0 < k → k ≤ 5 → leadPass (d.first k) = true) (s : ℝ) :
    ∀ k, 0 < k → ∀ hk : k ≤ 5,
    0 < (ev s (take (hk.trans (by decide)) (pencil p Q false false)).det).re :=
  fun k h₁ h₂ => pos_poly (h.leads k h₁ h₂) (hv k h₁ h₂) s

def Data.lengthOK (d : Data) := decide (d.A.length = d.B.length+1)

def valA (d : Data) (r : Ray) : Code := Pack.hom r.a r.b d.r
def valB (d : Data) (r : Ray) : Code := Pack.mul r.b (Pack.hom r.a r.b d.u)
def valC (d : Data) (r : Ray) : Code := Pack.mul r.b (Pack.hom r.a r.b d.v)
noncomputable def size (d : Data) (z : ℝ) := (small:ℝ)*z^d.A.length

lemma size_pos (d : Data) {z : ℝ} (hz : 0 < z) : 0 < size d z :=
  mul_pos s_pos (pow_pos hz _)

lemma values {d : Data} {g : Series} (h : Tracks d g) (hl : d.lengthOK = true)
    {r : Ray} {x t z : ℝ} (ha : At t r.a (x*z)) (hb : At t r.b z) :
    At t (valA d r) (size d z*Pack.eval g.a x) ∧
    At t (valB d r) (size d z*Pack.eval g.b x) ∧
    At t (valC d r) (size d z*Pack.eval g.c x) := by
  have h1 := (Pack.hom_ok h.a ha hb).1
  have h2 := hb.times (Pack.hom_ok h.b ha hb).1
  have h3 := hb.times (Pack.hom_ok h.c ha hb).1
  have he : d.A.length = d.B.length+1 := of_decide_eq_true hl
  rw [show d.r.length = d.A.length from (sizes _).1] at h1
  have eqn (y : ℝ) : z*(small*z^d.B.length*y) = size d z*y := by
    rw [size,he,pow_succ];ring
  rw [show d.u.length = d.B.length from (sizes _).1,eqn] at h2
  rw [show d.v.length = d.B.length from (sizes _).2,eqn] at h3
  exact ⟨h1,h2,h3⟩

def ampCheck (d : Data) (r : Ray) : Bool :=
  let a := valA d r
  let b := valB d r
  let c := valC d r
  Pack.check 768 48 a && Pack.check 768 48
    (Pack.sub (Pack.mul a a) (Pack.add (Pack.mul b b) (Pack.mul c c)))

lemma tail {d : Data} {g : Series} (h : Tracks d g) (hl : d.lengthOK = true)
    {L : ℕ} (hv : ampCheck d ⟨L,0⟩ = true)
    {x : ℝ} (hx : Pack.at100 L ≤ x) (θ : ℝ) : 0 ≤ g.f θ x := by
  let r : Ray := ⟨L,0⟩
  have hr : r.has x := ⟨hx,Or.inl rfl⟩
  obtain ⟨t,z,ht,hz,ha,hb⟩ := Ray.maps hr
  obtain ⟨a,b,c⟩ := values h hl ha hb
  simp only [ampCheck,Bool.and_eq_true] at hv
  have h₀ := a.nn ht hv.1
  have h₁ := ((a.times a).diff ((b.times b).plus (c.times c))).nn ht hv.2
  have hp := size_pos d hz
  apply nonneg_of_mul_nonneg_right _ hp
  rw [Series.f,mul_add,mul_add,← mul_assoc (size d z) (Pack.eval g.b x),
    ← mul_assoc (size d z) (Pack.eval g.c x)]
  exact all_angles h₀ h₁

end Bio.glucose_insulin_sdm_global_stability.Freq
