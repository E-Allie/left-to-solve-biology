import Full.Lists

/-! Project interval coefficients of p(iσ) to real and imaginary parts.
Zero projections are exact, including for the sine coefficient at σ = 0. -/
open Polynomial
open scoped ComplexConjugate
namespace Bio.glucose_insulin_sdm_global_stability.Freq
open Pack (Ball Book BookOK Link)
open Spectral

def project : Book → Book × Book
  | [] => ([],[])
  | c::l =>
    let z := project l
    (c::z.2.map Ball.minus,Ball.nat 0::z.1)

lemma sizes (l : Book) : (project l).1.length = l.length ∧ (project l).2.length = l.length := by
  induction l with
  | nil => simp [project]
  | cons a l ih => simp [project,ih.1,ih.2]

lemma ev_C (x t : ℝ) : ev t (C x) = (x:ℂ) := by simp [ev]
lemma ev_X (t : ℝ) : ev t X = Complex.I*t := by simp [ev]

lemma ev_neg (p : ℝ[X]) (s : ℝ) : ev (-s) p = conj (ev s p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul,map_pow,ev_C,ev_X,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
    rw [mul_neg,neg_mul]

lemma step (p : ℝ[X]) (x : ℝ) :
    (ev x p).re = p.coeff 0 - x * (ev x (divX p)).im ∧
    (ev x p).im = x * (ev x (divX p)).re := by
  have he := congrArg (ev x) (X_mul_divX_add p)
  rw [map_add,map_mul,ev_X,ev_C] at he
  rw [← he]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem project_ok {l : Book} {p : ℝ[X]} (h : BookOK l small p) :
    ∃ r i : List ℝ, Link small (project l).1 r ∧ Link small (project l).2 i ∧
      (∀ s : ℝ, (ev s p).re = Pack.eval r s) ∧ (∀ s : ℝ, (ev s p).im = Pack.eval i s) := by
  induction l generalizing p with
  | nil =>
    have hs : (small:ℝ) ≠ 0 := by norm_num [small]
    have hz : p = 0 := by
      ext j
      have ht := h j
      simp [Pack.get,Ball.Holds,Ball.nat] at ht
      rw [coeff_zero]
      exact (mul_eq_zero.mp (le_antisymm ht.2 ht.1)).resolve_left hs
    exact ⟨[],[],.nil,.nil,by simp [hz,Pack.eval],by simp [hz,Pack.eval]⟩
  | cons a l ih =>
    have k : BookOK l small (divX p) := fun j => by rw [coeff_divX];exact h (j+1)
    obtain ⟨r,i,hr,hi,h₁,h₂⟩ := ih k
    refine ⟨p.coeff 0 :: i.map Neg.neg,0::r,.cons (h 0) hi.minus,
      .cons (by simpa using (Ball.nat_holds 0)) hr,?_,?_⟩
    · intro s
      rw [(step p s).1,h₂,Pack.eval,Pack.eval_neg]
      ring
    intro s
    rw [(step p s).2,h₁,Pack.eval,zero_add]

def Data.r (d : Data) := (project d.A).1
def Data.u (d : Data) := (project d.B).1
def Data.v (d : Data) := (project d.B).2

structure Series where
  a : List ℝ
  b : List ℝ
  c : List ℝ

structure Tracks (d : Data) (f : Series) : Prop where
  a : Link small d.r f.a
  b : Link small d.u f.b
  c : Link small d.v f.c

noncomputable def Series.f (g : Series) (θ x : ℝ) :=
  Pack.eval g.a x + Pack.eval g.b x * Real.cos (x*θ) + Pack.eval g.c x * Real.sin (x*θ)

def Describes (g : Series) (p : Loop) (Q : Touch.Coeff) : Prop :=
  (∀ x, (ev x (diag p Q)).re = Pack.eval g.a x) ∧
  (∀ x, (ev x (off p Q)).re = Pack.eval g.b x) ∧
  (∀ x, (ev x (off p Q)).im = Pack.eval g.c x)

theorem series_of {d : Data} {p : Loop} {Q : Touch.Coeff} (h : Enclosed d p Q) :
    ∃ g, Tracks d g ∧ Describes g p Q := by
  obtain ⟨a,_,ha,_,h1,_⟩ := project_ok h.diags
  obtain ⟨b,c,hb,hc,h2,h3⟩ := project_ok h.offs
  exact ⟨⟨a,b,c⟩,⟨ha,hb,hc⟩,h1,h2,h3⟩

lemma map_pair {f : ℝ[X] →+* ℂ} {a b : ℝ[X]} {u v : ℂ}
    (hu : f a = u) (hv : f b = v) : (f (a+b)).re = u.re + v.re := by
  rw [map_add,hu,hv,Complex.add_re]

lemma map_const_mul {f : ℝ[X] →+* ℂ} {a b : ℝ[X]} {u v : ℂ}
    (hu : f a = u) (hv : f b = v) : f (a*b) = u*v := by
  rw [map_mul,hu,hv]

lemma diag_re (p : Loop) (Q : Touch.Coeff) (s : ℝ) :
    (ev s (diag p Q)).re = (mixed p Q s false false).re + (mixed p Q s true true).re := by
  unfold diag
  exact map_pair (eval_mixed p Q false false s) (eval_mixed p Q true true s)

lemma off_ev (p : Loop) (Q : Touch.Coeff) (s : ℝ) :
    ev s (off p Q) = 2 * mixed p Q s false true := by
  have hc : ev s (C (2:ℝ)) = 2 := by rw [ev_C];norm_num
  unfold off
  exact map_const_mul hc (eval_mixed p Q false true s)

lemma Describes.exact {g : Series} {p : Loop} {Q : Touch.Coeff} (h : Describes g p Q)
    (hq : ∀ i j, Q i j = Q j i) (s : ℝ) :
    (p.gram Q s).det.re = g.f p.θ s := by
  unfold Series.f
  rw [gram_re p hq]
  have ha := h.1 s
  have hb := h.2.1 s
  have hc := h.2.2 s
  rw [diag_re] at ha
  rw [off_ev] at hb hc
  simp only [Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero,add_zero] at hb hc
  rw [ha,hb,hc]

lemma Describes.even {g : Series} {p : Loop} {Q : Touch.Coeff} (h : Describes g p Q)
    (x θ : ℝ) : g.f θ (-x) = g.f θ x := by
  unfold Series.f
  simp only [← h.1,← h.2.1,← h.2.2,ev_neg,Complex.conj_re,Complex.conj_im,
    neg_mul,Real.cos_neg,Real.sin_neg,mul_neg,neg_neg]

end Bio.glucose_insulin_sdm_global_stability.Freq
