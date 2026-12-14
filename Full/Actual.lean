import Full.Cancel

/-!
Apply the determinant sign to the unapproximated vectors in LocalDet.
The auxiliary polynomial weight need not be divided out at the origin.
-/
namespace Bio.glucose_insulin_sdm_global_stability.Local
open Spectral Freq

structure Represents (p : Loop) (x : ℝ) (z : Values) : Prop where
  f : z.k * (p.f x-x+x^2/2) = x^3*z.f
  g : z.k * (p.h x-x-p.b₂*x^2) = x^3*z.g
  df : z.k * (deriv p.f x-1+x) = x^2*z.df
  dg : z.k * (deriv p.h x-1-2*p.b₂*x) = x^2*z.dg

lemma Represents.linear {p : Loop} {x : ℝ} {z : Values} (h : Represents p x z) (v : ℝ) :
    sumVec z x v = fun i => z.k * p.feature (x,v,0) i := by
  funext i
  fin_cases i <;> simp [sumVec,L,R,N,Loop.feature] <;>
    first | ring1 | exact h.f.symm | exact h.g.symm | (left;ring1) | linear_combination -v*h.df | linear_combination -v*h.dg

lemma accel (p : Loop) (x v : ℝ) :
    vecV x v = fun i => p.feature (x,v,1) i - p.feature (x,v,0) i := by
  funext i
  fin_cases i <;> simp [vecV,Loop.feature] <;> ring

lemma bil_scale_left (Q : Touch.Coeff) (a : ℝ) (u v : Vec) :
    bilinear Q (fun i => a*u i) v = a*bilinear Q u v := by
  simpa using bil_scale Q u v a 1

lemma Represents.D {p : Loop} {x : ℝ} {z : Values} (h : Represents p x z) (v : ℝ)
    {Q : Touch.Coeff} (hq : Structural Q) :
    Local.D Q z x v =
      z.k^2*(realForm Q (p.feature (x,v,0)) * realForm Q (vecV x v)
        - bilinear Q (p.feature (x,v,0)) (vecV x v) ^ 2) := by
  rw [hq.reduce,h.linear v,bil_scale,bil_scale_left]
  change _ = z.k^2 * (bilinear Q (p.feature (x,v,0)) (p.feature (x,v,0)) *
    bilinear Q (vecV x v) (vecV x v) - _)
  ring

lemma local_sign {p : Loop} {z : Values} {x v : ℝ} {Q : Touch.Coeff} (hq : Structural Q)
    {B₀ : ℝ → ℝ} (hp : 0 < B₀ x) (h : Represents p x z)
    (hc : bilinear Q (vecV x v) (vecV x v) < 0)
    (hd : x ≠ 0 ∨ v ≠ 0 → 0 < D Q z x v) : LocalDet p Q B₀ x v := by
  have hv : V B₀ p.feature x v = fun i => B₀ x*vecV x v i := by rw [accel];rfl
  have he : U B₀ p.feature x v = fun i => B₀ x*p.feature (x,v,0) i := rfl
  unfold LocalDet
  dsimp only
  rw [hv,he,form_scale,form_scale,bil_scale]
  constructor
  · exact mul_neg_of_pos_of_neg (sq_pos_of_pos hp) hc
  intro hn
  have hh := hd hn
  rw [h.D v hq] at hh
  have hpos := pos_of_mul_pos_right hh (sq_nonneg z.k)
  apply lt_of_lt_of_eq (mul_pos (pow_pos hp 4) hpos)
  ring

theorem point_test {a : Raw} {p p₀ : Loop} {Q : Touch.Coeff}
    (ha : a.input.Valid scale p₀ Q) (hs : Structural Q)
    {r : Region} {x v u w : ℝ} (h : Point r x v u w)
    {b : Polys} {z : Values} (hz : Approx b u z) (hf : Represents p x z)
    {δc δd ε : ℕ} {c₁ c₂ : Cert} (hc : cCheck a r δc c₁ = true)
    (hd : dCheck a r b δd ε c₂ = true) {B₀ : ℝ → ℝ} (hp : 0 < B₀ x) :
    LocalDet p Q B₀ x v :=
  local_sign hs hp hf (c_negative ha h hc) (fun hn => d_positive ha h hn hz hd)

end Bio.glucose_insulin_sdm_global_stability.Local
