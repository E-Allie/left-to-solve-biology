import Full.DPositive

/-! Algebraic removal of the quadratic and cubic terms at equilibrium. -/
namespace Bio.glucose_insulin_sdm_global_stability.Local
open Spectral

structure Structural (Q : Touch.Coeff) : Prop where
  h00 : Q 0 0 = 0
  h01 : Q 0 1 = 0
  h02 : Q 0 2 = 0
  h03 : Q 0 3 = 0
  h04 : Q 0 4 = -Q 1 3
  h05 : Q 0 5 = -Q 1 4
  h10 : Q 1 0 = 0
  h11 : Q 1 1 = 0
  h12 : Q 1 2 = 0
  h15 : Q 1 5 = 0
  symm : ∀ i j, Q i j = Q j i

lemma structural (p : Loop) (r : Touch.Coeff) : Structural (Touch.witness p r) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Touch.symmetric _ _⟩

lemma first_pair (Q : Touch.Coeff) (z : Values) (x v : ℝ) (y : Vec) :
    bilinear Q (L z x v) y =
      z.k*x * ∑ j, Q 0 j * y j + z.k*v * ∑ j, Q 1 j * y j := by
  have he (i : Fin 17) : (∑ j, Q i j * (L z x v i * y j)) =
      L z x v i * ∑ j, Q i j * y j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp only [bilinear,he]
  let f := fun i : Fin 17 => ∑ j, Q i j * y j
  change (∑ i : Fin 17, L z x v i * f i) = z.k*x*f 0 + z.k*v*f 1
  have hg (a : Vec) : (∑ i : Fin 17, L z x v i * a i) = z.k*x*a 0+z.k*v*a 1 := by
    simp [L,Fin.sum_univ_succ]
  exact hg f

lemma Structural.cancel {Q : Touch.Coeff} (h : Structural Q) (z : Values) (x v : ℝ) :
    bilinear Q (L z x v) (L z x v) = 0 ∧
    bilinear Q (L z x v) (R z x v) = 0 ∧
    bilinear Q (L z x v) (vecV x v) = bilinear Q (L z x v) (partV x v) := by
  simp only [first_pair]
  simp [L,R,vecV,partV,Fin.sum_univ_succ,h.h00,h.h01,h.h02,h.h03,
    h.h04,h.h05,h.h10,h.h11,h.h12,h.h15]
  ring

lemma bil_add (Q : Touch.Coeff) (u v w : Vec) :
    bilinear Q (u+v) w = bilinear Q u w + bilinear Q v w := by
  simp only [bilinear,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]

lemma bil_scale (Q : Touch.Coeff) (u v : Vec) (a b : ℝ) :
    bilinear Q (fun i => a*u i) (fun i => b*v i) = (a*b)*bilinear Q u v := by
  simp only [bilinear,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

noncomputable def sumVec (z : Values) (x v : ℝ) := L z x v + (R z x v + N z x v)

lemma Structural.reduce {Q : Touch.Coeff} (h : Structural Q) (z : Values) (x v : ℝ) :
    D Q z x v = bilinear Q (sumVec z x v) (sumVec z x v) * bilinear Q (vecV x v) (vecV x v)
      - (bilinear Q (sumVec z x v) (vecV x v))^2 := by
  obtain ⟨hl,hr,hv⟩ := h.cancel z x v
  let l := L z x v
  let r := R z x v
  let n := N z x v
  have ha : bilinear Q l (r+n) = bilinear Q l n := by
    rw [bilinear_swap Q h.symm l,bil_add,bilinear_swap Q h.symm r l,hr,
      zero_add,bilinear_swap Q h.symm n l]
  have h1 : bilinear Q (sumVec z x v) (sumVec z x v) = A Q z x v := by
    change bilinear Q (l+(r+n)) (l+(r+n)) =
      bilinear Q (r+n) (r+n) + 2*bilinear Q l n
    rw [bil_add,bilinear_swap Q h.symm l,bil_add,
      bilinear_swap Q h.symm (r+n) l,bilinear_swap Q h.symm (r+n) (l+(r+n)),bil_add,
      hl,ha]
    ring
  rw [h1,D,sumVec,bil_add,hv,B,add_comm (bilinear Q (L z x v) (partV x v))]

end Bio.glucose_insulin_sdm_global_stability.Local
