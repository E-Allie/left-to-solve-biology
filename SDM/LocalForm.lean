import SDM.Minors

/-! Eliminate the unbounded scalar R by a two-dimensional determinant. -/
open Matrix Set
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

noncomputable def bilinear {κ : Type} [Fintype κ] (Q : κ → κ → ℝ)
    (u v : κ → ℝ) : ℝ := ∑ i, ∑ j, Q i j * (u i * v j)

lemma bilinear_swap {κ : Type} [Fintype κ] (Q : κ → κ → ℝ)
    (h : ∀ i j, Q i j = Q j i) (u v : κ → ℝ) :
    bilinear Q u v = bilinear Q v u := by
  unfold bilinear
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h j i,mul_comm (u j)]

lemma form_line {κ : Type} [Fintype κ] (Q : κ → κ → ℝ)
    (h : ∀ i j, Q i j = Q j i) (u v : κ → ℝ) (r : ℝ) :
    realForm Q (fun i => u i + r * v i) =
      realForm Q u + 2*r*bilinear Q u v + r^2*realForm Q v := by
  have heq : 2*r*bilinear Q u v = r*bilinear Q u v + r*bilinear Q v u := by
    rw [bilinear_swap Q h v u];ring
  rw [heq]
  simp only [realForm, bilinear, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma form_scale {κ : Type} [Fintype κ] (Q : κ → κ → ℝ) (z : κ → ℝ) (a : ℝ) :
    realForm Q (fun i => a*z i) = a^2 * realForm Q z := by
  simp only [realForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

noncomputable def U {κ : Type} (B : ℝ → ℝ) (f : ℝ × ℝ × ℝ → κ → ℝ)
    (x v : ℝ) (i : κ) := B x * f (x,v,0) i
noncomputable def V {κ : Type} (B : ℝ → ℝ) (f : ℝ × ℝ × ℝ → κ → ℝ)
    (x v : ℝ) (i : κ) := B x * (f (x,v,1) i - f (x,v,0) i)

lemma Loop.affine_feature (p : Loop) (B : ℝ → ℝ) (x v r : ℝ) :
    (fun i => B x * p.feature (x,v,r) i) =
      fun i => U B p.feature x v i + r * V B p.feature x v i := by
  funext i
  fin_cases i <;> simp [U,V,feature] <;> ring

lemma Loop.zero_feature (p : Loop) : p.feature (0,0,0) = 0 := by
  funext i
  fin_cases i <;> simp [feature,p.f0,p.h0]

def LocalDet (p : Loop) (Q : Fin 17 → Fin 17 → ℝ) (B : ℝ → ℝ)
    (x v : ℝ) : Prop :=
  let u := U B p.feature x v
  let y := V B p.feature x v
  realForm Q y < 0 ∧
  (x ≠ 0 ∨ v ≠ 0 → 0 < realForm Q u * realForm Q y - (bilinear Q u y)^2)

lemma Loop.local_sign (p : Loop) {Q : Fin 17 → Fin 17 → ℝ}
    (h : ∀ i j, Q i j = Q j i) {B : ℝ → ℝ} {x v : ℝ}
    (hb : 0 < B x) (hd : LocalDet p Q B x v) (r : ℝ) :
    realForm Q (p.feature (x,v,r)) ≤ 0 ∧
    (realForm Q (p.feature (x,v,r)) = 0 → x = 0) := by
  let u := U B p.feature x v
  let y := V B p.feature x v
  obtain ⟨hc,hD⟩ := hd
  have heq : (B x)^2 * realForm Q (p.feature (x,v,r)) =
      realForm Q u + 2*r*bilinear Q u y + r^2 * realForm Q y := by
    rw [← form_scale,p.affine_feature,form_line Q h]
  by_cases hv : x ≠ 0 ∨ v ≠ 0
  · have hpos : 0 < realForm Q u * realForm Q y - (bilinear Q u y)^2 := hD hv
    have hn : realForm Q y < 0 := hc
    have hx : realForm Q (p.feature (x,v,r)) < 0 := by
      apply neg_of_mul_neg_right _ (sq_nonneg (B x))
      rw [heq]
      by_contra! hnn
      linarith only [mul_nonpos_of_nonneg_of_nonpos hnn hn.le, hpos,
        sq_nonneg (bilinear Q u y + r*realForm Q y)]
    exact ⟨hx.le,fun h' => False.elim (hx.ne h')⟩
  push Not at hv
  obtain ⟨rfl,rfl⟩ := hv
  refine ⟨?_,fun _ => rfl⟩
  apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos hb)
  rw [heq]
  have hu : u = 0 := by
    funext i
    simp [u,U,p.zero_feature]
  rw [hu]
  have hn : realForm Q y < 0 := hc
  have hz : realForm Q 0 = 0 := by simp [realForm]
  have hz' : bilinear Q 0 y = 0 := by simp [bilinear]
  rw [hz,hz',mul_zero,add_zero,zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn.le

end Bio.glucose_insulin_sdm_global_stability.Spectral
