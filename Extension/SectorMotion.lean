import Extension.SectorForm
import Extension.Separation

/-!
Combine the frequency test and two pointwise slope bounds. The only
quantity subtracted from the spectral integral is a total derivative.
-/
open Set Filter Topology
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability.Sector
open Spectral

structure Motion (F P : ℝ → ℝ) (r q τ : ℝ) where
  x : ℝ → ℝ
  j : ℝ → ℝ
  hr : 0 < r
  ht : 0 ≤ τ
  hx : Tracked 2 x
  hj : Tracked 2 j
  dr : Tendsto x tails (𝓝 0) → Tendsto j tails (𝓝 0)
  cf : Continuous F
  cp : ContDiff ℝ 1 P
  flow : ∀ t, F (x t) = -deriv x t/r - j (t-τ)
  force : ∀ t, P (x t) = q*j t+deriv j t/r

def SectorBound (n μ : ℝ) (F P : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, 0 ≤ n*deriv P x ∧ n*deriv P x ≤ 1 ∧
    (x ≠ 0 → μ*(P x)^2 < F x*P x) ∧ (x = 0 → P x = 0)

noncomputable def loss (r n C μ : ℝ) (F P : ℝ → ℝ) (z : ℝ × ℝ) :=
  let a := n*deriv P z.1
  a*(1-a)*(z.2/r)^2 + coeff C μ*(F z.1*P z.1-μ*(P z.1)^2)

lemma strict_loss {r n C μ : ℝ} {F P : ℝ → ℝ} {S : Set ℝ}
    (hd : 0 < coeff C μ) (h : SectorBound n μ F P S) (z : ℝ × ℝ) (hz : z.1 ∈ S) :
    0 ≤ loss r n C μ F P z ∧ (loss r n C μ F P z = 0 → z.1 = 0) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h z.1 hz
  have hp := mul_nonneg (mul_nonneg h₁ (sub_nonneg.mpr h₂)) (sq_nonneg (z.2/r))
  by_cases he : z.1 = 0
  · unfold loss
    dsimp only
    rw [h₄ he]
    exact ⟨by simpa using hp,fun _ => he⟩
  have hpos := add_pos_of_nonneg_of_pos hp (mul_pos hd (sub_pos.mpr (h₃ he)))
  exact ⟨hpos.le,fun heq => False.elim (hpos.ne' heq)⟩

noncomputable def pot (r C μ : ℝ) (F P : ℝ → ℝ) (x : ℝ) :=
  (-F x+(μ-coeff C μ)*P x)/r

namespace Motion
variable {F P : ℝ → ℝ} {r q τ : ℝ}

noncomputable def xy (h : Motion F P r q τ) : Fin 2 → ℝ → ℝ := ![h.x,h.j]
noncomputable def state (h : Motion F P r q τ) (t : ℝ) := (h.x t,deriv h.x t)

lemma tracked (h : Motion F P r q τ) (i : Fin 2) : Tracked 2 (h.xy i) := by
  fin_cases i
  · exact h.hx
  exact h.hj

lemma decay (h : Motion F P r q τ) (hx : Tendsto h.x tails (𝓝 0)) (i : Fin 2) :
    Tendsto (h.xy i) tails (𝓝 0) := by
  fin_cases i
  · exact hx
  exact h.dr hx

lemma dforce (h : Motion F P r q τ) (t : ℝ) :
    deriv P (h.x t)*deriv h.x t = q*deriv h.j t+deriv (deriv h.j) t/r := by
  have he : P ∘ h.x = (fun t => q*h.j t+deriv h.j t/r) := funext h.force
  have hx := ((h.cp.differentiable (by simp) (h.x t)).hasDerivAt.comp t
    (diff_smooth h.hx.base.1 t).hasDerivAt)
  have hj := ((diff_smooth h.hj.base.1 t).hasDerivAt.const_mul q).add
    ((diff_smooth h.hj.step.2.base.1 t).hasDerivAt.div_const r)
  rw [he] at hx
  exact hx.unique hj

set_option maxHeartbeats 1500000 in
lemma identity (h : Motion F P r q τ) (n C μ t : ℝ) :
    augmented (rows r q n) (matrix C μ) (pot r C μ F P) 0 (sample τ h.xy t) =
      -loss r n C μ F P (h.state t) := by
  have hx : h.xy 0 = h.x := rfl
  have hj : h.xy 1 = h.j := rfl
  let a := sample τ h.xy t
  have h1 : observe (rows r q n 0) a = deriv h.x t/r := by
    norm_num [a,rows,observe,sample,takeD,hx];ring
  have h2 : observe (rows r q n 1) a = F (h.x t) := by
    rw [h.flow]
    norm_num [a,rows,observe,sample,takeD,hx,hj];ring
  have h3 : observe (rows r q n 2) a = P (h.x t) := by
    rw [h.force,show rows r q n 2 = [(q,false,1,0),(1/r,false,1,1)] by rfl]
    norm_num [a,observe,sample,takeD,hj];ring
  have h4 : observe (rows r q n 3) a = n/r*(deriv P (h.x t)*deriv h.x t) := by
    rw [h.dforce,show rows r q n 3 = [(n*q/r,false,1,1),(n/r^2,false,1,2)] by rfl]
    norm_num [a,observe,sample,takeD,hj,Function.iterate_succ_apply'];ring
  have h5 : a (false,0,0) = h.x t := by simp [a,sample,takeD,hx]
  have h6 : a (false,0,1) = deriv h.x t := by simp [a,sample,takeD,hx]
  change augmented _ _ _ 0 a = _
  simp only [augmented,Spectral.form,realForm,Fin.sum_univ_four,h1,h2,h3,h4,h5,h6]
  simp [matrix,loss,pot,state]
  ring

end Motion
end Bio.glucose_insulin_sdm_global_stability.Sector
