import Extension.Vertical

/-!
After multiplying the deviations by exp(-βt) and scaling the insulin
coordinate by a G_b, the linearization is X' = -p X - Y and
Y' = k X(t-τ) - q Y.
-/
open Set Filter Topology
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability

structure Weighted where
  p : ℝ
  q : ℝ
  k : ℝ
  τ : ℝ
  hp : 0 < p
  hq : 0 < q
  hk : 0 < k
  ht : 0 ≤ τ

namespace Weighted
open Spectral

noncomputable def symbolAt (d : Weighted) (b : ℝ) : ℂ :=
  (d.p + Complex.I*b)*(d.q + Complex.I*b) +
  d.k*Complex.exp (-Complex.I*b*d.τ)

def Gap (d : Weighted) : Prop := ∃ ε > (0:ℝ), ∀ b, ε ≤ ‖d.symbolAt b‖

structure Entire (d : Weighted) (X Y : ℝ → ℝ) : Prop where
  x : ∀ t, |X t| ≤ 1
  y : ∀ t, |Y t| ≤ 1
  dx : ∀ t, HasDerivAt X (-d.p*X t - Y t) t
  dy : ∀ t, HasDerivAt Y (d.k*X (t-d.τ) - d.q*Y t) t

lemma Entire.smooth {d : Weighted} {X Y : ℝ → ℝ} (h : d.Entire X Y) :
    ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y := by
  have hx : Differentiable ℝ X := fun t => (h.dx t).differentiableAt
  have hy : Differentiable ℝ Y := fun t => (h.dy t).differentiableAt
  have hn (n : ℕ) : ContDiff ℝ n X ∧ ContDiff ℝ n Y := by
    induction n with
    | zero => simpa using And.intro hx.continuous hy.continuous
    | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_deriv,contDiff_succ_iff_deriv]
      have hX : deriv X = fun t => -d.p*X t-Y t := funext fun t => (h.dx t).deriv
      have hY : deriv Y = fun t => d.k*X (t-d.τ)-d.q*Y t := funext fun t => (h.dy t).deriv
      rw [hX,hY]
      exact ⟨⟨hx,by simp,(contDiff_const.mul ih.1).sub ih.2⟩,
        ⟨hy,by simp,(contDiff_const.mul (ih.1.comp (contDiff_id.sub contDiff_const))).sub
          (contDiff_const.mul ih.2)⟩⟩
  exact ⟨contDiff_infty.mpr (fun i => (hn _).1),contDiff_infty.mpr (fun i => (hn _).2)⟩

lemma Entire.bound {d : Weighted} {X Y : ℝ → ℝ} (h : d.Entire X Y) (t : ℝ) :
    |deriv X t| ≤ d.p+1 ∧ |deriv Y t| ≤ d.k+d.q := by
  rw [(h.dx t).deriv,(h.dy t).deriv]
  constructor
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_neg,abs_of_pos d.hp]
    exact add_le_add (mul_le_of_le_one_right d.hp.le (h.x _)) (h.y _)
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos d.hk,abs_of_pos d.hq]
  exact add_le_add (mul_le_of_le_one_right d.hk.le (h.x _))
    (mul_le_of_le_one_right d.hq.le (h.y _))

lemma Entire.tracked {d : Weighted} {X Y : ℝ → ℝ} (h : d.Entire X Y) (n : ℕ) :
    Tracked n X ∧ Tracked n Y := by
  induction n with
  | zero =>
    have hs := h.smooth
    have hu := uc_of_deriv (diff_smooth hs.1) (add_pos d.hp one_pos).le (fun t => (h.bound t).1)
    have hv := uc_of_deriv (diff_smooth hs.2) (add_pos d.hk d.hq).le (fun t => (h.bound t).2)
    exact ⟨⟨hs.1,hu,1,one_pos,fun t => by rw [Real.norm_eq_abs];exact h.x t⟩,
      ⟨hs.2,hv,1,one_pos,fun t => by rw [Real.norm_eq_abs];exact h.y t⟩⟩
  | succ n ih =>
    have hX : deriv X = fun t => -d.p*X t-Y t := funext fun t => (h.dx t).deriv
    have hY : deriv Y = fun t => d.k*X (t-d.τ)-d.q*Y t := funext fun t => (h.dy t).deriv
    rw [Tracked,Tracked,hX,hY]
    refine ⟨⟨ih.1,?_⟩,⟨ih.2,?_⟩⟩
    · simpa using ih.1.affine ih.2 (-d.p) 1 1
    simpa using (ih.1.shift d.τ).affine ih.2 d.k d.q 1

lemma Entire.order_two {d : Weighted} {X Y : ℝ → ℝ} (h : d.Entire X Y) (t : ℝ) :
    deriv (deriv X) t + (d.p+d.q)*deriv X t + d.p*d.q*X t + d.k*X (t-d.τ) = 0 := by
  have he : deriv X = fun t => -d.p*X t - Y t := funext fun t => (h.dx t).deriv
  have h2 := (((h.dx t).const_mul (-d.p)).sub (h.dy t)).deriv
  change deriv (fun t => -d.p*X t-Y t) t = _ at h2
  rw [he,h2]
  ring

end Weighted

namespace Scale

noncomputable def weighted {m : Model} (s : Scale m) {τ β : ℝ} (ht : 0 ≤ τ) (hb : 0 < β) :
    Weighted :=
  ⟨s.A+β,m.c+β,s.strength*Real.exp (-β*τ),τ,add_pos s.posA hb,add_pos m.hc hb,
    mul_pos s.strength_pos (Real.exp_pos _),ht⟩

lemma symbol_weighted {m : Model} (s : Scale m) {τ β : ℝ} (ht : 0 ≤ τ) (hb : 0 < β)
    (b : ℝ) :
    (s.weighted ht hb).symbolAt b = s.characteristic τ (point β b) := by
  have he : -point β b*(τ:ℂ) = ↑(-β*τ) + -Complex.I*b*τ := by
    unfold point
    push_cast
    ring
  rw [s.char_eq,he,Complex.exp_add,← Complex.ofReal_exp]
  unfold Weighted.symbolAt weighted point
  push_cast
  ring

lemma gap_weighted {m : Model} (s : Scale m) {τ a : ℝ} (ht : 0 ≤ τ) (ha : 0 < a) :
    ∃ β : ℝ, ∃ hb : 0 < β, β < a ∧ (s.weighted ht hb).Gap := by
  obtain ⟨β,hβ,ε,hε,h⟩ := s.vertical ht ha
  refine ⟨β,hβ.1,hβ.2,ε,hε,?_⟩
  intro b
  rw [s.symbol_weighted]
  exact h _

end Scale
end Bio.glucose_insulin_sdm_global_stability
