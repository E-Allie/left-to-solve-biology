import Extension.Peak

/-! A characteristic root to the right of the chosen weight supplies an
exact solution of the weighted linear system, bounded in the past. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability

structure Weighted.Mode (d : Weighted) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  df : ∀ t, HasDerivAt f (-d.p*f t-g t) t
  dg : ∀ t, HasDerivAt g (d.k*f (t-d.τ) - d.q*g t) t
  at0 : f 0 = 1
  left : ∃ B > 0, ∀ t ≤ 0, |f t| ≤ B ∧ |g t| ≤ B

namespace Scale

lemma mode {m : Model} (s : Scale m) {τ β : ℝ} (ht : 0 ≤ τ) (hb : 0 < β)
    {z : ℂ} (hβ : β < z.re) (hz : s.characteristic τ z = 0) :
    Nonempty (s.weighted ht hb).Mode := by
  let p := s.A+β
  let q := m.c+β
  let k := s.strength * Real.exp (-β*τ)
  let r : ℂ := z-β
  let y : ℂ := -(z+s.A)
  let u := fun t : ℝ => Complex.exp (r*t)
  have h1 : r = -(p:ℂ)-y := by
    unfold r p y
    push_cast
    ring
  have hk : ↑k*Complex.exp (-r*τ) = s.strength*Complex.exp (-z*τ) := by
    rw [show (k:ℂ) = s.strength*Complex.exp (↑(-β*τ)) by
      rw [← Complex.ofReal_exp,← Complex.ofReal_mul],mul_assoc,← Complex.exp_add]
    have h : (↑(-β*τ):ℂ) + -r*τ = -z*τ := by unfold r;push_cast;ring
    rw [h]
  have h2 : y*r = k*Complex.exp (-r*τ) - q*y := by
    rw [hk]
    rw [s.char_eq] at hz
    unfold r y q
    push_cast
    linear_combination -hz
  have du (t : ℝ) : HasDerivAt u (u t*r) t := by
    simpa [u] using (((hasDerivAt_id' t).ofReal_comp.const_mul r).cexp)
  refine ⟨fun t => (u t).re,fun t => (y*u t).re,?_,?_,?_,?_⟩
  · intro t
    have he : u t*r = -(p:ℂ)*u t-y*u t := by
      conv_lhs => rw [h1]
      ring
    have hd := Touch.re_deriv (du t)
    rw [he] at hd
    change HasDerivAt _ (-p*(u t).re-(y*u t).re) _
    simpa [Complex.mul_re] using hd
  · intro t
    have he : y*(u t*r) = (k:ℂ)*u (t-τ) - q*(y*u t) := by
      have he₁ : u (t-τ) = Complex.exp (-r*τ)*u t := by
        rw [show u (t-τ) = Complex.exp (r*↑(t-τ)) from rfl,
          show r*↑(t-τ) = -r*τ+r*t by push_cast;ring,Complex.exp_add]
      rw [he₁,mul_comm (u t) r,← mul_assoc,h2]
      ring
    have hd := Touch.re_deriv ((du t).const_mul y)
    rw [he] at hd
    change HasDerivAt _ (k*(u (t-τ)).re-q*(y*u t).re) _
    simpa [Complex.mul_re] using hd
  · simp [u]
  refine ⟨max 1 ‖y‖,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro t h
  have hu : ‖u t‖ ≤ 1 := by
    rw [show u t = Complex.exp (r*t) from rfl,Complex.norm_exp,Real.exp_le_one_iff]
    have hp : 0 < r.re := by simpa [r] using sub_pos.mpr hβ
    simpa using mul_nonpos_of_nonneg_of_nonpos hp.le h
  refine ⟨(Complex.abs_re_le_norm _).trans (hu.trans (le_max_left _ _)),
    (Complex.abs_re_le_norm _).trans ?_⟩
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans (le_max_right _ _)

end Scale
end Bio.glucose_insulin_sdm_global_stability
