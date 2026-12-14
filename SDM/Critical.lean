import SDM.LocalForm

/-! Exact normalization of the first imaginary-root delay. -/
open Real
namespace Bio.glucose_insulin_sdm_global_stability.Scale

noncomputable def W {m : Model} (s : Scale m) : ℝ := s.speed / m.c
noncomputable def phase {m : Model} (s : Scale m) : ℝ :=
  π - Real.arctan s.w - Real.arctan s.W
noncomputable def firstDelay {m : Model} (s : Scale m) : ℝ := s.phase/s.speed

def Balanced {m : Model} (s : Scale m) : Prop :=
  (1+s.w^2)*(1+s.W^2) = s.K^2

/-- The dimensionless characteristic equation on the positive imaginary axis. -/
def Imaginary {m : Model} (s : Scale m) (τ r : ℝ) : Prop :=
  (1+Complex.I*r)*(1+Complex.I*(r*s.A/m.c:ℝ)) =
    -s.K * Complex.exp (-Complex.I*(r*s.A*τ:ℝ))

lemma phase_pos {m : Model} (s : Scale m) : 0 < s.phase := by
  unfold phase
  linarith only [Real.arctan_lt_pi_div_two s.w,Real.arctan_lt_pi_div_two s.W]

lemma first_pos {m : Model} (s : Scale m) : 0 < s.firstDelay :=
  div_pos s.phase_pos s.posSpeed

lemma phase_small {m : Model} (s : Scale m) : s.phase < 2*π := by
  have hw := Real.arctan_pos.mpr s.hw
  have hW := Real.arctan_pos.mpr (show 0 < s.W from div_pos s.posSpeed m.hc)
  unfold phase
  linarith only [hw,hW,Real.pi_pos]

lemma angle_identity (r : ℝ) :
    Complex.exp ((Real.arctan r:ℂ)*Complex.I) =
      (1+Complex.I*r)/(Real.sqrt (1+r^2):ℂ) := by
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
      Real.cos_arctan,Real.sin_arctan]
  push_cast
  ring

lemma phase_identity {m : Model} (s : Scale m) (hb : s.Balanced) :
    (1+Complex.I*s.w)*(1+Complex.I*s.W) =
      -s.K * Complex.exp (-Complex.I*(s.phase:ℂ)) := by
  have he : -Complex.I*(s.phase:ℂ) =
      -(π:ℂ)*Complex.I + (Real.arctan s.w:ℂ)*Complex.I +
        (Real.arctan s.W:ℂ)*Complex.I := by
    unfold phase
    push_cast
    ring
  have hp : Complex.exp (-(π:ℂ)*Complex.I) = -1 := by
    rw [neg_mul,Complex.exp_neg,Complex.exp_pi_mul_I]
    norm_num
  have hk := congrArg Real.sqrt hb
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq s.posK.le] at hk
  rw [he,Complex.exp_add,Complex.exp_add,hp,angle_identity,angle_identity,← hk]
  push_cast
  have hw : (Real.sqrt (1+s.w^2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hW : (Real.sqrt (1+s.W^2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

lemma at_critical {m : Model} (s : Scale m) (hb : s.Balanced) :
    s.Imaginary s.firstDelay s.w := by
  change (1+Complex.I*s.w)*(1+Complex.I*s.W) =
    -s.K * Complex.exp (-Complex.I * ↑(s.speed * s.firstDelay))
  rw [firstDelay,mul_div_cancel₀ _ s.posSpeed.ne']
  exact s.phase_identity hb

lemma norm_factor (x : ℝ) : ‖(1:ℂ)+Complex.I*x‖^2 = 1+x^2 := by
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

lemma only_frequency {m : Model} (s : Scale m) (hb : s.Balanced)
    {τ r : ℝ} (hr : 0 < r) (h : s.Imaginary τ r) : r = s.w := by
  have hn := congrArg (fun z : ℂ => ‖z‖^2) h
  rw [norm_mul,mul_pow,norm_factor,norm_factor,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos s.posK,Complex.norm_exp] at hn
  have h₀ : (-Complex.I*(r*s.A*τ:ℝ)).re = 0 := by simp
  rw [h₀,Real.exp_zero,mul_one] at hn
  let F := fun z : ℝ => (1+z^2)*(1+(z*s.A/m.c)^2)
  have hs : StrictMonoOn F (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hp : 0 < x := hx
    have ht := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy s.posA) m.hc
    have hh := div_pos (mul_pos hp s.posA) m.hc
    dsimp [F]
    gcongr
  exact hs.injOn hr s.hw (hn.trans hb.symm)

theorem first_crossing {m : Model} (s : Scale m) (hb : s.Balanced)
    {τ r : ℝ} (ht : 0 ≤ τ) (hr : 0 < r) (h : s.Imaginary τ r) :
    s.firstDelay ≤ τ := by
  have he := s.only_frequency hb hr h
  subst r
  have heq : Complex.exp (-Complex.I * ↑(s.speed*τ)) =
      Complex.exp (-Complex.I * (s.phase:ℂ)) :=
    mul_left_cancel₀ (show -(s.K:ℂ) ≠ 0 from neg_ne_zero.mpr (by exact_mod_cast s.posK.ne'))
      ((show -(s.K:ℂ)*Complex.exp (-Complex.I*↑(s.speed*τ)) =
        (1+Complex.I*s.w)*(1+Complex.I*s.W) from h.symm).trans (s.phase_identity hb))
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hi := congrArg Complex.im hk
  simp at hi
  rw [firstDelay,div_le_iff₀ s.posSpeed]
  rcases le_or_gt k 0 with hneg|hpos
  · have h₁ : (k:ℝ) ≤ 0 := by exact_mod_cast hneg
    linarith only [hi,mul_nonpos_of_nonpos_of_nonneg h₁ Real.pi_pos.le]
  · have h₁ : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
    linarith only [hi,mul_le_mul_of_nonneg_right h₁ Real.pi_pos.le,s.phase_small,
      mul_nonneg s.posSpeed.le ht]

end Bio.glucose_insulin_sdm_global_stability.Scale
