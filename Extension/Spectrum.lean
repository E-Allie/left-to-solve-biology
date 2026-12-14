import Extension.Branch

/-!
The physical characteristic equation has no roots with nonnegative
real part before the stated threshold. The first root is simple and a
right-half-plane root exists at every strictly greater delay.
-/
open Real
open scoped ComplexConjugate
namespace Bio.glucose_insulin_sdm_global_stability.Scale

lemma reflect {m : Model} (s : Scale m) {τ : ℝ} {z : ℂ}
    (h : s.characteristic τ z = 0) :
    s.characteristic τ (point z.re |z.im|) = 0 := by
  rcases le_total 0 z.im with hp|hn
  · rwa [point,abs_of_nonneg hp,mul_comm Complex.I,Complex.re_add_im]
  have he : point z.re |z.im| = conj z := by
    rw [abs_of_nonpos hn]
    apply Complex.ext <;> simp [point]
  rw [he]
  have hh := congrArg (starRingEnd ℂ) h
  rw [char_eq] at hh ⊢
  simpa only [map_add,map_mul,map_neg,map_zero,Complex.conj_ofReal,← Complex.exp_conj] using hh

lemma speed_bound {m : Model} (s : Scale m) (hs : s.Balanced)
    {τ a b : ℝ} (ht : 0 ≤ τ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : s.characteristic τ (point a b) = 0) : b ≤ s.speed := by
  have h := ((s.polar_constraints ht ha hb hz).1.trans_le (s.fall ht ha)).trans_eq
    (s.at_zero hs).symm
  have h2 := pow_le_pow_left₀ (s.len_pos ha _).le h 2
  rw [s.len_sq,s.len_sq,zero_add,zero_add] at h2
  have hp := s.posSpeed
  have hA := s.posA
  have hc := m.hc
  by_contra! hlt
  have hx : (s.A^2+s.speed^2)*(m.c^2+s.speed^2) <
      ((a+s.A)^2+b^2)*((a+m.c)^2+b^2) := by
    have hu : s.A ≤ a+s.A := le_add_of_nonneg_left ha
    have hv : m.c ≤ a+m.c := le_add_of_nonneg_left ha
    have hl : s.speed^2 < b^2 := by gcongr
    have p1 := add_lt_add_of_le_of_lt (pow_le_pow_left₀ hA.le hu 2) hl
    have p2 := add_le_add (pow_le_pow_left₀ hc.le hv 2) hl.le
    exact (mul_lt_mul_of_pos_right p1 (by positivity)).trans_le
      (mul_le_mul_of_nonneg_left p2 (by positivity))
  exact h2.not_gt hx

lemma turn_bound {m : Model} (s : Scale m) (hs : s.Balanced)
    {τ a b : ℝ} (ht : 0 ≤ τ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : s.characteristic τ (point a b) = 0) :
    s.firstDelay ≤ τ ∧ (0 < a → s.firstDelay < τ) := by
  have h₁ := s.speed_bound hs ht ha hb hz
  have h₂ := (s.polar_constraints ht ha hb hz).2
  rw [← s.angle_zero,turn,turn,zero_add,zero_add] at h₂
  have hA := s.posA
  have hc := m.hc
  have h3 := Real.arctan_mono (div_le_div₀ s.posSpeed.le h₁ hA (le_add_of_nonneg_left ha))
  have h4 := Real.arctan_mono (div_le_div₀ s.posSpeed.le h₁ hc (le_add_of_nonneg_left ha))
  have h5 := mul_le_mul_of_nonneg_right h₁ ht
  constructor
  · apply le_of_mul_le_mul_left _ s.posSpeed
    linarith only [h₂,h3,h4,h5]
  intro hp
  have h6 := Real.arctan_strictMono
    ((div_le_div_of_nonneg_right h₁ (add_pos hp hA).le).trans_lt
      (div_lt_div_of_pos_left s.posSpeed hA (lt_add_of_pos_left _ hp)))
  apply lt_of_mul_lt_mul_left _ s.posSpeed.le
  linarith only [h₂,h6,h4,h5]

theorem right_half_plane {m : Model} (s : Scale m) (hs : s.Balanced)
    {τ : ℝ} (ht : 0 ≤ τ) :
    (∃ z : ℂ, 0 < z.re ∧ s.characteristic τ z = 0) ↔ s.firstDelay < τ := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact (s.turn_bound hs ht hz.le (abs_nonneg _) (s.reflect h)).2 hz
  intro h
  obtain ⟨a,b,ha,_,he⟩ := s.positive_root hs h
  exact ⟨_,by simpa [point],he⟩

theorem left_of_crossing {m : Model} (s : Scale m) (hs : s.Balanced)
    {τ : ℝ} (ht : 0 ≤ τ) (hu : τ < s.firstDelay)
    (z : ℂ) (h : s.characteristic τ z = 0) : z.re < 0 := by
  by_contra! hz
  exact hu.not_ge (s.turn_bound hs ht hz (abs_nonneg _) (s.reflect h)).1

lemma characteristic_derivative {m : Model} (s : Scale m) (τ : ℝ) {z : ℂ}
    (hz : s.characteristic τ z = 0) :
    HasDerivAt (s.characteristic τ) ((z+m.c)+(z+s.A)+τ*((z+s.A)*(z+m.c))) z := by
  rw [s.char_eq,add_eq_zero_iff_eq_neg] at hz
  have h := hasDerivAt_id' z
  have ha := (h.add_const (s.A:ℂ)).fun_mul (h.add_const (m.c:ℂ))
  have hb := ((h.neg.mul_const (τ:ℂ)).cexp).const_mul (s.strength:ℂ)
  rw [show s.characteristic τ = fun v => (v+s.A)*(v+m.c) +
    s.strength*Complex.exp (-v*τ) from funext (s.char_eq τ)]
  refine (ha.add hb).congr_deriv ?_
  simp only [Pi.neg_apply,hz]
  ring

theorem simple {m : Model} (s : Scale m) (hs : s.Balanced) :
    deriv (s.characteristic s.firstDelay) (Complex.I*s.speed) ≠ 0 := by
  have h := (s.characteristic_derivative _ (s.first_physical hs).2.2.1).deriv
  rw [h]
  intro he
  have hi := congrArg Complex.im he
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.add_re,Complex.mul_re,Complex.zero_im,zero_mul,add_zero,zero_add,
    mul_zero,one_mul,sub_zero] at hi
  have hp := s.posSpeed
  have hA := s.posA
  have hc := m.hc
  have ht := s.first_pos
  exact (show 0 < s.speed+s.speed+s.firstDelay*(s.A*s.speed+s.speed*m.c) by positivity).ne'
    (by linarith only [hi])

end Bio.glucose_insulin_sdm_global_stability.Scale
