import Full.BandData

/-! The complete frequency tests, including both contact points. -/
namespace Bio.glucose_insulin_sdm_global_stability.Freq
open Spectral

lemma atom_loop {m : Model} (s : Scale m) {τ : ℝ} (ht : 0 ≤ τ) (a : Atom) :
    atom (s.loop ht) a = atom (criticalLoop s) a := by
  cases a <;> rfl

lemma pencil_loop {m : Model} (s : Scale m) {τ : ℝ} (ht : 0 ≤ τ)
    (Q : Touch.Coeff) (a b : Bool) :
    pencil (s.loop ht) Q a b = pencil (criticalLoop s) Q a b := by
  simp only [pencil,front,back,formal,atom_loop s ht]

set_option maxRecDepth 8192 in
lemma describe_loop {m : Model} {s : Scale m} {τ : ℝ} {Q : Touch.Coeff} {g : Series}
    (h : Describes g (criticalLoop s) Q) (ht : 0 ≤ τ) : Describes g (s.loop ht) Q := by
  unfold Describes diag off
  rw [pencil_loop s ht Q false false, pencil_loop s ht Q true true, pencil_loop s ht Q false true]
  exact h

lemma first_angle {m : Model} (s : Scale m) : (criticalLoop s).θ = s.phase := by
  change s.speed * s.firstDelay = s.phase
  rw [Scale.firstDelay,mul_div_cancel₀ _ s.posSpeed.ne']

lemma at_one {m : Model} {s : Scale m} (hb : s.Balanced)
    {R : Touch.Coeff} {g : Series}
    (h : Describes g (criticalLoop s) (Touch.witness (criticalLoop s) R)) :
    g.f s.phase 1 = 0 ∧ HasDerivAt (g.f s.phase) 0 1 := by
  have he := h.exact (Touch.symmetric _ _)
  rw [first_angle] at he
  obtain ⟨h₁,h₂⟩ := Touch.double_zero s hb R
  exact ⟨(he 1).symm.trans (congrArg Complex.re h₁),
    h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => (he x).symm)⟩

theorem spectrum {m : Model} {s : Scale m} (hb : s.Balanced)
    {R : Touch.Coeff} {d : Data} {t : Tight.Seed} {j L : ℕ}
    (htest : Enclosed d (criticalLoop s) (Touch.witness (criticalLoop s) R))
    (hminor : ∀ k, 0 < k → k ≤ 5 → leadPass (d.first k) = true)
    (hband : Band d t j L) (hparam : Tight.Valid t s) (hθ : s.phase ≤ 2)
    {τ : ℝ} (ht : 0 ≤ τ) (hlo : Pack.at100 j*s.firstDelay ≤ τ)
    (hhi : τ ≤ s.firstDelay) (x : ℝ) :
    MinorTest ((s.loop ht).gram (Touch.witness (criticalLoop s) R) x) := by
  apply minor_sufficient
  · intro k hk hk'
    rw [pencil_loop]
    exact leads htest hminor x k hk hk'
  obtain ⟨g,hg,he⟩ := series_of htest
  obtain ⟨h₀,h₁⟩ := at_one hb he
  have hsmall : Small t.D s.phase := ⟨Fixed.around_ok hparam.phase,s.phase_pos.le,hθ⟩
  have h1 : Pack.at100 j*s.phase ≤ (s.loop ht).θ := by
    have ha := mul_le_mul_of_nonneg_left hlo s.posSpeed.le
    rw [mul_left_comm,Scale.firstDelay,mul_div_cancel₀ _ s.posSpeed.ne'] at ha
    exact ha
  have h2 : (s.loop ht).θ ≤ s.phase := (mul_le_mul_of_nonneg_left hhi s.posSpeed.le).trans_eq
    (first_angle s)
  have hz := hband.covers hg hsmall h₀ h₁ h1 h2 (abs_nonneg x)
  rw [(describe_loop he ht).exact (Touch.symmetric _ _)]
  rcases le_total 0 x with hx|hx
  · rwa [abs_of_nonneg hx] at hz
  rwa [abs_of_nonpos hx,he.even] at hz

theorem spectrum7 {τ : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ critical7.firstDelay) (σ : ℝ) :
    MinorTest ((critical7.loop ht).gram Q7 σ) :=
  spectrum balanced7 enclosed7 leading7 band7 Tight.anchor7
    (Grid.phase7.2.trans (by norm_num)) ht (by simpa [Pack.at100]) hu σ

theorem spectrum27m {τ : ℝ} (ht : 0 ≤ τ) (hl : 82/100*critical27.firstDelay ≤ τ)
    (hu : τ ≤ critical27.firstDelay) (σ : ℝ) :
    MinorTest ((critical27.loop ht).gram Q27m σ) :=
  spectrum balanced27 enclosed27m leading27m band27m Tight.anchor27
    (Grid.phase27.2.trans (by norm_num)) ht (by simpa [Pack.at100] using hl) hu σ

theorem spectrum27 {τ : ℝ} (ht : 0 ≤ τ) (hl : 90/100*critical27.firstDelay ≤ τ)
    (hu : τ ≤ critical27.firstDelay) (σ : ℝ) :
    MinorTest ((critical27.loop ht).gram Q27 σ) :=
  spectrum balanced27 enclosed27 leading27 band27 Tight.anchor27
    (Grid.phase27.2.trans (by norm_num)) ht (by simpa [Pack.at100] using hl) hu σ

end Bio.glucose_insulin_sdm_global_stability.Freq
