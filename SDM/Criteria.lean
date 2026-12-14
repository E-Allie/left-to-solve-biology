import SDM.Physical

/-!
Two sufficient conditions for the original SDM. These are conditional
theorems. In the computer-assisted argument, the domain and numerical
inequalities are discharged separately by the integer interval verifier.
-/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Scale
open Spectral

def Enclosed {m : Model} (s : Scale m) (τ l u : ℝ) : Prop :=
  ∀ G I, m.Entire τ G I → ∀ t, s.E.1*l ≤ G t ∧ G t ≤ s.E.1*u

def band {m : Model} (s : Scale m) (l u : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {z | z.1 ∈ Icc (Real.log l) (Real.log u) ∧
    Real.exp (-z.1)-1-s.w*z.2.1 ∈ Icc (s.K*s.feedback (Real.log l)) (s.K*s.feedback (Real.log u))}

lemma band_closed {m : Model} (s : Scale m) (l u : ℝ) : IsClosed (s.band l u) :=
  (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_Icc.preimage (((Real.continuous_exp.comp continuous_fst.neg).sub
      continuous_const).sub (continuous_const.mul continuous_snd.fst)))

lemma in_band {m : Model} (s : Scale m) {τ l u : ℝ} (ht : 0 ≤ τ) (hl : 0 < l) (hu : 0 < u)
    (hb : s.Enclosed τ l u) {G I : ℝ → ℝ} (h : m.Entire τ G I) (t : ℝ) :
    (s.curve ht h).state t ∈ s.band l u := by
  have hg := s.eqm.1
  have hs := hb G I h
  have hi := (m.range_map h hs).1
  have h1 : s.logG G t = Real.log (G (t/s.speed)/s.E.1) :=
    (Real.log_div (m.entire_pos h _).1.ne' hg.ne').symm
  have h2 : Real.exp (-s.logG G t)-1-s.w*deriv (s.logG G) t =
      m.a*(I (t/s.speed)-s.E.2)/s.A := by
    have h0 := s.logG_eq ht h t
    have he : (t-s.speed*τ)/s.speed+τ=t/s.speed := by
      field_simp [s.posSpeed.ne']
      ring
    rw [h0,insulin,he]
    dsimp only [loop]
    field_simp [s.posK.ne',s.posA.ne']
    ring
  constructor
  · change s.logG G t ∈ _
    rw [h1]
    have hlow : l ≤ G (t/s.speed)/s.E.1 :=
      (le_div_iff₀ hg).mpr (by rw [mul_comm];exact (hs _).1)
    have hhigh : G (t/s.speed)/s.E.1 ≤ u :=
      (div_le_iff₀ hg).mpr (by rw [mul_comm];exact (hs _).2)
    exact ⟨Real.log_le_log hl hlow,Real.log_le_log (hl.trans_le hlow) hhigh⟩
  change Real.exp (-s.logG G t)-1-s.w*deriv (s.logG G) t ∈ _
  rw [h2,s.z_response hl,s.z_response hu]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub (hi _).1 le_rfl) m.ha.le) s.posA.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub (hi _).2 le_rfl) m.ha.le) s.posA.le⟩

theorem gas_of_matrix {m : Model} (s : Scale m) {τ l u : ℝ}
    (ht : 0 ≤ τ) (hl : 0 < l) (hu : 0 < u)
    (hb : s.Enclosed τ l u) (Q : Fin 17 → Fin 17 → ℝ)
    (hfreq : ∀ σ z, 0 ≤ complexForm Q ((s.loop ht).columns σ z))
    (hloc : ∀ z ∈ s.band l u, realForm Q ((s.loop ht).feature z) ≤ 0)
    (hzero : ∀ z ∈ s.band l u, realForm Q ((s.loop ht).feature z) = 0 → z.1 = 0) :
    m.GAS τ := by
  apply m.gas_of_trivial_orbits ht
  intro G I h
  exact s.basal_of_zero ht h ((s.curve ht h).trivial_of_matrix Q hfreq
    (s.band_closed l u) (s.in_band ht hl hu hb h) hloc hzero)

theorem gas_of_short {m : Model} (s : Scale m) {τ l u r : ℝ}
    (ht : 0 ≤ τ) (hl : 0 < l) (hu : 0 < u) (hb : s.Enclosed τ l u)
    (hr : -r ≤ Real.log l ∧ Real.log u ≤ r)
    (hfreq : ∀ σ, (1/5:ℝ) ≤ ‖(s.loop ht).char σ‖)
    (hloc : ∀ x, |x| ≤ r → x ≠ 0 →
      2 * (((s.loop ht).f x-x)^2 + s.K^2*(s.feedback x-x)^2) < (1/5:ℝ)^2*x^2) :
    m.GAS τ := by
  apply m.gas_of_trivial_orbits ht
  intro G I h
  apply s.basal_of_zero ht h
  apply (s.curve ht h).trivial_of_short hfreq _ hloc
  intro t
  have hmem := (s.in_band ht hl hu hb h t).1
  exact abs_le.mpr ⟨hr.1.trans hmem.1, hmem.2.trans hr.2⟩

end Bio.glucose_insulin_sdm_global_stability.Scale
