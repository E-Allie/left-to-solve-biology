import SDM.Propagation

/-! Certificates can be chained without assuming that a maximum is attained. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability
namespace Envelope

/-- A finite list of applications of the one-sided envelope theorem.
The first exclusion only needs a global lower bound. -/
inductive Squeeze (P : ℝ → ℝ) (q T m₀ : ℝ) : ℝ → ℝ → Prop
  | first {M : ℝ} (cert : Pass P q T 1 m₀ M) : Squeeze P q T m₀ m₀ M
  | upper {m M u : ℝ} (prev : Squeeze P q T m₀ m M)
      (cert : Pass P q T 1 m u) : Squeeze P q T m₀ m u
  | lower {m M l : ℝ} (prev : Squeeze P q T m₀ m M)
      (cert : Pass P q T (-1) (-M) (-l)) : Squeeze P q T m₀ l M

def Pass.restrict {P : ℝ → ℝ} {q T t e a b : ℝ} (d : Pass P q T e a b)
    (h : t ≤ T) : Pass P q t e a b where
  n := d.n
  rounds := d.rounds
  h := d.h
  L := d.L
  Y := d.Y
  step_pos := d.step_pos
  delay := h.trans d.delay
  init := d.init
  start := d.start
  tail := d.tail
  filter := d.filter
  pos := d.pos
  den := d.den
  refineCell := d.refineCell
  last_pos := d.last_pos
  exclude := d.exclude

theorem Squeeze.bounds {P : ℝ → ℝ} {q T t m₀ l u : ℝ} (cert : Squeeze P q T m₀ l u)
    (p : Path P q t) (ht : t ≤ T) (hm : ∀ x, m₀ ≤ p.z x) :
    ∀ x, l ≤ p.z x ∧ p.z x ≤ u := by
  induction cert with
  | first d =>
    have h := (d.restrict ht).bound p (Or.inl rfl) (fun x => by simpa using hm x)
    exact fun x => ⟨hm x,by simpa using h x⟩
  | upper _ d ih =>
    have h := (d.restrict ht).bound p (Or.inl rfl) (fun x => by simpa using (ih x).1)
    exact fun x => ⟨(ih x).1,by simpa using h x⟩
  | lower _ d ih =>
    have h := (d.restrict ht).bound p (Or.inr rfl) (fun x => by simpa using (ih x).2)
    exact fun x => ⟨by simpa using h x,(ih x).2⟩

end Envelope
namespace Scale
open Envelope

noncomputable def P {m : Model} (s : Scale m) (z : ℝ) :=
  m.a*(m.J (s.E.1*z)-s.E.2)/s.A

lemma P_mono {m : Model} (s : Scale m) : Monotone s.P := by
  intro u v h
  have hm := m.secretion_mono (mul_le_mul_of_nonneg_left h s.eqm.1.le)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub (div_le_div_of_nonneg_right hm m.hc.le) le_rfl) m.ha.le) s.posA.le

lemma P_formula {m : Model} (s : Scale m) {z : ℝ} (hz : 0 < z) :
    s.P z = (1-m.e/s.A)*(z^m.γ-1)/(1+s.ρ*z^m.γ) := by
  change m.a*(m.J (s.E.1*z)-s.E.2)/s.A = _
  rw [← s.z_response hz,feedback,mul_comm m.γ,← Real.rpow_def_of_pos hz]
  have hρ := s.posρ
  have hγ := m.hγ
  have hp := Real.rpow_pos_of_pos hz m.γ
  unfold K
  field_simp

noncomputable def path {m : Model} (s : Scale m) {τ : ℝ} (hτ : 0 ≤ τ)
    {G I : ℝ → ℝ} (h : m.Entire τ G I) : Envelope.Path s.P (m.c/s.A) (s.A*τ) where
  z t := G (t/s.A)/s.E.1
  y t := m.a*(I (t/s.A)-s.E.2)/s.A
  monotone := s.P_mono
  hp := div_pos m.hc s.posA
  delay := mul_nonneg s.posA.le hτ
  pos t := div_pos (m.entire_pos h _).1 s.eqm.1
  bd := by
    obtain ⟨B,_,hB⟩ := h.1
    have hc : Continuous (fun y => m.a * (y-s.E.2)/s.A) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).div_const _
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := B)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max (B/s.E.1) C, fun t => ⟨?_,?_⟩⟩
    · rw [abs_of_nonneg (div_nonneg (hB _).1.1 s.eqm.1.le)]
      exact (div_le_div_of_nonneg_right (hB _).1.2 s.eqm.1.le).trans (le_max_left _ _)
    · have hh := hC (I (t/s.A)) (hB _).2
      rw [Real.norm_eq_abs] at hh
      exact hh.trans (le_max_right _ _)
  dz t := by
    have hd := ((h.2.1 (t/s.A)).comp t ((hasDerivAt_id' t).div_const s.A)).div_const s.E.1
    convert hd using 1 <;> try rfl
    have he : s.A * s.E.1 = m.b := div_mul_cancel₀ _ s.eqm.1.ne'
    field_simp [s.posA.ne',s.eqm.1.ne']
    linarith only [he,congrArg (fun r => r*G (t/s.A)) s.rest]
  dy t := by
    have hd := ((((h.2.2 (t/s.A)).comp t ((hasDerivAt_id' t).div_const s.A)).sub_const
      s.E.2).const_mul m.a).div_const s.A
    convert hd using 1 <;> try rfl
    have he : (t-s.A*τ)/s.A = t/s.A-τ := by
      rw [sub_div,mul_div_cancel_left₀ _ s.posA.ne']
    simp only [P,Model.J,he,mul_div_cancel₀ _ s.eqm.1.ne']
    field_simp [s.posA.ne',m.hc.ne']
    ring

/-- This hypothesis contains only real inequalities on the parameters
and the finite arrays of the envelope calculation. -/
def RangeData {m : Model} (s : Scale m) (τ l u : ℝ) : Prop :=
  ∃ m₀ T, s.E.1*m₀ ≤ m.b/(m.e+m.a*(m.d/m.c)) ∧ s.A*τ ≤ T ∧
    Squeeze s.P (m.c/s.A) T m₀ l u

theorem enclosed_of_data {m : Model} (s : Scale m) {τ l u : ℝ} (ht : 0 ≤ τ)
    (data : s.RangeData τ l u) : s.Enclosed τ l u := by
  obtain ⟨m₀,T,h0,hT,d⟩ := data
  intro G I h t
  obtain ⟨B,_,hb⟩ := h.1
  have hc (x : ℝ) : s.E.1*m₀ ≤ G x := by
    have h1 := (m.range_map (l := 0) (u := B) h (fun r => (hb r).1)).2 x
    have h2 : m.drain B ≤ m.e+m.a*(m.d/m.c) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (m.secretion_le B) m.hc.le)
        m.ha.le)
    exact h0.trans ((div_le_div_of_nonneg_left m.hb.le (m.drain_pos B) h2).trans h1.1)
  have hmin (x : ℝ) : m₀ ≤ (s.path ht h).z x :=
    (le_div_iff₀ s.eqm.1).mpr (by rw [mul_comm]; exact hc _)
  have h1 := d.bounds _ hT hmin (t*s.A)
  change l ≤ G (t*s.A/s.A)/s.E.1 ∧ G (t*s.A/s.A)/s.E.1 ≤ u at h1
  rw [mul_div_cancel_right₀ _ s.posA.ne'] at h1
  rw [mul_comm s.E.1 l,mul_comm s.E.1 u]
  exact ⟨(le_div_iff₀ s.eqm.1).mp h1.1, (div_le_iff₀ s.eqm.1).mp h1.2⟩

end Scale
end Bio.glucose_insulin_sdm_global_stability
