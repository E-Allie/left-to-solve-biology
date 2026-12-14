import Extension.Robustness
import Extension.Spectrum

/-!
The exact nonlinear claim, physical characteristic transition, and the
absence of nonconstant periodic solutions on the entire certified range.
-/
open Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability

lemma limit_periodic {f : ℝ → ℝ} {T y : ℝ} (ht : 0 < T) (h : Function.Periodic f T)
    (hl : Tendsto f atTop (𝓝 y)) (x : ℝ) : f x = y := by
  have hh := hl.comp (tendsto_atTop_add_const_left atTop x
    (tendsto_natCast_atTop_atTop.atTop_mul_const ht))
  exact tendsto_nhds_unique (tendsto_const_nhds (x := f x)) (hh.congr'
    (Eventually.of_forall (fun n => h.nat_mul n x)))

theorem periodic_solution {m : Model} {τ T : ℝ} {G I : ℝ → ℝ} (h : m.GAS τ)
    (s : m.Sol τ G I) (ht : 0 < T)
    (hg : Function.Periodic G T) (hi : Function.Periodic I T) :
    ∀ E, m.Eqm E → ∀ t, G t = E.1 ∧ I t = E.2 := by
  intro E he t
  obtain ⟨h1,h2⟩ := (h.2 E he).2 _ _ s
  exact ⟨limit_periodic ht hg h1 t,limit_periodic ht hi h2 t⟩

def Conclusion {m : Model} (s : Scale m) : Prop :=
  s.FirstPhysical ∧
  deriv (s.characteristic s.firstDelay) (Complex.I*s.speed) ≠ 0 ∧
  (∀ τ, 0 ≤ τ → ((∃ z : ℂ, 0 < z.re ∧ s.characteristic τ z = 0) ↔ s.firstDelay < τ)) ∧
  (∀ τ, 0 ≤ τ → τ < s.firstDelay → ∀ z : ℂ, s.characteristic τ z = 0 → z.re < 0) ∧
  (∀ τ, 0 ≤ τ → τ ≤ s.firstDelay → m.CompleteGAS τ) ∧
  (∀ τ, 0 ≤ τ → τ ≤ s.firstDelay → ∀ T, 0 < T → ∀ G I,
    m.Sol τ G I → Function.Periodic G T → Function.Periodic I T →
      ∀ t, G t = s.E.1 ∧ I t = s.E.2)

theorem combine {m : Model} (s : Scale m) (h : s.Balanced) (hr : ThroughCrossing s) :
    Conclusion s :=
  ⟨s.first_physical h,s.simple h,fun _ ht => s.right_half_plane h ht,
    fun _ ht hu => s.left_of_crossing h ht hu,hr.2.2,fun τ ht hu _ hp _ _ hs hg hi =>
      periodic_solution (hr.2.1 τ ht hu) hs hp hg hi _ s.eqm⟩

theorem both_models : Conclusion critical7 ∧ Conclusion critical27 :=
  ⟨combine critical7 balanced7 stability_through_crossing.1,
    combine critical27 balanced27 stability_through_crossing.2⟩

end Bio.glucose_insulin_sdm_global_stability
