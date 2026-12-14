import Extension.Spectrum

/-! Choose a positive exponential weight below an unstable root with
a root-free vertical line, and prove a uniform frequency gap there. -/
open Set Filter Topology Complex
namespace Bio.glucose_insulin_sdm_global_stability.Scale

lemma countable_roots {m : Model} (s : Scale m) (τ : ℝ) :
    {z | s.characteristic τ z = 0}.Countable := by
  have ha : AnalyticOnNhd ℂ (s.characteristic τ) univ := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_univ
    exact (show Differentiable ℂ (s.characteristic τ) by unfold characteristic;fun_prop).differentiableOn
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hz|hz
  · have he : s.characteristic τ 0 = 0 := hz (mem_univ 0)
    rw [s.char_eq] at he
    have hp := congrArg Complex.re he
    simp at hp
    linarith only [hp,mul_pos s.posA m.hc,s.strength_pos]
  have hc : {z | s.characteristic τ z = 0}ᶜ ∈ codiscrete ℂ := hz
  obtain ⟨h1,h2⟩ := compl_mem_codiscrete_iff.mp hc
  exact h1.isLindelof.countable_of_isDiscrete h2

lemma exp_line {a b τ : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ τ) :
    ‖Complex.exp (-point a b*τ)‖ ≤ 1 := by
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  simpa [point] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht

lemma large_char {m : Model} (s : Scale m) {τ a b : ℝ} (ht : 0 ≤ τ) (ha : 0 ≤ a)
    (hb : s.strength+1 ≤ |b|) : 1 ≤ ‖s.characteristic τ (point a b)‖ := by
  let z := point a b
  have h₁ (v : ℝ) : |b| ≤ ‖z+v‖ := by
    simpa [z,point] using Complex.abs_im_le_norm (z+v)
  have h₂ := mul_le_mul (h₁ s.A) (h₁ m.c) (abs_nonneg b) (norm_nonneg _)
  have hh : ‖(s.strength:ℂ)*Complex.exp (-z*τ)‖ ≤ s.strength := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos s.strength_pos]
    exact mul_le_of_le_one_right s.strength_pos.le (exp_line ha ht)
  have h₃ : s.strength+1 ≤ ‖(z+s.A)*(z+m.c)‖ := by
    rw [norm_mul]
    have h₄ : 1 ≤ |b| := le_trans (le_add_of_nonneg_left s.strength_pos.le) hb
    apply le_trans _ h₂
    simpa only [mul_one] using mul_le_mul hb h₄ zero_le_one (abs_nonneg b)
  rw [s.char_eq]
  have hd := norm_sub_norm_le ((z+s.A)*(z+m.c)) (-(s.strength:ℂ)*Complex.exp (-z*τ))
  rw [neg_mul,norm_neg,sub_neg_eq_add] at hd
  change 1 ≤ ‖(z+s.A)*(z+m.c) + (s.strength:ℂ)*Complex.exp (-z*τ)‖
  linarith only [hd,h₃,hh]

theorem vertical {m : Model} (s : Scale m) {τ a : ℝ} (ht : 0 ≤ τ) (ha : 0 < a) :
    ∃ β ∈ Ioo (0:ℝ) a, ∃ ε > (0:ℝ), ∀ b : ℝ, ε ≤ ‖s.characteristic τ (point β b)‖ := by
  have hc := (s.countable_roots τ).image Complex.re
  have hsub : ¬ Ioo (0:ℝ) a ⊆ Complex.re '' {z | s.characteristic τ z = 0} :=
    fun h => ha.not_ge (Cardinal.Real.Ioo_countable_iff.mp (hc.mono h))
  obtain ⟨β,hβ,hn⟩ := Set.not_subset.mp hsub
  let f := fun b => ‖s.characteristic τ (point β b)‖
  let R := s.strength+1
  have hR : 0 < R := add_pos s.strength_pos one_pos
  have hf : Continuous f := by unfold f characteristic point;fun_prop
  obtain ⟨y,_,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show -R ≤ R by linarith)) hf.continuousOn
  have hp : 0 < f y := norm_pos_iff.mpr fun h => hn ⟨point β y,h,by simp [point]⟩
  refine ⟨β,hβ,min 1 (f y),lt_min one_pos hp,fun b => ?_⟩
  rcases le_total |b| R with h|h
  · exact (min_le_right _ _).trans (hmin (abs_le.mp h))
  exact (min_le_left _ _).trans (s.large_char ht hβ.1.le h)

end Bio.glucose_insulin_sdm_global_stability.Scale
