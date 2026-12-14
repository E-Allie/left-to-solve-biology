import Extension.Mode

/-! The nonlinear residual becomes uniformly small relative to the two
weighted signals as the entire forward solution approaches the equilibrium. -/
open Set Filter Topology Real
namespace Bio.glucose_insulin_sdm_global_stability.Scale

noncomputable def coupling {m : Model} (s : Scale m) := m.a*s.E.1
lemma coupling_pos {m : Model} (s : Scale m) : 0 < s.coupling := mul_pos m.ha s.eqm.1

lemma tolerance {m : Model} (s : Scale m) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ g i : ℝ, |g-s.E.1| < δ → |i-s.E.2| < δ →
      |m.a*(i-s.E.2)| ≤ ε ∧
      |s.coupling*(m.secretion g-m.secretion s.E.1)-s.strength*(g-s.E.1)| ≤
        ε*|g-s.E.1| := by
  have hd : HasDerivAt (fun t => s.coupling*m.secretion t) s.strength s.E.1 :=
    (m.secretion_diff s.eqm.1).hasDerivAt.const_mul _
  obtain ⟨d,hd,hs⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd.tendsto_slope ε he
  refine ⟨min (ε/m.a) d,lt_min (div_pos he m.ha) hd,?_⟩
  intro g i hg hi
  constructor
  · rw [abs_mul,abs_of_pos m.ha,mul_comm]
    exact ((lt_div_iff₀ m.ha).mp (lt_min_iff.mp hi).1).le
  by_cases hz : g = s.E.1
  · subst g;simp
  have hf := hs hz (by rw [Real.dist_eq];exact (lt_min_iff.mp hg).2)
  rw [Real.dist_eq,slope_def_field,div_sub' (sub_ne_zero.mpr hz),abs_div,
    div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hz)),← mul_sub,mul_comm (g-s.E.1)] at hf
  exact hf.le

noncomputable def wx {m : Model} (s : Scale m) (β : ℝ) (G : ℝ → ℝ) (t : ℝ) :=
  exp (-β*t)*(G t-s.E.1)
noncomputable def wy {m : Model} (s : Scale m) (β : ℝ) (I : ℝ → ℝ) (t : ℝ) :=
  s.coupling * (exp (-β*t)*(I t-s.E.2))

lemma eq_glucose {m : Model} (s : Scale m) (g i : ℝ) :
    m.b-m.e*g-m.a*g*i =
      -s.A*(g-s.E.1)-s.coupling*(i-s.E.2)-m.a*(i-s.E.2)*(g-s.E.1) := by
  rw [s.rest,coupling]
  linear_combination s.eqm.2.2.1

lemma dx {m : Model} (s : Scale m) {β τ : ℝ} (hb : 0 < β) (ht : 0 ≤ τ)
    {G I : ℝ → ℝ} (h : m.Sol τ G I) {ε t : ℝ} (hp : 0 < t)
    (h1 : |m.a*(I t-s.E.2)| ≤ ε) :
    let d := s.weighted ht hb
    ∃ r, HasDerivAt (s.wx β G) r t ∧
      |r - (-d.p*s.wx β G t - s.wy β I t)| ≤ ε * |s.wx β G t| := by
  have hf := (((hasDerivAt_id' t).const_mul (-β)).exp).fun_mul
    ((h.2.2.2.1 t hp).sub_const s.E.1)
  refine ⟨_,hf,?_⟩
  dsimp only [weighted,wx,wy]
  rw [s.eq_glucose]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
  rw [← abs_mul]
  apply le_of_eq
  rw [← abs_neg (m.a*(I t-s.E.2)*_)]
  congr 1
  ring

lemma dy {m : Model} (s : Scale m) {β τ : ℝ} (hb : 0 < β) (ht : 0 ≤ τ)
    {G I : ℝ → ℝ} (h : m.Sol τ G I) {ε t : ℝ} (he : 0 < ε) (hp : 0 < t)
    (h2 : |s.coupling*(m.secretion (G (t-τ))-m.secretion s.E.1) -
      s.strength*(G (t-τ)-s.E.1)| ≤ ε*|G (t-τ)-s.E.1|) :
    let d := s.weighted ht hb
    ∃ r, HasDerivAt (s.wy β I) r t ∧
      |r - (d.k*s.wx β G (t-τ) - d.q*s.wy β I t)| ≤ ε * |s.wx β G (t-τ)| := by
  have hf := ((((hasDerivAt_id' t).const_mul (-β)).exp).fun_mul
    ((h.2.2.2.2 t hp).sub_const s.E.2)).const_mul s.coupling
  refine ⟨_,hf,?_⟩
  have hsec : m.secretion s.E.1 = m.c*s.E.2 := sub_eq_zero.mp s.eqm.2.2.2
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-β*t)).le
  rw [hsec,← abs_of_pos (Real.exp_pos (-β*t)),← abs_mul,abs_of_pos (Real.exp_pos (-β*t))] at h3
  have hx : exp (-β*τ)*exp (-β*(t-τ)) = exp (-β*t) := by
    rw [← exp_add];congr 1;ring
  have h4 : exp (-β*t) ≤ exp (-β*(t-τ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (sub_le_self _ ht) (neg_nonpos.mpr hb.le))
  dsimp only [weighted,wx,wy]
  refine le_trans (le_trans ?_ h3) ?_
  · rw [mul_assoc s.strength _ (exp _ * _),← mul_assoc (exp _) (exp _),hx]
    unfold Model.secretion
    apply le_of_eq
    congr 1
    ring
  rw [abs_mul,abs_of_pos (Real.exp_pos _),mul_left_comm ε]
  exact mul_le_mul_of_nonneg_right h4 (mul_nonneg he.le (abs_nonneg _))

end Bio.glucose_insulin_sdm_global_stability.Scale
