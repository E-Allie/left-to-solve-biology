import Extension.Chamber13
import Extension.Limits

/-!
Perturb each of the seven positive coefficients independently by any
factor from 0.7 to 1.3, then choose any delay from zero to 1.3 times the
published value. Every resulting fixed model has a unique global positive
solution for each admissible history, with global asymptotic stability.
-/
namespace Bio.glucose_insulin_sdm_global_stability

theorem box13_30 : StableBox subject13 18 (3/10) := by
  intro m h τ ht hu
  apply Model.chamber13 (m := m) (r := 63/1000) (by norm_num) ht
  · linarith only [hu]
  · rw [le_div_iff₀ (by norm_num)]
    exact le_trans (by norm_num [subject13]) h.c.1
  · rw [le_div_iff₀ m.hc]
    exact (mul_le_mul_of_nonneg_left h.c.2 (by norm_num : (0:ℝ) ≤ 53/100)).trans
      (by norm_num [subject13])
  · rw [le_div_iff₀ (by norm_num)]
    exact le_trans (by norm_num [subject13]) h.e₀.1
  · exact le_trans (by norm_num [subject13]) h.γ.1
  · exact h.γ.2.trans (by norm_num [subject13])
  · have hα := m.hα
    rw [Model.supply,div_le_iff₀ (by positivity)]
    have hb := h.b.2
    have hh := h.α.1
    norm_num [subject13] at hb hh
    linarith only [hb,hh]
  have hc := m.hc
  rw [Model.budget,div_le_iff₀ (by positivity)]
  have hp := h.prod
  have hl := h.c.1
  norm_num [subject13] at hp hl
  linarith only [hp,hl]

theorem robust_five_30 :
    StableBox subject7 (101688/10000) (3/10) ∧
    StableBox subject27 (85/4) (3/10) ∧
    StableBox subject6 (33/4) (3/10) ∧
    StableBox subject8 (624999/100000) (3/10) ∧
    StableBox subject13 18 (3/10) :=
  ⟨box7_30,box27_30,box6_30,box8_30,box13_30⟩

/-- Simultaneous robustness at 30 percent. The guarantee for all five
examples cannot hold at 41.7 percent, by the explicit fit-7 witness. -/
def AllFiveBox (e : ℝ) : Prop :=
  StableBox subject7 (101688/10000) e ∧
  StableBox subject27 (85/4) e ∧
  StableBox subject6 (33/4) e ∧
  StableBox subject8 (624999/100000) e ∧
  StableBox subject13 18 e

theorem robustness_limits :
    (∀ e, 0 ≤ e → e ≤ 3/10 → AllFiveBox e) ∧
    (∀ e, 417/1000 ≤ e → ¬AllFiveBox e) := by
  refine ⟨fun _ _ h => ?_,fun _ h he => ?_⟩
  · exact ⟨box7_30.mono (by norm_num) h,box27_30.mono (by norm_num) h,
      box6_30.mono (by norm_num) h,box8_30.mono (by norm_num) h,box13_30.mono (by norm_num) h⟩
  apply Examples.failure7
  rw [show (12711/1250:ℝ) = 101688/10000 by norm_num]
  exact he.1.mono (by norm_num) h

end Bio.glucose_insulin_sdm_global_stability
