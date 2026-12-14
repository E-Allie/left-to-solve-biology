import Extension.Cells13
import Extension.RhoTables

/-!
For the fit-13 family the frequency multipliers can depend on clearance
and the peak of the putative bounded complete solution. Each choice is
fixed for the whole time axis of that solution.
-/
open Set Real
namespace Bio.glucose_insulin_sdm_global_stability.Model
open Sector

lemma peak_slopes {m : Model} {r U n μ : ℝ} (hr : 0 < r) (hu : 0 < U)
    (hn : 0 < n) (hm : 0 ≤ μ) (h : n*(m.γ*m.level r U) ≤ 1)
    (hs : μ < n*m.recharge r U) :
    m.Slopes r (n*(r/m.c)) (μ*(r/m.c)) U := by
  have hc := m.hc
  have hp := div_pos hr hc
  intro z hz hU
  constructor
  · have h1 := (m.gain_vs_secretion hz).trans
      (mul_le_mul_of_nonneg_left (m.secretion_mono hU) (mul_pos m.hγ m.ha).le)
    apply (mul_le_mul_of_nonneg_left h1 (mul_pos hn hp).le).trans
    rw [show n*(r/m.c)*(m.γ*m.a*m.secretion U) = n*(m.γ*m.level r U)*r^2 by
      unfold level;field_simp]
    exact mul_le_of_le_one_left (sq_nonneg _) h
  have h2 : μ*(r*U) < n*m.b := by
    rw [recharge,← mul_div_assoc,lt_div_iff₀ (mul_pos hr hu)] at hs
    exact hs
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hr.le) hm
  linarith only [mul_lt_mul_of_pos_left (h3.trans_lt h2) hp]

lemma by_peak {m : Model} {r U τ n C μ : ℝ} {G I : ℝ → ℝ}
    (hr : 0 < r) (ht : 0 ≤ τ) (hT : r*τ ≤ 59/40)
    (hq : 1 ≤ m.c/r) (hb : 53/100 ≤ r/m.c) (he : m.Entire τ G I)
    (hu : IsLUB (range G) U) (hu' : 0 < U) (heq : (baseScale m).E.1 ≤ U)
    (p : RhoPass n C μ (53/100) (53/50) (77/100) (59/40))
    (h : n*(m.γ*m.level r U) ≤ 1) (hs : μ < n*m.recharge r U) :
    m.Eqm (G 0,I 0) := by
  have hc := m.hc
  have hp := div_pos hr hc
  have hx : r/m.c*(m.c/r) = 1 := by field_simp
  have hy : r/m.c ≤ 1 := (div_le_one hc).mpr ((one_le_div hr).mp hq)
  exact sector_constant hr ht (mul_pos p.hn hp) (mul_pos p.hc hp)
    (mul_nonneg p.hm hp.le) (p.nonneg hb hy (mul_nonneg hr.le ht) hT hx)
    (peak_slopes hr hu' p.hn p.hm h hs) he heq (fun t => hu.1 (mem_range_self t))

theorem chamber13 {m : Model} {r τ : ℝ} (hr : 0 < r) (ht : 0 ≤ τ)
    (hT : r*τ ≤ 59/40) (hq : 1 ≤ m.c/r) (hb : 53/100 ≤ r/m.c)
    (he : 977/10000 ≤ m.e/r) (hl : 203/100 ≤ m.γ) (hh : m.γ ≤ 377/100)
    (hs : m.supply r ≤ 693/10000) (ha : m.budget r ≤ 1128/100) :
    m.CompleteGAS τ := by
  apply m.complete_nonneg ht
  apply m.gas_of_trivial_orbits ht
  intro G I h
  obtain ⟨U,hu,hu',heq⟩ := peak h
  have hg : 1 ≤ m.γ := le_trans (by norm_num) hl
  let o := orbit hr ht hq hg h hu
  have hf : o.Family := by
    refine ⟨hT,he,hl,hh,U/m.α,div_pos hu' m.hα,?_,?_⟩
    · change m.recharge r U*(U/m.α) ≤ _
      have hα := m.hα
      rw [show m.recharge r U*(U/m.α) = m.supply r by unfold recharge supply;field_simp]
      exact hs
    change m.level r U ≤ 1128/100*Sector.hill m.γ (U/m.α)
    rw [m.level_value _ hu']
    have hz := Real.rpow_pos_of_pos (div_pos hu' m.hα) m.γ
    exact mul_le_mul_of_nonneg_right ha (by unfold Sector.hill;positivity)
  rcases le_total (m.γ*m.level r U) (7/10) with h0|h1
  · apply by_peak hr ht hT hq hb h hu hu' heq low13
    · linarith only [h0]
    exact mul_pos (by norm_num) o.hm
  have h2 : 18/100 ≤ m.level r U := by
    linarith only [h1,mul_le_mul_of_nonneg_right hh (m.level_pos hr hu').le]
  have h3 : 16/100 < m.recharge r U :=
    o.small_supply hT he (hh.trans (by norm_num)) h2
  have h4 : m.γ*m.level r U ≤ 96/100 := hf.bound
  apply by_peak hr ht hT hq hb h hu hu' heq high13
  · linarith only [h4]
  linarith only [h3]

end Bio.glucose_insulin_sdm_global_stability.Model
