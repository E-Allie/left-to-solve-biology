import Extension.SectorMotion

/-! Exclude every nonconstant bounded entire trajectory on a closed
glucose range satisfying the slope and sector inequalities. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Sector
open Spectral

theorem Motion.trivial {F P : ℝ → ℝ} {r q τ n C μ : ℝ} {S : Set ℝ}
    (h : Motion F P r q τ) (hd : 0 < coeff C μ)
    (hs : ∀ σ, 0 ≤ Sector.form n C μ q (r*τ) σ)
    (hc : IsClosed S) (hx : ∀ t, h.x t ∈ S) (hk : SectorBound n μ F P S) :
    ∀ t, h.x t = 0 := by
  have hp : Continuous (pot r C μ F P) :=
    (h.cf.neg.add (continuous_const.mul h.cp.continuous)).div_const _
  have hl : Continuous (loss r n C μ F P) := by
    have hg := h.cf
    have hq' := h.cp.continuous
    have hder : Continuous (deriv P) := h.cp.continuous_deriv le_rfl
    unfold loss
    fun_prop
  have hst : Reg h.state := h.hx.base.2.pair h.hx.step.2.base.2
  have hnn (t : ℝ) : 0 ≤ loss r n C μ F P (h.state t) :=
    (strict_loss hd hk _ (hx t)).1
  have hc' : UniformContinuous (fun t => -loss r n C μ F P (h.state t)) :=
    (hst.compose hl).uc.neg
  have hdec (h₀ : Decays (fun t => - -loss r n C μ F P (h.state t))) :
      Tendsto h.x tails (𝓝 0) := by
    rw [decays_iff] at h₀
    simp only [neg_neg] at h₀
    obtain ⟨B,_,hb⟩ := hst.bd
    have hmem (t : ℝ) : h.state t ∈ Metric.closedBall 0 B ∩ Prod.fst ⁻¹' S :=
      ⟨by rw [Metric.mem_closedBall,dist_zero_right];exact hb t,hx t⟩
    exact vanishes_on_compact
      ((isCompact_closedBall _ _).inter_right (hc.preimage continuous_fst)) hl continuous_fst
      (fun z hz => (strict_loss hd hk z hz.2).2) hmem h₀
  have he := separation_with_primitive h.ht (spectral h.hr hs) hp 0
    (fun i => (h.tracked i).base.1) (tracked_bound h.tracked) (h.identity n C μ)
    hc' (fun t => neg_nonpos.mpr (hnn t))
    (fun hloss => tracked_decay h.tracked (h.decay (hdec hloss)))
  intro t
  exact (strict_loss hd hk (h.state t) (hx t)).2 (neg_eq_zero.mp (he t))

end Bio.glucose_insulin_sdm_global_stability.Sector
