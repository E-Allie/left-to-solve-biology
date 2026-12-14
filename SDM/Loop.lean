import SDM.Tracked

/-!
A delayed scalar feedback loop in log coordinates. The shifted insulin
signal j puts the only translation in the first equation.
-/
open Set Filter Topology
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

structure Loop where
  w : ℝ
  W : ℝ
  K : ℝ
  θ : ℝ
  b₂ : ℝ
  f : ℝ → ℝ
  h : ℝ → ℝ
  hw : 0 < w
  hW : 0 < W
  hK : 0 < K
  hθ : 0 ≤ θ
  cf : ContDiff ℝ ∞ f
  ch : ContDiff ℝ ∞ h
  f0 : f 0 = 0
  h0 : h 0 = 0

structure Curve (p : Loop) where
  x : ℝ → ℝ
  j : ℝ → ℝ
  sx : ContDiff ℝ ∞ x
  sj : ContDiff ℝ ∞ j
  bounded : ∃ B > 0, ∀ t, |x t| ≤ B ∧ |j t| ≤ B
  eqx : ∀ t, p.w * deriv x t = -p.f (x t) - p.K * j (t-p.θ)
  eqj : ∀ t, p.W * deriv j t = p.h (x t) - j t

namespace Curve

noncomputable def v {p : Loop} (u : Curve p) := deriv u.x
noncomputable def res {p : Loop} (u : Curve p) (t : ℝ) := deriv u.v t + u.x t

lemma dX {p : Loop} (u : Curve p) :
    deriv u.x = fun t => ((-1)*p.f (u.x t) - p.K * u.j (t-p.θ))/p.w := by
  funext t
  rw [eq_div_iff p.hw.ne',mul_comm,u.eqx,neg_one_mul]

lemma dJ {p : Loop} (u : Curve p) :
    deriv u.j = fun t => (1*p.h (u.x t) - 1*u.j t)/p.W := by
  funext t
  rw [eq_div_iff p.hW.ne',mul_comm,u.eqj,one_mul,one_mul]

lemma track_zero {p : Loop} (u : Curve p) : Tracked 0 u.x ∧ Tracked 0 u.j := by
  obtain ⟨B,hB,hb⟩ := u.bounded
  have hx (t : ℝ) : u.x t ∈ Icc (-B) B := abs_le.mp (hb t).1
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    p.cf.continuous.continuousOn
  obtain ⟨D,hd⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
    p.ch.continuous.continuousOn
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc _ (hx 0))
  have hD : 0 ≤ D := (norm_nonneg _).trans (hd _ (hx 0))
  have hw := p.hw
  have hW := p.hW
  have hK := p.hK
  have h₁ (t : ℝ) : |deriv u.x t| ≤ (C + p.K * B)/p.w := by
    simp only [u.dX,neg_one_mul,abs_div,abs_of_pos hw]
    apply div_le_div_of_nonneg_right _ hw.le
    apply (abs_sub _ _).trans
    rw [abs_neg,abs_mul,abs_of_pos hK]
    exact add_le_add (by simpa only [Real.norm_eq_abs] using hc _ (hx t))
      (mul_le_mul_of_nonneg_left (hb _).2 hK.le)
  have h₂ (t : ℝ) : |deriv u.j t| ≤ (D+B)/p.W := by
    simp only [u.dJ,one_mul,abs_div,abs_of_pos hW]
    apply div_le_div_of_nonneg_right _ hW.le
    exact (abs_sub _ _).trans (add_le_add
      (by simpa only [Real.norm_eq_abs] using hd _ (hx t)) (hb t).2)
  exact ⟨⟨u.sx, uc_of_deriv (diff_smooth u.sx) (by positivity) h₁,
      B,hB,fun t => by rw [Real.norm_eq_abs]; exact (hb t).1⟩,
    ⟨u.sj,uc_of_deriv (diff_smooth u.sj) (by positivity) h₂,
      B,hB,fun t => by rw [Real.norm_eq_abs]; exact (hb t).2⟩⟩

lemma tracking {p : Loop} (u : Curve p) (n : ℕ) : Tracked n u.x ∧ Tracked n u.j := by
  induction n with
  | zero => exact u.track_zero
  | succ n ih =>
    simp only [Tracked,u.dX,u.dJ]
    exact ⟨⟨ih.1,(ih.1.compose p.cf).affine (ih.2.shift p.θ) _ _ _⟩,
      ⟨ih.2,(ih.1.compose p.ch).affine ih.2 _ _ _⟩⟩

lemma velocity {p : Loop} (u : Curve p) (n : ℕ) : Tracked n u.v :=
  (u.tracking (n+1)).1.step.2

noncomputable def signals {p : Loop} (u : Curve p) : Fin 6 → ℝ → ℝ :=
  ![u.x, fun t => u.x t ^ 2, fun t => u.v t ^ 2, fun t => u.x t ^ 3,
    fun t => u.v t ^ 3, u.j]

lemma signals_tracked {p : Loop} (u : Curve p) (i : Fin 6) :
    Tracked 2 (u.signals i) := by
  have hx := (u.tracking 2).1
  have hv := u.velocity 2
  fin_cases i
  · exact hx
  · exact hx.compose (contDiff_id.pow 2)
  · exact hv.compose (contDiff_id.pow 2)
  · exact hx.compose (contDiff_id.pow 3)
  · exact hv.compose (contDiff_id.pow 3)
  · exact (u.tracking 2).2

lemma signal_decay {p : Loop} (u : Curve p) (hx : Tendsto u.x tails (𝓝 0))
    (i : Fin 6) : Tendsto (u.signals i) tails (𝓝 0) := by
  have hv : Tendsto u.v tails (𝓝 0) := decay_deriv (diff_smooth u.sx)
    (u.velocity 0).base.2.uc hx
  have hj : Tendsto u.j tails (𝓝 0) := by
    have he : u.j = fun t => (-p.f (u.x (t+p.θ)) - p.w * u.v (t+p.θ))/p.K := by
      funext t
      have h := u.eqx (t+p.θ)
      rw [add_sub_cancel_right] at h
      rw [eq_div_iff p.hK.ne',v]
      linarith
    rw [he]
    have h0 := ((p.cf.continuous.tendsto 0).comp (hx.comp (tails_shift p.θ))).neg
    simpa only [Function.comp_def,p.f0,neg_zero,mul_zero,sub_zero,zero_div] using
      (h0.sub ((hv.comp (tails_shift p.θ)).const_mul p.w)).div_const p.K
  fin_cases i
  · exact hx
  · change Tendsto (fun t => u.x t ^ 2) tails _
    simpa only [zero_pow (show 2 ≠ (0:ℕ) by decide)] using hx.pow 2
  · change Tendsto (fun t => u.v t ^ 2) tails _
    simpa only [zero_pow (show 2 ≠ (0:ℕ) by decide)] using hv.pow 2
  · change Tendsto (fun t => u.x t ^ 3) tails _
    simpa only [zero_pow (show 3 ≠ (0:ℕ) by decide)] using hx.pow 3
  · change Tendsto (fun t => u.v t ^ 3) tails _
    simpa only [zero_pow (show 3 ≠ (0:ℕ) by decide)] using hv.pow 3
  · exact hj

noncomputable def state {p : Loop} (u : Curve p) (t : ℝ) := (u.x t,u.v t,u.res t)

lemma state_regular {p : Loop} (u : Curve p) : Reg u.state :=
  let hx := (u.tracking 0).1.base.2
  let hv := u.velocity 1
  hx.pair (hv.base.2.pair (hv.step.2.base.2.add hx))

/-- The only conditions left here are a closed region containing the orbit,
a pointwise sign on that region and positivity of the symbol. -/
theorem trivial {p : Loop} (u : Curve p) {κ : Type} [Fintype κ] {A : κ → Row (Fin 6)}
    {Q : κ → κ → ℝ} (hs : NonnegativeSymbol p.θ A Q)
    {F : ℝ × ℝ × ℝ → ℝ} (hc : Continuous F)
    (he : ∀ t, density p.θ A Q u.signals t = F (u.state t))
    {S : Set (ℝ × ℝ × ℝ)} (hS : IsClosed S) (hm : ∀ t, u.state t ∈ S)
    (h₁ : ∀ z ∈ S, F z ≤ 0) (h₂ : ∀ z ∈ S, F z = 0 → z.1 = 0) :
    ∀ t, u.x t = 0 := by
  have heq : density p.θ A Q u.signals = fun t => F (u.state t) := funext he
  have huc : UniformContinuous (density p.θ A Q u.signals) := heq.symm ▸
    (u.state_regular.compose hc).uc
  have hdec (h : Decays (fun t => -density p.θ A Q u.signals t)) :
      Tendsto u.x tails (𝓝 0) := by
    obtain ⟨C,_,hC⟩ := u.state_regular.bd
    have hlim := (decays_iff.mp h).neg
    simp only [heq,neg_neg,neg_zero] at hlim
    have hset : ∀ t, u.state t ∈ Metric.closedBall 0 C ∩ S :=
      fun t => ⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact hC t, hm t⟩
    exact vanishes_on_compact ((isCompact_closedBall _ _).inter_right hS) hc continuous_fst
      (fun x h' => h₂ x h'.2) hset hlim
  have hzero := separation p.hθ hs (fun i => (u.signals_tracked i).base.1)
    (tracked_bound u.signals_tracked) huc (fun t => (he t).trans_le (h₁ _ (hm t)))
    (fun h => tracked_decay u.signals_tracked (u.signal_decay (hdec h)))
  exact fun t => h₂ _ (hm t) ((he t).symm.trans (hzero t))

end Curve
end Bio.glucose_insulin_sdm_global_stability.Spectral
