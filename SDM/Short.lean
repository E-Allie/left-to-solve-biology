import SDM.Lift

/-! The short delay case uses just three rows. -/
open Set Filter Topology
open scoped ContDiff ComplexConjugate
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

noncomputable def Loop.shortRows (p : Loop) : Fin 3 → Row (Fin 6) :=
  ![[(1,false,0,0)],
    [(-1,false,0,0),(-p.w,false,0,1),(-p.K,true,5,0)],
    [(-1,false,0,0),(1,false,5,0),(p.W,false,5,1)]]

noncomputable def Loop.shortQ (p : Loop) : Fin 3 → Fin 3 → ℝ :=
  ![![-(1/5)^2,0,0], ![0,2,0], ![0,0,2*p.K^2]]

noncomputable def Loop.filterGain (p : Loop) (σ : ℝ) : ℂ :=
  p.K * Complex.exp (-Complex.I * σ * p.θ) / (1 + p.W * (Complex.I * σ))

noncomputable def Loop.char (p : Loop) (σ : ℝ) : ℂ :=
  1 + p.w * (Complex.I * σ) + p.filterGain σ

lemma Loop.denom_bound (p : Loop) (σ : ℝ) :
    1 ≤ ‖(1 : ℂ) + p.W * (Complex.I * σ)‖ := by
  simpa using Complex.re_le_norm ((1:ℂ)+p.W*(Complex.I*σ))

lemma Loop.filter_bound (p : Loop) (σ : ℝ) : ‖p.filterGain σ‖ ≤ p.K := by
  rw [filterGain,norm_div,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos p.hK]
  have e : (-Complex.I * (σ:ℂ) * p.θ).re = 0 := by simp
  rw [e,Real.exp_zero,mul_one]
  exact div_le_self p.hK.le (p.denom_bound σ)

lemma Loop.short_complex (p : Loop) (z : Fin 3 → ℂ) :
    complexForm p.shortQ z =
      -(1/5:ℝ)^2 * ‖z 0‖^2 + 2*‖z 1‖^2 + 2*p.K^2*‖z 2‖^2 := by
  simp [complexForm,shortQ,Fin.sum_univ_three,Complex.sq_norm,Complex.normSq_apply]

lemma Loop.short_spectral (p : Loop) (h : ∀ σ, (1/5:ℝ) ≤ ‖p.char σ‖) :
    NonnegativeSymbol p.θ p.shortRows p.shortQ := by
  intro σ z
  let b := -(1+p.w*(Complex.I*σ))*z 0 - p.K*Complex.exp (-Complex.I*σ*p.θ)*z 5
  let c := -z 0 + (1+p.W*(Complex.I*σ))*z 5
  have hb : symbol (p.shortRows 1) (wave p.θ σ z) = b := by
    norm_num [shortRows,symbol,wave,b]; ring
  have hc : symbol (p.shortRows 2) (wave p.θ σ z) = c := by
    rw [show p.shortRows 2 = [(-1,false,0,0),(1,false,5,0),(p.W,false,5,1)] by rfl]
    norm_num [symbol,wave,c]; ring
  have ha : symbol (p.shortRows 0) (wave p.θ σ z) = z 0 := by
    norm_num [shortRows,symbol,wave]
  have hd : (1:ℂ)+p.W*(Complex.I*σ) ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le one_pos (p.denom_bound σ))
  have he : p.char σ * z 0 = -(b + p.filterGain σ * c) := by
    have elim : p.filterGain σ * (1 + p.W * (Complex.I * σ)) =
        p.K * Complex.exp (-Complex.I * σ * p.θ) := div_mul_cancel₀ _ hd
    dsimp only [char,b,c]
    linear_combination z 5 * elim
  have hle : (1/5:ℝ)*‖z 0‖ ≤ ‖b‖+p.K*‖c‖ := calc
    _ ≤ ‖p.char σ‖ * ‖z 0‖ := mul_le_mul_of_nonneg_right (h σ) (norm_nonneg _)
    _ = ‖b + p.filterGain σ * c‖ := by rw [← norm_mul,he,norm_neg]
    _ ≤ ‖b‖+‖p.filterGain σ * c‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_mul]; gcongr; exact p.filter_bound σ
  rw [short_complex]
  simp only [ha,hb,hc]
  linarith only [pow_le_pow_left₀ (by positivity) hle 2, sq_nonneg (‖b‖-p.K*‖c‖)]

noncomputable def Loop.shortLoss (p : Loop) (x : ℝ) :=
  -(1/5:ℝ)^2 * x^2 + 2*(p.f x-x)^2 + 2*p.K^2*(p.h x-x)^2

lemma Curve.short_density {p : Loop} (u : Curve p) (t : ℝ) :
    density p.θ p.shortRows p.shortQ u.signals t = p.shortLoss (u.x t) := by
  have h0 : u.signals 0 = u.x := rfl
  have h5 : u.signals 5 = u.j := rfl
  have he := u.eqx t
  have he' := u.eqj t
  have h₁ : observe (p.shortRows 1) (sample p.θ u.signals t) = p.f (u.x t) - u.x t := by
    norm_num [Loop.shortRows,observe,sample,takeD,h0,h5,Function.iterate_succ_apply']
    linarith
  have h₂ : observe (p.shortRows 2) (sample p.θ u.signals t) = p.h (u.x t) - u.x t := by
    rw [show p.shortRows 2 = [(-1,false,0,0),(1,false,5,0),(p.W,false,5,1)] by rfl]
    norm_num [observe,sample,takeD,h0,h5,Function.iterate_succ_apply']
    linarith
  have h₃ : observe (p.shortRows 0) (sample p.θ u.signals t) = u.x t := by
    norm_num [Loop.shortRows,observe,sample,takeD,h0]
  simp only [density,realForm,Fin.sum_univ_three,h₁,h₂,h₃]
  simp [Loop.shortQ,Loop.shortLoss]
  ring

theorem Curve.trivial_of_short {p : Loop} (u : Curve p) {r : ℝ}
    (hs : ∀ σ, (1/5:ℝ) ≤ ‖p.char σ‖)
    (hm : ∀ t, |u.x t| ≤ r)
    (hl : ∀ x, |x| ≤ r → x ≠ 0 →
      2*((p.f x-x)^2 + p.K^2*(p.h x-x)^2) < (1/5:ℝ)^2*x^2) :
    ∀ t, u.x t = 0 := by
  have hc : Continuous p.shortLoss := by
    have hf := p.cf.continuous
    have hh := p.ch.continuous
    unfold Loop.shortLoss
    fun_prop
  let S := {z : ℝ × ℝ × ℝ | |z.1| ≤ r}
  have hS : IsClosed S := isClosed_le continuous_fst.abs continuous_const
  apply u.trivial (p.short_spectral hs) (hc.comp continuous_fst) u.short_density hS (fun t => hm t)
  · intro z hz
    change p.shortLoss z.1 ≤ 0
    by_cases h : z.1 = 0
    · simp [Loop.shortLoss,h,p.f0,p.h0]
    unfold Loop.shortLoss
    linarith only [hl _ hz h]
  intro z hz h
  change p.shortLoss z.1 = 0 at h
  unfold Loop.shortLoss at h
  by_contra hne
  linarith only [h,hl _ hz hne]

end Bio.glucose_insulin_sdm_global_stability.Spectral
