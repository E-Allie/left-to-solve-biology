import Extension.Weighted

/-!
A gap on the weighted vertical line excludes nonzero bounded entire
solutions of the weighted linear system. Use exactly the cutoff theorem
used for the nonlinear stability proof.
-/
open Set Filter Topology
open scoped ComplexConjugate ContDiff
namespace Bio.glucose_insulin_sdm_global_stability.Weighted
open Spectral

noncomputable def rows (d : Weighted) : Fin 2 → Row (Fin 1) :=
  ![[(1,false,0,0)],[(1,false,0,2),(d.p+d.q,false,0,1),
    (d.p*d.q,false,0,0),(d.k,true,0,0)]]

noncomputable def mat (ε : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![-ε^2,0],![0,1]]

lemma matrix_eq (ε : ℝ) (z : Fin 2 → ℂ) :
    complexForm (mat ε) z = -ε^2*‖z 0‖^2 + ‖z 1‖^2 := by
  simp [complexForm,mat,Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply]

lemma frequency {d : Weighted} {ε : ℝ} (he : 0 < ε) (h : ∀ b, ε ≤ ‖d.symbolAt b‖) :
    NonnegativeSymbol d.τ d.rows (mat ε) := by
  intro σ z
  have h1 : symbol (d.rows 0) (wave d.τ σ z) = z 0 := by
    norm_num [rows,symbol,wave]
  have h2 : symbol (d.rows 1) (wave d.τ σ z) = d.symbolAt σ * z 0 := by
    norm_num [rows,symbol,wave,symbolAt]
    ring
  rw [matrix_eq]
  simp only [h1,h2,norm_mul,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he.le (h σ) 2)
    (sq_nonneg ‖z 0‖)]

lemma physical {d : Weighted} {X Y : ℝ → ℝ} (h : d.Entire X Y) (ε t : ℝ) :
    density d.τ d.rows (mat ε) (fun _ => X) t = -ε^2*(X t)^2 := by
  have h₀ : observe (d.rows 0) (sample d.τ (fun _ => X) t) = X t := by
    norm_num [rows,observe,sample,takeD]
  have h₁ : observe (d.rows 1) (sample d.τ (fun _ => X) t) = 0 := by
    norm_num [rows,observe,sample,takeD,Function.iterate_succ_apply']
    linarith only [h.order_two t]
  simp only [density,realForm,Fin.sum_univ_two,h₀,h₁]
  simp [mat,sq]

theorem rigid {d : Weighted} {X Y : ℝ → ℝ} (h : d.Entire X Y) (hg : d.Gap) :
    ∀ t : ℝ, X t = 0 ∧ Y t = 0 := by
  obtain ⟨ε,he,hε⟩ := hg
  let f := fun _ : Fin 1 => X
  have ht (i : Fin 1) : Tracked 2 (f i) := (h.tracked 2).1
  let F := fun x : ℝ => -ε^2*x^2
  have hf : Continuous F := by unfold F;fun_prop
  have heq : density d.τ d.rows (mat ε) f = F ∘ X := funext (physical h ε)
  have hu : UniformContinuous (density d.τ d.rows (mat ε) f) :=
    heq.symm ▸ (((h.tracked 0).1.base.2).compose hf).uc
  have hn (t : ℝ) : density d.τ d.rows (mat ε) f t ≤ 0 := by
    rw [physical h]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)
  have h0 (x : ℝ) : F x = 0 → x = 0 := by
    simp [F,he.ne']
  have hdec (hd : Decays (fun t => -density d.τ d.rows (mat ε) f t)) :
      ∀ i, Tendsto (f i) tails (𝓝 0) := by
    have h₀ := ((decays_iff.mp hd).neg)
    simp only [heq,neg_neg,neg_zero,Function.comp_def] at h₀
    intro i
    exact vanishes_on_compact (isCompact_Icc (a := (-1:ℝ)) (b := 1)) hf continuous_id
      (fun x _ => h0 x) (fun t => abs_le.mp (h.x t)) h₀
  have hh := separation d.ht (frequency he hε) (fun i => (ht i).base.1)
    (tracked_bound ht) hu hn (fun k => tracked_decay ht (hdec k))
  have hx (t : ℝ) := h0 (X t) ((congrFun heq t).symm.trans (hh t))
  have hj : X = fun _ => 0 := funext hx
  intro t
  have hz := h.dx t
  rw [hx,hj] at hz
  have hyy := hz.unique (hasDerivAt_const t (0:ℝ))
  exact ⟨hx t,by simpa using hyy⟩

end Bio.glucose_insulin_sdm_global_stability.Weighted
