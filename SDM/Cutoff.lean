import SDM.Window

/-! Fixed smooth transitions at the ends of an expanding interval. -/
open Set Filter Topology
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

lemma smooth_D {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (by simpa using h)

lemma diff_smooth {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  h.differentiable (by simp)

lemma smooth_takeD {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (k : Fin 3) : ContDiff ℝ ∞ (takeD k f) := by
  fin_cases k
  · exact h
  · exact smooth_D h
  · exact smooth_D (smooth_D h)

lemma takeD_local {f g : ℝ → ℝ} {t : ℝ} (he : f =ᶠ[𝓝 t] g) (k : Fin 3) :
    takeD k f t = takeD k g t := by
  fin_cases k
  · exact he.eq_of_nhds
  · exact he.deriv_eq
  · exact he.deriv.deriv_eq

lemma takeD_zero (k : Fin 3) (t : ℝ) : takeD k (fun _ => 0) t = 0 := by
  fin_cases k
  · rfl
  · exact deriv_const _ _
  · change deriv (deriv (fun _ : ℝ => (0:ℝ))) t = 0
    simp

lemma translated_D {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (a : ℝ) :
    deriv (fun x => f (x+a)) = fun x => deriv f (x+a) := by
  funext x
  have H := ((diff_smooth h (x+a)).hasDerivAt.comp x ((hasDerivAt_id' x).add_const a)).deriv
  simpa only [Function.comp_def,mul_one] using H

lemma translated_takeD {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (a x : ℝ) (k : Fin 3) :
    takeD k (fun y => f (y+a)) x = takeD k f (x+a) := by
  fin_cases k
  · rfl
  · exact congrFun (translated_D h a) x
  · change deriv (deriv (fun y => f (y+a))) x = deriv (deriv f) (x+a)
    rw [translated_D h,translated_D (smooth_D h)]

lemma sub_takeD {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (k : Fin 3) (t : ℝ) : takeD k (fun s => f s - g s) t = takeD k f t - takeD k g t := by
  have hd : deriv (fun s => f s - g s) = fun s => deriv f s - deriv g s :=
    funext fun s => deriv_fun_sub (diff_smooth hf s) (diff_smooth hg s)
  fin_cases k
  · rfl
  · exact congrFun hd t
  · change deriv (deriv (fun s => f s - g s)) t = deriv (deriv f) t - deriv (deriv g) t
    rw [hd, deriv_fun_sub (diff_smooth (smooth_D hf) t) (diff_smooth (smooth_D hg) t)]

lemma product_takeD {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {B b t : ℝ} (h₁ : ∀ k : Fin 3, |takeD k f t| ≤ B)
    (h₂ : ∀ k : Fin 3, |takeD k g t| ≤ b) (k : Fin 3) :
    |takeD k (fun s => f s * g s) t| ≤ 4 * B * b := by
  have hb := (abs_nonneg _).trans (h₂ 0)
  have hB := (abs_nonneg _).trans (h₁ 0)
  have hmul (i j : Fin 3) : |takeD i f t * takeD j g t| ≤ B*b := by
    rw [abs_mul]
    exact mul_le_mul (h₁ i) (h₂ j) (abs_nonneg _) hB
  have hd : deriv (fun s => f s * g s) = fun s => deriv f s * g s + f s * deriv g s :=
    funext fun s => deriv_fun_mul (diff_smooth hf s) (diff_smooth hg s)
  have hn := mul_nonneg hB hb
  fin_cases k
  · exact (hmul 0 0).trans (by linarith)
  · change |deriv (fun s => f s * g s) t| ≤ _
    rw [hd]
    apply le_trans (abs_add_le _ _)
    have h := add_le_add (hmul 1 0) (hmul 0 1)
    exact h.trans (by linarith)
  · change |deriv (deriv (fun s => f s * g s)) t| ≤ _
    have hf' := diff_smooth hf t
    have hg' := diff_smooth hg t
    have hf'' := diff_smooth (smooth_D hf) t
    have hg'' := diff_smooth (smooth_D hg) t
    have ha : DifferentiableAt ℝ (fun s => deriv f s * g s) t := hf''.mul hg'
    have hb' : DifferentiableAt ℝ (fun s => f s * deriv g s) t := hf'.mul hg''
    rw [hd,deriv_fun_add ha hb',
      deriv_fun_mul hf'' hg',deriv_fun_mul hf' hg'']
    have h := add_le_add (add_le_add (hmul 2 0) (hmul 1 1)) (add_le_add (hmul 1 1) (hmul 0 2))
    exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
      (h.trans (by linarith)))

noncomputable def mask (R x : ℝ) :=
  Real.smoothTransition (x+(R+2))-Real.smoothTransition (x+(-R-1))

lemma mask_smooth (R : ℝ) : ContDiff ℝ ∞ (mask R) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))

lemma mask_bounds : ∃ B > 0, ∀ R x : ℝ, ∀ k : Fin 3, |takeD k (mask R) x| ≤ B := by
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h1 : Continuous (fun z : Fin 3 × ℝ => takeD z.1 Real.smoothTransition z.2) := by
    rw [continuous_prod_of_discrete_left]
    exact fun k => (smooth_takeD hc k).continuous
  have hs : IsCompact ((univ : Set (Fin 3)) ×ˢ Icc (0:ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn h1.continuousOn
  let L := max 1 C
  have hL : 1 ≤ L := le_max_left _ _
  have h (x : ℝ) (k : Fin 3) : |takeD k Real.smoothTransition x| ≤ L := by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · have hb := hC (k,x) ⟨mem_univ _,hx⟩
      rw [Real.norm_eq_abs] at hb
      exact hb.trans (le_max_right _ _)
    have he : ∃ z : ℝ, |z| ≤ 1 ∧ Real.smoothTransition =ᶠ[𝓝 x] (fun _ => z) := by
      rcases lt_or_ge x 0 with ht|ht
      · refine ⟨0,by norm_num,?_⟩
        filter_upwards [Iio_mem_nhds ht] with s hs'
        exact Real.smoothTransition.zero_of_nonpos (mem_Iio.mp hs').le
      have hgt : 1 < x := lt_of_not_ge fun h' => hx ⟨ht,h'⟩
      refine ⟨1,by norm_num,?_⟩
      filter_upwards [Ioi_mem_nhds hgt] with s hs'
      exact Real.smoothTransition.one_of_one_le (mem_Ioi.mp hs').le
    obtain ⟨z,hz,heq⟩ := he
    rw [takeD_local heq]
    apply le_trans _ hL
    fin_cases k
    · exact hz
    · change |deriv (fun _ : ℝ => z) x| ≤ 1
      simp
    · change |deriv (deriv (fun _ : ℝ => z)) x| ≤ 1
      simp
  refine ⟨L+L,by linarith,?_⟩
  intro R x k
  have hshift (a : ℝ) : ContDiff ℝ ∞ (fun t => Real.smoothTransition (t+a)) :=
    hc.comp (contDiff_id.add contDiff_const)
  unfold mask
  rw [sub_takeD (hshift _) (hshift _),translated_takeD hc,translated_takeD hc]
  exact (abs_sub _ _).trans (add_le_add (h _ _) (h _ _))

lemma mask_inside {R t : ℝ} (h : |t| ≤ R) : mask R =ᶠ[𝓝 t] (fun _ => 1) := by
  have ht := abs_le.mp h
  filter_upwards [Ioo_mem_nhds (show -R-1<t by linarith) (show t<R+1 by linarith)] with x hx
  rw [mask,Real.smoothTransition.one_of_one_le (by linarith [hx.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hx.2]),sub_zero]

lemma mask_outside {R t : ℝ} (hr : 0 ≤ R) (h : R+3 ≤ |t|) :
    mask R =ᶠ[𝓝 t] (fun _ => 0) := by
  rcases le_total t 0 with ht|ht
  · rw [abs_of_nonpos ht] at h
    filter_upwards [Iio_mem_nhds (show t < -R-2 by linarith)] with x hx
    have hx' := mem_Iio.mp hx
    rw [mask,Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith),sub_self]
  rw [abs_of_nonneg ht] at h
  filter_upwards [Ioi_mem_nhds (show R+2 < t by linarith)] with x hx
  have hx' := mem_Ioi.mp hx
  rw [mask,Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),sub_self]

lemma mask_test {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) {R : ℝ} (hR : 0 ≤ R) :
    Test (fun t => mask R t * f t) := by
  refine ⟨(mask_smooth R).mul h,
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R+3)) (b := R+3)) ?_⟩
  intro x hx
  apply abs_le.mp
  by_contra! h'
  have heq := (mask_outside hR h'.le).eq_of_nhds
  exact hx (by change mask R x * f x = 0; rw [heq,zero_mul])

end Bio.glucose_insulin_sdm_global_stability.Spectral
