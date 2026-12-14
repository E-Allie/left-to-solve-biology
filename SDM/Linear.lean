import Statements.«glucose-insulin-sdm-global-stability»

/-!
Integration factors and the method of steps. The initial function can be
nondifferentiable, including at the join. All derivatives used below are
interior derivatives.
-/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Steps

noncomputable def prim (q : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, q s

lemma prim_deriv {q : ℝ → ℝ} (hq : Continuous q) (t : ℝ) :
    HasDerivAt (prim q) (q t) t :=
  intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 t)
    (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt

lemma prim_cont {q : ℝ → ℝ} (hq : Continuous q) : Continuous (prim q) :=
  continuous_iff_continuousAt.mpr fun t => (prim_deriv hq t).continuousAt

/-- Extend a history z by solving y' = p - q y on the right. -/
noncomputable def extend (z p q : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then z t else
    Real.exp (-prim q t) * (z 0 + prim (fun s => Real.exp (prim q s) * p s) t)

lemma extend_left {z p q : ℝ → ℝ} {t : ℝ} (ht : t ≤ 0) : extend z p q t = z t :=
  if_pos ht

lemma extend_cont {z p q : ℝ → ℝ} (hz : Continuous z) (hp : Continuous p) (hq : Continuous q) :
    Continuous (extend z p q) := by
  have hi := prim_cont ((Real.continuous_exp.comp (prim_cont hq)).mul hp)
  exact hz.if_le ((Real.continuous_exp.comp (prim_cont hq).neg).mul (continuous_const.add hi))
    continuous_id continuous_const (by intro x hx; change x = 0 at hx; simp [hx, prim])

lemma extend_deriv {z p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (extend z p q) (p t - q t * extend z p q t) t := by
  have h := (prim_deriv hq t).neg.exp.mul
    ((prim_deriv ((Real.continuous_exp.comp (prim_cont hq)).mul hp) t).const_add (z 0))
  have he : Real.exp (-prim q t) * Real.exp (prim q t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have heq : extend z p q =ᶠ[𝓝 t] fun x =>
      Real.exp (-prim q x) * (z 0 + prim (fun s => Real.exp (prim q s) * p s) x) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact if_neg (not_le.mpr hx)
  convert h.congr_of_eventuallyEq heq using 1 <;> try rfl
  simp only [extend, if_neg (not_le.mpr ht), Pi.mul_apply, Function.comp_apply]
  rw [show (Real.exp ∘ prim q * p) = (fun s => Real.exp (prim q s) * p s) by rfl]
  linear_combination -p t * he

lemma extend_pos {z p q : ℝ → ℝ} (hz : 0 < z 0) (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ p t)
    {t : ℝ} (ht : 0 ≤ t) : 0 < extend z p q t := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa only [extend_left le_rfl]
  rw [extend, if_neg (not_le.mpr ht)]
  exact mul_pos (Real.exp_pos _) (add_pos_of_pos_of_nonneg hz
    (intervalIntegral.integral_nonneg ht.le fun s hs =>
      mul_nonneg (Real.exp_pos _).le (hp s hs.1)))

/-- Agreement for two scalar linear equations with the same coefficients.
Only the difference equation is needed. -/
lemma eq_of_linear {x y q : ℝ → ℝ} {T : ℝ}
    (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hq : Continuous q) (h0 : x 0 = y 0)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => x s - y s) (-q t * (x t - y t)) t) :
    EqOn x y (Icc 0 T) := by
  intro t ht
  rcases ht.1.eq_or_lt with h | h
  · rwa [← h]
  let w := fun s => Real.exp (prim q s) * (x s - y s)
  have hw : ContinuousOn w (Icc 0 t) :=
    ((Real.continuous_exp.comp (prim_cont hq)).continuousOn.mul (hx.sub hy)).mono (Icc_subset_Icc_right ht.2)
  have hdw : ∀ s ∈ Ioo 0 t, HasDerivAt w 0 s := by
    intro s hs
    have hds := hd s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    convert (prim_deriv hq s).exp.mul hds using 1 <;> try rfl
    ring
  obtain ⟨s, _, hs⟩ := exists_hasDerivAt_eq_slope w (fun _ => 0) h hw hdw
  have hzero := (div_eq_zero_iff.mp hs.symm).resolve_right (sub_ne_zero.mpr h.ne')
  have hw0 : w 0 = 0 := by simp [w, h0]
  rw [hw0, sub_zero] at hzero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (Real.exp_pos _).ne')

lemma extend_agree {z p q p' q' : ℝ → ℝ} {T : ℝ}
    (hz : Continuous z) (hp : Continuous p) (hq : Continuous q)
    (hp' : Continuous p') (hq' : Continuous q')
    (ep : EqOn p p' (Icc 0 T)) (eq : EqOn q q' (Icc 0 T)) :
    EqOn (extend z p q) (extend z p' q') (Iic T) := by
  have H : EqOn (extend z p q) (extend z p' q') (Icc 0 T) := by
    apply eq_of_linear (extend_cont hz hp hq).continuousOn (extend_cont hz hp' hq').continuousOn
      hq (by rw [extend_left le_rfl, extend_left le_rfl])
    intro t ht
    convert (extend_deriv (z := z) hp hq ht.1).sub (extend_deriv (z := z) hp' hq' ht.1) using 1 <;> try rfl
    rw [ep (Ioo_subset_Icc_self ht), eq (Ioo_subset_Icc_self ht)]
    ring
  intro t ht
  rcases le_total t 0 with h | h
  · rw [extend_left h, extend_left h]
  exact H ⟨h, ht⟩

/-- An operator whose value up to time T + τ only uses its input up to time T
has a continuous fixed point. Each compact interval stabilizes after finitely
many iterations, so no norm estimates or regular history are needed. -/
theorem delayed_fixed_point {τ : ℝ} (hτ : 0 < τ) (z : ℝ → ℝ) (hz : Continuous z)
    (F : (ℝ → ℝ) → ℝ → ℝ)
    (hF : ∀ x, Continuous x → Continuous (F x))
    (h0 : ∀ x, EqOn (F x) z (Iic 0))
    (hstep : ∀ x y, Continuous x → Continuous y → ∀ T : ℝ, 0 ≤ T →
      EqOn x y (Iic T) → EqOn (F x) (F y) (Iic (T + τ))) :
    ∃ x, Continuous x ∧ F x = x := by
  let u := fun n : ℕ => F^[n] z
  have hs (n : ℕ) : u (n + 1) = F (u n) := Function.iterate_succ_apply' _ _ _
  have hc (n : ℕ) : Continuous (u n) := by
    induction n with
    | zero => exact hz
    | succ n ih => rw [hs]; exact hF _ ih
  have stab (n m : ℕ) (hnm : n ≤ m) : EqOn (u m) (u n) (Iic (n * τ)) := by
    induction n generalizing m with
    | zero =>
      norm_num
      cases m with
      | zero => exact fun _ _ => rfl
      | succ m => rw [hs]; exact h0 _
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        rw [hs m, hs n, Nat.cast_succ, add_mul, one_mul]
        exact hstep _ _ (hc m) (hc n) _ (by positivity) (ih m (by omega))
  have ex (t : ℝ) : ∃ n : ℕ, t < n * τ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
    exact ⟨n, (div_lt_iff₀ hτ).mp hn⟩
  choose N hN using ex
  let x := fun t => u (N t) t
  have eq (n : ℕ) : EqOn x (u n) (Iic (n * τ)) := by
    intro t ht
    exact (stab (N t) (max n (N t)) (le_max_right _ _) (hN t).le).symm.trans
      (stab n (max n (N t)) (le_max_left _ _) ht)
  have hxc : Continuous x := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (hc (N t)).continuousAt.congr
    filter_upwards [Iio_mem_nhds (hN t)] with s hs'
    exact (eq (N t) (show s ≤ ↑(N t) * τ from (mem_Iio.mp hs').le)).symm
  refine ⟨x, hxc, ?_⟩
  funext t
  let n := N t
  have ht : t ≤ n * τ := (hN t).le
  have hf := hstep x (u n) hxc (hc n) _ (by positivity) (eq n)
  have ht' : t ≤ (n : ℝ) * τ + τ := by linarith
  have hv := eq (n+1) (show t ≤ ((n+1 : ℕ) : ℝ) * τ by push_cast; linarith)
  rw [hs] at hv
  exact (hf ht').trans hv.symm

end Bio.glucose_insulin_sdm_global_stability.Steps
