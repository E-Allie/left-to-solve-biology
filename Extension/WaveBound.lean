import Full.Arc

/-!
Scalar inequalities for a delay-dependent criterion uniform over parameter
boxes. Two elementary Taylor bounds on the nonnegative half line suffice.
-/
open Real Set
namespace Bio.glucose_insulin_sdm_global_stability.Sector

lemma zero_rise {f g : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (h : ∀ t, HasDerivAt f (g t) t) (hp : ∀ t, 0 ≤ t → 0 ≤ g t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hc : Differentiable ℝ f := fun t => (h t).differentiableAt
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hc.continuous.continuousOn
      hc.differentiableOn
    intro t ht
    rw [(h t).deriv]
    exact hp _ (interior_subset ht)
  exact h0.trans (hm (mem_Ici.mpr le_rfl) hx hx)

noncomputable def c4 (x : ℝ) := 1-x^2/2+x^4/24
noncomputable def s5 (x : ℝ) := x-x^3/6+x^5/120
noncomputable def c6 (x : ℝ) := 1-x^2/2+x^4/24-x^6/720

lemma c4_bound (x : ℝ) (hx : 0 ≤ x) : cos x ≤ c4 x := by
  apply sub_nonneg.mp
  have hh : ∀ t : ℝ, HasDerivAt (fun u => c4 u-cos u) (sin t - (t-t^3/6)) t := by
    intro t
    have h := hasDerivAt_id' t
    have hc := (((h.pow 2).div_const 2).const_sub 1).add ((h.pow 4).div_const 24)
    refine (hc.sub h.cos).congr_deriv ?_
    push_cast;ring
  exact zero_rise (by simp [c4]) hh (fun _ h => sub_nonneg.mpr (sin_ge_sub_cube h)) hx

lemma s5_bound (x : ℝ) (hx : 0 ≤ x) : sin x ≤ s5 x := by
  apply sub_nonneg.mp
  have hh : ∀ t : ℝ, HasDerivAt (fun u => s5 u-sin u) (c4 t-cos t) t := by
    intro t
    have h := hasDerivAt_id' t
    have hc := (h.sub ((h.pow 3).div_const 6)).add ((h.pow 5).div_const 120)
    refine (hc.sub h.sin).congr_deriv ?_
    unfold c4;push_cast;ring
  exact zero_rise (by simp [s5]) hh (fun _ h => sub_nonneg.mpr (c4_bound _ h)) hx

lemma c6_bound (x : ℝ) (hx : 0 ≤ x) : c6 x ≤ cos x := by
  apply sub_nonneg.mp
  have hh : ∀ t : ℝ, HasDerivAt (fun u => cos u-c6 u) (s5 t-sin t) t := by
    intro t
    have h := hasDerivAt_id' t
    have hc := (((h.pow 2).div_const 2).const_sub 1).add ((h.pow 4).div_const 24)
    refine (h.cos.sub (hc.sub ((h.pow 6).div_const 720))).congr_deriv ?_
    unfold s5;push_cast;ring
  exact zero_rise (by simp [c6]) hh (fun _ h => sub_nonneg.mpr (s5_bound _ h)) hx

noncomputable def cut : ℝ := 86/100

noncomputable def poly (n C μ q T y : ℝ) :=
  (3*n^2*y + C*μ + μ^2)*(q^2+y)-1 +
    (C*q-2*n*y)*(1-T^2*y/2+T^4*y^2/24-T^6*y^3/720) -
    (C+2*n*q)*(T*y-T^3*y^2/6+T^5*y^3/120)

noncomputable def form (n C μ q θ σ : ℝ) :=
  (3*(n*σ)^2+C*μ+μ^2)*(q^2+σ^2)-1 +
    (C*q-2*n*σ^2)*cos (σ*θ) - (C+2*n*q)*σ*sin (σ*θ)

structure Pass (n C μ q T : ℝ) : Prop where
  hn : 0 < n
  hc : 0 < C
  hm : 0 ≤ μ
  hq : 0 < q
  ht : 0 < T
  ht1 : cut*T ≤ 157/100
  ht2 : 2*n*cut^2 ≤ C*q
  ht3 : T ≤ 3*n*q
  hu : 1 ≤ 3*((n*cut)^2*(q^2+cut^2))
  hv : (C^2+4*(n*cut)^2)*(q^2+cut^2) ≤ (3*((n*cut)^2*(q^2+cut^2))-1)^2
  test : ∀ y : ℝ, 0 ≤ y → y ≤ cut^2 → 0 ≤ poly n C μ q T y

end Bio.glucose_insulin_sdm_global_stability.Sector
