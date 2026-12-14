import SDM.Translate

/-! Continuous dependence on bounded time intervals at zero delay. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

lemma growth_one {u : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn u (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → ∃ d, HasDerivAt u d t ∧ d ≤ C * u t)
    {t : ℝ} (ht : 0 ≤ t) : Real.exp (-C*t)*u t ≤ u 0 := by
  let w := fun x => Real.exp (-C*x)*u x
  have hw : ContinuousOn w (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hc
  have h (s : ℝ) (hs : s ∈ interior (Ici (0:ℝ))) :
      DifferentiableAt ℝ w s ∧ deriv w s ≤ 0 := by
    rw [interior_Ici] at hs
    obtain ⟨d,hd',hdc⟩ := hd s hs
    have he : HasDerivAt w (Real.exp (-C*s)*(-C*1)*u s+Real.exp (-C*s)*d) s :=
      (((hasDerivAt_id' s).const_mul (-C)).exp).mul hd'
    refine ⟨he.differentiableAt,?_⟩
    rw [he.deriv]
    linarith only [mul_le_mul_of_nonneg_left hdc (Real.exp_pos (-C*s)).le]
  have hmono := antitoneOn_of_deriv_nonpos (convex_Ici _) hw
    (fun s hs => (h s hs).1.differentiableWithinAt) (fun s hs => (h s hs).2)
  have hn := hmono (mem_Ici.mpr le_rfl) ht ht
  simpa [w] using hn

lemma zero_comparison (m : Model) {G I g i : ℝ → ℝ} (h : m.Sol 0 G I)
    (k : m.Sol 0 g i) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(2+m.slope^2)*t)*((Real.log (G t)-Real.log (g t))^2+(m.a*(I t-i t))^2) ≤
      (Real.log (G 0)-Real.log (g 0))^2+(m.a*(I 0-i 0))^2 := by
  let o := m.osc (g := 1) one_pos
  let X := fun t => Real.log (G t) - Real.log (g t)
  let Y := fun t => m.a * (I t-i t)
  let V := fun t => X t ^ 2 + Y t ^ 2
  have hp (t : ℝ) (ht : 0 ≤ t) := m.solution_pos le_rfl h (show -(0:ℝ) ≤ t by simpa)
  have hq (t : ℝ) (ht : 0 ≤ t) := m.solution_pos le_rfl k (show -(0:ℝ) ≤ t by simpa)
  have hc : ContinuousOn V (Ici 0) := by
    have a := h.1
    have b := h.2.1
    have c := k.1
    have d := k.2.1
    rw [neg_zero] at a b c d
    have hx : ContinuousOn X (Ici 0) :=
      (a.log (fun t ht => (hp t ht).1.ne')).sub (c.log (fun t ht => (hq t ht).1.ne'))
    have hy : ContinuousOn Y (Ici 0) := continuousOn_const.mul (b.sub d)
    exact (hx.pow 2).add (hy.pow 2)
  have hd (t : ℝ) (ht : 0 < t) :
      ∃ d, HasDerivAt V d t ∧ d ≤ (2+o.L^2)*V t := by
    have hG := (hp t ht.le).1
    have hg' := (hq t ht.le).1
    let a := o.f (Real.log (G t)) - o.f (Real.log (g t))
    let b := o.p (Real.log (G t)) - o.p (Real.log (g t))
    have hxa : 0 ≤ X t * a := by
      rcases le_total (Real.log (G t)) (Real.log (g t)) with hle|hle
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
          (sub_nonpos.mpr (o.mf.monotone hle))
      exact mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (o.mf.monotone hle))
    have hb : b^2 ≤ o.L^2 * X t ^ 2 := o.lip _ _
    have hx : HasDerivAt X (-a - Y t) t := by
      convert ((h.2.2.2.1 t ht).log hG.ne').sub ((k.2.2.2.1 t ht).log hg'.ne') using 1 <;>
        try rfl
      simp only [a,Y,o,osc,one_mul,Real.exp_log hG,Real.exp_log hg']
      field_simp [hG.ne',hg'.ne']
      ring
    have hy : HasDerivAt Y (b - m.c * Y t) t := by
      convert ((h.2.2.2.2 t ht).sub (k.2.2.2.2 t ht)).const_mul m.a using 1 <;> try rfl
      simp only [b,Y,o,osc,one_mul,Real.exp_log hG,Real.exp_log hg',sub_zero,secretion]
      ring
    refine ⟨_,(hx.pow 2).add (hy.pow 2),?_⟩
    norm_num [V]
    linarith only [hb,hxa,sq_nonneg (X t + Y t),sq_nonneg (Y t-b),sq_nonneg (X t),
      mul_nonneg m.hc.le (sq_nonneg (Y t)),mul_nonneg (sq_nonneg o.L) (sq_nonneg (Y t))]
  exact growth_one hc hd ht

lemma zero_unique (m : Model) {G I g i : ℝ → ℝ} (h : m.Sol 0 G I)
    (k : m.Sol 0 g i) (hg : G 0 = g 0) (hi : I 0 = i 0) :
    EqOn G g (Ici 0) ∧ EqOn I i (Ici 0) := by
  let X := fun t => Real.log (G t) - Real.log (g t)
  let Y := fun t => m.a * (I t-i t)
  let V := fun t => X t ^ 2 + Y t ^ 2
  have hp (t : ℝ) (ht : 0 ≤ t) := m.solution_pos le_rfl h (show -(0:ℝ) ≤ t by simpa)
  have hq (t : ℝ) (ht : 0 ≤ t) := m.solution_pos le_rfl k (show -(0:ℝ) ≤ t by simpa)
  have ht (t : ℝ) (ht' : 0 ≤ t) : V t ≤ 0 := by
    have he := m.zero_comparison h k ht'
    simp only [hg,hi,sub_self,mul_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add] at he
    exact nonpos_of_mul_nonpos_right he (Real.exp_pos _)
  constructor
  · intro t h'
    have hz : X t = 0 := by nlinarith [show X t ^ 2 + Y t ^ 2 ≤ 0 from ht t h',sq_nonneg (Y t)]
    have he := congrArg Real.exp (sub_eq_zero.mp (show Real.log (G t) - Real.log (g t) = 0 from hz))
    rwa [Real.exp_log (hp t h').1,Real.exp_log (hq t h').1] at he
  intro t h'
  have hz : Y t = 0 := by nlinarith [show X t ^ 2 + Y t ^ 2 ≤ 0 from ht t h',sq_nonneg (X t)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left m.ha.ne')

lemma finite_zero (m : Model) {E : ℝ × ℝ} (hE : m.Eqm E)
    (T ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ G I, m.Sol 0 G I → (∀ s ∈ Icc (-(0:ℝ)) 0,
      |G s-E.1| < δ ∧ |I s-E.2| < δ) →
      ∀ t ∈ Icc 0 T, |G t-E.1| < ε ∧ |I t-E.2| < ε := by
  let C := 2+m.slope^2
  have ha := m.ha
  obtain ⟨r,hr,hback⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_exp.continuousAt (x := Real.log E.1)) ε he
  let d := min r (m.a*ε)
  have hd : 0 < d := lt_min hr (mul_pos ha he)
  let F := fun z : ℝ × ℝ => (Real.log z.1-Real.log E.1)^2 + (m.a*(z.2-E.2))^2
  have hf : ContinuousAt F E := by have h₁ := hE.1.ne'; unfold F;fun_prop
  obtain ⟨δ,hδ,hδ'⟩ := Metric.continuousAt_iff.mp hf
    (Real.exp (-C*T)*d^2) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro G I h hist t ht
  have h0 := hist 0 (by simp)
  have h1 := hδ' (x := (G 0,I 0)) (by simpa [Prod.dist_eq,Real.dist_eq] using h0)
  have hf0 : F E = 0 := by simp [F]
  rw [hf0,Real.dist_eq,sub_zero] at h1
  have hs : m.Sol 0 (fun _ => E.1) (fun _ => E.2) :=
    ⟨continuousOn_const,continuousOn_const,fun _ _ => ⟨hE.1,hE.2.1⟩,
      fun t _ => by rw [hE.2.2.1];exact hasDerivAt_const _ _,
      fun t _ => by rw [hE.2.2.2];exact hasDerivAt_const _ _⟩
  have cmp : Real.exp (-C*t)*F (G t,I t) ≤ F (G 0,I 0) := m.zero_comparison h hs ht.1
  have h2 : F (G t,I t) < d^2 := by
    apply lt_of_mul_lt_mul_left _ (Real.exp_pos (-C*T)).le
    have hl := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht.2 (neg_nonpos.mpr (show 0 ≤ C by unfold C;positivity)))
    have hn : 0 ≤ F (G t,I t) := by unfold F;positivity
    exact (mul_le_mul_of_nonneg_right hl hn).trans_lt (cmp.trans_lt ((le_abs_self _).trans_lt h1))
  change (Real.log (G t)-Real.log E.1)^2 + (m.a*(I t-E.2))^2 < d^2 at h2
  have hx := abs_lt_of_sq_lt_sq' ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt h2) hd.le
  have hy := abs_lt_of_sq_lt_sq' ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt h2) hd.le
  have hp := (m.solution_pos le_rfl h (show -(0:ℝ) ≤ t by simpa using ht.1)).1
  have hb := hback (x := Real.log (G t)) (by rw [Real.dist_eq];exact (abs_lt.mpr hx).trans_le (min_le_left _ _))
  rw [Real.exp_log hp,Real.exp_log hE.1,Real.dist_eq] at hb
  rw [← abs_lt,abs_mul,abs_of_pos ha] at hy
  exact ⟨hb,(mul_lt_mul_iff_right₀ ha).mp (hy.trans_le (min_le_right _ _))⟩

end Bio.glucose_insulin_sdm_global_stability.Model
