import SDM.Trapping

/-! A bounded limit on the whole line, from a family of late observations. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model
open OrbitLimit

/-- A bounded complete nonnegative solution. Positivity is a consequence. -/
def Entire (m : Model) (τ : ℝ) (G I : ℝ → ℝ) : Prop :=
  (∃ B : ℝ, 0 < B ∧ ∀ t, G t ∈ Icc 0 B ∧ I t ∈ Icc 0 B) ∧
    (∀ t : ℝ, HasDerivAt G (m.b - m.e * G t - m.a * G t * I t) t) ∧
    (∀ t : ℝ, HasDerivAt I (m.secretion (G (t-τ)) - m.c * I t) t)

lemma entire_pos (m : Model) {τ : ℝ} {G I : ℝ → ℝ} (h : m.Entire τ G I)
    (t : ℝ) : 0 < G t ∧ 0 < I t := by
  obtain ⟨_,_,hb⟩ := h.1
  have hg (x : ℝ) : 0 < G x := by
    refine lt_of_le_of_ne (hb x).1.1 ?_
    intro he
    have hm : IsLocalMin G x := Eventually.of_forall (fun y => he ▸ (hb y).1.1)
    have hz := hm.hasDerivAt_eq_zero (h.2.1 x)
    rw [← he] at hz
    linarith only [m.hb,hz]
  refine ⟨hg t,lt_of_le_of_ne (hb t).2.1 ?_⟩
  intro he
  have hm : IsLocalMin I t := Eventually.of_forall (fun y => he ▸ (hb y).2.1)
  have hz := hm.hasDerivAt_eq_zero (h.2.2 t)
  rw [← he] at hz
  linarith only [hz,m.secretion_pos (hg (t-τ))]

lemma joint_shift {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {S : ℕ → ℝ} {l : Filter ℕ}
    (hs : Tendsto S l atTop) {C : ℝ} (hC : 0 < C)
    (hp : ∀ t, Tendsto (fun n => f n (S n + t)) l (𝓝 (g t)))
    (hd : ∀ n t, 0 < t → ∃ d, HasDerivAt (f n) d t ∧ |d| ≤ C)
    (x : ℝ) : Tendsto (fun a : ℕ × ℝ => f a.1 (S a.1 + a.2)) (l ×ˢ 𝓝 x) (𝓝 (g x)) := by
  apply joint (f := fun n t => f n (S n + t)) hC hp _ x
  intro s
  filter_upwards [hs.eventually (eventually_gt_atTop (1-s))] with n hn
  intro y hy
  rw [Real.dist_eq] at hy
  have hs' : S n+s ∈ Ioi (0:ℝ) := by rw [mem_Ioi]; linarith
  have hy' : S n+y ∈ Ioi (0:ℝ) := by
    rw [mem_Ioi]
    linarith [(abs_lt.mp hy).1]
  have dif (a : ℝ) (ha : a ∈ Ioi (0:ℝ)) : DifferentiableAt ℝ (f n) a := by
    obtain ⟨_,h,_⟩ := hd n a ha
    exact h.differentiableAt
  have bd (a : ℝ) (ha : a ∈ Ioi (0:ℝ)) : ‖deriv (f n) a‖ ≤ C := by
    obtain ⟨d,h,h'⟩ := hd n a ha
    rwa [h.deriv,Real.norm_eq_abs]
  have h := (convex_Ioi _).norm_image_sub_le_of_norm_deriv_le dif bd hs' hy'
  simpa only [Real.dist_eq,Real.norm_eq_abs, add_sub_add_left_eq_sub] using h

lemma shifted_interior {S : ℕ → ℝ} {l : Filter ℕ} (hs : Tendsto S l atTop) (x : ℝ) :
    ∀ᶠ a : ℕ × ℝ in l ×ˢ 𝓝 x, 0 < S a.1 + a.2 := by
  filter_upwards [tendsto_fst.eventually (hs.eventually (eventually_gt_atTop (1-x))),
    tendsto_snd.eventually (show ∀ᶠ u in 𝓝 x, x-1<u from Ioi_mem_nhds (by linarith))]
    with a h1 h2
  linarith

lemma shift_deriv {f : ℝ → ℝ} {S t y : ℝ} (hd : HasDerivAt f y (S+t)) :
    HasDerivAt (fun x => f (S+x)) y t := by
  simpa only [Function.comp_def,mul_one] using hd.comp t ((hasDerivAt_id' t).const_add S)

theorem translate_limit (m : Model) {τ : ℝ}
    (G I : ℕ → ℝ → ℝ) (hs : ∀ n, m.Sol τ (G n) (I n))
    {B : ℝ} (hB : 0 < B) (hb : ∀ n t, 0 ≤ t → G n t ∈ Icc 0 B ∧ I n t ∈ Icc 0 B)
    {S : ℕ → ℝ} (hS : Tendsto S atTop atTop) :
    ∃ (l : Filter ℕ) (_ : l.NeBot) (g i : ℝ → ℝ), m.Entire τ g i ∧
      Tendsto (fun n => G n (S n)) l (𝓝 (g 0)) ∧ Tendsto (fun n => I n (S n)) l (𝓝 (i 0)) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let l : Filter ℕ := U
  have hT : Tendsto S l atTop := hS.mono_left (Ultrafilter.of_le _)
  have bound (t : ℝ) : ∀ᶠ n in l, G n (S n+t) ∈ Icc 0 B ∧ I n (S n+t) ∈ Icc 0 B := by
    filter_upwards [hT.eventually (eventually_ge_atTop (-t))] with n hn
    exact hb n _ (by linarith)
  choose g bg tg using fun t => bounded_limit U ((bound t).mono (fun _ h => h.1))
  choose i bi ti using fun t => bounded_limit U ((bound t).mono (fun _ h => h.2))
  have cx := add_pos (add_pos m.hb (mul_pos m.he hB)) (mul_pos (mul_pos m.ha hB) hB)
  have cy := add_pos m.hd (mul_pos m.hc hB)
  have Gjoint := joint_shift (f := G) (g := g) hT cx tg (by
    intro n t ht
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hb n t ht.le
    refine ⟨_,(hs n).2.2.2.1 t ht,abs_le.mpr ?_⟩
    have h1 := mul_le_mul_of_nonneg_left b m.he.le
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul b d c hB.le) m.ha.le
    have h3 := mul_nonneg m.he.le a
    have h4 := mul_nonneg (mul_nonneg m.ha.le a) c
    constructor <;> linarith only [m.hb,h1,h2,h3,h4])
  have Ijoint := joint_shift (f := I) (g := i) hT cy ti (by
    intro n t ht
    obtain ⟨a,b⟩ := (hb n t ht.le).2
    refine ⟨_,(hs n).2.2.2.2 t ht,?_⟩
    change |m.secretion (G n (t-τ)) - m.c * I n t| ≤ _
    have h1 := mul_le_mul_of_nonneg_left b m.hc.le
    have h2 := mul_nonneg m.hc.le a
    exact abs_le.mpr (by constructor <;> linarith only
      [h1,h2,m.secretion_nn (G n (t-τ)),m.secretion_le (G n (t-τ))]))
  refine ⟨l, by dsimp [l]; infer_instance,g,i,⟨⟨B,hB,fun t => ⟨bg t,bi t⟩⟩,?_,?_⟩,
    by simpa only [add_zero] using tg 0, by simpa only [add_zero] using ti 0⟩
  · intro t
    apply limit_deriv (l := l) (f := fun n u => G n (S n+u))
      (f' := fun n u => m.b - m.e * G n (S n+u) - m.a * G n (S n+u) * I n (S n+u)) tg
    · filter_upwards [shifted_interior hT t] with a ha
      exact shift_deriv ((hs a.1).2.2.2.1 _ ha)
    exact (tendsto_const_nhds.sub ((Gjoint t).const_mul m.e)).sub
      (((Gjoint t).const_mul m.a).mul (Ijoint t))
  · intro t
    apply limit_deriv (l := l) (f := fun n u => I n (S n+u))
      (f' := fun n u => m.secretion (G n (S n+(u-τ))) - m.c * I n (S n+u)) ti
    · filter_upwards [shifted_interior hT t] with a ha
      rw [← add_sub_assoc]
      exact shift_deriv ((hs a.1).2.2.2.2 _ ha)
    have hdel : Tendsto (fun a : ℕ × ℝ => G a.1 (S a.1+(a.2-τ))) (l ×ˢ 𝓝 t) (𝓝 (g (t-τ))) :=
      (Gjoint (t-τ)).comp (tendsto_fst.prodMk (tendsto_snd.sub_const τ))
    exact (m.secretion_cont.continuousAt.tendsto.comp hdel).sub ((Ijoint t).const_mul m.c)

end Bio.glucose_insulin_sdm_global_stability.Model
