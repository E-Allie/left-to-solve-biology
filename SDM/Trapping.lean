import SDM.Compact

/-! Uniform bounds and control on finite time intervals. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model
open OrbitLimit

lemma secretion_le (m : Model) (x : ℝ) : m.secretion x ≤ m.d := by
  have ha := Real.rpow_pos_of_pos m.hα m.γ
  have ht := Real.rpow_nonneg (le_max_right x 0) m.γ
  apply mul_le_of_le_one_right m.hd.le
  unfold hill
  exact (div_le_one (add_pos_of_pos_of_nonneg ha ht)).mpr (le_add_of_nonneg_left ha.le)

/-- A closed rectangle containing all future states of histories for
which the two present values are bounded above by C. -/
lemma common_bounds (m : Model) {C : ℝ} (hC : 0 < C) :
    ∃ B > 0, ∀ τ ≥ 0, ∀ G I, m.Sol τ G I → G 0 ≤ C → I 0 ≤ C →
    ∀ t ≥ (0 : ℝ), G t ∈ Icc 0 B ∧ I t ∈ Icc 0 B := by
  let B := C + m.b/m.e + m.d/m.c
  have hbe := div_pos m.hb m.he
  have hdc := div_pos m.hd m.hc
  have b₀ : C ≤ B := by dsimp [B]; linarith
  have hb : m.b ≤ B * m.e :=
    (div_le_iff₀ m.he).mp (by dsimp [B]; linarith)
  have hd : m.d ≤ B * m.c :=
    (div_le_iff₀ m.hc).mp (by dsimp [B]; linarith)
  refine ⟨B, hC.trans_le b₀, ?_⟩
  intro τ hτ G I hs hG hI t ht
  have sub : Icc 0 t ⊆ Ici (-τ) := fun _ hx => (neg_nonpos.mpr hτ).trans hx.1
  have hp := m.solution_pos hτ hs ((neg_nonpos.mpr hτ).trans ht)
  refine ⟨⟨hp.1.le, barrier ht (hs.1.mono sub) (hG.trans b₀) ?_⟩,
    ⟨hp.2.le, barrier ht (hs.2.1.mono sub) (hI.trans b₀) ?_⟩⟩
  · intro s hs' h
    have hp' := m.solution_pos hτ hs ((neg_nonpos.mpr hτ).trans hs'.1.le)
    refine ⟨_,hs.2.2.2.1 s hs'.1,?_⟩
    linarith only [hb, mul_lt_mul_of_pos_left h m.he, mul_pos (mul_pos m.ha hp'.1) hp'.2]
  · intro s hs' h
    refine ⟨_,hs.2.2.2.2 s hs'.1,?_⟩
    change m.secretion _ - m.c * I s < 0
    linarith only [hd, mul_lt_mul_of_pos_left h m.hc, m.secretion_le (G (s-τ))]

lemma uniform_bounds (m : Model) {τ C : ℝ} (hτ : 0 ≤ τ) (hC : 0 < C) :
    ∃ B > 0, ∀ G I, m.Sol τ G I → G 0 ≤ C → I 0 ≤ C →
    ∀ t ≥ (0 : ℝ), G t ∈ Icc 0 B ∧ I t ∈ Icc 0 B := by
  obtain ⟨B,hB,h⟩ := m.common_bounds hC
  exact ⟨B,hB,h τ hτ⟩

lemma track {f : ℝ → ℝ} {T L r z : ℝ} (ht : 0 ≤ T) (hL : 0 < L) (hr : 0 < r)
    (hc : ContinuousOn f (Icc 0 T)) (h0 : |f 0 - z| ≤ r)
    (hd : ∀ t ∈ Ioc 0 T, ∃ p y, L ≤ p ∧ |y| ≤ L*r ∧
      HasDerivAt f (y - p*(f t - z)) t) : |f T - z| ≤ r := by
  have hi := abs_le.mp h0
  have h1 : f T ≤ z+r := by
    apply barrier ht hc (by linarith)
    intro s hs h
    obtain ⟨p,y,hp,hy,h'⟩ := hd s hs
    refine ⟨_,h',?_⟩
    linarith only [(abs_le.mp hy).2, mul_le_mul_of_nonneg_right hp hr.le,
      mul_lt_mul_of_pos_left (show r < f s - z by linarith) (hL.trans_le hp)]
  have h2 : z-r ≤ f T := by
    apply OrbitLimit.floor ht hc (by linarith)
    intro s hs h
    obtain ⟨p,y,hp,hy,h'⟩ := hd s hs
    refine ⟨_,h',?_⟩
    linarith only [(abs_le.mp hy).1, mul_le_mul_of_nonneg_right hp hr.le,
      mul_lt_mul_of_pos_left (show f s - z < -r by linarith) (hL.trans_le hp)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Continuous dependence at equilibrium through any prescribed finite
number of delay intervals. -/
lemma finite_stability (m : Model) {τ : ℝ} (hτ : 0 ≤ τ) {E : ℝ × ℝ} (hE : m.Eqm E)
    (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ G I, m.Sol τ G I →
      (∀ t ∈ Icc (-τ) 0, |G t-E.1| < δ ∧ |I t-E.2| < δ) →
      ∀ t ∈ Icc (-τ) (↑n * τ), |G t-E.1| < ε ∧ |I t-E.2| < ε := by
  induction n generalizing ε with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact ⟨ε,he,fun _ _ _ h => h⟩
  | succ n ih =>
    let r := ε/2
    let s := min r (m.e*r/(m.a*E.1))
    have hr : 0 < r := half_pos he
    have ha := mul_pos m.ha hE.1
    have hsr : s ≤ r := min_le_left _ _
    have hs : 0 < s := lt_min hr (div_pos (mul_pos m.he hr) ha)
    have hsa : s * (m.a*E.1) ≤ m.e*r := (le_div_iff₀ ha).mp (min_le_right _ _)
    obtain ⟨l,hl,hc⟩ := Metric.continuousAt_iff.mp
      (m.secretion_cont.continuousAt (x := E.1)) (m.c*s) (mul_pos m.hc hs)
    obtain ⟨d,hd,h₁⟩ := ih l hl
    refine ⟨min d s,lt_min hd hs,?_⟩
    intro G I hsol hist t ht
    have old := h₁ G I hsol (fun a ha =>
      ⟨(lt_min_iff.mp (hist a ha).1).1,(lt_min_iff.mp (hist a ha).2).1⟩)
    have hz : -τ ≤ 0 := neg_nonpos.mpr hτ
    have hse := hsr.trans_lt (half_lt_self he)
    rcases le_total t 0 with ht'|ht'
    · obtain ⟨g,i⟩ := hist t ⟨ht.1,ht'⟩
      exact ⟨(lt_min_iff.mp g).2.trans hse,(lt_min_iff.mp i).2.trans hse⟩
    have h0 := hist 0 ⟨hz,le_rfl⟩
    have hb : t ≤ ↑n * τ + τ := by simpa only [Nat.cast_succ, add_mul, one_mul] using ht.2
    have hI : ∀ u ∈ Icc 0 t, |I u - E.2| ≤ s := by
      intro u hu
      apply track hu.1 m.hc hs
        (hsol.2.1.mono (fun _ h => hz.trans h.1)) (lt_min_iff.mp h0.2).2.le
      intro a ha'
      have hh : a-τ ∈ Icc (-τ) (↑n*τ) := ⟨by linarith [ha'.1], by linarith [ha'.2,hu.2]⟩
      have hp : dist (G (a-τ)) E.1 < l := by rw [Real.dist_eq]; exact (old _ hh).1
      have hq := hc hp
      rw [Real.dist_eq] at hq
      refine ⟨m.c,m.secretion (G (a-τ))-m.secretion E.1,le_rfl,hq.le,?_⟩
      convert hsol.2.2.2.2 a ha'.1 using 1
      unfold secretion
      linarith only [hE.2.2.2]
    have hG : |G t-E.1| ≤ r := by
      apply track ht' m.he hr
        (hsol.1.mono (fun _ h => hz.trans h.1)) ((lt_min_iff.mp h0.1).2.le.trans hsr)
      intro a ha'
      have hp := m.solution_pos hτ hsol (hz.trans ha'.1.le)
      refine ⟨m.e+m.a*I a,-(m.a*E.1)*(I a-E.2),
        le_add_of_nonneg_right (mul_pos m.ha hp.2).le,?_,?_⟩
      · rw [abs_mul, abs_neg, abs_of_pos ha, mul_comm]
        exact (mul_le_mul_of_nonneg_right (hI a ⟨ha'.1.le,ha'.2⟩) ha.le).trans hsa
      convert hsol.2.2.2.1 a ha'.1 using 1
      linarith only [hE.2.2.1]
    exact ⟨hG.trans_lt (half_lt_self he), (hI t ⟨ht',le_rfl⟩).trans_lt hse⟩

end Bio.glucose_insulin_sdm_global_stability.Model
