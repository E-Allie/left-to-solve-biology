import SDM.RangeInstances

/-! Dimensionless tight brackets for the two frequency parameters. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid

lemma K_bounds {m : Model} {s : Scale m} {d : Data} (h : Profile d s) :
    (1-val d.dhi)*m.γ/(1+val d.rhi) ≤ s.K ∧
    s.K ≤ (1-val d.dlo)*m.γ/(1+val d.rlo) := by
  have a := sub_nonneg.mpr (h.high.trans h.edgeD)
  have b := sub_nonneg.mpr (h.low.trans (h.high.trans h.edgeD))
  have hr := s.posρ
  have hr' := val_nn d.rlo
  unfold Scale.K
  exact ⟨div_le_div₀ (mul_nonneg a m.hγ.le)
    (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl h.high) m.hγ.le)
    (by positivity) (add_le_add le_rfl h.rmax),
    div_le_div₀ (mul_nonneg b m.hγ.le)
    (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl h.low) m.hγ.le)
    (by positivity) (add_le_add le_rfl h.rmin)⟩

structure Box {m : Model} (s : Scale m) (a b l u k K : ℝ) : Prop where
  wl : a ≤ s.w
  wu : s.w ≤ b
  Wl : l ≤ s.W
  Wu : s.W ≤ u
  Kl : k ≤ s.K
  Ku : s.K ≤ K

lemma freq_box {m : Model} (s : Scale m) (h : s.Balanced) {x y a b l u k K : ℝ}
    (hx : 0 < x) (hb : x ≤ s.E.1 ∧ s.E.1 ≤ y)
    (ha : 0 < a) (hb' : 0 < b) (hk : 0 < k) (hkl : k ≤ s.K) (hku : s.K ≤ K)
    (h₁ : (1+a^2)*(1+(a*(m.b/x)/m.c)^2) ≤ k^2)
    (h₂ : K^2 ≤ (1+b^2)*(1+(b*(m.b/y)/m.c)^2))
    (h₃ : l ≤ a*(m.b/y)/m.c) (h₄ : b*(m.b/x)/m.c ≤ u) :
    Box s a b l u k K := by
  have hc := m.hc
  have hp := m.hb
  have hw := s.hw
  have hu := s.posA
  have hy := s.eqm.1.trans_le hb.2
  have hmin : m.b/y ≤ s.A := div_le_div_of_nonneg_left hp.le s.eqm.1 hb.2
  have hmax : s.A ≤ m.b/x := div_le_div_of_nonneg_left hp.le hx hb.1
  have he : s.W = s.w*s.A/m.c := rfl
  have hw₀ : a ≤ s.w := by
    by_contra! hlo
    have h5 : (1+s.w^2)*(1+s.W^2) < (1+a^2)*(1+(a*(m.b/x)/m.c)^2) := by
      rw [he]
      apply lt_of_lt_of_le (b := (1+a^2)*(1+(a*s.A/m.c)^2)) <;> gcongr
    exact (h5.trans_le (h₁.trans (pow_le_pow_left₀ hk.le hkl 2))).ne h
  have hw₁ : s.w ≤ b := by
    by_contra! hhi
    have h5 : (1+b^2)*(1+(b*(m.b/y)/m.c)^2) < (1+s.w^2)*(1+s.W^2) := by
      rw [he]
      apply lt_of_le_of_lt (b := (1+b^2)*(1+(b*s.A/m.c)^2)) <;> gcongr
    exact ((pow_le_pow_left₀ s.posK.le hku 2).trans_lt (h₂.trans_lt h5)).ne h.symm
  refine ⟨hw₀,hw₁,h₃.trans ?_,le_trans ?_ h₄,hkl,hku⟩
  · rw [he]; gcongr
  rw [he]; gcongr

lemma box7 : Box critical7 (18128/10000) (1813/1000) (14228/100000)
    (14231/100000) (209122/100000) (209126/100000) := by
  obtain ⟨h,h'⟩ := K_bounds (profile7 critical7)
  apply freq_box critical7 balanced7 (by norm_num) (basal7 critical7)
    (by norm_num) (by norm_num) (by norm_num) (le_trans _ h) (le_trans h' _)
  all_goals norm_num [subject7,gridG7,val,unit]

lemma box27 : Box critical27 (256154/100000) (256160/100000) (8126/100000)
    (8127/100000) (275890/100000) (275892/100000) := by
  obtain ⟨h,h'⟩ := K_bounds (profile27 critical27)
  apply freq_box critical27 balanced27 (by norm_num) (basal27 critical27)
    (by norm_num) (by norm_num) (by norm_num) (le_trans _ h) (le_trans h' _)
  all_goals norm_num [subject27,gridG27,val,unit]

end Bio.glucose_insulin_sdm_global_stability.Grid
