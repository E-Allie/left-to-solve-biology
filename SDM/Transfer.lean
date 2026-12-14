import SDM.SmallGain

/-! The other three numerical examples in Figures 1, 2 and 4 of Li et al. -/
namespace Bio.glucose_insulin_sdm_global_stability

noncomputable def subject6 : Model :=
  ⟨377371/10000000000,108413/50000,9/80,358389/10000,110751/5000000,
    60253/500,411393/100000,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num⟩

noncomputable def subject8 : Model :=
  ⟨177923/5000000000,550617/1000000,1/20,114347/10000,249999/50000000,
    126001/1000,225483/100000,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num⟩

noncomputable def subject13 : Model :=
  ⟨117609/1000000000,107771/125000,9/100,225199/1000,87969/10000000,
    73433/200,29/10,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num⟩

lemma Model.ratio_secretion (m : Model) {x : ℝ} (hx : 0 < x) :
    m.secretion x = m.d * ((x/m.α)^m.γ / (1+(x/m.α)^m.γ)) := by
  unfold secretion hill
  rw [max_eq_left hx.le,Real.div_rpow hx.le m.hα.le]
  have h := Real.rpow_pos_of_pos m.hα m.γ
  have h' := Real.rpow_pos_of_pos hx m.γ
  field_simp

lemma Model.secretion_upper (m : Model) {x t : ℝ} (hx : 0 < x)
    (ht : (x/m.α)^m.γ ≤ t) :
    m.secretion x ≤ m.d * (t/(1+t)) := by
  rw [m.ratio_secretion hx]
  apply mul_le_mul_of_nonneg_left _ m.hd.le
  have hn := Real.rpow_pos_of_pos (div_pos hx m.hα) m.γ
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma Model.secretion_lower (m : Model) {x t : ℝ} (hx : 0 < x) (ht0 : 0 < t)
    (ht : t ≤ (x/m.α)^m.γ) :
    m.d * (t/(1+t)) ≤ m.secretion x := by
  rw [m.ratio_secretion hx]
  apply mul_le_mul_of_nonneg_left _ m.hd.le
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem transfer6 {τ : ℝ} (hτ : 0 ≤ τ) : subject6.GAS τ := by
  have h : ((98:ℝ)/subject6.α)^subject6.γ ≤ 1 :=
    Real.rpow_le_one (by norm_num [subject6]) (by norm_num [subject6]) subject6.hγ.le
  have hx := subject6.secretion_upper (by norm_num) h
  apply subject6.all_delays (U := 98) (by norm_num [subject6])
    (Or.inl (by norm_num [subject6])) _ hτ
  dsimp only [subject6] at hx ⊢
  linarith only [hx]

theorem transfer8 {τ : ℝ} (hτ : 0 ≤ τ) : subject8.GAS τ := by
  have h : ((111:ℝ)/subject8.α)^subject8.γ ≤ 78/100 := by
    refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num [subject8])
      (by norm_num [subject8]) (show (2:ℝ) ≤ subject8.γ by norm_num [subject8])).trans ?_
    norm_num [subject8]
  have hx := subject8.secretion_upper (by norm_num) h
  apply subject8.all_delays (U := 111) (by norm_num [subject8])
    (Or.inl (by norm_num [subject8])) _ hτ
  dsimp only [subject8] at hx ⊢
  linarith only [hx]

lemma power13 {x : ℝ} (hx : 0 < x) :
    ((x/subject13.α)^subject13.γ)^10 = (x/subject13.α)^29 := by
  rw [← Real.rpow_mul_natCast (div_pos hx subject13.hα).le]
  rw [show subject13.γ * ((10 : ℕ):ℝ) = ((29 : ℕ):ℝ) by norm_num [subject13],
    Real.rpow_natCast]

lemma bound13 : subject13.H (subject13.H (subject13.b/subject13.e)) ≤ 86 := by
  have h₁ : ((99:ℝ)/subject13.α)^subject13.γ ≤ 225/10000 := by
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num [subject13]) _)
      (by norm_num) (show 10 ≠ (0:ℕ) by norm_num),power13 (by norm_num)]
    norm_num [subject13]
  have h₂ : 425/100000 ≤ ((56:ℝ)/subject13.α)^subject13.γ := by
    rw [← pow_le_pow_iff_left₀ (by norm_num)
      (Real.rpow_nonneg (by norm_num [subject13]) _) (show 10 ≠ (0:ℕ) by norm_num),
      power13 (by norm_num)]
    norm_num [subject13]
  have h₃ : 56 ≤ subject13.H 99 := by
    have h := subject13.secretion_upper (by norm_num) h₁
    rw [Model.H,le_div_iff₀ (subject13.drain_pos _)]
    dsimp only [Model.drain,Model.J,subject13] at h ⊢
    linarith only [h]
  have h₄ : subject13.H 56 ≤ 86 := by
    have h := subject13.secretion_lower (by norm_num) (by norm_num) h₂
    rw [Model.H,div_le_iff₀ (subject13.drain_pos _)]
    dsimp only [Model.drain,Model.J,subject13] at h ⊢
    linarith only [h]
  have h₅ : subject13.b/subject13.e ≤ 99 := by norm_num [subject13]
  exact (subject13.Hanti (h₃.trans (subject13.Hanti h₅))).trans h₄

theorem transfer13 {τ : ℝ} (hτ : 0 ≤ τ) : subject13.GAS τ := by
  have h : ((86:ℝ)/subject13.α)^subject13.γ ≤ 15/1000 := by
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num [subject13]) _)
      (by norm_num) (show 10 ≠ (0:ℕ) by norm_num),power13 (by norm_num)]
    norm_num [subject13]
  have hx := subject13.secretion_upper (by norm_num) h
  apply subject13.all_delays (by norm_num [subject13]) (Or.inr bound13) _ hτ
  dsimp only [subject13] at hx ⊢
  linarith only [hx]

theorem transfer_all {τ : ℝ} (ht : 0 < τ) :
    subject6.CompleteGAS τ ∧ subject8.CompleteGAS τ ∧ subject13.CompleteGAS τ :=
  ⟨subject6.complete_of_gas ht (transfer6 ht.le),
    subject8.complete_of_gas ht (transfer8 ht.le),
    subject13.complete_of_gas ht (transfer13 ht.le)⟩

end Bio.glucose_insulin_sdm_global_stability
