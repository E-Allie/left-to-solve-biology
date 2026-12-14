import SDM.Remaining
import SDM.TableS7
import SDM.Cases

/-! Shorter delay guarantees independent of the frequency matrices. -/
namespace Bio.glucose_insulin_sdm_global_stability
open Grid Envelope
namespace Grid

set_option maxHeartbeats 1800000 in
lemma validS7 (s : Scale subject7) : Valid gridS7 s := by
  have hp : Profile gridS7 s := by
    apply profile_of_bracket s gridS7 (by norm_num) (basal7 s)
    · constructor <;> norm_num [gridS7,Data.beta,subject7]
    all_goals norm_num [gridS7,subject7,val,unit]
  apply valid_of_exp hp (by decide) (by decide) (basal7 s) rfl rfl
  all_goals norm_num [subject7,gridS7,Data.step,val,unit,series,err,Finset.sum_range_succ,Nat.factorial]

theorem short7 (s : Scale subject7) {τ : ℝ} (ht : s.A * τ ≤ 833/1000) :
    s.RangeData τ (966/1000) (1034/1000) := by
  have h := chainS7 (validS7 s)
  rw [show val 9660000000 = 966/1000 by norm_num [val,unit],
      show val 10340000000 = 1034/1000 by norm_num [val,unit]] at h
  exact ⟨_,_,start7 s,ht.trans (by norm_num [gridS7,Data.step]),h⟩

lemma smallRange7 : critical7.RangeData (78/100*critical7.firstDelay) (966/1000)
    (1034/1000) := by
  apply short7
  rw [scaled_delay,div_le_iff₀ critical7.hw]
  linarith only [phase7.2,box7.wl]

theorem short_data7 :
    critical7.ShortData (78/100*critical7.firstDelay) (966/1000) (1034/1000) (35/1000) := by
  have h := profile7 critical7
  refine ⟨by norm_num,by norm_num,smallRange7,small_log,?_,?_⟩
  · apply local_loss
    apply curvature_bound (val_nn _) h.rmin h.rmax box7.Ku
    all_goals norm_num [subject7,val,unit,gridG7]
  intro τ ht hu
  have hθ : (critical7.loop ht).θ ≤ 1527/1000 := by
    apply (scaled_phase critical7 hu).trans
    linarith only [phase7.2]
  apply short_margin (L := 186/100) (H := 229/100) (z := 101/100) _ hθ
    _ _ _ _ _ box7.wl box7.wu box7.Wl box7.Wu box7.Kl box7.Ku
  all_goals norm_num

theorem short_pair :
    (∀ τ : ℝ, 0 ≤ τ → τ ≤ 78/100*critical7.firstDelay → subject7.CompleteGAS τ) ∧
    (∀ τ : ℝ, 0 ≤ τ → τ ≤ 82/100*critical27.firstDelay → subject27.CompleteGAS τ) :=
  ⟨fun _ ht h => subject7.complete_nonneg ht (short_data7.gas ht h),
   fun _ ht h => subject27.complete_nonneg ht (short_data27.gas ht h)⟩

end Grid

theorem critical_delay_bounds :
    (7487/100 ≤ critical7.firstDelay ∧ critical7.firstDelay ≤ 7491/100) ∧
    (25455/100 ≤ critical27.firstDelay ∧ critical27.firstDelay ≤ 25458/100) := by
  have h7 := bracket_critical critical7 (by norm_num) (basal7 critical7) (by norm_num)
    ⟨box7.wl,box7.wu⟩ phase7 (by norm_num)
  have h27 := bracket_critical critical27 (by norm_num) (basal27 critical27) (by norm_num)
    ⟨box27.wl,box27.wu⟩ phase27 (by norm_num)
  exact ⟨⟨le_trans (by norm_num [subject7]) h7.1,
    h7.2.trans (by norm_num [subject7])⟩,⟨le_trans (by norm_num [subject27]) h27.1,
    h27.2.trans (by norm_num [subject27])⟩⟩

theorem kernel_minutes :
    (∀ τ : ℝ, 0 ≤ τ → τ ≤ 5839/100 → subject7.CompleteGAS τ) ∧
    (∀ τ : ℝ, 0 ≤ τ → τ ≤ 20873/100 → subject27.CompleteGAS τ) := by
  constructor
  · intro τ ht hu
    apply short_pair.1 _ ht
    linarith only [hu,critical_delay_bounds.1.1]
  intro τ ht hu
  apply short_pair.2 _ ht
  linarith only [hu,critical_delay_bounds.2.1]

end Bio.glucose_insulin_sdm_global_stability
