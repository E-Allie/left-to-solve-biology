import Full.Domain

namespace Bio.glucose_insulin_sdm_global_stability.Local
open Grid

set_option maxHeartbeats 2000000

lemma domain7 {x v : ℝ} (h : (x,v,0) ∈ critical7.band (59/100) (161/100)) :
    ∃ u w, Point region7 x v u w := by
  have ha : 1 + -(751/1000) ≤ val (gridG7.F true 5900000000) := by
    rw [show gridG7.F true 5900000000 = 2503933777 by decide +kernel]
    norm_num [val,unit]
  have hb : val (gridG7.F false 16100000000) ≤ 1 + 1005/1000 := by
    rw [show gridG7.F false 16100000000 = 20045081978 by decide +kernel]
    norm_num [val,unit]
  have hm := limits h (by norm_num) (by norm_num) (profile7 _)
    (by norm_num [val,unit]) (by norm_num [val,unit]) ha hb
  have hx : -(550/1000) ≤ x ∧ x ≤ 500/1000 := by
    apply log_interval h.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    all_goals norm_num [series,err,Finset.sum_range_succ,Nat.factorial]
  have hv : |v| ≤ 880/1000 := by
    apply speed_interval h.1 (by norm_num) (by norm_num) hm _ box7.wl
    all_goals norm_num
  apply region_point (by norm_num [region7]) (by norm_num [region7]) (by decide)
  · simpa [region7,neg_div] using hx
  · simpa [region7] using hv
  simp [region7]

lemma domain27m {x v : ℝ} (h : (x,v,0) ∈ critical27.band (78/100) (120384/100000)) :
    ∃ u w, Point region27m x v u w := by
  have ha : 1 + -(508/1000) ≤ val (gridG27.F true 7800000000) := by
    rw [show gridG27.F true 7800000000 = 4930882453 by decide +kernel]
    norm_num [val,unit]
  have hb : val (gridG27.F false 12038400000) ≤ 1 + 637/1000 := by
    rw [show gridG27.F false 12038400000 = 16357504526 by decide +kernel]
    norm_num [val,unit]
  have hm := limits h (by norm_num) (by norm_num) (profile27 _)
    (by norm_num [val,unit]) (by norm_num [val,unit]) ha hb
  have hx : -(300/1000) ≤ x ∧ x ≤ 220/1000 := by
    apply log_interval h.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    all_goals norm_num [series,err,Finset.sum_range_succ,Nat.factorial]
  have hv : |v| ≤ 420/1000 := by
    apply speed_interval h.1 (by norm_num) (by norm_num) hm _ box27.wl
    all_goals norm_num
  apply region_point (by norm_num [region27m]) (by norm_num [region27m]) (by decide)
  · simpa [region27m,neg_div] using hx
  · simpa [region27m] using hv
  simp [region27m]

lemma domain27 {x v : ℝ} (h : (x,v,0) ∈ critical27.band (63/100) (1337/1000)) :
    ∃ u w, Point region27 x v u w := by
  have ha : 1 + -(7353/10000) ≤ val (gridG27.F true 6300000000) := by
    rw [show gridG27.F true 6300000000 = 2648317293 by decide +kernel]
    norm_num [val,unit]
  have hb : val (gridG27.F false 13370000000) ≤ 1 + 1113/1000 := by
    rw [show gridG27.F false 13370000000 = 21127661082 by decide +kernel]
    norm_num [val,unit]
  have hm := limits h (by norm_num) (by norm_num) (profile27 _)
    (by norm_num [val,unit]) (by norm_num [val,unit]) ha hb
  have hx : -(465/1000) ≤ x ∧ x ≤ 295/1000 := by
    apply log_interval h.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    all_goals norm_num [series,err,Finset.sum_range_succ,Nat.factorial]
  have hv : |v| ≤ 570/1000 := by
    apply speed_interval h.1 (by norm_num) (by norm_num) hm _ box27.wl
    all_goals norm_num
  apply region_point (by norm_num [region27]) (by norm_num [region27]) (by decide)
  · simpa [region27,neg_div] using hx
  · simpa [region27] using hv
  intro _
  apply insulin_clip _ hv hm
  rw [abs_le]
  exact ⟨hx.1,hx.2.trans (by norm_num)⟩

end Bio.glucose_insulin_sdm_global_stability.Local
