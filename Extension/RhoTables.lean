import Extension.Reciprocal

/-! Low and high normalized gains for the fit-13 family. -/
namespace Bio.glucose_insulin_sdm_global_stability.Sector

set_option maxHeartbeats 2400000

lemma low13 : RhoPass (10/7) (7/2) (0) (53/100) (53/50) (77/100) (59/40) := by
  constructor
  all_goals try solve | norm_num
  · intro y hy
    have h := quartic (a := 105615186713859160066879/117600000000000000000000) (b := 90518940261296719/2822400000000000000000)
      (c := 1885432548030628271/358400000000000000) (d := (-1652743248870733/2867200000000000))
      (e := 2235568282973/103219200000000) (u := 67/125) hy (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    unfold rhoPoly
    exact h.trans_eq (by ring)
  · intro y hy
    have h := quartic (a := 31544050073939406665237/57344000000000000000000) (b := (-5264872817909773897/802816000000000000000))
      (c := 4080197756979247907/344064000000000000) (d := (-135393417955027/147456000000000))
      (e := 42180533641/1032192000000) (u := 399/1000) hy (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    unfold rhoPoly
    exact h.trans_eq (by ring)

lemma high13 : RhoPass (25/24) (3) (1/6) (53/100) (53/50) (77/100) (59/40) := by
  constructor
  all_goals try solve | norm_num
  · intro y hy
    have h := quartic (a := 4270563703280762272831133/141557760000000000000000000) (b := (-28879727891998086451/35389440000000000000000))
      (c := 8873169959556283733/2621440000000000000) (d := (-14962008663867859/35389440000000000))
      (e := 2235568282973/141557760000000) (u := 817/1000) hy (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    unfold rhoPoly
    exact h.trans_eq (by ring)
  · intro y hy
    have h := quartic (a := 11048901262636219733/452984832000000000000) (b := (-1267213168077727/2831155200000000000))
      (c := 70272374379768857/9437184000000000) (d := (-48285247995439/70778880000000))
      (e := 42180533641/1415577600000) (u := 113/200) hy (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    unfold rhoPoly
    exact h.trans_eq (by ring)

end Bio.glucose_insulin_sdm_global_stability.Sector
