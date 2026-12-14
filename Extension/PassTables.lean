import Extension.HalfLine

/-! The five scalar certificates. In each case recenter the quartic at
a rational point and bound it below by a positive quadratic. -/
namespace Bio.glucose_insulin_sdm_global_stability.Sector

lemma quartic {a b c d e u y cut : ℝ} (hy : y ≤ cut^2)
    (ha : 0 < a) (hd : d ≤ 0) (he : 0 ≤ e)
    (h : b^2 ≤ 4*a*(c+d*(cut^2-u))) :
    0 ≤ a+b*(y-u)+c*(y-u)^2+d*(y-u)^3+e*(y-u)^4 := by
  let z := y-u
  have hz : z ≤ cut^2-u := sub_le_sub hy le_rfl
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hz hd) (sq_nonneg z)
  have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg z)
  have h3 : 0 ≤ a+b*z+(c+d*(cut^2-u))*z^2 := by
    apply nonneg_of_mul_nonneg_right _ ha
    linarith only [h2,sq_nonneg (2*a+b*z)]
  change 0 ≤ a+b*z+c*z^2+d*z^3+e*z^4
  linarith only [h1,h3,mul_nonneg he (pow_nonneg (sq_nonneg z) 2)]

set_option maxHeartbeats 2400000

lemma low7 : Pass (100/71) (3) (0) (1) (42/25) := by
  constructor
  all_goals try solve | norm_num [cut]
  intro y _ hy
  have h := quartic (a := 2242475564661739751/120186805725097656250) (b := (-1799911607177482/480747222900390625))
    (c := 52767508725708918/3845977783203125) (d := (-670167004752/433349609375))
    (e := 304946208/3466796875) (u := 93/250) hy (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [cut])
  unfold poly
  exact h.trans_eq (by ring)

lemma mid7 : Pass (125/99) (61/20) (49/500) (1) (42/25) := by
  constructor
  all_goals try solve | norm_num [cut]
  intro y _ hy
  have h := quartic (a := 3073234204982278651/415420532226562500000) (b := (-24844853345482343/2492523193359375000))
    (c := 58967569724469601/4985046386718750) (d := (-95221844844/67138671875))
    (e := 8470728/107421875) (u := 217/500) hy (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [cut])
  unfold poly
  exact h.trans_eq (by ring)

lemma high7 : Pass (125/99) (11/4) (0) (28/25) (42/25) := by
  constructor
  all_goals try solve | norm_num [cut]
  intro y _ hy
  have h := quartic (a := 370208855150784249203/4154205322265625000000) (b := 6415604754977993/2265930175781250000)
    (c := 597881991867235177/49850463867187500) (d := (-480348974847/335693359375))
    (e := 8470728/107421875) (u := 199/500) hy (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [cut])
  unfold poly
  exact h.trans_eq (by ring)

lemma low27 : Pass (25/17) (3) (0) (1) (7/4) := by
  constructor
  all_goals try solve | norm_num [cut]
  intro y _ hy
  have h := quartic (a := 804888652907440613/17045913600000000000) (b := 5220177092629/532684800000000)
    (c := 14561951619441/946995200000) (d := (-240380917/125337600))
    (e := 588245/5013504) (u := 349/1000) hy (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [cut])
  unfold poly
  exact h.trans_eq (by ring)

lemma high27 : Pass (500/457) (9/4) (0) (13/10) (7/4) := by
  constructor
  all_goals try solve | norm_num [cut]
  intro y _ hy
  have h := quartic (a := 883048643839188191707/24636830515200000000000) (b := 212180054239950049/24636830515200000000)
    (c := 29223972420238289/2737425612800000) (d := (-82256485661/53909913600))
    (e := 2941225/33693696) (u := 409/1000) hy (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [cut])
  unfold poly
  exact h.trans_eq (by ring)

end Bio.glucose_insulin_sdm_global_stability.Sector
