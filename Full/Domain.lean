import Full.CData7
import Full.CData27m
import Full.CData27

/-! Push the kernel-verified glucose envelopes through the logarithm
and insulin balance. Keep the extra restriction for the large 27 region. -/
open Real Set
namespace Bio.glucose_insulin_sdm_global_stability.Local
open Grid

lemma limits {m : Model} {s : Scale m} {l h x v : ℝ}
    (hz : (x,v,0) ∈ s.band l h) (hl : 0 < l) (hh : 0 < h)
    {d : Data} (hp : Profile d s)
    {i j : ℕ} (hi : val i = l) (hj : val j = h)
    {p q : ℝ} (hi' : 1+p ≤ val (d.F true i)) (hj' : val (d.F false j) ≤ 1+q) :
    p ≤ exp (-x)-1-s.w*v ∧ exp (-x)-1-s.w*v ≤ q := by
  have h1 := hi'.trans (hp.lower_F i)
  have h2 := (hp.upper_F j).trans hj'
  rw [hi] at h1
  rw [hj] at h2
  have h3 : exp (-x)-1-s.w*v ∈ Icc (s.K*s.feedback (log l)) (s.K*s.feedback (log h)) := hz.2
  rw [s.z_response hl,s.z_response hh] at h3
  change exp (-x)-1-s.w*v ∈ Icc (s.P l) (s.P h) at h3
  exact ⟨(le_of_add_le_add_left h1).trans h3.1,h3.2.trans (le_of_add_le_add_left h2)⟩

lemma log_interval {l h X H x : ℝ} (hx : x ∈ Icc (Real.log l) (Real.log h))
    (hl : 0 < l) (hh : 0 < h) (hX : |-X| ≤ 1) (hH : |H| ≤ 1)
    (h1 : Grid.series (-X)+Grid.err (-X) ≤ l)
    (h2 : h ≤ Grid.series H-Grid.err H) :
    -X ≤ x ∧ x ≤ H := by
  exact ⟨((Real.le_log_iff_exp_le hl).mpr ((series_bound hX).2.trans h1)).trans hx.1,
    hx.2.trans ((Real.log_le_iff_le_exp hh).mpr (h2.trans (series_bound hH).1))⟩

lemma speed_interval {l h w x v V p q a : ℝ} (hx : x ∈ Icc (Real.log l) (Real.log h))
    (hl : 0 < l) (hh : 0 < h)
    (hv : p ≤ exp (-x)-1-w*v ∧ exp (-x)-1-w*v ≤ q)
    (ha : 0 < a) (hw : a ≤ w) (hV : 0 ≤ V)
    (h1 : 1+q-h⁻¹ ≤ a*V) (h2 : l⁻¹-1-p ≤ a*V) : |v| ≤ V := by
  have hu := Real.exp_le_exp.mpr (neg_le_neg hx.1)
  have hz := Real.exp_le_exp.mpr (neg_le_neg hx.2)
  rw [exp_neg (Real.log l),exp_log hl] at hu
  rw [exp_neg (Real.log h),exp_log hh] at hz
  have hw' := mul_le_mul_of_nonneg_right hw hV
  apply le_of_mul_le_mul_left _ (ha.trans_le hw)
  rw [show w*|v| = |w*v| by rw [abs_mul,abs_of_pos (ha.trans_le hw)],abs_le]
  constructor <;> linarith only [hu,hz,hw',h1,h2,hv.1,hv.2]

lemma insulin_clip {x v : ℝ} (hx : |x| ≤ 465/1000) (hv : |v| ≤ 570/1000)
    (hy : -(7353/10000) ≤ exp (-x)-1-critical27.w*v ∧
      exp (-x)-1-critical27.w*v ≤ 1113/1000) :
    -(7358/10000) ≤ insulin x v ∧ insulin x v ≤ 11134/10000 := by
  have hw : |critical27.w - 256157/100000| ≤ 3/100000 := by
    rw [abs_le]
    constructor <;> linarith only [box27.wl,box27.wu]
  have hf := mul_le_mul hw hv (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at hf
  have he := Real.exp_bound (x := -x) (by rw [abs_neg];linarith) (by decide : 0 < 5)
  have he' := he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (abs_nonneg _) (show |-x| ≤ 465/1000 by rwa [abs_neg]) 5) (by positivity))
  norm_num [Finset.sum_range_succ,Nat.factorial,abs_le] at he'
  unfold insulin
  constructor <;> linarith only [he'.1,he'.2,hf.1,hf.2,hy.1,hy.2]

lemma region_point {r : Region} {x v : ℝ} (hX : 0 < (r.X:ℝ)) (hV : 0 < (r.V:ℝ))
    (hh : r.H ≤ r.X) (hx : -(r.X:ℝ)/1000 ≤ x ∧ x ≤ r.H/1000)
    (hv : |v| ≤ r.V/1000)
    (hc : r.clip = true → -(7358/10000) ≤ insulin x v ∧ insulin x v ≤ 11134/10000) :
    ∃ u w, Point r x v u w := by
  refine ⟨1000*x / r.X,1000*v / r.V,mul_div_cancel₀ _ hX.ne',mul_div_cancel₀ _ hV.ne',
    ?_,?_,hx.1,hx.2,hc⟩
  · rw [abs_div,abs_of_pos hX,div_le_iff₀ hX,abs_le]
    have h1 : (r.H:ℝ) ≤ r.X := by exact_mod_cast hh
    constructor <;> linarith only [hx.1,hx.2,h1]
  rw [abs_div,abs_mul,abs_of_pos hV,div_le_iff₀ hV,abs_of_pos (by norm_num : (0:ℝ) < 1000)]
  linarith only [hv]

end Bio.glucose_insulin_sdm_global_stability.Local
