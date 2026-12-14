import SDM.Linear

/-!
A scalar second-order system obtained by using log glucose and its
velocity. The delayed force is monotone, with globally bounded slope.
-/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability
open Steps

/-- The derivatives of f and p are k and l, respectively. -/
structure Oscillator where
  c : ℝ
  L : ℝ
  f : ℝ → ℝ
  k : ℝ → ℝ
  p : ℝ → ℝ
  l : ℝ → ℝ
  hc : 0 < c
  hL : 0 < L
  f0 : f 0 = 0
  p0 : p 0 = 0
  df : ∀ x, HasDerivAt f (k x) x
  dp : ∀ x, HasDerivAt p (l x) x
  ck : Continuous k
  cl : Continuous l
  hk : ∀ x, 0 < k x
  hl : ∀ x, 0 < l x
  hmax : ∀ x, l x ≤ L

namespace Oscillator

lemma cf (o : Oscillator) : Continuous o.f := continuous_iff_continuousAt.mpr fun x => (o.df x).continuousAt
lemma cp (o : Oscillator) : Continuous o.p := continuous_iff_continuousAt.mpr fun x => (o.dp x).continuousAt
lemma mf (o : Oscillator) : StrictMono o.f :=
  strictMono_of_deriv_pos fun x => (o.df x).deriv.symm ▸ o.hk x
lemma mp (o : Oscillator) : StrictMono o.p :=
  strictMono_of_deriv_pos fun x => (o.dp x).deriv.symm ▸ o.hl x

lemma fp_nn (o : Oscillator) (x : ℝ) : 0 ≤ o.f x * o.p x := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg (o.f0 ▸ o.mf.monotone hx) (o.p0 ▸ o.mp.monotone hx)
  · exact mul_nonneg_of_nonpos_of_nonpos (o.f0 ▸ o.mf.monotone hx) (o.p0 ▸ o.mp.monotone hx)

lemma lip (o : Oscillator) (x y : ℝ) : (o.p x - o.p y) ^ 2 ≤ o.L ^ 2 * (x - y) ^ 2 := by
  have H {x y : ℝ} (h : y < x) : (o.p x - o.p y) ^ 2 ≤ o.L ^ 2 * (x - y) ^ 2 := by
    obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope o.p o.l h o.cp.continuousOn
      (fun z _ => o.dp z)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sub_nonneg.mpr (o.mp.monotone h.le))
      ((div_le_iff₀ (sub_pos.mpr h)).mp (hz ▸ o.hmax z)) 2
  rcases lt_trichotomy x y with h | rfl | h
  · rw [← neg_sq (o.p x - o.p y), ← neg_sq (x - y), neg_sub, neg_sub]
    exact H h
  · simp
  exact H h

end Oscillator
end Bio.glucose_insulin_sdm_global_stability
