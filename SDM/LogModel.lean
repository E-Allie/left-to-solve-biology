import SDM.Equilibrium
import SDM.Scalar

/-! Exact log-glucose change of variables and the global slope estimate. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Model

noncomputable def slope (m : Model) : ℝ := m.a * m.d * m.γ / 4

noncomputable def gain (m : Model) (z : ℝ) : ℝ :=
  m.a * m.d * m.γ * (m.α ^ m.γ * z ^ m.γ) / (m.α ^ m.γ + z ^ m.γ)^2

lemma gain_pos (m : Model) {z : ℝ} (hz : 0 < z) : 0 < m.gain z := by
  have hα := Real.rpow_pos_of_pos m.hα m.γ
  have h := Real.rpow_pos_of_pos hz m.γ
  exact div_pos (mul_pos (mul_pos (mul_pos m.ha m.hd) m.hγ) (mul_pos hα h))
    (pow_pos (add_pos hα h) _)

lemma gain_le (m : Model) {z : ℝ} (hz : 0 < z) : m.gain z ≤ m.slope := by
  have hp := mul_pos (mul_pos m.ha m.hd) m.hγ
  have hn := add_pos (Real.rpow_pos_of_pos m.hα m.γ) (Real.rpow_pos_of_pos hz m.γ)
  unfold gain slope
  rw [div_le_div_iff₀ (pow_pos hn _) (by norm_num)]
  linarith only [mul_nonneg hp.le (sq_nonneg (m.α ^ m.γ - z ^ m.γ))]

lemma gain_cont (m : Model) {g : ℝ} (hg0 : 0 < g) :
    Continuous (fun x => m.gain (g * Real.exp x)) := by
  have hg : Continuous fun x => (g * Real.exp x) ^ m.γ :=
    (continuous_const.mul Real.continuous_exp).rpow_const (fun _ => Or.inr m.hγ.le)
  have hg' (x : ℝ) : m.α ^ m.γ + (g * Real.exp x) ^ m.γ ≠ 0 := by
    have hα := Real.rpow_pos_of_pos m.hα m.γ
    positivity
  exact (continuous_const.mul (continuous_const.mul hg)).div
    ((continuous_const.add hg).pow 2) (fun x => pow_ne_zero _ (hg' x))

lemma response_deriv (m : Model) {g : ℝ} (hg : 0 < g) (x : ℝ) :
    HasDerivAt (fun y => m.a * (m.secretion (g * Real.exp y) - m.secretion g))
      (m.gain (g * Real.exp x)) x := by
  let z := fun y => g * Real.exp y
  have hp (y) : 0 < z y := mul_pos hg (Real.exp_pos y)
  have hz : HasDerivAt z (z x) x := (Real.hasDerivAt_exp x).const_mul g
  have hw : HasDerivAt (fun y => z y ^ m.γ) (m.γ * z x ^ m.γ) x := by
    convert hz.rpow_const (p := m.γ) (Or.inl (hp x).ne') using 1
    rw [Real.rpow_sub_one (hp x).ne']
    field_simp [(hp x).ne']
  have hd := add_pos (Real.rpow_pos_of_pos m.hα m.γ) (Real.rpow_pos_of_pos (hp x) m.γ)
  have he : (fun y => m.a * (m.secretion (g * Real.exp y) - m.secretion g)) =
      fun y => m.a * (m.d * (z y ^ m.γ / (m.α ^ m.γ + z y ^ m.γ)) - m.secretion g) := by
    funext y
    change m.a * (m.secretion (z y) - m.secretion g) = _
    simp only [secretion, hill, max_eq_left (hp y).le]
  rw [he]
  have hh := (((hw.div (hw.const_add (m.α ^ m.γ)) hd.ne').const_mul m.d).sub_const
    (m.secretion g)).const_mul m.a
  convert hh using 1 <;> try rfl
  dsimp only [gain, z]
  ring

noncomputable def osc (m : Model) {g : ℝ} (hg : 0 < g) : Oscillator where
  c := m.c
  L := m.slope
  f x := m.b / g - m.b / (g * Real.exp x)
  k x := m.b / (g * Real.exp x)
  p x := m.a * (m.secretion (g * Real.exp x) - m.secretion g)
  l x := m.gain (g * Real.exp x)
  hc := m.hc
  hL := div_pos (mul_pos (mul_pos m.ha m.hd) m.hγ) (by norm_num)
  f0 := by simp
  p0 := by simp
  df x := by
    have hp := mul_pos hg (Real.exp_pos x)
    have h := ((hasDerivAt_const x m.b).div ((Real.hasDerivAt_exp x).const_mul g)
      hp.ne').const_sub (m.b / g)
    convert h using 1 <;> try rfl
    field_simp [hg.ne', (Real.exp_pos x).ne']
    ring
  dp := m.response_deriv hg
  ck := continuous_const.div (continuous_const.mul Real.continuous_exp)
    (fun x => (mul_pos hg (Real.exp_pos x)).ne')
  cl := m.gain_cont hg
  hk x := div_pos m.hb (mul_pos hg (Real.exp_pos x))
  hl x := m.gain_pos (mul_pos hg (Real.exp_pos x))
  hmax x := m.gain_le (mul_pos hg (Real.exp_pos x))

end Bio.glucose_insulin_sdm_global_stability.Model
