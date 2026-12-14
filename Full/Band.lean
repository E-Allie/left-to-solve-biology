import Full.Bend
import Full.Calibrate

/-! Place the univariate sign tests on the delay-frequency rectangle. -/
open Set Real
namespace Bio.glucose_insulin_sdm_global_stability.Freq
open Pack (Ray at100)
open Tight (Seed)

def bottom (t : Seed) (j : ℕ) : Fixed :=
  (t.D.times (Fixed.ct j)).div (Fixed.ct 100)

structure Band (d : Data) (t : Seed) (j L : ℕ) : Prop where
  start : j ≤ 100
  top : 101 ≤ L
  extent : L ≤ 500
  width : L * (100-j) * 2 ≤ 30000
  shape : d.lengthOK = true
  low : Pack.chain (positive (edge d (bottom t j))) L 0 [L/2] = true
  turn : positive (angle d t.D) ⟨0,L⟩ = true
  left : positive (edge d t.D) ⟨0,99⟩ = true
  middle : positive (bendCell d t.D) ⟨99,101⟩ = true
  right : positive (edge d t.D) ⟨101,L⟩ = true
  tail : ampCheck d ⟨L,0⟩ = true

lemma bottom_small {j : ℕ} {t : Seed} {θ : ℝ} (hs : Small t.D θ) (hj : j ≤ 100) :
    Small (bottom t j) (at100 j*θ) := by
  have hj' : at100 j ≤ 1 := by
    unfold at100
    rw [div_le_iff₀ (by norm_num),one_mul]
    exact_mod_cast hj
  refine ⟨?_,mul_nonneg (by unfold at100;positivity) hs.nn,
    (mul_le_of_le_one_left hs.nn hj').trans hs.hi⟩
  have h100 : (Fixed.ct 100).Holds 100 := by simpa using Fixed.ct_ok 100
  have h := (hs.encloses.times (Fixed.ofNat j)).div h100 (by decide)
  unfold at100
  rw [mul_comm,← mul_div_assoc]
  exact h

lemma Band.turn_bound {d : Data} {t : Seed} {j L : ℕ} (b : Band d t j L)
    {θ x : ℝ} (h : 0 ≤ x) (hx : x ≤ at100 L) (hd : θ ≤ 2) :
    x*θ - x*(at100 j*θ) ≤ π := by
  have hw : (L:ℝ) * (100-(j:ℝ)) * 2 ≤ 30000 := by
    have hh := (Nat.cast_le (α := ℝ)).mpr b.width
    simpa only [Nat.cast_mul,Nat.cast_sub b.start,Nat.cast_ofNat] using hh
  have hj : 0 ≤ 1 - at100 j := by
    have he : (j:ℝ) ≤ 100 := by exact_mod_cast b.start
    unfold at100
    linarith
  calc
    _ = x*(1-at100 j)*θ := by ring
    _ ≤ at100 L*(1-at100 j)*2 :=
      (mul_le_mul_of_nonneg_left hd (mul_nonneg h hj)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hj) (by norm_num))
    _ ≤ 3 := by unfold at100;linarith only [hw]
    _ ≤ π := Real.pi_gt_three.le

lemma Band.upper {d : Data} {t : Seed} {j L : ℕ} (b : Band d t j L)
    {g : Series} (h : Tracks d g) {θ x : ℝ} (hs : Small t.D θ)
    (hz : g.f θ 1 = 0) (hd : HasDerivAt (g.f θ) 0 1)
    (hx : 0 ≤ x) (hx' : x ≤ 5) (hxL : x < at100 L) : 0 ≤ g.f θ x := by
  rcases lt_or_ge x (at100 99) with h₁|h₁
  · exact edge_ok h b.shape hs hx hx' (r := ⟨0,99⟩)
      ⟨by simpa [at100],Or.inr h₁⟩ b.left
  rcases le_or_gt (at100 101) x with h₂|h₂
  · exact edge_ok h b.shape hs hx hx' (r := ⟨101,L⟩) ⟨h₂,Or.inr hxL⟩ b.right
  apply double_min (l := at100 99) (u := at100 101) (by norm_num [at100])
    ⟨h₁,h₂.le⟩ (g.grad θ) (g.curve θ) hz hd
  intro y hy
  exact bend_sound h b.shape hs ((show 0 ≤ at100 99 by norm_num [at100]).trans hy.1.le)
    (hy.2.le.trans (by norm_num [at100])) (r := ⟨99,101⟩) ⟨hy.1.le,Or.inr hy.2⟩ b.middle

theorem Band.covers {d : Data} {t : Seed} {j L : ℕ} (b : Band d t j L)
    {g : Series} (h : Tracks d g) {θ δ x : ℝ} (hs : Small t.D θ)
    (hz : g.f θ 1 = 0) (hd : HasDerivAt (g.f θ) 0 1)
    (hlo : at100 j*θ ≤ δ) (hhi : δ ≤ θ) (hx : 0 ≤ x) : 0 ≤ g.f δ x := by
  rcases le_or_gt (at100 L) x with hstart|hxL
  · exact Freq.tail h b.shape b.tail hstart δ
  have hx' : x ≤ 5 := by
    have he : (L:ℝ) ≤ 500 := by exact_mod_cast b.extent
    unfold at100 at hxL
    linarith
  have hcell : (Ray.mk 0 L).has x := ⟨by simpa [at100],Or.inr hxL⟩
  have h1 : 0 ≤ g.f (at100 j*θ) x := by
    apply Pack.chain_sound b.low _ hcell
    intro r hr hv
    exact edge_ok h b.shape (bottom_small hs b.start) hx hx' hr hv
  exact arc ⟨mul_le_mul_of_nonneg_left hlo hx,mul_le_mul_of_nonneg_left hhi hx⟩
    (b.turn_bound hx hxL.le hs.hi) h1 (b.upper h hs hz hd hx hx' hxL)
    (angle_ok h b.shape hs hx hx' hcell b.turn)

end Bio.glucose_insulin_sdm_global_stability.Freq
