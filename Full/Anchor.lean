import Full.Tight
import Full.Trig

/-! Precise enclosing points for the critical loop. The phase is located
by the real part of the exact characteristic equation on (0,π). -/
open Real
namespace Bio.glucose_insulin_sdm_global_stability.Tight
open Grid Freq Spectral

lemma phase_cos {m : Model} (s : Scale m) (h : s.Balanced) :
    -Real.cos s.phase = (1-s.w*s.W)/s.K := by
  have hi := congrArg Complex.re (s.phase_identity h)
  simp [Complex.exp_re] at hi
  rw [eq_div_iff s.posK.ne']
  linarith only [hi]

lemma phase_between {m : Model} (s : Scale m) (h : s.Balanced)
    {a b l u k K θ₁ θ₂ p q : ℝ} (hb : Box s a b l u k K)
    (_ha : 0 < a) (hl : 0 < l) (hk : 0 < k) (hu : b*u ≤ 1)
    (hp : p ≤ Real.cos θ₁) (hq : Real.cos θ₂ ≤ q)
    (hmin : 0 < θ₁) (hord : θ₁ ≤ θ₂) (hmax : θ₂ ≤ 3)
    (hx : -p ≤ (1-b*u)/K) (hy : (1-a*l)/k ≤ -q) :
    θ₁ ≤ s.phase ∧ s.phase ≤ θ₂ := by
  have hm := mul_le_mul hb.wl hb.Wl hl.le s.hw.le
  have hM := mul_le_mul hb.wu hb.Wu (hl.le.trans hb.Wl) (s.hw.le.trans hb.wu)
  have hr : 0 ≤ 1-s.w*s.W := sub_nonneg.mpr (hM.trans hu)
  have hr' : 0 ≤ 1-a*l := sub_nonneg.mpr (hm.trans (hM.trans hu))
  have h1 := hx.trans (div_le_div₀ hr (sub_le_sub le_rfl hM) s.posK hb.Ku)
  have h2 := (div_le_div₀ hr' (sub_le_sub le_rfl hm) hk hb.Kl).trans hy
  rw [← phase_cos _ h] at h1 h2
  have ht : s.phase < π := by
    unfold Scale.phase
    linarith only [Real.arctan_pos.mpr s.hw,Real.arctan_pos.mpr (hl.trans_le hb.Wl)]
  have hs : s.phase ∈ Set.Icc (0:ℝ) π := ⟨s.phase_pos.le,ht.le⟩
  have h₁ : θ₁ ∈ Set.Icc (0:ℝ) π := ⟨hmin.le,hord.trans (hmax.trans Real.pi_gt_three.le)⟩
  have h₂ : θ₂ ∈ Set.Icc (0:ℝ) π := ⟨hmin.le.trans hord,hmax.trans Real.pi_gt_three.le⟩
  exact ⟨(Real.strictAntiOn_cos.le_iff_ge hs h₁).mp ((neg_le_neg_iff.mp h1).trans hp),
    (Real.strictAntiOn_cos.le_iff_ge h₂ hs).mp (hq.trans (neg_le_neg_iff.mp h2))⟩

def unit : ℕ := 10^52
noncomputable def low (x r : ℕ) : ℝ := ((x-r:ℕ):ℝ)/unit
noncomputable def high (x r : ℕ) : ℝ := ((x+r:ℕ):ℝ)/unit
def Close (x r : ℕ) (y : ℝ) := low x r ≤ y ∧ y ≤ high x r

structure Seed where
  G : ℕ
  ρ : ℕ
  K : ℕ
  h : ℕ
  w : ℕ
  W : ℕ
  θ : ℕ

def Seed.box {m : Model} (t : Seed) (s : Scale m) :=
  Box s (low t.w 100) (high t.w 100) (low t.W 20) (high t.W 20)
    (low t.K 10) (high t.K 10)

structure Valid {m : Model} (t : Seed) (s : Scale m) : Prop where
  basal : Close t.G 2 s.E.1
  rho : Close t.ρ 1 s.ρ
  box : t.box s
  h2 : Close t.h 10 (Tight.h2 s)
  phase : Close t.θ 500 s.phase

end Bio.glucose_insulin_sdm_global_stability.Tight
