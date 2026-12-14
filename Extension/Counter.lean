import Extension.AllDelays
import Full.Trig

/-!
A sufficient test for instability at a single delay, with a proposed
physical frequency below the first crossing frequency. This avoids any
numerical solution of the characteristic equation in the certificate.
-/
open Real Set
namespace Bio.glucose_insulin_sdm_global_stability
namespace Scale
variable {m : Model} (s : Scale m)

lemma faster (h : s.Balanced) {ω : ℝ}
    (ht : (1+(ω/s.A)^2)*(1+(ω/m.c)^2) < s.K^2) :
    ω < s.speed := by
  by_contra! hn
  have h₁ : s.w ≤ ω/s.A := (le_div_iff₀ s.posA).mpr hn
  have h₂ : s.W ≤ ω/m.c := div_le_div_of_nonneg_right hn m.hc.le
  have hu := div_pos s.posSpeed m.hc
  have hw := s.hw
  have hW : 0 < s.W := hu
  exact ht.not_ge (h.ge.trans (mul_le_mul (add_le_add le_rfl
    (pow_le_pow_left₀ hw.le h₁ 2)) (add_le_add le_rfl (pow_le_pow_left₀ hW.le h₂ 2))
      (by positivity) (by positivity)))

lemma excess (h : s.Balanced) {τ ω : ℝ} (ht : 0 < τ) (hh : 0 < ω)
    (hf : (1+(ω/s.A)^2)*(1+(ω/m.c)^2) < s.K^2)
    (hc : s.K*cos (ω*τ) < ω/s.A*(ω/m.c)-1) : s.firstDelay < τ := by
  have hn := s.faster h hf
  have h₁ : ω/s.A ≤ s.w := (div_le_iff₀ s.posA).mpr hn.le
  have h₂ : ω/m.c ≤ s.W := div_le_div_of_nonneg_right hn.le m.hc.le
  have h₃ := mul_le_mul h₁ h₂ (div_pos hh m.hc).le s.hw.le
  have h₄ : cos (ω*τ) < cos s.phase := by
    have he := (eq_div_iff s.posK.ne').mp (Tight.phase_cos s h)
    apply lt_of_mul_lt_mul_left _ s.posK.le
    linarith only [h₃,he,hc]
  have h₅ : s.phase < ω*τ := by
    by_contra! hle
    have hp : s.phase ≤ π := by
      unfold phase
      linarith only [Real.arctan_pos.mpr s.hw,
        Real.arctan_pos.mpr (show 0 < s.W from div_pos s.posSpeed m.hc)]
    exact h₄.not_ge (Real.cos_le_cos_of_nonneg_of_le_pi (mul_pos hh ht).le hp hle)
  rw [firstDelay,div_lt_iff₀ s.posSpeed,mul_comm τ]
  exact h₅.trans (mul_lt_mul_of_pos_right hn ht)

theorem outside {τ ω l u k K v : ℝ}
    (hg : l ≤ s.E.1 ∧ s.E.1 ≤ u) (hk : 1 < k)
    (hK : k ≤ s.K ∧ s.K ≤ K) (ht : 0 < τ) (hw : 0 < ω)
    (hv : 0 ≤ v) (hc : cos (ω*τ) ≤ v)
    (ha : (1+(ω*u/m.b)^2)*(1+(ω/m.c)^2) < k^2)
    (hb : K*v < ω*l/m.b*(ω/m.c)-1) : ¬s.Stable τ := by
  have hK' := hk.trans_le hK.1
  let t := s.critical hK'
  have hT := s.critical_balanced hK'
  suffices h : t.firstDelay < τ from t.unstable_after hT h
  apply t.excess hT ht hw
  · change (1+(ω/(m.b/s.E.1))^2)*(1+(ω/m.c)^2) < s.K^2
    rw [div_div_eq_mul_div]
    apply lt_of_le_of_lt _ (ha.trans_le (pow_le_pow_left₀ (zero_le_one.trans hk.le) hK.1 2))
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (pow_le_pow_left₀ (div_pos (mul_pos hw s.eqm.1) m.hb).le
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg.2 hw.le) m.hb.le) 2))
      (by positivity)
  change s.K*cos (ω*τ) < ω/(m.b/s.E.1)*(ω/m.c)-1
  rw [div_div_eq_mul_div]
  apply lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hc s.posK.le).trans
    (mul_le_mul_of_nonneg_right hK.2 hv))
  exact hb.trans_le (sub_le_sub (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg.1 hw.le) m.hb.le)
    (div_pos hw m.hc).le) le_rfl)

end Scale

theorem box_fails {m n : Model} {τ e T : ℝ} (h : Nearby m n e)
    (ht : 0 ≤ τ) (hu : τ ≤ (1+e)*T) (hbad : ¬(baseScale n).Stable τ) :
    ¬StableBox m T e := fun hs => hbad (((hs _ h τ ht hu).1.2 _ (baseScale n).eqm).1)

end Bio.glucose_insulin_sdm_global_stability
