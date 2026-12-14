import SDM.CertifiedShort

/-!
The sharper formal reduction. The remaining local and frequency signs are
discharged by the later matrix certificates.
-/
namespace Bio.glucose_insulin_sdm_global_stability
open Spectral Grid

def Scale.MatrixData {m : Model} (s : Scale m) (d₁ d₂ l u : ℝ) : Prop :=
  ∃ Q : Fin 17 → Fin 17 → ℝ, (∀ i j, Q i j = Q j i) ∧
    (∀ x v : ℝ, (x,v,0) ∈ s.band l u →
      LocalDet (s.loop (le_refl (0:ℝ))) Q s.weight x v) ∧
    ∀ τ : ℝ, ∀ ht : 0 ≤ τ, d₁ ≤ τ → τ ≤ d₂ → ∀ σ : ℝ,
      MinorTest ((s.loop ht).gram Q σ)

def Matrix7 : Prop :=
  critical7.MatrixData 0 critical7.firstDelay (59/100) (161/100)

def Matrix27 : Prop :=
  let τ₀ := critical27.firstDelay
  critical27.MatrixData (82/100*τ₀) (90/100*τ₀) (78/100) (120384/100000) ∧
  critical27.MatrixData (90/100*τ₀) τ₀ (63/100) (1337/1000)

theorem stretch_from_matrices (h7 : Matrix7) (h27 : Matrix27) :
    ThroughCrossing critical7 ∧ ThroughCrossing critical27 := by
  apply stretch_from_certificates
  · exact ⟨by norm_num,by norm_num,curveRange7,h7⟩
  · exact ⟨short_data27, ⟨by norm_num,by norm_num,midRange27,h27.1⟩,
       ⟨by norm_num,by norm_num,curveRange27,h27.2⟩⟩

lemma bracket_critical {m : Model} (s : Scale m) {l u x y : ℝ}
    (hl : 0 < l) (hb : l ≤ s.E.1 ∧ s.E.1 ≤ u)
    (hx : 0 < x) (hw : x ≤ s.w ∧ s.w ≤ y) {a b : ℝ}
    (hd : a ≤ s.phase ∧ s.phase ≤ b) (ha : 0 ≤ a) :
    a/(y*(m.b/l)) ≤ s.firstDelay ∧ s.firstDelay ≤ b/(x*(m.b/u)) := by
  have hA := s.posA
  have hB := m.hb
  have hu := s.eqm.1.trans_le hb.2
  have h₁ : s.A ≤ m.b/l := div_le_div_of_nonneg_left m.hb.le hl hb.1
  have h₂ : m.b/u ≤ s.A := div_le_div_of_nonneg_left m.hb.le s.eqm.1 hb.2
  unfold Scale.firstDelay Scale.speed
  exact ⟨div_le_div₀ s.phase_pos.le hd.1 (mul_pos s.hw s.posA)
    (mul_le_mul hw.2 h₁ hA.le (s.hw.le.trans hw.2)),
    div_le_div₀ (ha.trans (hd.1.trans hd.2)) hd.2 (by positivity)
      (mul_le_mul hw.1 h₂ (by positivity) s.hw.le)⟩

end Bio.glucose_insulin_sdm_global_stability
