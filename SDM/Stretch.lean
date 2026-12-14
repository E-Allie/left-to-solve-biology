import SDM.Hopf
import SDM.Uniqueness

/-!
Explicit interface to the computer-assisted part of the proof. In this
file the interval claims are hypotheses of stretch_from_certificates.
The kernel proof of the original fitted targets does not need them.
-/
open Set
namespace Bio.glucose_insulin_sdm_global_stability
open Spectral
namespace Scale

lemma RangeData.mono {m : Model} {s : Scale m} {τ t l u : ℝ}
    (h : s.RangeData t l u) (ht : τ ≤ t) : s.RangeData τ l u := by
  obtain ⟨a,T,h₁,h₂,h₃⟩ := h
  exact ⟨a,T,h₁,(mul_le_mul_of_nonneg_left ht s.posA.le).trans h₂,h₃⟩

noncomputable def weight {m : Model} (s : Scale m) (x : ℝ) :=
  (1+s.ρ*Real.exp (m.γ*x))^2

lemma weight_pos {m : Model} (s : Scale m) (x : ℝ) : 0 < s.weight x :=
  sq_pos_of_pos (add_pos one_pos (mul_pos s.posρ (Real.exp_pos _)))

/-- The array and scalar sign conditions for one closed delay interval.
The state domain constrains position and velocity. Its third coordinate
is immaterial because it has been eliminated in LocalDet. -/
def LongData {m : Model} (s : Scale m) (d₁ d₂ l u : ℝ) : Prop :=
  0 < l ∧ 0 < u ∧ s.RangeData d₂ l u ∧
  ∃ Q : Fin 17 → Fin 17 → ℝ, (∀ i j, Q i j = Q j i) ∧
    (∀ x v : ℝ, (x,v,0) ∈ s.band l u →
      LocalDet (s.loop (le_refl (0:ℝ))) Q s.weight x v) ∧
    ∀ τ : ℝ, ∀ ht : 0 ≤ τ, d₁ ≤ τ → τ ≤ d₂ → ∀ σ : ℝ,
      MinorTest ((s.loop ht).gram Q σ)

def ShortData {m : Model} (s : Scale m) (d₂ l u r : ℝ) : Prop :=
  0 < l ∧ 0 < u ∧ s.RangeData d₂ l u ∧ (-r ≤ Real.log l ∧ Real.log u ≤ r) ∧
  (∀ x, |x| ≤ r → x ≠ 0 →
    2 * (((1-Real.exp (-x))-x)^2 + s.K^2 * (s.feedback x-x)^2) < (1/5:ℝ)^2*x^2) ∧
  (∀ τ : ℝ, ∀ ht : 0 ≤ τ, τ ≤ d₂ → ∀ σ : ℝ, (1/5:ℝ) ≤ ‖(s.loop ht).char σ‖)

theorem LongData.gas {m : Model} {s : Scale m} {d₁ d₂ l u τ : ℝ}
    (h : s.LongData d₁ d₂ l u) (ht : 0 ≤ τ) (ha : d₁ ≤ τ) (hb : τ ≤ d₂) : m.GAS τ := by
  obtain ⟨hl,hu,hr,Q,hq,hx,hf⟩ := h
  have hlocal (x v : ℝ) (hmem : (x,v,0) ∈ s.band l u) :
      LocalDet (s.loop ht) Q s.weight x v := hx x v hmem
  apply s.gas_of_matrix ht hl hu (s.enclosed_of_data ht (hr.mono hb)) Q
    ((s.loop ht).frequency_of_minors hq (hf τ ht ha hb))
  · rintro ⟨x,v,r⟩ hm
    exact ((s.loop ht).local_sign hq (s.weight_pos x) (hlocal x v hm) r).1
  · rintro ⟨x,v,r⟩ hm
    exact ((s.loop ht).local_sign hq (s.weight_pos x) (hlocal x v hm) r).2

theorem ShortData.gas {m : Model} {s : Scale m} {d₂ l u r τ : ℝ}
    (h : s.ShortData d₂ l u r) (ht : 0 ≤ τ) (hb : τ ≤ d₂) : m.GAS τ := by
  obtain ⟨hl,hu,hr,hlog,hx,hf⟩ := h
  exact s.gas_of_short ht hl hu (s.enclosed_of_data ht (hr.mono hb)) hlog (hf τ ht hb) hx

end Scale

def Certificate7 : Prop :=
  critical7.LongData 0 critical7.firstDelay (59/100) (161/100)

def Certificate27 : Prop :=
  let τ₀ := critical27.firstDelay
  critical27.ShortData (82/100*τ₀) (966/1000) (1034/1000) (35/1000) ∧
  critical27.LongData (82/100*τ₀) (90/100*τ₀) (78/100) (120384/100000) ∧
  critical27.LongData (90/100*τ₀) τ₀ (63/100) (1337/1000)

def ThroughCrossing {m : Model} (s : Scale m) : Prop :=
  (0 < s.firstDelay ∧ s.Imaginary s.firstDelay s.w ∧
    ∀ τ r : ℝ, 0 ≤ τ → 0 < r → s.Imaginary τ r → r = s.w ∧ s.firstDelay ≤ τ) ∧
  (∀ τ, 0 ≤ τ → τ ≤ s.firstDelay → m.GAS τ) ∧
  (∀ τ, 0 ≤ τ → τ ≤ s.firstDelay → m.CompleteGAS τ)

lemma crossing_of_gas {m : Model} (s : Scale m) (h : s.Balanced)
    (hgas : ∀ τ, 0 ≤ τ → τ ≤ s.firstDelay → m.GAS τ) : ThroughCrossing s :=
  ⟨crossings _ _ h, hgas,fun τ ht hu => m.complete_nonneg ht (hgas τ ht hu)⟩

theorem stretch_from_certificates (h7 : Certificate7) (h27 : Certificate27) :
    ThroughCrossing critical7 ∧ ThroughCrossing critical27 := by
  constructor
  · exact crossing_of_gas critical7 balanced7 (fun _ ht hu => Scale.LongData.gas h7 ht ht hu)
  · apply crossing_of_gas critical27 balanced27
    intro τ ht hu
    obtain ⟨hs,hm,hl⟩ := h27
    rcases le_total τ (82/100*critical27.firstDelay) with h|h
    · exact hs.gas ht h
    rcases le_total τ (90/100*critical27.firstDelay) with h'|h'
    · exact hm.gas ht h h'
    exact hl.gas ht h' hu

end Bio.glucose_insulin_sdm_global_stability
