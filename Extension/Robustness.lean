import Extension.Inward
import SDM.Fits

/-!
Independent relative perturbations of each of the seven model constants.
Every delay between zero and the perturbed upper endpoint is covered.
The widths are mathematical stress tests with no statistical interpretation.
-/
open Set
namespace Bio.glucose_insulin_sdm_global_stability

def Within (e a b : ℝ) : Prop := b ∈ Icc ((1-e)*a) ((1+e)*a)
structure Nearby (m n : Model) (e : ℝ) : Prop where
  a : Within e m.a n.a
  b : Within e m.b n.b
  c : Within e m.c n.c
  d : Within e m.d n.d
  e₀ : Within e m.e n.e
  α : Within e m.α n.α
  γ : Within e m.γ n.γ

def StableBox (m : Model) (T e : ℝ) : Prop :=
  ∀ n : Model, Nearby m n e → ∀ τ, 0 ≤ τ → τ ≤ (1+e)*T → n.CompleteGAS τ

lemma Within.mono {e f a b : ℝ} (h : Within e a b) (ha : 0 < a) (hf : e ≤ f) :
    Within f a b :=
  ⟨(mul_le_mul_of_nonneg_right (sub_le_sub le_rfl hf) ha.le).trans h.1,
   h.2.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hf) ha.le)⟩

lemma StableBox.mono {m : Model} {T e f : ℝ} (h : StableBox m T f)
    (ht : 0 ≤ T) (hf : e ≤ f) : StableBox m T e := by
  intro n k τ hτ hu
  exact h n ⟨k.a.mono m.ha hf,k.b.mono m.hb hf,k.c.mono m.hc hf,
    k.d.mono m.hd hf,k.e₀.mono m.he hf,k.α.mono m.hα hf,k.γ.mono m.hγ hf⟩ τ hτ
    (hu.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hf) ht))

theorem slope_box {m : Model} {T e : ℝ} (he : 0 ≤ e)
    (h : ((1+e)*m.a)*((1+e)*m.d)*((1+e)*m.γ)/4*((1+e)*T) < (1-e)*m.c) :
    StableBox m T e := by
  intro n k τ hτ hT
  apply n.complete_nonneg hτ
  apply n.gas_of_slope hτ
  refine lt_of_le_of_lt ?_ (h.trans_le k.c.1)
  have hp := m.ha
  have hq := m.hd
  have h1 := mul_le_mul k.a.2 k.d.2 n.hd.le (by positivity)
  have h2 := mul_le_mul h1 k.γ.2 n.hγ.le (by positivity)
  exact mul_le_mul (div_le_div_of_nonneg_right h2 (by norm_num)) hT hτ
    (by have := m.hγ;positivity)

theorem box7_19 : StableBox subject7 (101688/10000) (19/100) := by
  apply slope_box (by norm_num)
  norm_num [subject7]

theorem box27_19 : StableBox subject27 (85/4) (19/100) := by
  apply slope_box (by norm_num)
  norm_num [subject27]

theorem box6_19 : StableBox subject6 (33/4) (19/100) := by
  apply slope_box (by norm_num)
  norm_num [subject6]

theorem box8_19 : StableBox subject8 (624999/100000) (19/100) := by
  apply slope_box (by norm_num)
  norm_num [subject8]

theorem box13_10 : StableBox subject13 18 (1/10) := by
  intro m h τ hτ hu
  have hc : m.Corridor := by
    have h₁ := h.a
    have h₂ := h.b.2
    have h₃ := h.c
    have h₄ := h.d
    have h₅ := h.e₀.1
    have h₆ := h.α.1
    have h₇ := h.γ
    simp only [Within,Set.mem_Icc,subject13] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
    constructor <;> linarith only [h₁.1,h₁.2,h₂,h₃.1,h₃.2,h₄.1,h₄.2,h₅,h₆,h₇.1,h₇.2]
  exact hc.stable hτ (hu.trans (by norm_num))

theorem robust_five :
    StableBox subject7 (101688/10000) (1/10) ∧
    StableBox subject27 (85/4) (1/10) ∧
    StableBox subject6 (33/4) (1/10) ∧
    StableBox subject8 (624999/100000) (1/10) ∧
    StableBox subject13 18 (1/10) :=
  ⟨box7_19.mono (by norm_num) (by norm_num),box27_19.mono (by norm_num) (by norm_num),
   box6_19.mono (by norm_num) (by norm_num),box8_19.mono (by norm_num) (by norm_num),box13_10⟩

end Bio.glucose_insulin_sdm_global_stability
