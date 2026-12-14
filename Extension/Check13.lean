import Extension.Bounds13

/-!
The exclusion cells are integer-only. The coordinate units are 10⁻³
for the exponent and 10⁻⁶ for the other entries. A split covers its
parent because every real number lies on at least one side of a cut.
-/
namespace Bio.glucose_insulin_sdm_global_stability.UnitOrbit

def cellOK (gl gu lo hi l m t w R a W : ℕ) : Bool :=
  decide (0 < l ∧ l < 11280000 ∧ (l ≤ lo ∨ gu*l ≤ 960000000) ∧
    69300 ≤ m ∧ single gl m l = true ∧
    0 < t ∧ lower gu t w = true ∧ (97700+hi)*t ≤ m*1000000 ∧
    l*w*gu ≤ t*(97700+hi)*1000 ∧ R*1000000 ≤ 97700*1000000+l*w ∧
    0 < R ∧ R ≤ m ∧ R < 1000000 ∧ 0 < a ∧ a ≤ 1000000 ∧
    lower gu a W = true ∧
    (m-R)*(198*1000000-59*R)*1000000 ≤
      (1000000-a)*(80*1000000-59*R)*(1000000-R) ∧
    m*1000000 < 97700*1000000+l*W)

lemma scaled_mean {m R a : ℕ} (hr : R ≤ m) (hu : R < 1000000) (ha : a ≤ 1000000)
    (hc : (m-R)*(198*1000000-59*R)*1000000 ≤
      (1000000-a)*(80*1000000-59*R)*(1000000-R)) :
    (val m-val R)*(2+2*(59/40)-(59/40)*val R) ≤
      (1-val a)*(2-(59/40)*val R)*(1-val R) := by
  have h1 : 59*R ≤ 80*1000000 := by omega
  have h2 : 59*R ≤ 198*1000000 := by omega
  have h := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast [Nat.cast_sub hr,Nat.cast_sub h2,Nat.cast_sub h1,Nat.cast_sub ha,
    Nat.cast_sub hu.le] at h
  unfold val
  linarith only [h]

set_option maxHeartbeats 1500000 in
lemma cell_sound {o : UnitOrbit} (h : o.Family)
    {gl gu lo hi l m t w R a W : ℕ}
    (hg : exponent gl ≤ o.γ) (hp : o.γ ≤ exponent gu)
    (hlo : val lo ≤ o.H) (hhi : o.H ≤ val hi)
    (hc : cellOK gl gu lo hi l m t w R a W = true) : o.γ*o.H ≤ 96/100 := by
  unfold cellOK at hc
  obtain ⟨hl,hu,hu',hm,hp₀,ht,hw,htm,hk,hR,hr,hrm,hr',ha,ha',hW,hv,hf⟩ :=
    of_decide_eq_true hc
  by_contra! hb
  have hL : val l ≤ o.H := by
    rcases hu' with h'|h'
    · unfold val at *
      exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h') (by norm_num)) hlo
    by_contra! hi'
    have H : (gu:ℝ)*l ≤ 960000000 := by exact_mod_cast h'
    have hh := mul_le_mul hp hi'.le o.hh.le ((zero_le_one.trans o.hg).trans hp)
    unfold val exponent at hh
    linarith only [H,hh,hb]
  have hm₀ : 693/10000 ≤ val m := by
    unfold val
    linarith only [show (69300:ℝ) ≤ m by exact_mod_cast hm]
  have hm₁ := h.supply hL
    (by unfold val;linarith only [show (l:ℝ) < 11280000 by exact_mod_cast hu])
    hg hm₀ (single_sound hp₀ hm hu)
  have ht₀ : (977/10000+val hi)*val t ≤ val m := by
    have ht₁ : (97700+(hi:ℝ))*t ≤ m*1000000 := by exact_mod_cast htm
    unfold val
    linarith only [ht₁]
  have hk₀ : val l*val w*exponent gu ≤ val t*(977/10000+val hi) := by
    have hk₁ : (l:ℝ)*w*gu ≤ t*(97700+(hi:ℝ))*1000 := by exact_mod_cast hk
    unfold val exponent
    linarith only [hk₁]
  have hR₀ : val R ≤ 977/10000+val l*val w := by
    have hR₁ : (R:ℝ)*1000000 ≤ 97700*1000000+l*w := by exact_mod_cast hR
    unfold val
    linarith only [hR₁]
  have hlim := o.improved hm₁ h.he hL hhi hp (val_pos hl) (val_pos ht) (lower_sound hw)
    (val_nonneg w) ht₀ hk₀ hR₀
  have h1 : val R < 1 := by
    unfold val
    linarith only [show (R:ℝ) < 1000000 by exact_mod_cast hr']
  have h2 : val R ≤ val m := by
    unfold val
    exact div_le_div_of_nonneg_right (by exact_mod_cast hrm) (by norm_num)
  have hy := o.mean_bound h.ht (val_pos hr) h1 h2 (by norm_num) (scaled_mean hrm hr' ha' hv)
  have hx := o.necessary hlim (val_pos hr) h1 h2 hp hL (val_nonneg l) (val_pos ha)
    (val_nonneg W) (lower_sound hW) hy
  have hf₀ : (m:ℝ)*1000000 < 97700*1000000+l*W := by exact_mod_cast hf
  unfold val at hx hm₁
  linarith only [hf₀,hx,hm₁,h.he]

inductive Tree where
  | done
  | cell (l m t w R a W : ℕ)
  | gamma (c : ℕ) (left right : Tree)
  | level (c : ℕ) (left right : Tree)

def Tree.test (gl gu lo hi : ℕ) : Tree → Bool
  | .done => decide (gu*hi ≤ 960000000)
  | .cell l m t w R a W => cellOK gl gu lo hi l m t w R a W
  | .gamma c x y => x.test gl c lo hi && y.test c gu lo hi
  | .level c x y => x.test gl gu lo c && y.test gl gu c hi

lemma Tree.sound {o : UnitOrbit} (h : o.Family)
    {gl gu lo hi : ℕ} (hg : exponent gl ≤ o.γ) (hp : o.γ ≤ exponent gu)
    (hlo : val lo ≤ o.H) (hhi : o.H ≤ val hi) (tr : Tree)
    (hc : tr.test gl gu lo hi = true) : o.γ*o.H ≤ 96/100 := by
  induction tr generalizing gl gu lo hi with
  | done =>
    simp only [test,decide_eq_true_eq] at hc
    have ht := mul_le_mul hp hhi o.hh.le ((zero_le_one.trans o.hg).trans hp)
    have he : (gu:ℝ)*hi ≤ 960000000 := by exact_mod_cast hc
    unfold exponent val at ht
    linarith only [ht,he]
  | cell => exact cell_sound h hg hp hlo hhi hc
  | gamma c x y ix iy =>
    simp only [test,Bool.and_eq_true] at hc
    exact (le_total o.γ (exponent c)).elim (fun h' => ix hg h' hlo hhi hc.1)
      (fun h' => iy h' hp hlo hhi hc.2)
  | level c x y ix iy =>
    simp only [test,Bool.and_eq_true] at hc
    exact (le_total o.H (val c)).elim (fun h' => ix hg hp hlo h' hc.1)
      (fun h' => iy hg hp h' hhi hc.2)

end Bio.glucose_insulin_sdm_global_stability.UnitOrbit
