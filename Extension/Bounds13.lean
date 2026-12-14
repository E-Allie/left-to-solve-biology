import Extension.Mean13

/-! The two variables of the finite enclosure are the exponent and the
maximum normalized secretion H. Every other variable is bounded analytically. -/
open Real Set
namespace Bio.glucose_insulin_sdm_global_stability.UnitOrbit

structure Family (o : UnitOrbit) : Prop where
  ht : o.r*o.τ ≤ 59/40
  he : 977/10000 ≤ o.E
  gl : 203/100 ≤ o.γ
  gu : o.γ ≤ 377/100
  exists_z : ∃ z > 0, o.M*z ≤ 693/10000 ∧ o.H ≤ (1128/100)*(z^o.γ/(1+z^o.γ))

lemma Family.budget {o : UnitOrbit} (h : o.Family) : o.H ≤ 1128/100 := by
  obtain ⟨z,hz,_,h₀⟩ := h.exists_z
  exact h₀.trans (mul_le_of_le_one_right (by norm_num)
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)))

lemma Family.supply {o : UnitOrbit} (h : o.Family)
    {l g m : ℝ} (hl : l ≤ o.H) (hl' : l < 1128/100)
    (hg : g ≤ o.γ) (hm : 693/10000 ≤ m)
    (hp : ((693/10000)/m)^g ≤ l/(1128/100-l)) : o.M ≤ m := by
  obtain ⟨z,hz,hs,hu⟩ := h.exists_z
  have hr : 0 < m := (show (0:ℝ) < 693/10000 by norm_num).trans_le hm
  by_contra! hb
  have h₁ : z < (693/10000)/m := (lt_div_iff₀ hr).mpr
    ((mul_lt_mul_of_pos_left hb hz).trans_le (by rwa [mul_comm]))
  have h₂ : z^o.γ < l/(1128/100-l) := by
    apply (Real.rpow_lt_rpow hz.le h₁ (zero_lt_one.trans_le o.hg)).trans_le
    exact (Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hr).mpr hm) hg).trans hp
  rw [lt_div_iff₀ (sub_pos.mpr hl')] at h₂
  have h₃ := hl.trans hu
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h₃
  linarith only [h₂,h₃]

def single (g m l : ℕ) : Bool :=
  decide (69300^g*(11280000-l)^1000 ≤ l^1000*m^g)

def lower (p x w : ℕ) : Bool :=
  decide (w^1000*1000000^p ≤ x^p*1000000^1000)

noncomputable def val (a : ℕ) : ℝ := (a:ℝ)/1000000
noncomputable def exponent (g : ℕ) : ℝ := (g:ℝ)/1000

lemma val_nonneg (x : ℕ) : 0 ≤ val x := by unfold val;positivity
lemma val_pos {x : ℕ} (h : 0 < x) : 0 < val x := by unfold val;positivity

lemma single_sound {g m l : ℕ} (h : single g m l = true)
    (hm : 69300 ≤ m) (hl : l < 11280000) :
    ((693/10000)/val m)^exponent g ≤ val l/(1128/100-val l) := by
  have hm' : 0 < m := by omega
  have hl' : 0 < 11280000-l := by omega
  have he := (@Tight.rational_power 69300 m l (11280000-l) g 1000 (exponent g)
    hm' hl' (by decide) (by norm_num [exponent])).1.mpr (of_decide_eq_true h)
  rw [show (693/10000)/val m = (↑(69300:ℕ):ℝ)/m by unfold val;push_cast;field_simp;ring]
  refine he.trans_eq ?_
  have h₁ : (l:ℝ) < 11280000 := by exact_mod_cast hl
  rw [Nat.cast_sub hl.le]
  unfold val
  push_cast
  have h2 : 0 < 1128/100-(l:ℝ)/1000000 := by linarith
  have h3 := sub_pos.mpr h₁
  rw [div_eq_div_iff h3.ne' h2.ne']
  ring

lemma lower_sound {p x w : ℕ} (h : lower p x w = true) : val w ≤ val x ^ exponent p := by
  have he := (@Tight.rational_power x 1000000 w 1000000 p 1000 (exponent p)
    (by decide) (by decide) (by decide) (by norm_num [exponent])).2.mpr (of_decide_eq_true h)
  simpa only [val,Nat.cast_ofNat] using he

end Bio.glucose_insulin_sdm_global_stability.UnitOrbit
