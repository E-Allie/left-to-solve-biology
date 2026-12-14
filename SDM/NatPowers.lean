import SDM.NatEngine

/-! Proofs for each scaled rational power evaluation. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid

structure Exponent (d : Data) (g : ℝ) : Prop where
  pos : 0 < d.expN
  lt : d.expN < 100000
  eqn : g = 3+d.beta

lemma Exponent.bounds {d : Data} {g : ℝ} (h : Exponent d g) : 0 < d.beta ∧ d.beta < 1 := by
  have h1 : 0 < (d.expN:ℝ) := Nat.cast_pos.mpr h.pos
  have h2 : (d.expN:ℝ) < 100000 := by exact_mod_cast h.lt
  unfold Data.beta
  constructor <;> linarith

lemma Data.n_hom {d : Data} {g : ℝ} (h : Exponent d g) (x y : ℕ) (hy : 0 < y) :
    (d.polyN x y:ℝ) = (100000:ℝ)^2*y^2 * Pade.num d.beta ((x:ℝ)/y) := by
  have h1 := h.lt.le
  have h2 : d.expN ≤ 200000 := by omega
  have hp : 0 < (y:ℝ) := Nat.cast_pos.mpr hy
  simp only [Data.polyN,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h1,Nat.cast_sub h2,
    Nat.cast_ofNat,Pade.num,Data.beta]
  field_simp
  ring

lemma Data.d_hom {d : Data} {g : ℝ} (h : Exponent d g) (x y : ℕ) (hy : 0 < y) :
    (d.polyD x y:ℝ) = (100000:ℝ)^2*y^2 * Pade.den d.beta ((x:ℝ)/y) := by
  have h2 : d.expN ≤ 200000 := by have := h.lt; omega
  have hp : 0 < (y:ℝ) := Nat.cast_pos.mpr hy
  simp only [Data.polyD,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h2,Nat.cast_ofNat,
    Pade.den,Data.beta]
  field_simp
  ring

lemma Data.powerDen {d : Data} {g : ℝ} (h : Exponent d g) (lo : Bool) (x : ℕ) :
    0 < d.den lo x := by
  have hb := h.pos
  have hs : 0 < unit := by decide
  have ht : 0 < 200000-d.expN := by have := h.lt;omega
  cases lo <;> simp only [Data.den,Data.polyN,Data.polyD,ite_true,Bool.false_eq_true,ite_false] <;>
    positivity

noncomputable def Data.power (d : Data) (lo : Bool) (x : ℕ) : ℝ :=
  (d.num lo x:ℝ)/(d.den lo x:ℝ)

lemma Data.upper_power {d : Data} {g : ℝ} (h : Exponent d g) (x : ℕ) :
    (val x)^g ≤ d.power false x := by
  have hs : 0 < unit := by decide
  have hn : 0 < g := by rw [h.eqn]; linarith [h.bounds.1]
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · simp [val,Real.zero_rpow hn.ne',power,num]
  have he : d.power false x = val x ^ 3 * (Pade.num d.beta (val x)/Pade.den d.beta (val x)) := by
    simp only [power,num,den,Bool.false_eq_true,ite_false,Nat.cast_mul,n_hom h x unit hs,
      d_hom h x unit hs,val]
    have hp := unit_pos
    field_simp
  rw [he,h.eqn,Real.rpow_add (val_pos hx),Real.rpow_ofNat]
  exact mul_le_mul_of_nonneg_left (Pade.upper h.bounds.1 h.bounds.2 (val_pos hx))
    (pow_nonneg (val_nn x) _)

lemma Data.lower_power {d : Data} {g : ℝ} (h : Exponent d g) (x : ℕ) :
    d.power true x ≤ (val x)^g := by
  have hn : 0 < g := by rw [h.eqn]; linarith [h.bounds.1]
  rcases Nat.eq_zero_or_pos x with rfl|hx
  · simp [val,Real.zero_rpow hn.ne',power,num]
  have he : d.power true x =
      val x ^ 3 * (Pade.den d.beta (val x)⁻¹/Pade.num d.beta (val x)⁻¹) := by
    simp only [power,num,den,ite_true,Nat.cast_mul,n_hom h unit x hx,d_hom h unit x hx,
      val,inv_div]
    have hx' := Nat.cast_pos (α := ℝ) |>.mpr hx
    have hp := unit_pos
    field_simp
  rw [he,h.eqn,Real.rpow_add (val_pos hx),Real.rpow_ofNat]
  exact mul_le_mul_of_nonneg_left (Pade.lower h.bounds.1 h.bounds.2 (val_pos hx))
    (pow_nonneg (val_nn x) _)

end Bio.glucose_insulin_sdm_global_stability.Grid
