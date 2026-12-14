import SDM.NatPowers

/-! The directed natural-number bounds for the normalized removal rate 1+P. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid

structure Profile (d : Data) {m : Model} (s : Scale m) : Prop where
  exponent : Exponent d m.γ
  rmin : val d.rlo ≤ s.ρ
  rmax : s.ρ ≤ val d.rhi
  low : val d.dlo ≤ m.e/s.A
  high : m.e/s.A ≤ val d.dhi
  edge : d.dhi ≤ unit
  lowerD : 1 ≤ d.dlo
  lowerR : 1/9 ≤ val d.rlo

noncomputable def frac (δ r x : ℝ) := (δ+(1+r-δ)*x)/(1+r*x)

lemma frac_increasing {δ r x y : ℝ} (hδ : δ ≤ 1) (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : x ≤ y) :
    frac δ r x ≤ frac δ r y := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ) (add_nonneg one_pos.le hr))
    (sub_nonneg.mpr hy)
  unfold frac
  rw [div_le_div_iff₀ (by positivity) (by have h0 := hx.trans hy; positivity)]
  linarith only [h]

lemma val_sub {u v : ℕ} (h : v ≤ unit) : val (unit+u-v) = 1+val u-val v := by
  have h1 : v ≤ unit+u := h.trans (Nat.le_add_right _ _)
  unfold val
  rw [Nat.cast_sub h1,Nat.cast_add]
  field_simp [unit_pos.ne']

lemma raw_ratio {b : ℕ} (h : 0 < b) (n w r a : ℕ) :
    (↑(n*b+w*a:ℕ):ℝ)/(↑(unit*b+r*a:ℕ):ℝ) =
      (val n + val w * (a/(b:ℝ))) / (1+val r * (a/(b:ℝ))) := by
  have hp := unit_pos
  have hb : (0:ℝ) < b := Nat.cast_pos.mpr h
  simp only [val,Nat.cast_add,Nat.cast_mul]
  field_simp

lemma Profile.edgeD {d : Data} {m : Model} {s : Scale m} (h : Profile d s) :
    val d.dhi ≤ 1 := by
  rw [val,div_le_iff₀ unit_pos,one_mul,Nat.cast_le]
  exact h.edge

lemma Profile.identity {m : Model} (s : Scale m) {x : ℝ} (hx : 0 ≤ x) :
    1+s.P x = frac (m.e/s.A) s.ρ (x^m.γ) := by
  rcases hx.eq_or_lt with rfl|hx
  · have hr := s.rest
    have he : m.secretion 0 = 0 := by simp [Model.secretion,hill,Real.zero_rpow m.hγ.ne']
    simp only [Scale.P,Model.J,mul_zero,he,zero_div,Real.zero_rpow m.hγ.ne',frac,
      add_zero,div_one]
    field_simp [s.posA.ne']
    linarith
  rw [s.P_formula hx,frac]
  have hb := s.posρ
  have h1 := Real.rpow_pos_of_pos hx m.γ
  have hA := s.posA
  field_simp
  ring

lemma Profile.bounded {d : Data} {m : Model} {s : Scale m} (h : Profile d s)
    {x : ℝ} (hx : 0 ≤ x) : val 1 ≤ 1+s.P x ∧ 1+s.P x ≤ 10 := by
  rw [Profile.identity s hx]
  have ht := Real.rpow_nonneg hx m.γ
  have hd := h.high.trans h.edgeD
  have hu := (val_le.mpr h.lowerD).trans h.low
  have hr := h.lowerR.trans h.rmin
  have hρ := s.posρ
  have hδ := div_pos m.he s.posA
  constructor
  · have hh := frac_increasing hd hρ.le le_rfl ht
    exact hu.trans (by simpa [frac] using hh)
  unfold frac
  rw [div_le_iff₀ (by positivity)]
  linarith only [hd,mul_le_mul_of_nonneg_right hr ht,mul_nonneg hδ.le ht]

lemma Profile.lower_F {d : Data} {m : Model} {s : Scale m} (h : Profile d s) (x : ℕ) :
    val (d.F true x) ≤ 1+s.P (val x) := by
  let a := d.num true x
  let b := d.den true x
  have hb : 0 < b := Data.powerDen h.exponent true x
  have hpos : 0 < unit*b+d.rhi*a := Nat.add_pos_left
    (Nat.mul_pos (by decide : 0 < unit) hb) _
  have he := div_lower (d.dlo*b+(unit+d.rlo-d.dhi)*a) _ hpos
  rw [raw_ratio hb,val_sub h.edge] at he
  apply le_trans he
  rw [Profile.identity s (val_nn x)]
  let t := (a:ℝ)/(b:ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  apply le_trans _ (frac_increasing (h.high.trans h.edgeD) s.posρ.le ht (Data.lower_power h.exponent x))
  unfold frac
  have hρ := s.posρ
  have hd := h.high.trans h.edgeD
  have ha : 1+val d.rlo-val d.dhi ≤ 1+s.ρ-m.e/s.A := by linarith only [h.rmin,h.high]
  have hne : 0 ≤ 1+val d.rlo-val d.dhi := by linarith only [h.edgeD, val_nn d.rlo]
  exact div_le_div₀ (add_nonneg ((val_nn _).trans h.low) (mul_nonneg (hne.trans ha) ht))
    (add_le_add h.low (mul_le_mul_of_nonneg_right ha ht)) (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.rmax ht))

lemma Profile.upper_F {d : Data} {m : Model} {s : Scale m} (h : Profile d s) (x : ℕ) :
    1+s.P (val x) ≤ val (d.F false x) := by
  let a := d.num false x
  let b := d.den false x
  have hb : 0 < b := Data.powerDen h.exponent false x
  have hpos : 0 < unit*b+d.rlo*a := Nat.add_pos_left
    (Nat.mul_pos (by decide : 0 < unit) hb) _
  have hδ := h.low.trans h.high
  have he := div_upper (d.dhi*b+(unit+d.rhi-d.dlo)*a) _ hpos
  rw [raw_ratio hb,val_sub ((val_le.mp hδ).trans h.edge)] at he
  apply le_trans _ he
  rw [Profile.identity s (val_nn x)]
  let t := (a:ℝ)/(b:ℝ)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  apply le_trans (frac_increasing (h.high.trans h.edgeD) s.posρ.le
    (Real.rpow_nonneg (val_nn x) m.γ) (Data.upper_power h.exponent x))
  unfold frac
  have hρ := s.posρ
  have hδ₀ := div_pos m.he s.posA
  have ha : 1+s.ρ-m.e/s.A ≤ 1+val d.rhi-val d.dlo := by linarith only [h.rmax,h.low]
  have hne : 0 ≤ 1+s.ρ-m.e/s.A := by linarith only [h.high,h.edgeD,hρ]
  have hn := val_nn d.rlo
  exact div_le_div₀ (add_nonneg (val_nn d.dhi) (mul_nonneg (hne.trans ha) ht))
    (add_le_add h.high (mul_le_mul_of_nonneg_right ha ht))
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hn ht)) (add_le_add le_rfl (mul_le_mul_of_nonneg_right h.rmin ht))

end Bio.glucose_insulin_sdm_global_stability.Grid
