import Full.Contact

/-!
Construct the exact symmetric matrix from its free entries. Only the
upper triangular entries of the input R are used. Apart from the fixed
zeros and -1, the two head rows impose eleven real equations.
-/
open Complex Matrix
namespace Bio.glucose_insulin_sdm_global_stability.Touch
open Spectral

abbrev Coeff := Fin 17 → Fin 17 → ℝ

noncomputable def c (p : Loop) : ℝ := p.W^2/(1+p.W^2)
noncomputable def d (p : Loop) : ℝ := p.θ+p.W/(1+p.W^2)
noncomputable def zr (R : Coeff) : ℝ := R 0 8 + R 1 10
noncomputable def zi (p : Loop) (R : Coeff) : ℝ :=
  zr R * (c p - p.w*d p)/(p.w + d p + p.w*c p)
noncomputable def pr (p : Loop) (R : Coeff) : ℝ := zr R - p.w * zi p R
noncomputable def pi' (p : Loop) (R : Coeff) : ℝ := zi p R + p.w * zr R
noncomputable def q07 (p : Loop) (R : Coeff) : ℝ :=
  -4*(-R 1 3 - R 1 3/2 + zi p R/2 + p.b₂*pi' p R)/3
noncomputable def q17 (p : Loop) (R : Coeff) : ℝ :=
  -4*(zr R/2 + p.b₂*pr p R)/3

noncomputable def head₀ (p : Loop) (R : Coeff) : Fin 17 → ℝ :=
  ![0,0,0,0,-R 1 3,-R 1 4,-R 1 4 + q17 p R/2,q07 p R,R 0 8,
    -pr p R - R 1 11,R 0 10,R 0 11,(R 0 14 - R 1 13)/3,R 0 13,R 0 14,
    -R 1 16/3,R 0 16]

noncomputable def head₁ (p : Loop) (R : Coeff) : Fin 17 → ℝ :=
  ![0,0,0,R 1 3,R 1 4,0,-q07 p R/2,q17 p R,R 0 10 - zi p R,
    pi' p R + R 0 11,R 1 10,R 1 11,(R 1 14 + R 0 13)/3,R 1 13,R 1 14,
    R 0 16/3,R 1 16]

noncomputable def witness (p : Loop) (R : Coeff) : Coeff := fun i j =>
  if i = 0 then head₀ p R j else if j = 0 then head₀ p R i else
  if i = 1 then head₁ p R j else if j = 1 then head₁ p R i else
  if i = 2 ∧ j = 2 then -1 else R (min i j) (max i j)

lemma symmetric (p : Loop) (R : Coeff) : ∀ i j, witness p R i j = witness p R j i := by
  intro i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0 <;> simp [witness,hj]
  by_cases hj : j = 0
  · subst j
    simp [witness,hi]
  by_cases hk : i = 1
  · subst i
    by_cases hl : j = 1 <;> simp [witness,hj,hl]
  by_cases hl : j = 1
  · subst j
    simp [witness,hi,hk]
  simp only [witness,hi,hj,hk,hl,ite_false,min_comm i j,max_comm i j,and_comm]

lemma row₀ (p : Loop) (R : Coeff) (j : Fin 17) : witness p R 0 j = head₀ p R j := by
  simp [witness]

lemma row₁ (p : Loop) (R : Coeff) (j : Fin 17) : witness p R 1 j = head₁ p R j := by
  by_cases hj : j = 0
  · subst j
    rfl
  simp [witness,hj]

lemma slope_formula (p : Loop) :
    slope p = ↑(c p - p.w*d p) + I * ↑(p.w + d p + p.w*c p) := by
  have hc : dC p = ↑(c p) + I*↑(p.W/(1+p.W^2):ℝ) := by
    have hn : 1+I*(p.W:ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    have hp : 1+(p.W:ℂ)^2 ≠ 0 := by
      exact_mod_cast (show 1+p.W^2 ≠ 0 from ne_of_gt (by positivity))
    unfold dC c t₀
    push_cast
    field_simp
    linear_combination -↑p.W ^ 2 * I_sq
  unfold slope
  rw [dB,hc,U]
  unfold d
  push_cast
  linear_combination (↑p.w * ((↑p.θ : ℂ)+↑p.W/(1+↑p.W^2))) * I_sq

lemma zof (p : Loop) (R : Coeff) :
    Z (witness p R) = ↑(zr R) + I * ↑(zi p R) := by
  apply Complex.ext <;> simp [Z,g,row₀,row₁,head₀,head₁,zr]

lemma zi_contact (p : Loop) (R : Coeff) : (Z (witness p R) * slope p).re = 0 := by
  have hp := p.hw
  have hq : 0 < d p := add_pos_of_nonneg_of_pos p.hθ (div_pos p.hW (by positivity))
  have hc : 0 ≤ c p := by unfold c; positivity
  have hu : 0 < p.w + d p + p.w*c p := by positivity
  rw [zof,slope_formula]
  simp
  unfold zi
  rw [div_mul_cancel₀ _ hu.ne',sub_self]

set_option maxHeartbeats 1500000 in
theorem exact_rows (p : Loop) (R : Coeff) : Equations p (witness p R) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,zi_contact p R⟩
  all_goals
    try rw [zof]
    apply Complex.ext <;>
      simp [g,row₀,row₁,head₀,head₁,q07,q17,pr,pi',U,zr] <;> ring

theorem double_zero {m : Model} (s : Scale m) (h : s.Balanced) (R : Coeff) :
    let p := s.loop s.first_pos.le
    (p.gram (witness p R) 1).det = 0 ∧
      HasDerivAt (fun x => (p.gram (witness p R) x).det.re) 0 1 :=
  contact (symmetric _ R) (root_of_balanced s h) (exact_rows _ R)

end Bio.glucose_insulin_sdm_global_stability.Touch
