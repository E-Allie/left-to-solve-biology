import Full.At

/-!
Map a half-open cell to a nonnegative ray. An upper index of zero
designates a final cell extending to infinity.
-/
namespace Bio.glucose_insulin_sdm_global_stability.Pack

structure Ray where
  left : ℕ
  right : ℕ

noncomputable def at100 (k : ℕ) : ℝ := (k:ℝ)/100

def Ray.has (r : Ray) (x : ℝ) : Prop :=
  at100 r.left ≤ x ∧ (r.right = 0 ∨ x < at100 r.right)

def Ray.a (r : Ray) :=
  if r.right = 0 then add (num r.left) var
  else add (num r.left) (mul (num r.right) var)
def Ray.b (r : Ray) :=
  if r.right = 0 then num 100 else add (num 100) (mul (num 100) var)

theorem Ray.maps {r : Ray} {x : ℝ} (h : r.has x) :
    ∃ t d : ℝ, 0 ≤ t ∧ 0 < d ∧ At t r.a (x*d) ∧ At t r.b d := by
  obtain ⟨hl,hr⟩ := h
  unfold at100 at hl hr
  rw [div_le_iff₀ (by norm_num)] at hl
  by_cases h0 : r.right = 0
  · rw [a,b,if_pos h0,if_pos h0]
    let t := x * 100 - r.left
    refine ⟨t,(100:ℕ),sub_nonneg.mpr hl,by norm_num,?_,At.nat _ _⟩
    have h1 := (At.nat t r.left).plus (At.var t)
    rwa [show (r.left:ℝ) + t = x * ((100:ℕ):ℝ) by norm_num [t]] at h1
  have hh := (lt_div_iff₀ (by norm_num : (0:ℝ)<100)).mp (hr.resolve_left h0)
  rw [a,b,if_neg h0,if_neg h0]
  let t := (x*100-r.left)/(r.right-x*100)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hh).le
  have he : t * (r.right-x*100) = x*100-r.left := div_mul_cancel₀ _ (sub_pos.mpr hh).ne'
  let d : ℝ := ((100:ℕ):ℝ) + ((100:ℕ):ℝ)*t
  refine ⟨t,d,ht,by unfold d;positivity,?_,(At.nat t 100).plus ((At.nat t 100).times (At.var t))⟩
  have h1 := (At.nat t r.left).plus ((At.nat t r.right).times (At.var t))
  rw [show (r.left:ℝ) + r.right * t = x*d by unfold d;push_cast;linarith only [he]] at h1
  exact h1

def chain (f : Ray → Bool) (u : ℕ) : ℕ → List ℕ → Bool
  | l,[] => f ⟨l,u⟩
  | l,k::ks => f ⟨l,k⟩ && chain f u k ks

theorem chain_sound {f : Ray → Bool} {x : ℝ} {l u : ℕ} {ks : List ℕ}
    {P : Prop} (h : chain f u l ks = true)
    (hv : ∀ r, r.has x → f r = true → P)
    (hx : (Ray.mk l u).has x) : P := by
  induction ks generalizing l with
  | nil => exact hv _ hx h
  | cons k ks ih =>
    rw [chain,Bool.and_eq_true] at h
    rcases lt_or_ge x (at100 k) with h1|h1
    · exact hv ⟨l,k⟩ ⟨hx.1,Or.inr h1⟩ h.1
    exact ih h.2 ⟨h1,hx.2⟩

end Bio.glucose_insulin_sdm_global_stability.Pack
