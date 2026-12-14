import SDM.Pade

/-! Natural number operations for directed bounds. A true direction
rounds down for an upper exclusion, and a false one rounds up for
a lower exclusion. Every quantity stored is nonnegative. -/
namespace Bio.glucose_insulin_sdm_global_stability.Grid

def unit : ℕ := 10000000000

structure Data where
  expN : ℕ
  rlo : ℕ
  rhi : ℕ
  dlo : ℕ
  dhi : ℕ
  μlo : ℕ
  μhi : ℕ
  ticks : ℕ
  n : ℕ

def divide (lo : Bool) (u v : ℕ) : ℕ :=
  if lo then u / v else (v + u - 1) / v

def Data.polyN (d : Data) (y z : ℕ) : ℕ :=
  let b := d.expN
  let a := 100000+b
  let c := 200000-b
  b*a*y*y+2*a*c*y*z+(100000-b)*c*z*z

def Data.polyD (d : Data) (y z : ℕ) : ℕ :=
  200000*((200000-d.expN)*y+(100000+d.expN)*z)*z

def Data.num (d : Data) (lo : Bool) (x : ℕ) : ℕ :=
  x*x*x*(if lo then d.polyD unit x else d.polyN x unit)

def Data.den (d : Data) (lo : Bool) (x : ℕ) : ℕ :=
  unit*unit*unit*(if lo then d.polyN unit x else d.polyD x unit)

def Data.F (d : Data) (lo : Bool) (x : ℕ) : ℕ :=
  let u := d.num lo x
  let v := d.den lo x
  let num := if lo then d.dlo*v+(unit+d.rlo-d.dhi)*u else d.dhi*v+(unit+d.rhi-d.dlo)*u
  let den := unit*v+(if lo then d.rhi else d.rlo)*u
  divide lo (unit*num) den

def clip (v : ℕ) := min (unit*10) (max 1 v)

def Data.mix (d : Data) (lo : Bool) (z y : ℕ) : ℕ :=
  let a := unit - (if lo then d.μhi else d.μlo)
  let b := if lo then d.μlo else d.μhi
  clip (divide lo (a*z+b*y) unit)

def Data.advance (d : Data) (lo : Bool) (base old a : ℕ) : ℕ :=
  let raw := divide lo ((d.ticks*old-unit)*unit) (d.ticks*unit-a)
  if lo then min old (max base raw) else max old (min base raw)

def Data.aux (d : Data) (lo : Bool) (base : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => clip (d.F lo base)
  | k+1 => d.mix lo (d.F lo (x (3*d.n-k))) (d.aux lo base x k)

def Data.weight (d : Data) (lo : Bool) (base : ℕ) (x : ℕ → ℕ) (j : ℕ) :=
  d.aux lo base x (2*d.n-j)

def Data.next (d : Data) (lo : Bool) (base target : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => target
  | j+1 => d.advance lo base (d.next lo base target x j) (d.weight lo base x (j+1))

def Data.row (d : Data) (lo : Bool) (base target : ℕ) : ℕ → ℕ → ℕ
  | 0 => fun j => if j=0 then target else base
  | k+1 => d.next lo base target (d.row lo base target k)

def Data.last (d : Data) (lo : Bool) (base target k : ℕ) : ℕ :=
  d.weight lo base (d.row lo base target k) 0

def Data.accept (d : Data) (lo : Bool) (base target k : ℕ) : Bool :=
  let z := d.last lo base target k * target
  if lo then decide (unit*unit < z) else decide (z < unit*unit)

noncomputable def val (x : ℕ) : ℝ := (x:ℝ)/(unit:ℝ)
noncomputable def Data.beta (d : Data) : ℝ := (d.expN:ℝ)/100000

lemma unit_pos : 0 < (unit:ℝ) := by norm_num [unit]
lemma val_nn (x : ℕ) : 0 ≤ val x := div_nonneg (Nat.cast_nonneg _) unit_pos.le
lemma val_pos {x : ℕ} (h : 0 < x) : 0 < val x := div_pos (Nat.cast_pos.mpr h) unit_pos

lemma val_le {x y : ℕ} : val x ≤ val y ↔ x ≤ y := by
  unfold val
  rw [div_le_div_iff_of_pos_right unit_pos,Nat.cast_le]

lemma cast_div_lower (x y : ℕ) (hy : 0 < y) : (↑(x/y:ℕ) : ℝ) ≤ (x:ℝ)/y := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hy)]
  exact_mod_cast Nat.div_mul_le_self x y

lemma cast_div_upper (x y : ℕ) (hy : 0 < y) : (x:ℝ)/y ≤ (↑((y+x-1)/y:ℕ) : ℝ) := by
  have h := Nat.mod_lt (y+x-1) hy
  have h1 := Nat.div_add_mod (y+x-1) y
  have hle : x ≤ (y+x-1)/y*y := by rw [mul_comm]; omega
  rw [div_le_iff₀ (Nat.cast_pos.mpr hy)]
  exact_mod_cast hle

lemma div_lower (x y : ℕ) (hy : 0 < y) :
    val (divide true (unit*x) y) ≤ (x:ℝ) / y := by
  have h := cast_div_lower (unit*x) y hy
  rw [Nat.cast_mul] at h
  exact (div_le_iff₀ unit_pos).mpr (h.trans_eq (by ring))

lemma div_upper (x y : ℕ) (hy : 0 < y) :
    (x:ℝ) / y ≤ val (divide false (unit*x) y) := by
  have h := cast_div_upper (unit*x) y hy
  rw [Nat.cast_mul] at h
  exact (le_div_iff₀ unit_pos).mpr (le_trans (by ring_nf; exact le_rfl) h)

end Bio.glucose_insulin_sdm_global_stability.Grid
