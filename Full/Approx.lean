import Full.Quad
import Full.Lists

/-!
The polynomial weight and the four weighted nonlinear remainders. A
uniform error can be added to the constant term separately at each point.
-/
namespace Bio.glucose_insulin_sdm_global_stability.Local
open Pack (Code At2 num mul add)

structure Polys where
  den : List ℤ
  f : List ℤ
  g : List ℤ
  df : List ℤ
  dg : List ℤ
  err : ℕ

structure Values where
  k : ℝ
  f : ℝ
  g : ℝ
  df : ℝ
  dg : ℝ

def M : ℕ := 10^18
def uUnit : ℕ := M * 1000^3

noncomputable def value (l : List ℤ) (u : ℝ) := Pack.eval (l.map Int.cast) u
noncomputable def weight (b : Polys) (u : ℝ) := value b.den u / M

structure Approx (b : Polys) (u : ℝ) (z : Values) : Prop where
  eq : z.k = weight b u
  f : |M*z.f - value b.f u| ≤ b.err
  g : |M*z.g - value b.g u| ≤ b.err
  df : |M*z.df - value b.df u| ≤ b.err
  dg : |M*z.dg - value b.dg u| ≤ b.err

def poly : List ℤ → Code
  | [] => num 0
  | a::l => add (Pack.lit (Pack.Ball.int a)) (mul (Pack.mon 11) (poly l))
def withErr (l : List ℤ) (ε : ℕ) := add (poly l) (Pack.lit (Pack.near 0 ε))

lemma poly_ok (x y : ℝ) (l : List ℤ) : At2 x y 0 (poly l) (value l x) := by
  induction l with
  | nil =>
    rw [value,List.map_nil,Pack.eval,poly]
    exact At2.zero _ _ _
  | cons c l ih =>
    rw [value,List.map_cons,Pack.eval,poly]
    exact (At2.int x y c).plus ((At2.x_var x y).times ih)

lemma err_ok {x z : ℝ} {l : List ℤ} {ε : ℕ} (h : |M*z-value l x| ≤ ε) (y : ℝ) :
    At2 x y 0 (withErr l ε) (M*z) := by
  have he : (Pack.near 0 ε).Holds (M*z-value l x) := by
    rwa [Pack.near_iff,Int.cast_zero,sub_zero]
  have hv := (poly_ok x y l).plus (At2.const he)
  rwa [add_sub_cancel] at hv

lemma Approx.den {b : Polys} {u : ℝ} {z : Values} (h : Approx b u z) (w : ℝ) :
    At2 u w 0 (poly b.den) (M*z.k) := by
  rw [h.eq,weight,mul_div_cancel₀ _ (show (M:ℝ) ≠ 0 by norm_num [M])]
  exact poly_ok _ _ _

noncomputable def L (z : Values) (x v : ℝ) : Vec :=
  ![z.k*x,z.k*v,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def R (z : Values) (x v : ℝ) : Vec :=
  ![0,0,0,z.k*x^2,z.k*x*v,z.k*v^2,0,0,0,0,0,0,0,0,0,0,0]
noncomputable def N (z : Values) (x v : ℝ) : Vec :=
  ![0,0,0,0,0,0,0,0,x^3*z.f,x^3*z.g,x^2*v*z.df,x^2*v*z.dg,z.k*x^3,z.k*x^2*v,
    z.k*(2*x*v^2-x^3),z.k*v^3,-z.k*x*v^2]

def lw (b : Polys) (r : Region) : Words :=
  let k := mul (poly b.den) (num 1000000)
  let z := num 0
  ![mul k r.Xword,mul k r.Vword,z,z,z,z,z,z,z,z,z,z,z,z,z,z,z]

def rw2 (b : Polys) (r : Region) : Words :=
  let k := mul (poly b.den) (num 1000)
  let z := num 0
  let x := r.Xword
  let v := r.Vword
  ![z,z,z,mul k (mul x x),mul k (mul x v),mul k (mul v v),z,z,z,z,z,z,z,z,z,z,z]

def nw (b : Polys) (r : Region) : Words :=
  let k := poly b.den
  let z := num 0
  let x := r.Xword
  let v := r.Vword
  let a := mul (mul x x) x
  let c := mul (mul x x) v
  let e := mul x (mul v v)
  ![z,z,z,z,z,z,z,z,mul a (withErr b.f b.err),mul a (withErr b.g b.err),
    mul c (withErr b.df b.err),mul c (withErr b.dg b.err),mul k a,mul k c,
    mul k (Pack.sub (mul (num 2) e) a),mul k (mul v (mul v v)),mul (Pack.neg k) e]

def uw (b : Polys) (r : Region) : Words := fun i => add (rw2 b r i) (nw b r i)

end Bio.glucose_insulin_sdm_global_stability.Local
