import SDM.Loop

/-! The seventeen real features and the six-column Fourier matrix. -/
open Set Filter Topology
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

noncomputable def Loop.rows (p : Loop) : Fin 17 → Row (Fin 6) :=
  ![[(1,false,0,0)],
    [(1,false,0,1)],
    [(1,false,0,0),(1,false,0,2)],
    [(1,false,1,0)],
    [(1/2,false,1,1)],
    [(1,false,2,0)],
    [(1,false,1,0),(1/2,false,1,2),(-1,false,2,0)],
    [(1/2,false,1,1),(1/2,false,2,1)],
    [(-1,false,0,0),(-p.w,false,0,1),(1/2,false,1,0),(-p.K,true,5,0)],
    [(-1,false,0,0),(-p.b₂,false,1,0),(1,false,5,0),(p.W,false,5,1)],
    [(-1,false,0,1),(-p.w,false,0,2),(1/2,false,1,1),(-p.K,true,5,1)],
    [(-1,false,0,1),(-p.b₂,false,1,1),(1,false,5,1),(p.W,false,5,2)],
    [(1,false,3,0)],
    [(1/3,false,3,1)],
    [(1/3,false,3,2)],
    [(1,false,4,0)],
    [(1/3,false,4,1)]]

noncomputable def Loop.feature (p : Loop) (z : ℝ × ℝ × ℝ) : Fin 17 → ℝ :=
  let x := z.1
  let v := z.2.1
  let R := z.2.2
  ![x,v,R,x^2,x*v,v^2,x*R,v*R,p.f x-x+x^2/2,p.h x-x-p.b₂*x^2,
    (deriv p.f x-1+x)*v,(deriv p.h x-1-2*p.b₂*x)*v,
    x^3,x^2*v,2*x*v^2+x^2*(R-x),v^3,v^2*(R-x)]

noncomputable def Loop.columns (p : Loop) (σ : ℝ) (z : Fin 6 → ℂ) : Fin 17 → ℂ :=
  let a := Complex.I * σ
  let B := -(1+p.w*a)*z 0 + z 1/2 - p.K*Complex.exp (-a*p.θ)*z 5
  let C := -z 0 - p.b₂*z 1 + (1+p.W*a)*z 5
  ![z 0,a*z 0,(1+a^2)*z 0,z 1,a*z 1/2,z 2,
    (1+a^2/2)*z 1-z 2,a*(z 2+z 1)/2,B,C,a*B,a*C,
    z 3,a*z 3/3,a^2*z 3/3,z 4,a*z 4/3]

set_option maxHeartbeats 1200000 in
lemma Loop.fourier_identity (p : Loop) (σ : ℝ) (z : Fin 6 → ℂ) :
    (fun i => symbol (p.rows i) (wave p.θ σ z)) = p.columns σ z := by
  funext i
  fin_cases i <;> norm_num [symbol,rows,columns,wave] <;> ring

lemma dPower {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    deriv (fun t => f t ^ n) = fun t => (n:ℝ) * f t ^ (n-1) * deriv f t := by
  funext t
  exact ((diff_smooth hf t).hasDerivAt.pow n).deriv

lemma d2Power {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    deriv (deriv (fun t => f t ^ n)) = fun t =>
      (n:ℝ) * ((n-1 : ℕ) * f t ^ (n-2) * deriv f t) * deriv f t +
        (n:ℝ)*f t^(n-1)*deriv (deriv f) t := by
  rw [dPower hf n]
  funext t
  have h := (diff_smooth hf t).hasDerivAt
  have h' := (diff_smooth (smooth_D hf) t).hasDerivAt
  have he := (((h.pow (n-1)).const_mul (n:ℝ)).mul h').deriv
  rw [show n-1-1=n-2 by omega] at he
  exact he

lemma Curve.dEqX {p : Loop} (u : Curve p) (t : ℝ) :
    p.w * deriv (deriv u.x) t =
      -(deriv p.f (u.x t) * deriv u.x t) - p.K * deriv u.j (t-p.θ) := by
  have ha := ((diff_smooth (smooth_D u.sx) t).hasDerivAt.const_mul p.w).deriv
  have he : (fun s => p.w * deriv u.x s) =
      (fun s => -p.f (u.x s) - p.K * u.j (s-p.θ)) := funext u.eqx
  have h1 := (diff_smooth p.cf (u.x t)).hasDerivAt.comp t
    (diff_smooth u.sx t).hasDerivAt
  have h2 := (diff_smooth u.sj (t-p.θ)).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const p.θ)
  rw [← ha,he]
  simpa only [mul_one] using! (h1.neg.sub (h2.const_mul p.K)).deriv

lemma Curve.dEqJ {p : Loop} (u : Curve p) (t : ℝ) :
    p.W * deriv (deriv u.j) t =
      deriv p.h (u.x t) * deriv u.x t - deriv u.j t := by
  have ha := ((diff_smooth (smooth_D u.sj) t).hasDerivAt.const_mul p.W).deriv
  have he : (fun s => p.W * deriv u.j s) =
      (fun s => p.h (u.x s) - u.j s) := funext u.eqj
  have h1 := (diff_smooth p.ch (u.x t)).hasDerivAt.comp t
    (diff_smooth u.sx t).hasDerivAt
  rw [← ha,he]
  exact (h1.sub (diff_smooth u.sj t).hasDerivAt).deriv

set_option maxHeartbeats 1800000 in
lemma Curve.state_identity {p : Loop} (u : Curve p) (t : ℝ) :
    (fun i => observe (p.rows i) (sample p.θ u.signals t)) = p.feature (u.state t) := by
  have hv : ContDiff ℝ ∞ (deriv u.x) := smooth_D u.sx
  have h0 : u.signals 0 = u.x := rfl
  have h1 : u.signals 1 = fun t => u.x t ^ 2 := rfl
  have h2 : u.signals 2 = fun t => deriv u.x t ^ 2 := rfl
  have h3 : u.signals 3 = fun t => u.x t ^ 3 := rfl
  have h4 : u.signals 4 = fun t => deriv u.x t ^ 3 := rfl
  have h5 : u.signals 5 = u.j := rfl
  have e1 := u.eqx t
  have e2 := u.eqj t
  have e3 := u.dEqX t
  have e4 := u.dEqJ t
  funext i
  fin_cases i <;>
    norm_num [Loop.rows,Loop.feature,observe,sample,h0,h1,h2,h3,h4,h5,state,res,v,takeD,
      Function.iterate_succ_apply',d2Power u.sx] <;>
    norm_num [dPower u.sx,dPower hv] <;>
    first | ring1 | linarith only [e1,e2,e3,e4]

lemma Loop.feature_cont (p : Loop) : Continuous p.feature := by
  have hf := p.cf.continuous
  have hh := p.ch.continuous
  have hd := (smooth_D p.cf).continuous
  have he := (smooth_D p.ch).continuous
  apply continuous_pi
  intro i
  fin_cases i <;> simp [feature] <;> fun_prop

lemma realForm_cont {κ : Type} [Fintype κ] (Q : κ → κ → ℝ) :
    Continuous (realForm Q) := by
  unfold realForm
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_apply i).mul (continuous_apply j))

/-- The spectral and state inequalities of the long-delay certificate
imply vanishing of any complete normalized curve in the closed domain. -/
theorem Curve.trivial_of_matrix {p : Loop} (u : Curve p) (Q : Fin 17 → Fin 17 → ℝ)
    (hs : ∀ σ z, 0 ≤ complexForm Q (p.columns σ z))
    {S : Set (ℝ × ℝ × ℝ)} (hS : IsClosed S) (hm : ∀ t, u.state t ∈ S)
    (hl : ∀ z ∈ S, realForm Q (p.feature z) ≤ 0)
    (hz : ∀ z ∈ S, realForm Q (p.feature z) = 0 → z.1 = 0) :
    ∀ t, u.x t = 0 := by
  have hf : NonnegativeSymbol p.θ p.rows Q := by
    intro σ z
    rw [p.fourier_identity]
    exact hs σ z
  apply u.trivial hf ((realForm_cont Q).comp p.feature_cont) _ hS hm hl hz
  intro t
  unfold density
  rw [u.state_identity]
  rfl

end Bio.glucose_insulin_sdm_global_stability.Spectral
