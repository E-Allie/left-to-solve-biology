import Full.JetData

/-! Prove the four uniform error estimates, with no division by the
coordinate or the common polynomial weight in the sign check. -/
namespace Bio.glucose_insulin_sdm_global_stability.Jet
open Pack (At Code mul add sub num Ray)
open Local (Polys Approx Point Region value weight M)

def audit (s : Cell) (b : Polys) (l : List ℤ) (p q : Code) : Bool :=
  let e := mul (mul (Pack.power s.b b.den.length) (num b.err)) q
  let v := sub (mul (evalInt s b.den) p) (mul (evalInt s l) q)
  decide (b.den.length = l.length) &&
    Pack.check 1792 50 (add e v) && Pack.check 1792 50 (sub e v)

lemma scalar {a w p n d k e : ℝ} (ha : 0 < a) (hd : 0 < d) (hk : 0 < k)
    (hp : 0 ≤ k*e*(a*d) + (k*w*(a*n) - k*p*(a*d)))
    (hm : 0 ≤ k*e*(a*d) - (k*w*(a*n) - k*p*(a*d))) :
    |w*(n/d)-p| ≤ e := by
  have ht := mul_pos (mul_pos hk ha) hd
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ ht
    rw [mul_sub,mul_left_comm _ w,mul_assoc (k*a) d (n/d),mul_div_cancel₀ _ hd.ne']
    linarith only [hp]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_sub,mul_left_comm _ w,mul_assoc (k*a) d (n/d),mul_div_cancel₀ _ hd.ne']
  linarith only [hm]

lemma audit_ok {s : Cell} {t z u n d : ℝ} {b : Polys} {l : List ℤ} {p q : Code}
    (ht : 0 ≤ t) (hz : 0 < z) (hx : At t s.a (u*z)) (hy : At t s.b z)
    (hp : At t p (unitSize z*n)) (hq : At t q (unitSize z*d)) (hd : 0 < d)
    (h : audit s b l p q = true) :
    |M*(weight b u*(n/d)) - value l u| ≤ b.err := by
  simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ := ((hy.pow b.den.length).times (At.nat t b.err)).times hq
  have h₂ := (evalInt_ok hx hy b.den).times hp
  have h₃ := (evalInt_ok hx hy l).times hq
  rw [← h.1.1] at h₃
  have h₄ := h₂.diff h₃
  have h₅ := (h₁.plus h₄).nn ht h.1.2
  have h₆ := (h₁.diff h₄).nn ht h.2
  rw [← mul_assoc,weight,mul_div_cancel₀ _ (show (M:ℝ) ≠ 0 by norm_num [M])]
  exact scalar (unit_pos hz) hd (pow_pos hz _) h₅ h₆

def checkCell (p : Params) (b : Polys) (neg : Bool) (r : Ray) : Bool :=
  let c := Cell.mk neg r
  audit c b b.f (Pack.neg (p.F c 3)) (unit c) &&
    audit c b b.g (p.H c) (p.J c) &&
    audit c b b.df (p.F c 2) (unit c) &&
    audit c b b.dg (p.H₂ c) (p.J₂ c)

lemma on_cell {p : Params} {m : Model} {s : Scale m} {r : Region}
    (h : Valid p s r) {b : Polys} {x v u w : ℝ} (k : Point r x v u w)
    {neg : Bool} {a : Ray} (ha : Covers ⟨neg,a⟩ u)
    (hv : checkCell p b neg a = true) :
    Approx b u (trueValues s x (weight b u)) := by
  simp only [checkCell,Bool.and_eq_true] at hv
  obtain ⟨t,z,ht,hz,hx,hy⟩ := maps ha
  have he : radius r * u = x := by
    rw [radius,div_mul_eq_mul_div,k.xeq,mul_div_cancel_left₀ _ (by norm_num)]
  have hc : Chart p s r ⟨neg,a⟩ t z x u := ⟨h,k.ux,he,hx,hy⟩
  have hj := J_pos m.γ s.ρ x s.posρ
  have hj' : 0 < J₂ m.γ s.ρ x := by rw [J_sq];exact sq_pos_of_pos hj
  have hf := (hc.simple 3 le_rfl).minus
  rw [← mul_neg] at hf
  have h₁ := audit_ok ht hz hx hy hf (unit_ok hy) one_pos hv.1.1.1
  have h₂ := audit_ok ht hz hx hy (hc.simple 2 (by decide)) (unit_ok hy) one_pos hv.1.2
  rw [div_one] at h₁ h₂
  exact ⟨rfl,h₁,audit_ok ht hz hx hy hc.H_ok hc.J_ok hj hv.1.1.2,
    h₂,audit_ok ht hz hx hy hc.H₂_ok hc.J₂_ok hj' hv.2⟩

structure Passed (p : Params) (r : Region) (b : Polys) (endpt : ℕ) : Prop where
  covers : r.H*10000 < endpt*r.X
  negative : Pack.chain (checkCell p b true) 10001 0 [5000] = true
  positive : checkCell p b false ⟨0,endpt⟩ = true

theorem on_region {p : Params} {m : Model} {s : Scale m} {r : Region}
    (h : Valid p s r) {b : Polys} {x v u w : ℝ} (k : Point r x v u w)
    {endpt : ℕ} (hv : Passed p r b endpt) :
    Approx b u (trueValues s x (weight b u)) := by
  rcases le_total u 0 with hn|hu
  · have ht : (Ray.mk 0 10001).has (-(100*u)) := by
      refine ⟨?_,Or.inr ?_⟩
      · norm_num [Pack.at100];linarith
      norm_num [Pack.at100]
      linarith only [(abs_le.mp k.ux).1]
    exact Pack.chain_sound (x := -(100*u)) hv.negative (fun r hr h' =>
      on_cell h k (neg := true) (a := r) hr h') ht
  have hx : 0 < (r.X:ℝ) := by
    have h₀ := h.ap
    unfold radius at h₀
    linarith only [h₀]
  have he : (r.H:ℝ)*10000 < endpt*(r.X:ℝ) := by exact_mod_cast hv.covers
  have ht : (Ray.mk 0 endpt).has (100*u) := by
    refine ⟨by simp [Pack.at100];positivity,Or.inr ?_⟩
    rw [Pack.at100,lt_div_iff₀ (by norm_num)]
    apply lt_of_mul_lt_mul_right _ hx.le
    linarith only [k.xeq,k.xhi,he]
  exact on_cell h k (neg := false) (a := ⟨0,endpt⟩) ht hv.positive

end Bio.glucose_insulin_sdm_global_stability.Jet
