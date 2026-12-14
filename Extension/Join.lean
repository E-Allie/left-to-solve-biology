import Extension.Past

/-! Assemble the weighted signals and bound their defects on each open
side of the join. The delayed term uses the same signal across the join. -/
open Set Filter Topology Real
namespace Bio.glucose_insulin_sdm_global_stability.Scale

namespace CloseSolution

noncomputable def X {m : Model} {s : Scale m} {τ β : ℝ} {ht : 0 ≤ τ} {hb : 0 < β}
  {r : (s.weighted ht hb).Mode} {δ k : ℝ} {G I : ℝ → ℝ}
    (_ : s.CloseSolution ht hb r δ k G I) :=
  splice (fun t => k * r.f t) (s.wx β G)
noncomputable def Y {m : Model} {s : Scale m} {τ β : ℝ} {ht : 0 ≤ τ} {hb : 0 < β}
  {r : (s.weighted ht hb).Mode} {δ k : ℝ} {G I : ℝ → ℝ}
    (_ : s.CloseSolution ht hb r δ k G I) :=
  splice (fun t => k * r.g t) (s.wy β I)

lemma now {m : Model} {s : Scale m} {τ β : ℝ} {ht : 0 ≤ τ} {hb : 0 < β}
  {r : (s.weighted ht hb).Mode} {δ k : ℝ} {G I : ℝ → ℝ}
    (h : s.CloseSolution ht hb r δ k G I) (t : ℝ) (ht' : -τ ≤ t) :
    h.X t = s.wx β G t ∧ h.Y t = s.wy β I t := by
  unfold X Y splice
  split
  next ht0 => exact ⟨(h.x t ⟨ht',ht0⟩).symm,(h.y t ⟨ht',ht0⟩).symm⟩
  exact ⟨rfl,rfl⟩

lemma past {m : Model} {s : Scale m} {τ β : ℝ} {ht : 0 ≤ τ} {hb : 0 < β}
  {r : (s.weighted ht hb).Mode} {δ k : ℝ} {G I : ℝ → ℝ}
    (h : s.CloseSolution ht hb r δ k G I) (t : ℝ) (ht' : t ≤ 0) :
    h.X t = k*r.f t ∧ h.Y t = k*r.g t := by
  simp [X,Y,splice,ht']

lemma regular {m : Model} {s : Scale m} {τ β : ℝ} {ht : 0 ≤ τ} {hb : 0 < β}
  {r : (s.weighted ht hb).Mode} {δ k : ℝ} {G I : ℝ → ℝ}
    (h : s.CloseSolution ht hb r δ k G I) : Continuous h.X ∧ Continuous h.Y := by
  have h0 : (0:ℝ) ∈ Icc (-τ) 0 := ⟨neg_nonpos.mpr ht,le_rfl⟩
  have hf : Continuous r.f := continuous_iff_continuousAt.mpr (fun t => (r.df t).continuousAt)
  have hg : Continuous r.g := continuous_iff_continuousAt.mpr (fun t => (r.dg t).continuousAt)
  have hG := h.sol.1.mono (Ici_subset_Ici.mpr (neg_nonpos.mpr ht))
  have hI := h.sol.2.1.mono (Ici_subset_Ici.mpr (neg_nonpos.mpr ht))
  constructor
  · apply join_time (continuous_const.mul hf) _ (h.x 0 h0).symm
    unfold wx
    fun_prop
  apply join_time (continuous_const.mul hg) _ (h.y 0 h0).symm
  unfold wy
  fun_prop

lemma bounded {m : Model} {s : Scale m} {τ β : ℝ} {ht : 0 ≤ τ} {hb : 0 < β}
  {r : (s.weighted ht hb).Mode} {δ k : ℝ} {G I : ℝ → ℝ}
    (h : s.CloseSolution ht hb r δ k G I) :
    ∃ b, ∀ t, |h.X t| + |h.Y t| ≤ b := by
  obtain ⟨B,_,hB⟩ := r.left
  refine ⟨max (k*B+k*B) (δ+s.coupling*δ),?_⟩
  intro t
  rcases le_total t 0 with hp|hp
  · rw [(h.past t hp).1,(h.past t hp).2,abs_mul,abs_mul,abs_of_pos h.pos]
    exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonneg_left (hB _ hp).1 h.pos.le)
      (mul_le_mul_of_nonneg_left (hB _ hp).2 h.pos.le))
  have hm := (neg_nonpos.mpr ht).trans hp
  have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) hp)
  rw [(h.now t hm).1,(h.now t hm).2,wx,wy,abs_mul,abs_mul,abs_mul,
    abs_of_pos s.coupling_pos,abs_of_pos (exp_pos _)]
  have h1 := mul_le_mul he (h.near t hm).1.le (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul he (h.near t hm).2.le (abs_nonneg _) zero_le_one
  rw [one_mul] at h1 h2
  exact le_max_of_le_right (add_le_add h1 (mul_le_mul_of_nonneg_left h2 s.coupling_pos.le))

lemma small_error {m : Model} {s : Scale m} {τ β : ℝ} {ht : 0 ≤ τ} {hb : 0 < β}
  {r : (s.weighted ht hb).Mode} {δ k : ℝ} {G I : ℝ → ℝ}
    (h : s.CloseSolution ht hb r δ k G I) {ε : ℝ} (he : 0 < ε)
    (hl : ∀ g i : ℝ, |g-s.E.1| < δ → |i-s.E.2| < δ →
      |m.a*(i-s.E.2)| ≤ ε ∧
      |s.coupling*(m.secretion g-m.secretion s.E.1)-s.strength*(g-s.E.1)| ≤
        ε*|g-s.E.1|) :
    (s.weighted ht hb).SmallError ε h.X h.Y := by
  have hk (t : ℝ) (ht' : -τ ≤ t) := hl _ _ (h.near t ht').1 (h.near t ht').2
  refine ⟨h.regular.1,h.regular.2,h.bounded,?_,?_,?_⟩
  · rw [(h.past _ le_rfl).1,r.at0,mul_one]
    exact h.pos.ne'
  · intro t hn
    rcases lt_or_gt_of_ne hn with hp|hp
    · refine ⟨_,left_deriv hp ((r.df t).const_mul k),?_⟩
      rw [(h.past t hp.le).1,(h.past t hp.le).2]
      have hz : ∀ p : ℝ, k*(-p*r.f t-r.g t) - (-p*(k*r.f t)-k*r.g t) = 0 :=
        fun _ => by ring
      rw [hz,abs_zero]
      exact mul_nonneg he.le (abs_nonneg _)
    have ht' := (neg_nonpos.mpr ht).trans hp.le
    obtain ⟨v,hv,hv'⟩ := s.dx hb ht h.sol hp (hk t ht').1
    refine ⟨v,right_deriv hp hv,?_⟩
    rwa [(h.now _ ht').1,(h.now _ ht').2]
  intro t hn
  rcases lt_or_gt_of_ne hn with hp|hp
  · refine ⟨_,left_deriv hp ((r.dg t).const_mul k),?_⟩
    have hdelay := (sub_le_self t ht).trans hp.le
    change |k*((s.weighted ht hb).k*r.f (t-τ)-(s.weighted ht hb).q*r.g t) -
      ((s.weighted ht hb).k*h.X (t-τ)-(s.weighted ht hb).q*h.Y t)| ≤ ε * |h.X (t-τ)|
    rw [(h.past _ hdelay).1,(h.past _ hp.le).2]
    have hz : ∀ a b : ℝ, k*(a*r.f (t-τ)-b*r.g t) - (a*(k*r.f (t-τ))-b*(k*r.g t)) = 0 :=
      fun _ _ => by ring
    rw [hz,abs_zero]
    exact mul_nonneg he.le (abs_nonneg _)
  have ht' := (neg_nonpos.mpr ht).trans hp.le
  have hd : -τ ≤ t-τ := by linarith
  obtain ⟨v,hv,hv'⟩ := s.dy hb ht h.sol he hp (hk (t-τ) hd).2
  refine ⟨v,right_deriv hp hv,?_⟩
  change |v-((s.weighted ht hb).k*h.X (t-τ)-(s.weighted ht hb).q*h.Y t)| ≤ ε*|h.X (t-τ)|
  rwa [(h.now _ hd).1,(h.now _ ht').2]

end CloseSolution
end Bio.glucose_insulin_sdm_global_stability.Scale
