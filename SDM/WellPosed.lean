import SDM.Linear

/-! Global solvability, including uniqueness on the time domain that the equation sees. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability

structure Model where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  α : ℝ
  γ : ℝ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hd : 0 < d
  he : 0 < e
  hα : 0 < α
  hγ : 0 < γ

namespace Model
open Steps

abbrev Sol (m : Model) (τ : ℝ) (G I : ℝ → ℝ) : Prop :=
  IsSolution m.a m.b m.c m.d m.e m.α m.γ τ G I

abbrev Eqm (m : Model) (E : ℝ × ℝ) : Prop :=
  IsPositiveEquilibrium m.a m.b m.c m.d m.e m.α m.γ E

abbrev GAS (m : Model) (τ : ℝ) : Prop :=
  GASAtFittedParameters m.a m.b m.c m.d m.e m.α m.γ τ

noncomputable def secretion (m : Model) (x : ℝ) : ℝ := m.d * hill m.α m.γ x

lemma secretion_nn (m : Model) (x : ℝ) : 0 ≤ m.secretion x :=
  mul_nonneg m.hd.le (div_nonneg (Real.rpow_nonneg (le_max_right x 0) _)
    (add_nonneg (Real.rpow_nonneg m.hα.le _) (Real.rpow_nonneg (le_max_right x 0) _)))

lemma secretion_cont (m : Model) : Continuous m.secretion := by
  have h : Continuous fun x : ℝ => (max x 0) ^ m.γ :=
    (continuous_id.max continuous_const).rpow_const (fun _ => Or.inr m.hγ.le)
  exact continuous_const.mul (h.div (continuous_const.add h) (fun x =>
    (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos m.hα m.γ)
      (Real.rpow_nonneg (le_max_right x 0) _)).ne'))

/-- Extend a continuous pair on the history interval to all future times.
No values of the history functions outside the interval are read. -/
theorem exists_solution (m : Model) {τ : ℝ} {g i : ℝ → ℝ} (hτ : 0 < τ) (hg : ContinuousOn g (Icc (-τ) 0))
    (hi : ContinuousOn i (Icc (-τ) 0)) (hpos : ∀ s ∈ Icc (-τ) 0, 0 < g s ∧ 0 < i s) :
    ∃ G I, m.Sol τ G I ∧ EqOn G g (Icc (-τ) 0) ∧ EqOn I i (Icc (-τ) 0) := by
  let clip := fun t : ℝ => min 0 (max (-τ) t)
  have hclip : Continuous clip := continuous_const.min (continuous_const.max continuous_id)
  have mem (t : ℝ) : clip t ∈ Icc (-τ) 0 :=
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  have same {s : ℝ} (hs : s ∈ Icc (-τ) 0) : clip s = s := by
    simp [clip, max_eq_right hs.1, min_eq_right hs.2]
  let z := g ∘ clip
  let w := i ∘ clip
  have hz : Continuous z := hg.comp_continuous hclip mem
  have hw : Continuous w := hi.comp_continuous hclip mem
  let p := fun (x : ℝ → ℝ) (t : ℝ) => m.secretion (x (t - τ))
  let ins := fun x => extend w (p x) (fun _ => m.c)
  let q := fun x t => m.e + m.a * ins x t
  let F := fun x => extend z (fun _ => m.b) (q x)
  have hp {x} (hx : Continuous x) : Continuous (p x) :=
    m.secretion_cont.comp (hx.comp (continuous_id.sub continuous_const))
  have hI {x} (hx : Continuous x) : Continuous (ins x) :=
    extend_cont hw (hp hx) continuous_const
  have hq {x} (hx : Continuous x) : Continuous (q x) :=
    continuous_const.add (continuous_const.mul (hI hx))
  have HF {x} (hx : Continuous x) : Continuous (F x) :=
    extend_cont hz continuous_const (hq hx)
  have H0 (x : ℝ → ℝ) : EqOn (F x) z (Iic 0) := fun _ hs => extend_left hs
  have Hstep (x y : ℝ → ℝ) (hx : Continuous x) (hy : Continuous y)
      (T : ℝ) (_ : 0 ≤ T) (heq : EqOn x y (Iic T)) :
      EqOn (F x) (F y) (Iic (T + τ)) := by
    have hp' : EqOn (p x) (p y) (Icc 0 (T + τ)) := by
      intro t ht
      exact congrArg m.secretion (heq (show t - τ ≤ T by linarith [ht.2]))
    have hI' : EqOn (ins x) (ins y) (Iic (T + τ)) :=
      extend_agree hw (hp hx) continuous_const (hp hy) continuous_const hp' (fun _ _ => rfl)
    exact extend_agree hz continuous_const (hq hx) continuous_const (hq hy) (fun _ _ => rfl)
      (fun t ht => congrArg (fun r => m.e + m.a * r) (hI' ht.2))
  obtain ⟨x, hx, hfix⟩ := delayed_fixed_point hτ z hz F (fun _ => HF) H0 Hstep
  have hxg : EqOn x g (Icc (-τ) 0) := by
    intro t ht
    exact (congrFun hfix t).symm.trans ((H0 x ht.2).trans (congrArg g (same ht)))
  have hwi : EqOn (ins x) i (Icc (-τ) 0) := by
    intro t ht
    exact (extend_left ht.2).trans (congrArg i (same ht))
  refine ⟨x, ins x, ⟨hx.continuousOn, (hI hx).continuousOn, ?_, ?_, ?_⟩, hxg, hwi⟩
  · intro t ht
    rw [hxg ht, hwi ht]
    exact hpos t ht
  · intro t ht
    have h : HasDerivAt (F x) (m.b - q x t * F x t) t :=
      extend_deriv continuous_const (hq hx) ht
    rw [hfix] at h
    convert h using 1
    dsimp [q]
    ring
  · intro t ht
    exact extend_deriv (z := w) (hp hx) continuous_const ht

/-- Future uniqueness uses the glucose history and only the present insulin.
This also covers distinct continuous choices of past insulin. -/
theorem future_unique (m : Model) {τ : ℝ} {G I g i : ℝ → ℝ} (hτ : 0 < τ) (hs : m.Sol τ G I) (hs' : m.Sol τ g i)
    (hg : EqOn G g (Icc (-τ) 0)) (hi : I 0 = i 0) :
    EqOn G g (Ici (-τ)) ∧ EqOn I i (Ici 0) := by
  have hz : -τ ≤ 0 := by linarith
  let q := fun t : ℝ => m.e + m.a * I (max 0 t)
  have hq : Continuous q := continuous_const.add (continuous_const.mul
    (hs.2.1.comp_continuous (continuous_const.max continuous_id)
      (fun t => hz.trans (le_max_left 0 t))))
  have H (n : ℕ) : EqOn G g (Icc (-τ) (n * τ)) ∧ EqOn I i (Icc 0 (n * τ)) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, Icc_self]
      exact ⟨hg, fun t ht => by rw [mem_singleton_iff.mp ht, hi]⟩
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have sub : Icc 0 (↑n * τ + τ) ⊆ Ici (-τ) := fun _ ht => hz.trans ht.1
      have hI : EqOn I i (Icc 0 (↑n * τ + τ)) := by
        apply eq_of_linear (hs.2.1.mono sub) (hs'.2.1.mono sub)
          (continuous_const (y := m.c)) hi
        intro t ht
        have hd : G (t - τ) = g (t - τ) :=
          ih.1 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        convert (hs.2.2.2.2 t ht.1).sub (hs'.2.2.2.2 t ht.1) using 1 <;> try rfl
        rw [hd]
        ring
      have hG : EqOn G g (Icc 0 (↑n * τ + τ)) := by
        apply eq_of_linear (hs.1.mono sub) (hs'.1.mono sub) hq (hg ⟨hz, le_rfl⟩)
        intro t ht
        convert (hs.2.2.2.1 t ht.1).sub (hs'.2.2.2.1 t ht.1) using 1 <;> try rfl
        dsimp [q]
        rw [max_eq_right ht.1.le, hI (Ioo_subset_Icc_self ht)]
        ring
      exact ⟨fun t ht => (le_total t 0).elim (fun h => hg ⟨ht.1,h⟩)
        (fun h => hG ⟨h,ht.2⟩), hI⟩
  constructor
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
    exact (H n).1 ⟨ht, ((div_lt_iff₀ hτ).mp hn).le⟩
  · intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
    exact (H n).2 ⟨ht, ((div_lt_iff₀ hτ).mp hn).le⟩

end Model
end Bio.glucose_insulin_sdm_global_stability
