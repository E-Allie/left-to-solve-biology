import Extension.OneBreak

/-!
No normalized approximate solution on the whole real line can have
arbitrarily small uniform residual if the linear symbol has a gap.
One time at which the derivative may not exist is allowed.
-/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Weighted

structure Almost (d : Weighted) (ε c : ℝ) (X Y : ℝ → ℝ) : Prop where
  cx : Continuous X
  cy : Continuous Y
  x : ∀ t, |X t| ≤ 1
  y : ∀ t, |Y t| ≤ 1
  peak : 1/2 ≤ |X 0|+|Y 0|
  dx : ∀ t, t ≠ c → ∃ r, HasDerivAt X r t ∧ |r-(-d.p*X t-Y t)| ≤ ε
  dy : ∀ t, t ≠ c → ∃ r, HasDerivAt Y r t ∧ |r-(d.k*X (t-d.τ)-d.q*Y t)| ≤ ε

lemma Almost.lip {d : Weighted} {ε c : ℝ} {X Y : ℝ → ℝ} (h : d.Almost ε c X Y)
    (he : ε ≤ 1) (x y : ℝ) :
    dist (X y) (X x) ≤ (1+(d.p+1))*dist y x ∧
    dist (Y y) (Y x) ≤ (1+(d.k+d.q))*dist y x := by
  constructor
  · apply OneBreak.lipschitz (c := c) h.cx
    intro t ht
    obtain ⟨r,hr,hg⟩ := h.dx t ht
    refine ⟨r,hr,?_⟩
    have hm : |-d.p*X t-Y t| ≤ d.p+1 := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_neg,abs_of_pos d.hp]
      exact add_le_add (mul_le_of_le_one_right d.hp.le (h.x t)) (h.y t)
    have hh := (abs_add_le (r-(-d.p*X t-Y t)) (-d.p*X t-Y t)).trans (add_le_add (hg.trans he) hm)
    rwa [sub_add_cancel] at hh
  apply OneBreak.lipschitz (c := c) h.cy
  intro t ht
  obtain ⟨r,hr,hg⟩ := h.dy t ht
  refine ⟨r,hr,?_⟩
  let s := d.k*X (t-d.τ)-d.q*Y t
  have hm : |s| ≤ d.k+d.q := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos d.hk,abs_of_pos d.hq]
    exact add_le_add (mul_le_of_le_one_right d.hk.le (h.x _))
      (mul_le_of_le_one_right d.hq.le (h.y _))
  have hh := (abs_add_le (r-s) s).trans (add_le_add (hg.trans he) hm)
  rwa [sub_add_cancel] at hh

lemma signed_limit (U : Ultrafilter ℕ) {g : ℕ → ℝ} (h : ∀ n, |g n| ≤ 1) :
    ∃ z, |z| ≤ 1 ∧ Tendsto g (U : Filter ℕ) (𝓝 z) := by
  have hm : (Ultrafilter.map g U : Filter ℝ) ≤ 𝓟 (Icc (-1:ℝ) 1) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    change ∀ᶠ n in (U : Filter ℕ), g n ∈ Icc (-1:ℝ) 1
    exact Eventually.of_forall fun n => abs_le.mp (h n)
  obtain ⟨z,hz,t⟩ := isCompact_Icc.ultrafilter_le_nhds _ hm
  exact ⟨z,abs_le.mpr hz,by rw [Ultrafilter.coe_map] at t;exact t⟩

lemma uniform_gap {d : Weighted} (h : d.Gap) :
    ∃ ε > 0, ∀ c X Y, ¬d.Almost ε c X Y := by
  by_contra! hn
  let e := fun n : ℕ => (1:ℝ)/(n+1)
  have he (n : ℕ) : 0 < e n := by unfold e;positivity
  have hb (n : ℕ) : e n ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))
  choose c X Y H using fun n => hn (e n) (he n)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let l : Filter ℕ := U
  have hl : l.NeBot := by unfold l;infer_instance
  have ht : Tendsto e l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  choose x bx tx using fun t => signed_limit U (g := fun n => X n t) (fun n => (H n).x t)
  choose y by' ty using fun t => signed_limit U (g := fun n => Y n t) (fun n => (H n).y t)
  have hx := OrbitLimit.joint (l := l) (f := X) (g := x)
    (add_pos one_pos (add_pos d.hp one_pos)) tx
    (fun s => Eventually.of_forall fun n t _ => ((H n).lip (hb n) s t).1)
  have hy := OrbitLimit.joint (l := l) (f := Y) (g := y)
    (add_pos one_pos (add_pos d.hk d.hq)) ty
    (fun s => Eventually.of_forall fun n t _ => ((H n).lip (hb n) s t).2)
  have hz : d.Entire x y := by
    refine ⟨bx,by',?_,?_⟩
    · intro t
      apply OneBreak.limit (p := fun n t => -d.p*X n t-Y n t) (c := c)
        (fun n => (H n).cx) (tx) (fun n => (H n).dx) _ ht
      exact ((hx t).const_mul (-d.p)).sub (hy t)
    intro t
    apply OneBreak.limit (p := fun n t => d.k*X n (t-d.τ)-d.q*Y n t) (c := c)
      (fun n => (H n).cy) (ty) (fun n => (H n).dy) _ ht
    have hh : Tendsto (fun a : ℕ × ℝ => X a.1 (a.2-d.τ)) (l ×ˢ 𝓝 t) (𝓝 (x (t-d.τ))) :=
      (hx (t-d.τ)).comp (tendsto_fst.prodMk (tendsto_snd.sub_const d.τ))
    exact (hh.const_mul d.k).sub ((hy t).const_mul d.q)
  have peak : 1/2 ≤ |x 0|+|y 0| :=
    ge_of_tendsto ((tx 0).abs.add (ty 0).abs) (Eventually.of_forall fun n => (H n).peak)
  obtain ⟨h₁,h₂⟩ := rigid hz h 0
  norm_num [h₁,h₂] at peak

end Bio.glucose_insulin_sdm_global_stability.Weighted
