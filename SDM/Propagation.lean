import SDM.Envelope

/-! Propagating the certified envelopes over all intermediate times. -/
open Set Filter Topology
namespace Bio.glucose_insulin_sdm_global_stability.Envelope

lemma signed_mono {P : ℝ → ℝ} (hp : Monotone P) (e : ℝ) :
    Monotone (fun v => e * P (e*v)) := by
  intro u v huv
  rcases le_total 0 e with he|he
  · exact mul_le_mul_of_nonneg_left (hp (mul_le_mul_of_nonneg_left huv he)) he
  · exact mul_le_mul_of_nonpos_left (hp (mul_le_mul_of_nonpos_left huv he)) he

structure Path (P : ℝ → ℝ) (q T : ℝ) where
  z : ℝ → ℝ
  y : ℝ → ℝ
  monotone : Monotone P
  hp : 0 < q
  delay : 0 ≤ T
  pos : ∀ t, 0 < z t
  bd : ∃ C, ∀ t, |z t| ≤ C ∧ |y t| ≤ C
  dz : ∀ t, HasDerivAt z (1-(1+y t)*z t) t
  dy : ∀ t, HasDerivAt y (q*(P (z (t-T)) - y t)) t

lemma signed_square {e : ℝ} (he : e = 1 ∨ e = -1) (t : ℝ) : e*(e*t) = t := by
  rcases he with rfl|rfl <;> ring

lemma Path.signed_lower {P : ℝ → ℝ} {q T e a : ℝ} (p : Path P q T)
    (he : e = 1 ∨ e = -1) (ha : ∀ t, a ≤ e*p.z t) (t : ℝ) :
    e*P (e*a) ≤ e*p.y t := by
  obtain ⟨C,h⟩ := p.bd
  have hb (u : ℝ) : -C ≤ e*p.y u := by
    have h₀ := abs_le.mp (h u).2
    rcases he with rfl|rfl <;> linarith
  apply Model.floor_on_line p.hp hb _ t
  intro x
  refine ⟨_,(p.dy x).const_mul e,?_⟩
  have h1 : e*P (e*a) ≤ e*P (e*(e*p.z (x-T))) := signed_mono p.monotone e (ha (x-T))
  rw [signed_square he] at h1
  linarith only [mul_le_mul_of_nonneg_left h1 p.hp.le]

def Lower {P : ℝ → ℝ} {q T e a b : ℝ} (d : Pass P q T e a b)
    (f : ℝ → ℝ) (row : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, j ≤ 3*d.n → ∀ s ∈ Icc (0:ℝ) (j*d.h), row j ≤ f s

lemma Pass.filter_lower {P : ℝ → ℝ} {q T e a b : ℝ} (d : Pass P q T e a b)
    (p : Path P q T) (he : e = 1 ∨ e = -1) (ha : ∀ t, a ≤ e*p.z t)
    {t : ℝ} {i : ℕ} (hi : i ≤ d.rounds)
    (hx : Lower d (fun s => e*p.z (t-s)) (d.L i)) :
    Lower d (fun s => e*p.y (t-s)) (d.Y i) := by
  have tail (j : ℕ) (hj : j ≤ 3*d.n) (hh : 2*d.n ≤ j) (s : ℝ) :
      d.Y i j ≤ e*p.y (t-s) := (d.tail i j hi hh hj).trans (p.signed_lower he ha _)
  have hq (k : ℕ) : ∀ j : ℕ, j ≤ 3*d.n → 2*d.n ≤ j+k →
      ∀ s ∈ Icc (0:ℝ) (j*d.h), d.Y i j ≤ e*p.y (t-s) := by
    induction k with
    | zero => exact fun j hj hj' s _ => tail j hj hj' s
    | succ k ih =>
      intro j hj hkj s hs
      rcases le_or_gt (2*d.n) j with h|h
      · exact tail j hj h s
      have hh := d.step_pos
      have h1 : d.Y i (j+1) ≤ e*p.y (t-(s+d.h)) :=
        ih (j+1) (by omega) (by omega) _
          ⟨by linarith [hs.1],by push_cast;linarith [hs.2]⟩
      let y := fun r => e*p.y (t-(s+r))
      let z := fun r => e*P (p.z (t-(s+r)-T))
      have hd (r : ℝ) : HasDerivAt y (q*(y r-z r)) r := by
        have hr := (((hasDerivAt_id' r).const_add s).const_sub t)
        convert ((p.dy (t-(s+r))).comp r hr).const_mul e using 1 <;> try rfl
        dsimp [y,z]
        ring
      have hl (r : ℝ) (hr : r ∈ Icc 0 d.h) :
          e*P (e*d.L i (j+d.n+1)) ≤ z r := by
        have hmem : s+r+T ∈ Icc (0:ℝ) ((↑(j+d.n+1:ℕ):ℝ)*d.h) := by
          constructor
          · linarith [p.delay,hs.1,hr.1]
          push_cast
          linarith [hs.2,hr.2,d.delay]
        have hl' : e*P (e*d.L i (j+d.n+1)) ≤ e*P (e*(e*p.z (t-(s+r+T)))) :=
          signed_mono p.monotone e (hx _ (by omega) _ hmem)
        dsimp only [z]
        rwa [signed_square he, ← sub_sub] at hl'
      have h₂ := filter_step p.hp d.step_pos hd hl (show d.Y i (j+1) ≤ y d.h from h1)
      simpa only [y, add_zero] using (d.filter i j hi h).trans h₂
  exact fun j hj => hq (2*d.n) j hj (by omega)

lemma Pass.cell_lower {P : ℝ → ℝ} {q T e a b : ℝ} (d : Pass P q T e a b)
    (p : Path P q T) (he : e = 1 ∨ e = -1) (ha : ∀ t, a ≤ e*p.z t)
    {t : ℝ} (ht : b ≤ e*p.z t) {i : ℕ} (hi : i < d.rounds)
    (hy : Lower d (fun s => e*p.y (t-s)) (d.Y i)) :
    Lower d (fun s => e*p.z (t-s)) (d.L (i+1)) := by
  let x := fun r => e*p.z (t-r)
  have dx (r : ℝ) : HasDerivAt x ((1+p.y (t-r))*x r-e) r := by
    convert ((p.dz (t-r)).comp r ((hasDerivAt_id' r).const_sub t)).const_mul e using 1 <;> try rfl
    dsimp [x]
    ring
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun r => (dx r).continuousAt
  intro j
  induction j with
  | zero =>
    intro _ r hr
    have hr0 : r = 0 := by simpa using hr
    simp only [hr0,sub_zero]
    exact (d.start (i+1) hi).trans ht
  | succ j ih =>
    intro hj r hr
    have hh := d.step_pos
    have hz : 0 ≤ (j:ℝ)*d.h := by positivity
    have h1 := d.refineCell i j hi hj
    have hprev := ih (by omega)
    rcases le_total r (j*d.h) with hold|hnew
    · exact h1.trans ((min_le_left _ _).trans (hprev r ⟨hr.1,hold⟩))
    have heq : (↑(j+1:ℕ):ℝ)*d.h = ↑j*d.h+d.h := by push_cast; ring
    have h₀ : d.L (i+1) j ≤ x (j*d.h) := hprev _ ⟨hz,le_rfl⟩
    apply h1.trans
    apply one_cell hh (d.pos i (j+1) hi (by omega) hj) (d.den i (j+1) hi (by omega) hj)
      hc (fun s => ha _) h₀ _ ⟨hnew,hr.2.trans_eq heq⟩
    intro s hs
    refine ⟨_,dx s,?_⟩
    have hys : d.Y i (j+1) ≤ e*p.y (t-s) :=
      hy (j+1) hj s ⟨hz.trans hs.1,hs.2.trans_eq heq.symm⟩
    have hmul := mul_le_mul_of_nonneg_right hys (p.pos (t-s)).le
    dsimp [x]
    rcases he with rfl|rfl <;> linarith only [hmul]

theorem Pass.bound {P : ℝ → ℝ} {q T e a b : ℝ} (d : Pass P q T e a b)
    (p : Path P q T) (he : e = 1 ∨ e = -1) (ha : ∀ t, a ≤ e*p.z t) (t : ℝ) :
    e*p.z t ≤ b := by
  obtain ⟨C,hC⟩ := p.bd
  have hb (x : ℝ) : e*p.z x ≤ C := by
    have hx := abs_le.mp (hC x).1
    rcases he with rfl|rfl <;> linarith
  have hc : Continuous (fun s => e*p.z s) :=
    continuous_iff_continuousAt.mpr fun s => ((p.dz s).const_mul e).continuousAt
  apply global_barrier (sub_pos.mpr d.exclude) hc hb _ t
  intro u hu
  have h (i : ℕ) (hi : i ≤ d.rounds) :
      Lower d (fun s => e*p.z (u-s)) (d.L i) := by
    induction i with
    | zero =>
      intro j hj r hr
      rcases j with _|j
      · have hr0 : r = 0 := by simpa using hr
        simp only [hr0,sub_zero]
        exact (d.start 0 hi).trans hu.le
      exact (d.init _ (by omega) hj).trans (ha _)
    | succ i ih =>
      exact d.cell_lower p he ha hu.le hi
        (d.filter_lower p he ha (by omega) (ih (by omega)))
  have hy := d.filter_lower p he ha le_rfl (h _ le_rfl) 0 (by omega) 0 ⟨le_rfl,by simp⟩
  simp only [sub_zero] at hy
  refine ⟨_,(p.dz u).const_mul e,?_⟩
  have h1 := mul_le_mul_of_nonneg_left hu.le d.last_pos.le
  have h2 := mul_le_mul_of_nonneg_right hy (p.pos u).le
  rcases he with rfl|rfl <;> linarith only [h1,h2]

end Bio.glucose_insulin_sdm_global_stability.Envelope
