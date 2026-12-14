import SDM.Signals

/-! A smooth function whose derivatives up to order n are bounded and
uniformly continuous. The time variable ranges over the entire line. -/
open Set Filter Topology
open scoped ContDiff
namespace Bio.glucose_insulin_sdm_global_stability.Spectral

def Tracked : ℕ → (ℝ → ℝ) → Prop
  | 0,f => ContDiff ℝ ∞ f ∧ Reg f
  | n+1,f => Tracked n f ∧ Tracked n (deriv f)

lemma Tracked.base {n : ℕ} {f : ℝ → ℝ} (h : Tracked n f) : ContDiff ℝ ∞ f ∧ Reg f := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Tracked] at h; exact ih h.1

lemma Tracked.step {n : ℕ} {f : ℝ → ℝ} (h : Tracked (n+1) f) :
    Tracked n f ∧ Tracked n (deriv f) := by rwa [Tracked] at h

lemma Tracked.plus {n : ℕ} {f g : ℝ → ℝ} (hf : Tracked n f) (hg : Tracked n g) :
    Tracked n (fun x => f x + g x) := by
  have h := hf.base.1
  have k := hg.base.1
  induction n generalizing f g with
  | zero => exact ⟨h.add k,hf.base.2.add hg.base.2⟩
  | succ n ih =>
    have e : deriv (fun x => f x + g x) = fun x => deriv f x + deriv g x :=
      funext fun x => deriv_fun_add (diff_smooth h x) (diff_smooth k x)
    rw [Tracked,e]
    exact ⟨ih hf.step.1 hg.step.1 h k,
      ih hf.step.2 hg.step.2 (smooth_D h) (smooth_D k)⟩

lemma Tracked.times {n : ℕ} {f g : ℝ → ℝ} (hf : Tracked n f) (hg : Tracked n g) :
    Tracked n (fun x => f x * g x) := by
  induction n generalizing f g with
  | zero => exact ⟨hf.base.1.mul hg.base.1,hf.base.2.mul hg.base.2⟩
  | succ n ih =>
    have e : deriv (fun x => f x * g x) = fun x => deriv f x * g x + f x * deriv g x :=
      funext fun x => deriv_fun_mul (diff_smooth hf.base.1 x) (diff_smooth hg.base.1 x)
    rw [Tracked,e]
    exact ⟨ih hf.step.1 hg.step.1, (ih hf.step.2 hg.step.1).plus (ih hf.step.1 hg.step.2)⟩

lemma Tracked.compose {n : ℕ} {f g : ℝ → ℝ} (hf : Tracked n f) (hg : ContDiff ℝ ∞ g) :
    Tracked n (fun x => g (f x)) := by
  induction n generalizing f g with
  | zero => exact ⟨hg.comp hf.base.1,hf.base.2.compose hg.continuous⟩
  | succ n ih =>
    have e : deriv (fun x => g (f x)) = fun x => deriv g (f x) * deriv f x :=
      funext fun x => ((diff_smooth hg (f x)).hasDerivAt.comp x
        (diff_smooth hf.base.1 x).hasDerivAt).deriv
    rw [Tracked,e]
    exact ⟨ih hf.step.1 hg,(ih hf.step.1 (smooth_D hg)).times hf.step.2⟩

lemma Tracked.shift {n : ℕ} {f : ℝ → ℝ} (hf : Tracked n f) (c : ℝ) :
    Tracked n (fun t => f (t-c)) := by
  induction n generalizing f with
  | zero => exact ⟨hf.base.1.comp (contDiff_id.sub contDiff_const), hf.base.2.shift c⟩
  | succ n ih =>
    have e : deriv (fun x => f (x-c)) = fun x => deriv f (x-c) := by
      simpa only [sub_eq_add_neg] using translated_D hf.base.1 (-c)
    rw [Tracked,e]
    exact ⟨ih hf.step.1,ih hf.step.2⟩

lemma Tracked.affine {n : ℕ} {f g : ℝ → ℝ} (hf : Tracked n f) (hg : Tracked n g)
    (a b c : ℝ) : Tracked n (fun t => (a * f t - b * g t)/c) := by
  have h₁ : ContDiff ℝ ∞ (fun x : ℝ => a*x) := contDiff_const.mul contDiff_id
  have h₂ : ContDiff ℝ ∞ (fun x : ℝ => -(b*x)) := (contDiff_const.mul contDiff_id).neg
  have h₃ : ContDiff ℝ ∞ (fun x : ℝ => x/c) := contDiff_id.div_const _
  simpa only [sub_eq_add_neg] using ((hf.compose h₁).plus (hg.compose h₂)).compose h₃

lemma Tracked.order {f : ℝ → ℝ} (h : Tracked 2 f) (k : Fin 3) : Reg (takeD k f) := by
  fin_cases k
  · exact h.base.2
  · exact h.step.2.base.2
  · exact h.step.2.step.2.base.2

lemma Tracked.vanish {f : ℝ → ℝ} (h : Tracked 2 f) (hf : Tendsto f tails (𝓝 0))
    (k : Fin 3) : Tendsto (takeD k f) tails (𝓝 0) := by
  have h₁ := decay_deriv (diff_smooth h.base.1) h.step.2.base.2.uc hf
  have h₂ := decay_deriv (diff_smooth h.step.2.base.1) h.step.2.step.2.base.2.uc h₁
  fin_cases k
  · exact hf
  · exact h₁
  · exact h₂

lemma tracked_bound {ι : Type} [Fintype ι] {u : ι → ℝ → ℝ} (h : ∀ i, Tracked 2 (u i)) :
    ∃ b > 0, ∀ t i k, |takeD k (u i) t| ≤ b := by
  choose b hb B using fun i k => ((h i).order k).bd
  obtain ⟨C,hC⟩ := (finite_range (fun z : ι × Fin 3 => b z.1 z.2)).bddAbove
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro t i k
  rw [← Real.norm_eq_abs]
  exact (B i k t).trans ((hC (mem_range_self (i,k))).trans (le_max_left _ _))

lemma tracked_decay {ι : Type} [Fintype ι] {u : ι → ℝ → ℝ} (h : ∀ i, Tracked 2 (u i))
    (hd : ∀ i, Tendsto (u i) tails (𝓝 0)) (b : ℝ) (hb : 0 < b) :
    ∃ r ≥ (0:ℝ), ∀ t, r ≤ |t| → ∀ i k, |takeD k (u i) t| ≤ b := by
  apply eventually_tails.mp
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro k
  filter_upwards [Metric.tendsto_nhds.mp ((h i).vanish (hd i) k) b hb] with t ht
  rw [Real.dist_eq,sub_zero] at ht
  exact ht.le

end Bio.glucose_insulin_sdm_global_stability.Spectral
