module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cheban, "The Integration of Stepanov
   Remotely Almost Periodic Functions", arXiv:2603.07503, https://arxiv.org/abs/2603.07503.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.RemotelyAlmostPeriodic
public import PaperLib.MeasureTheory.Function.LocLp

/-!
# Remote Recurrence Comparability and Product Flows

This module formalizes Section 2.1 of David Cheban's paper
*The Integration of Stepanov Remotely Almost Periodic Functions* (`arXiv:2603.07503`):

1. **Remote convergence sequences and comparability (`defLS1`, `defB1`(iii))**:
   - The family $\mathfrak{L}_x^{+\infty}$ (`remoteConvSeqs`) of sequences $t_n \to +\infty$
     along which $\varphi(t_n, x)$ converges, and remote recurrence comparability
     $\mathfrak{L}_y^{+\infty} \subseteq \mathfrak{L}_x^{+\infty}$
     (`IsRemotelyRecurrenceComparable`).
2. **Preservation theorems (`thRAP4.0`, `thRAP4`) and product flows**:
   - Preservation of asymptotic $\tau$-periodicity under remote recurrence comparability
     (`IsRemotelyRecurrenceComparable.isAsymptoticallyPeriodicPt`, Theorem `thRAP4.0`).
   - Preservation of remote $\tau$-periodicity and remote stationarity under remote recurrence
     comparability (`IsRemotelyRecurrenceComparable.isRemotelyPeriodicPt` and
     `IsRemotelyRecurrenceComparable.isRemotelyStationaryPt`, Theorem `thRAP4`).
   - Binary product flow definition (`prodFlow`, defining the product-flow construction
     referenced in Lemma 2.17 / `lEAP2`(i), without proving equi-almost periodicity).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal omegaLimit Topology

namespace Papers.arxiv_2603_07503

section DynamicalComparability

variable {T X Y : Type*} [TimeAxis T] [MetricSpace X] [MetricSpace Y]

/-- Every shift $s \mapsto s + t$ on a `TimeAxis T` reaches arbitrary upper bounds $L \in T$. -/
lemma timeAxis_shift_reaches (t L : T) : ∃ c : T, L ≤ c + t := by
  obtain ⟨c, hc⟩ := TimeAxis.surj_nonneg (T := T) (max 0 (TimeAxis.toReal L - TimeAxis.toReal t))
    (le_max_left _ _)
  refine ⟨c, TimeAxis.toReal_le_toReal.mp ?_⟩
  rw [TimeAxis.toReal_add, hc]
  linarith [le_max_right (0 : ℝ) (TimeAxis.toReal L - TimeAxis.toReal t)]

/-- Existence of a sequence in `T` diverging to `atTop`. -/
lemma exists_seq_tendsto_atTop_timeAxis : ∃ u : ℕ → T, Tendsto u atTop atTop := by
  refine ⟨fun n : ℕ ↦ Classical.choose (TimeAxis.surj_nonneg (T := T) (n : ℝ) (Nat.cast_nonneg n)),
    tendsto_atTop.mpr fun b ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (TimeAxis.toReal b)
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ TimeAxis.toReal_le_toReal.mp ?_⟩
  rw [Classical.choose_spec (TimeAxis.surj_nonneg (T := T) (n : ℝ) (Nat.cast_nonneg n))]
  exact hN.trans (Nat.cast_le.mpr hn)

/-- Compactness of closed intervals `[a, b]` in `T`. -/
lemma isCompact_Icc_timeAxis (a b : T) : IsCompact (Icc a b) := by
  refine TimeAxis.isClosedEmbedding_toReal.isCompact_iff.mpr ?_
  refine (isCompact_Icc (a := TimeAxis.toReal a) (b := TimeAxis.toReal b)).of_isClosed_subset
    (TimeAxis.isClosedEmbedding_toReal.isClosedMap _ isClosed_Icc) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨TimeAxis.toReal_le_toReal.mpr ht.1, TimeAxis.toReal_le_toReal.mpr ht.2⟩

private lemma toReal_nsmul_timeAxis (k : ℕ) (p : T) :
    TimeAxis.toReal (k • p) = (k : ℝ) * TimeAxis.toReal p := by
  induction k with
  | zero => simp [TimeAxis.toReal_zero]
  | succ k ih =>
    rw [succ_nsmul, TimeAxis.toReal_add, ih]
    push_cast
    ring

/-- The family $\mathfrak{L}_x^{+\infty}$ of sequences $(t_n)_{n \in \mathbb{N}}$ in `T`
diverging to $+\infty$ such that $(\varphi(t_n, x))_{n \in \mathbb{N}}$ converges in `X`
(Section 2.1, `defLS1`). -/
def remoteConvSeqs (ϕ : Flow T X) (x : X) : Set (ℕ → T) :=
  {t : ℕ → T | Tendsto t atTop atTop ∧ ∃ z : X, Tendsto (fun n : ℕ ↦ ϕ (t n) x) atTop (𝓝 z)}

/-- A point $x \in X$ is *remotely comparable by the character of recurrence* with $y \in Y$ if
$\mathfrak{L}_y^{+\infty} \subseteq \mathfrak{L}_x^{+\infty}$ (Definition `defB1`(iii)). -/
def IsRemotelyRecurrenceComparable (ϕ : Flow T X) (ψ : Flow T Y) (x : X) (y : Y) : Prop :=
  remoteConvSeqs ψ y ⊆ remoteConvSeqs ϕ x

/-- Interleaving two sequences $u, v \colon \mathbb{N} \to \alpha$. -/
private def interleaveSeq {α : Type*} (u v : ℕ → α) (n : ℕ) : α :=
  if Even n then u (n / 2) else v (n / 2)

private lemma interleaveSeq_two_mul {α : Type*} (u v : ℕ → α) (k : ℕ) :
    interleaveSeq u v (2 * k) = u k := by
  simp [interleaveSeq]

private lemma interleaveSeq_two_mul_add_one {α : Type*} (u v : ℕ → α) (k : ℕ) :
    interleaveSeq u v (2 * k + 1) = v k := by
  have h1 : ¬ Even (2 * k + 1) := by simp
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [interleaveSeq, h1, h2]

private lemma tendsto_interleaveSeq_atTop {α : Type*} [Preorder α] {u v : ℕ → α}
    (hu : Tendsto u atTop atTop) (hv : Tendsto v atTop atTop) :
    Tendsto (interleaveSeq u v) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_atTop.mp hu b)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_atTop.mp hv b)
  refine eventually_atTop.mpr ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, interleaveSeq_two_mul]
    exact hN₁ k (by omega)
  · rw [interleaveSeq_two_mul_add_one]
    exact hN₂ k (by omega)

private lemma tendsto_interleaveSeq_nhds {α Z : Type*} [TopologicalSpace Z] {f : α → Z}
    {u v : ℕ → α} {z : Z} (hu : Tendsto (fun k ↦ f (u k)) atTop (𝓝 z))
    (hv : Tendsto (fun k ↦ f (v k)) atTop (𝓝 z)) :
    Tendsto (fun n ↦ f (interleaveSeq u v n)) atTop (𝓝 z) := by
  refine tendsto_nhds.mpr fun U hU hzU ↦ ?_
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_nhds.mp hu U hU hzU)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_nhds.mp hv U hU hzU)
  refine eventually_atTop.mpr ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · dsimp only
    rw [← two_mul, interleaveSeq_two_mul]
    exact hN₁ k (by omega)
  · dsimp only
    rw [interleaveSeq_two_mul_add_one]
    exact hN₂ k (by omega)

private lemma tendsto_add_const_atTop_timeAxis {u : ℕ → T} (hu : Tendsto u atTop atTop) (p : T) :
    Tendsto (fun k ↦ u k + p) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨c, hc⟩ := timeAxis_shift_reaches p b
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hu c)
  refine eventually_atTop.mpr ⟨N, fun k hk ↦ hc.trans (add_le_add_left (hN k hk) p)⟩

private lemma eq_of_interleave_conv {ϕ : Flow T X} {x : X} {u v : ℕ → T} {z₁ z₂ : X}
    (hu : Tendsto (fun k ↦ ϕ (u k) x) atTop (𝓝 z₁))
    (hv : Tendsto (fun k ↦ ϕ (v k) x) atTop (𝓝 z₂))
    (hint : interleaveSeq u v ∈ remoteConvSeqs ϕ x) :
    z₁ = z₂ := by
  obtain ⟨_, z₃, hz₃⟩ := hint
  have h1 : Tendsto (fun k ↦ ϕ (u k) x) atTop (𝓝 z₃) := by
    have hmul : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun k hk ↦ by omega⟩
    have hsub := hz₃.comp hmul
    simpa [Function.comp_def, interleaveSeq_two_mul] using hsub
  have h2 : Tendsto (fun k ↦ ϕ (v k) x) atTop (𝓝 z₃) := by
    have hmul : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun k hk ↦ by omega⟩
    have hsub := hz₃.comp hmul
    simpa [Function.comp_def, interleaveSeq_two_mul_add_one] using hsub
  exact (tendsto_nhds_unique hu h1).trans (tendsto_nhds_unique hv h2).symm

/-- **Theorem `thRAP4.0`**: if $y$ is asymptotically $p$-periodic and $x$ is remotely comparable
by the character of recurrence with $y$, then $x$ is asymptotically $p$-periodic. -/
theorem IsRemotelyRecurrenceComparable.isAsymptoticallyPeriodicPt {ϕ : Flow T X} {ψ : Flow T Y}
    {x : X} {y : Y} (hcomp : IsRemotelyRecurrenceComparable ϕ ψ x y) {p : T}
    (hy : ψ.IsAsymptoticallyPeriodicPt p y) :
    ϕ.IsAsymptoticallyPeriodicPt p x := by
  obtain ⟨hp, q, hqper, hqlim⟩ := hy
  refine ⟨hp, ?_⟩
  have hq_nsmul : ∀ k : ℕ, ψ (k • p) q = q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul', ψ.map_add, ih, hqper.2]
  have hp_pos_real : 0 < TimeAxis.toReal p := by
    rw [← TimeAxis.toReal_zero (T := T)]
    exact TimeAxis.toReal_lt_toReal.mpr hp
  have hseq_y : Tendsto (fun k : ℕ ↦ ψ (k • p) y) atTop (𝓝 q) := by
    rw [Metric.tendsto_atTop] at hqlim ⊢
    intro ε hε
    obtain ⟨B, hB⟩ := hqlim ε hε
    obtain ⟨N, hN⟩ := exists_nat_ge (TimeAxis.toReal B / TimeAxis.toReal p)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hkB : B ≤ k • p := TimeAxis.toReal_le_toReal.mp (by
      rw [toReal_nsmul_timeAxis]
      exact (div_le_iff₀ hp_pos_real).mp (hN.trans (Nat.cast_le.mpr hk)))
    have h := hB (k • p) hkB
    rwa [hq_nsmul k, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
  have hnsmul_top : Tendsto (fun k : ℕ ↦ k • p) atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (TimeAxis.toReal B / TimeAxis.toReal p)
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ TimeAxis.toReal_le_toReal.mp (by
      rw [toReal_nsmul_timeAxis]
      exact (div_le_iff₀ hp_pos_real).mp (hN.trans (Nat.cast_le.mpr hk)))⟩
  obtain ⟨_, x₀, hx₀⟩ := hcomp ⟨hnsmul_top, q, hseq_y⟩
  have hx₀_per : ϕ.IsPeriodicPt p x₀ := by
    refine ⟨hp, ?_⟩
    have hcont : Continuous (fun z : X ↦ ϕ p z) := by fun_prop
    have h1 : Tendsto (fun k : ℕ ↦ ϕ ((k + 1) • p) x) atTop (𝓝 (ϕ p x₀)) := by
      refine ((hcont.tendsto x₀).comp hx₀).congr fun k ↦ ?_
      rw [Function.comp_apply, ← ϕ.map_add, succ_nsmul']
    have h2 : Tendsto (fun k : ℕ ↦ ϕ ((k + 1) • p) x) atTop (𝓝 x₀) :=
      hx₀.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  refine ⟨x₀, hx₀_per, ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hnot⟩ := hnot
  obtain ⟨u₀, hu₀⟩ := exists_seq_tendsto_atTop_timeAxis (T := T)
  have hex : ∀ n : ℕ, ∃ t : T, u₀ n ≤ t ∧ ε ≤ dist (ϕ t x) (ϕ t x₀) := fun n ↦ by
    obtain ⟨t, htu, hge⟩ := hnot (u₀ n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hge
    exact ⟨t, htu, hge⟩
  let t : ℕ → T := fun n ↦ Classical.choose (hex n)
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (Classical.choose_spec (hex n)).1) hu₀
  have ht_ge : ∀ n : ℕ, ε ≤ dist (ϕ (t n) x) (ϕ (t n) x₀) :=
    fun n ↦ (Classical.choose_spec (hex n)).2
  have ht_y : Tendsto (fun n ↦ dist (ψ (t n) y) (ψ (t n) q)) atTop (𝓝 0) :=
    hqlim.comp ht_top
  have hx₀_nsmul : ∀ k : ℕ, ϕ (k • p) x₀ = x₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul', ϕ.map_add, ih, hx₀_per.2]
  have hx₀_q : ∀ n : ℕ, ∃ s ∈ Icc (0 : T) p, ϕ (t n) x₀ = ϕ s x₀ ∧ ψ (t n) q = ψ s q := by
    intro n
    set k : ℤ := ⌊TimeAxis.toReal (t n) / TimeAxis.toReal p⌋
    set r : ℝ := TimeAxis.toReal (t n) - (k : ℝ) * TimeAxis.toReal p
    have hr0 : 0 ≤ r := by
      have h1 : (k : ℝ) ≤ TimeAxis.toReal (t n) / TimeAxis.toReal p := Int.floor_le _
      have h2 := (le_div_iff₀ hp_pos_real).mp h1
      linarith
    have hrp : r ≤ TimeAxis.toReal p := by
      have h1 : TimeAxis.toReal (t n) / TimeAxis.toReal p < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hp_pos_real).mp h1
      linarith
    obtain ⟨s, hs⟩ := TimeAxis.surj_nonneg (T := T) r hr0
    refine ⟨s, ⟨TimeAxis.toReal_le_toReal.mp (by rw [hs, TimeAxis.toReal_zero]; exact hr0),
      TimeAxis.toReal_le_toReal.mp (by rw [hs]; exact hrp)⟩, ?_, ?_⟩
    · by_cases hk0 : 0 ≤ k
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk0
        have hteq : t n = s + m • p := TimeAxis.toReal_injective (by
          rw [TimeAxis.toReal_add, hs, toReal_nsmul_timeAxis]
          dsimp [r]; rw [hm, Int.cast_natCast]; ring)
        rw [hteq, ϕ.map_add, hx₀_nsmul m]
      · push Not at hk0
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
        have hk_eq : (k : ℝ) = -(m : ℝ) := by
          have : k = -(m : ℤ) := by omega
          exact_mod_cast this
        have hseq : s = t n + m • p := TimeAxis.toReal_injective (by
          rw [TimeAxis.toReal_add, hs, toReal_nsmul_timeAxis]
          dsimp [r]; rw [hk_eq]; ring)
        rw [hseq, ϕ.map_add, hx₀_nsmul m]
    · by_cases hk0 : 0 ≤ k
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hk0
        have hteq : t n = s + m • p := TimeAxis.toReal_injective (by
          rw [TimeAxis.toReal_add, hs, toReal_nsmul_timeAxis]
          dsimp [r]; rw [hm, Int.cast_natCast]; ring)
        rw [hteq, ψ.map_add, hq_nsmul m]
      · push Not at hk0
        obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
        have hk_eq : (k : ℝ) = -(m : ℝ) := by
          have : k = -(m : ℤ) := by omega
          exact_mod_cast this
        have hseq : s = t n + m • p := TimeAxis.toReal_injective (by
          rw [TimeAxis.toReal_add, hs, toReal_nsmul_timeAxis]
          dsimp [r]; rw [hk_eq]; ring)
        rw [hseq, ψ.map_add, hq_nsmul m]
  let s : ℕ → T := fun n ↦ Classical.choose (hx₀_q n)
  have hs_mem : ∀ n : ℕ, s n ∈ Icc (0 : T) p := fun n ↦ (Classical.choose_spec (hx₀_q n)).1
  obtain ⟨sLim, _, φ, hφ_mono, hs_lim⟩ := (isCompact_Icc_timeAxis (0 : T) p).tendsto_subseq hs_mem
  have hs_lim' : Tendsto (fun k ↦ s (φ k)) atTop (𝓝 sLim) := hs_lim
  have hsub_top : Tendsto (fun k ↦ t (φ k)) atTop atTop := ht_top.comp hφ_mono.tendsto_atTop
  have hq_lim : Tendsto (fun k ↦ ψ (t (φ k)) q) atTop (𝓝 (ψ sLim q)) := by
    have hcont : Continuous (fun r : T ↦ ψ r q) := by fun_prop
    refine ((hcont.tendsto sLim).comp hs_lim').congr fun k ↦ ?_
    exact (Classical.choose_spec (hx₀_q (φ k))).2.2.symm
  have hsub_y : Tendsto (fun k ↦ ψ (t (φ k)) y) atTop (𝓝 (ψ sLim q)) := by
    rw [Metric.tendsto_atTop] at hq_lim ⊢
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := hq_lim (δ / 2) (half_pos hδ)
    have ht_y_sub : Tendsto (fun k ↦ dist (ψ (t (φ k)) y) (ψ (t (φ k)) q)) atTop (𝓝 0) :=
      ht_y.comp hφ_mono.tendsto_atTop
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht_y_sub (δ / 2) (half_pos hδ)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1 := hN₁ k (le_max_left _ _ |>.trans hk)
    have h2 := hN₂ k (le_max_right _ _ |>.trans hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  obtain ⟨_, xLim, hxLim⟩ := hcomp ⟨hsub_top, ψ sLim q, hsub_y⟩
  have hx₀_eq : ϕ sLim x₀ = xLim := by
    have hv_y : Tendsto (fun k : ℕ ↦ ψ (sLim + k • p) y) atTop (𝓝 (ψ sLim q)) := by
      have hcont : Continuous (fun z : Y ↦ ψ sLim z) := by fun_prop
      refine (hcont.continuousAt.tendsto.comp hseq_y).congr fun k ↦ ?_
      rw [Function.comp_apply, ← ψ.map_add]
    have hv_top : Tendsto (fun k : ℕ ↦ sLim + k • p) atTop atTop := by
      refine tendsto_atTop.mpr fun B ↦ ?_
      obtain ⟨c, hc⟩ := timeAxis_shift_reaches sLim B
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hnsmul_top c)
      refine eventually_atTop.mpr ⟨N, fun k hk ↦ hc.trans ?_⟩
      rw [add_comm]
      exact add_le_add_right (hN k hk) sLim
    have hint_y : interleaveSeq (fun k ↦ t (φ k)) (fun k ↦ sLim + k • p) ∈ remoteConvSeqs ψ y :=
      ⟨tendsto_interleaveSeq_atTop hsub_top hv_top, ψ sLim q,
        tendsto_interleaveSeq_nhds (f := fun r : T ↦ ψ r y) hsub_y hv_y⟩
    have hv_x : Tendsto (fun k : ℕ ↦ ϕ (sLim + k • p) x) atTop (𝓝 (ϕ sLim x₀)) := by
      have hcont : Continuous (fun z : X ↦ ϕ sLim z) := by fun_prop
      refine (hcont.continuousAt.tendsto.comp hx₀).congr fun k ↦ ?_
      rw [Function.comp_apply, ← ϕ.map_add]
    exact (eq_of_interleave_conv hxLim hv_x (hcomp hint_y)).symm
  have hlim_x₀ : Tendsto (fun k ↦ ϕ (t (φ k)) x₀) atTop (𝓝 xLim) := by
    rw [← hx₀_eq]
    have hcont : Continuous (fun r : T ↦ ϕ r x₀) := by fun_prop
    refine ((hcont.tendsto sLim).comp hs_lim').congr fun k ↦ ?_
    exact (Classical.choose_spec (hx₀_q (φ k))).2.1.symm
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hxLim (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hlim_x₀ (ε / 2) (half_pos hε)
  have h1 := hK₁ (max K₁ K₂) (le_max_left _ _)
  have h2 := hK₂ (max K₁ K₂) (le_max_right _ _)
  have h3 := ht_ge (φ (max K₁ K₂))
  have htri : dist (ϕ (t (φ (max K₁ K₂))) x) (ϕ (t (φ (max K₁ K₂))) x₀) < ε :=
    (dist_triangle_right _ _ xLim).trans_lt (by linarith)
  linarith

/-- **Theorem `thRAP4` (remotely periodic case)**: if $y$ is positively Lagrange stable and
remotely $p$-periodic, and $x$ is remotely comparable with $y$, then $x$ is remotely
$p$-periodic. -/
theorem IsRemotelyRecurrenceComparable.isRemotelyPeriodicPt {ϕ : Flow T X} {ψ : Flow T Y}
    {x : X} {y : Y} (hcomp : IsRemotelyRecurrenceComparable ϕ ψ x y)
    (hlag_y : ψ.IsPosLagrangeStable y) {p : T} (hy : ψ.IsRemotelyPeriodicPt p y) :
    ϕ.IsRemotelyPeriodicPt p x := by
  refine ⟨hy.1, ?_⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hnot⟩ := hnot
  obtain ⟨u₀, hu₀⟩ := exists_seq_tendsto_atTop_timeAxis (T := T)
  have hex : ∀ n : ℕ, ∃ t : T, max 0 (u₀ n) ≤ t ∧ ε ≤ dist (ϕ (t + p) x) (ϕ t x) := fun n ↦ by
    obtain ⟨t, htu, hge⟩ := hnot (max 0 (u₀ n))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hge
    exact ⟨t, htu, hge⟩
  let t : ℕ → T := fun n ↦ Classical.choose (hex n)
  have ht_nonneg : ∀ n : ℕ, 0 ≤ t n :=
    fun n ↦ (le_max_left _ _).trans (Classical.choose_spec (hex n)).1
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right _ _).trans (Classical.choose_spec (hex n)).1) hu₀
  have ht_ge : ∀ n : ℕ, ε ≤ dist (ϕ (t n + p) x) (ϕ (t n) x) :=
    fun n ↦ (Classical.choose_spec (hex n)).2
  obtain ⟨yLim, _, φ, hφ_mono, hy_lim⟩ :=
    hlag_y.tendsto_subseq (fun n ↦ subset_closure ⟨⟨t n, ht_nonneg n⟩, rfl⟩)
  have hy_lim' : Tendsto (fun k ↦ ψ (t (φ k)) y) atTop (𝓝 yLim) := hy_lim
  have hsub_top : Tendsto (fun k ↦ t (φ k)) atTop atTop := ht_top.comp hφ_mono.tendsto_atTop
  have hy_shift_lim : Tendsto (fun k ↦ ψ (t (φ k) + p) y) atTop (𝓝 yLim) := by
    rw [Metric.tendsto_atTop] at hy_lim' ⊢
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := hy_lim' (δ / 2) (half_pos hδ)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hy.2.comp hsub_top) (δ / 2) (half_pos hδ)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1 := hN₁ k (le_max_left _ _ |>.trans hk)
    have h2 := hN₂ k (le_max_right _ _ |>.trans hk)
    rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
    exact (dist_triangle _ _ _).trans_lt (by linarith)
  have hu_in : (fun k ↦ t (φ k)) ∈ remoteConvSeqs ψ y := ⟨hsub_top, yLim, hy_lim'⟩
  have hv_in : (fun k ↦ t (φ k) + p) ∈ remoteConvSeqs ψ y :=
    ⟨tendsto_add_const_atTop_timeAxis hsub_top p, yLim, hy_shift_lim⟩
  have hint_in : interleaveSeq (fun k ↦ t (φ k)) (fun k ↦ t (φ k) + p) ∈ remoteConvSeqs ψ y :=
    ⟨tendsto_interleaveSeq_atTop hsub_top (tendsto_add_const_atTop_timeAxis hsub_top p), yLim,
      tendsto_interleaveSeq_nhds (f := fun r : T ↦ ψ r y) hy_lim' hy_shift_lim⟩
  obtain ⟨_, z₁, hz₁⟩ := hcomp hu_in
  obtain ⟨_, z₂, hz₂⟩ := hcomp hv_in
  have hz_eq : z₁ = z₂ := eq_of_interleave_conv hz₁ hz₂ (hcomp hint_in)
  subst hz_eq
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hz₁ (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hz₂ (ε / 2) (half_pos hε)
  have h1 := hK₁ (max K₁ K₂) (le_max_left _ _)
  have h2 := hK₂ (max K₁ K₂) (le_max_right _ _)
  have h3 := ht_ge (φ (max K₁ K₂))
  have htri : dist (ϕ (t (φ (max K₁ K₂)) + p) x) (ϕ (t (φ (max K₁ K₂))) x) < ε :=
    (dist_triangle_right _ _ z₁).trans_lt (by linarith)
  linarith

/-- **Theorem `thRAP4` (remotely stationary case)**: if $y$ is positively Lagrange stable and
remotely stationary, and $x$ is remotely comparable with $y$, then $x$ is remotely stationary. -/
theorem IsRemotelyRecurrenceComparable.isRemotelyStationaryPt {ϕ : Flow T X} {ψ : Flow T Y}
    {x : X} {y : Y} (hcomp : IsRemotelyRecurrenceComparable ϕ ψ x y)
    (hlag_y : ψ.IsPosLagrangeStable y) (hy : ψ.IsRemotelyStationaryPt y) :
    ϕ.IsRemotelyStationaryPt x :=
  fun p hp ↦ hcomp.isRemotelyPeriodicPt hlag_y (hy p hp)

/-- Binary product flow `(t, (a, b)) ↦ (ϕ₁ t a, ϕ₂ t b)` on `A × B`.
This defines the product-flow construction appearing in Lemma 2.17 (`lEAP2`(i));
it does not prove the equi-almost periodicity statement of Lemma 2.17 (`lEAP2`(i)). -/
def prodFlow {τ A B : Type*} [TopologicalSpace τ] [TopologicalSpace A] [TopologicalSpace B]
    [AddMonoid τ] (ϕ₁ : Flow τ A) (ϕ₂ : Flow τ B) : Flow τ (A × B) where
  toFun t p := (ϕ₁ t p.1, ϕ₂ t p.2)
  cont' := by fun_prop
  map_add' t₁ t₂ p := Prod.ext (ϕ₁.map_add t₁ t₂ p.1) (ϕ₂.map_add t₁ t₂ p.2)
  map_zero' p := Prod.ext (ϕ₁.map_zero_apply p.1) (ϕ₂.map_zero_apply p.2)

end DynamicalComparability

end Papers.arxiv_2603_07503
