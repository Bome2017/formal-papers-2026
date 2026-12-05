module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

/-!
# Metric Space Exit Times, Recurrence Times, and Isometric Flows

This file formalizes the metric-space recurrence framework of Kotowski and Oszmaniec
(`arXiv:2601.10409v3`): exit times, first and subsequent recurrence times, packing and covering
numbers of subsets of a pseudo-metric space, and upper bounds on first and subsequent recurrence
times for continuous one-parameter isometric flows in terms of exit times and packing numbers.

## Main declarations

- `exitTimeSet`, `exitTime`,
  `HasFiniteExitTime`: the exit time $t_{\mathrm{exit}}(\varepsilon)$ of a
  trajectory $x : \mathbb{R} \to X$ from the $\varepsilon$-ball around $x_0$.
- `recTimeSet`, `recTime`: the first recurrence time
  $t_{\mathrm{rec}}(\varepsilon)$ after $t_{\mathrm{exit}}(\varepsilon)$.
- `kthExitTime`, `kthRecTime`: the $k$-th exit and recurrence
  times $t_{\mathrm{exit}}^{(k)}(\varepsilon)$ and $t_{\mathrm{rec}}^{(k)}(\varepsilon)$.
- `IsSeparated`, `IsPackingOf`,
  `packingCardSet`, `packingNumber`: $\varepsilon$-packings and
  the packing number $\mathcal{N}_{\mathrm{pack}}(S, \varepsilon)$ of $S \subseteq X$.
- `IsCoveringOf`, `coveringCardSet`,
  `coveringNumber`, `coveringNumber_image_le`: $\varepsilon$-coverings, the covering number
  $\mathcal{N}_{\mathrm{cov}}(S, \varepsilon)$ of $S \subseteq X$, and monotonicity under
  distance-nonincreasing maps.
- `IsIsometricFlow`: a one-parameter action $\varphi : \mathbb{R} \to X \to X$
  preserving distance.
- `recTime_le_exitTime_mul_packingNumber`,
  `exists_recurrence_le_exitTime_mul_packingNumber`: Proposition 1 bound
  $t_{\mathrm{rec}}(\varepsilon) \le t_{\mathrm{exit}}(\varepsilon) \cdot
  \mathcal{N}_{\mathrm{pack}}(S, \varepsilon)$.
- `kthRecTime_le_mul_exitTime_two_mul_packingNumber`: subsequent recurrence bound
  $t_{\mathrm{rec}}^{(k)}(\varepsilon) \le k \cdot t_{\mathrm{exit}}(2\varepsilon) \cdot
  \mathcal{N}_{\mathrm{pack}}(S, \varepsilon / 2)$.

## Source correspondence

-  (`PRL_main.tex:269-271`) ↔ `exitTimeSet`,
  `exitTime`
-  (`PRL_main.tex:273-275`) ↔ `recTimeSet`,
  `recTime`, `kthExitTime`, `kthRecTime`
-  (`PRL_appendix.tex:6-15`) ↔ `packingNumber`,
  `coveringNumber`, `coveringNumber_le_packingNumber`,
  `coveringNumber_two_mul_le_packingNumber`, `packingNumber_le_coveringNumber_half`,
  `counterexample_packingNumber_le_coveringNumber`
- ,  (`PRL_appendix.tex:19-70`) ↔
  `exists_iterate_dist_lt_of_isPacking_bdd`,
  `exists_recurrence_le_exitTime_mul_packingNumber`,
  `recTime_le_exitTime_mul_packingNumber`
-  (`PRL_appendix.tex:155-158`) ↔ `coveringNumber_image_le`
-  (`PRL_supplement.tex:18-33`) ↔
  `exists_strictMono_iterate_dist_lt_of_isPacking_bdd`,
  `exitTime_shift_eq`, `exitTime_from_near_le_exitTime_two_mul`,
  `kthRecTime_le_mul_exitTime_two_mul_packingNumber`

## Formalization notes

* Equation `\eqref{eq:pack-cov}` (`PRL_appendix.tex:14` in `arXiv:2601.10409v3`): under the
  paper's `ε ≤ dist` packing and open-ball (`Metric.ball`) internal covering definitions,
  the left inequality `N_cov(S, 2ε) ≤ N_pack(S, ε)` holds
  (`coveringNumber_two_mul_le_packingNumber`), whereas the right inequality
  `N_pack(S, ε) ≤ N_cov(S, ε)` is false on `S = Set.Icc (0 : ℝ) 1` at `ε = 1`
  (`counterexample_packingNumber_le_coveringNumber`), with sharp repair
  `N_pack(S, ε) ≤ N_cov(S, ε / 2)` (`packingNumber_le_coveringNumber_half`).
-/

@[expose] public section

namespace Papers.arxiv_2601_10409

section ExitAndRecurrenceTimes

variable {X : Type*} [PseudoMetricSpace X]

/-- The set of positive times at which the trajectory `x` is at distance at least `ε` from `x₀`. -/
def exitTimeSet (x : ℝ → X) (x₀ : X) (ε : ℝ) : Set ℝ :=
  { t : ℝ | 0 < t ∧ ε ≤ dist x₀ (x t) }

theorem exitTimeSet_def (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    exitTimeSet x x₀ ε = { t : ℝ | 0 < t ∧ ε ≤ dist x₀ (x t) } :=
  rfl

@[simp, grind =]
theorem mem_exitTimeSet {x : ℝ → X} {x₀ : X} {ε t : ℝ} :
    t ∈ exitTimeSet x x₀ ε ↔ 0 < t ∧ ε ≤ dist x₀ (x t) :=
  Iff.rfl

/-- The exit time `t_exit(ε)` of a trajectory `x : ℝ → X` on scale `ε` around `x₀`, defined as the
infimum of positive times `t > 0` with `dist x₀ (x t) ≥ ε`. -/
noncomputable def exitTime (x : ℝ → X) (x₀ : X) (ε : ℝ) : ℝ :=
  sInf (exitTimeSet x x₀ ε)

theorem exitTime_def (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    exitTime x x₀ ε = sInf (exitTimeSet x x₀ ε) :=
  rfl

/-- Predicate expressing that the trajectory `x` leaves the open `ε`-ball around `x₀` at some
positive finite time `t > 0`. -/
def HasFiniteExitTime (x : ℝ → X) (x₀ : X) (ε : ℝ) : Prop :=
  (exitTimeSet x x₀ ε).Nonempty

theorem hasFiniteExitTime_def (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    HasFiniteExitTime x x₀ ε = (exitTimeSet x x₀ ε).Nonempty :=
  rfl

@[simp, grind =]
theorem hasFiniteExitTime_iff (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    HasFiniteExitTime x x₀ ε ↔ (exitTimeSet x x₀ ε).Nonempty :=
  Iff.rfl

/-- The set of times strictly after `exitTime x x₀ ε` at which the trajectory `x` returns within
distance `ε` of `x₀`. -/
def recTimeSet (x : ℝ → X) (x₀ : X) (ε : ℝ) : Set ℝ :=
  { t : ℝ | exitTime x x₀ ε < t ∧ dist x₀ (x t) ≤ ε }

theorem recTimeSet_def (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    recTimeSet x x₀ ε = { t : ℝ | exitTime x x₀ ε < t ∧ dist x₀ (x t) ≤ ε } :=
  rfl

@[simp, grind =]
theorem mem_recTimeSet {x : ℝ → X} {x₀ : X} {ε t : ℝ} :
    t ∈ recTimeSet x x₀ ε ↔ exitTime x x₀ ε < t ∧ dist x₀ (x t) ≤ ε :=
  Iff.rfl

/-- The first recurrence time `t_rec(ε)` of a trajectory `x : ℝ → X` on scale `ε` around `x₀`,
defined as the infimum of times `t > exitTime x x₀ ε` with `dist x₀ (x t) ≤ ε`. -/
noncomputable def recTime (x : ℝ → X) (x₀ : X) (ε : ℝ) : ℝ :=
  sInf (recTimeSet x x₀ ε)

theorem recTime_def (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    recTime x x₀ ε = sInf (recTimeSet x x₀ ε) :=
  rfl

/-- The `k`-th recurrence time `t_rec^{(k)}(ε)` of a trajectory `x : ℝ → X` around `x₀`, defined
recursively by `t_rec^{(0)}(ε) = 0` and, for `k + 1`, as the first return to `{y | dist x₀ y ≤ ε}`
strictly after the `(k + 1)`-st exit time after `t_rec^{(k)}(ε)`. -/
noncomputable def kthRecTime (x : ℝ → X) (x₀ : X) (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    sInf { t : ℝ |
      sInf { s : ℝ | kthRecTime x x₀ ε k < s ∧ ε ≤ dist x₀ (x s) } < t ∧ dist x₀ (x t) ≤ ε }

/-- The `k`-th exit time `t_exit^{(k)}(ε)` of a trajectory `x : ℝ → X` around `x₀`, defined by
`t_exit^{(0)}(ε) = 0` and, for `k + 1`, as the first exit from `{y | dist x₀ y < ε}` strictly after
`kthRecTime x x₀ ε k`. -/
noncomputable def kthExitTime (x : ℝ → X) (x₀ : X) (ε : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => sInf { t : ℝ | kthRecTime x x₀ ε k < t ∧ ε ≤ dist x₀ (x t) }

@[simp, grind =]
theorem kthRecTime_zero (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    kthRecTime x x₀ ε 0 = 0 :=
  rfl

@[simp, grind =]
theorem kthExitTime_zero (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    kthExitTime x x₀ ε 0 = 0 :=
  rfl

theorem kthExitTime_succ (x : ℝ → X) (x₀ : X) (ε : ℝ) (k : ℕ) :
    kthExitTime x x₀ ε (k + 1) =
      sInf { t : ℝ | kthRecTime x x₀ ε k < t ∧ ε ≤ dist x₀ (x t) } :=
  rfl

theorem kthRecTime_succ (x : ℝ → X) (x₀ : X) (ε : ℝ) (k : ℕ) :
    kthRecTime x x₀ ε (k + 1) =
      sInf { t : ℝ | kthExitTime x x₀ ε (k + 1) < t ∧ dist x₀ (x t) ≤ ε } :=
  rfl

@[simp, grind =]
theorem kthExitTime_one (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    kthExitTime x x₀ ε 1 = exitTime x x₀ ε :=
  rfl

@[simp, grind =]
theorem kthRecTime_one (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    kthRecTime x x₀ ε 1 = recTime x x₀ ε :=
  rfl

/-- The exit-time set `exitTimeSet x x₀ ε` is bounded below by `0`. -/
theorem bddBelow_exitTimeSet (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    BddBelow (exitTimeSet x x₀ ε) :=
  ⟨0, fun _ ht ↦ ht.1.le⟩

/-- The recurrence-time set `recTimeSet x x₀ ε` is bounded below by `exitTime x x₀ ε`. -/
theorem bddBelow_recTimeSet (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    BddBelow (recTimeSet x x₀ ε) :=
  ⟨exitTime x x₀ ε, fun _ ht ↦ ht.1.le⟩

/-- The exit time `exitTime x x₀ ε` is always nonnegative. -/
theorem exitTime_nonneg (x : ℝ → X) (x₀ : X) (ε : ℝ) :
    0 ≤ exitTime x x₀ ε :=
  Real.sInf_nonneg fun _ ht ↦ ht.1.le

/-- Any positive time `t > 0` with `ε ≤ dist x₀ (x t)` is an upper bound on `exitTime x x₀ ε`. -/
theorem exitTime_le_of_mem {x : ℝ → X} {x₀ : X} {ε t : ℝ}
    (ht : 0 < t) (hd : ε ≤ dist x₀ (x t)) :
    exitTime x x₀ ε ≤ t :=
  csInf_le (bddBelow_exitTimeSet x x₀ ε) ⟨ht, hd⟩

/-- Any time `t > exitTime x x₀ ε` with `dist x₀ (x t) ≤ ε` is an upper bound on
`recTime x x₀ ε`. -/
theorem recTime_le_of_mem {x : ℝ → X} {x₀ : X} {ε t : ℝ}
    (ht : exitTime x x₀ ε < t) (hd : dist x₀ (x t) ≤ ε) :
    recTime x x₀ ε ≤ t :=
  csInf_le (bddBelow_recTimeSet x x₀ ε) ⟨ht, hd⟩

/-- If `x` has finite exit time and stays strictly within distance `ε` of `x₀` on `(0, T)`, then
`T ≤ exitTime x x₀ ε`. -/
theorem le_exitTime_of_forall_lt {x : ℝ → X} {x₀ : X} {ε T : ℝ}
    (hfin : HasFiniteExitTime x x₀ ε)
    (hT : ∀ t ∈ Set.Ioo 0 T, dist x₀ (x t) < ε) :
    T ≤ exitTime x x₀ ε :=
  le_csInf hfin fun t ⟨ht0, htd⟩ ↦ not_lt.mp fun htT ↦ (hT t ⟨ht0, htT⟩).not_ge htd

/-- If `recTimeSet x x₀ ε` is nonempty and `dist x₀ (x t) > ε` for all
`t ∈ (exitTime x x₀ ε, T]`, then `T ≤ recTime x x₀ ε`. -/
theorem le_recTime_of_forall_gt {x : ℝ → X} {x₀ : X} {ε T : ℝ}
    (hrec : (recTimeSet x x₀ ε).Nonempty)
    (hT : ∀ t ∈ Set.Ioc (exitTime x x₀ ε) T, ε < dist x₀ (x t)) :
    T ≤ recTime x x₀ ε :=
  le_csInf hrec fun t ⟨ht0, htd⟩ ↦ not_lt.mp fun htT ↦ (hT t ⟨ht0, htT.le⟩).not_ge htd

/-- If `x` is continuous and `recTimeSet x x₀ ε` is nonempty, then at the recurrence time
`recTime x x₀ ε` we have `dist x₀ (x (recTime x x₀ ε)) ≤ ε`. -/
theorem dist_recTime_le {x : ℝ → X} {x₀ : X} {ε : ℝ}
    (hc : Continuous x) (hrec : (recTimeSet x x₀ ε).Nonempty) :
    dist x₀ (x (recTime x x₀ ε)) ≤ ε := by
  have hclosed : IsClosed { t : ℝ | dist x₀ (x t) ≤ ε } :=
    isClosed_le (continuous_const.dist hc) continuous_const
  have hsub : recTimeSet x x₀ ε ⊆ { t : ℝ | dist x₀ (x t) ≤ ε } := fun _ ht ↦ ht.2
  exact hclosed.closure_subset_iff.mpr hsub
    ((isGLB_csInf hrec (bddBelow_recTimeSet x x₀ ε)).mem_closure hrec)

/-- If `x` is continuous, `recTimeSet x x₀ ε` is nonempty, `exitTime x x₀ ε < T`, and
`dist x₀ (x t) > ε` for all `t ∈ (exitTime x x₀ ε, T]`, then `T < recTime x x₀ ε`. -/
theorem lt_recTime_of_forall_gt {x : ℝ → X} {x₀ : X} {ε T : ℝ}
    (hc : Continuous x) (hrec : (recTimeSet x x₀ ε).Nonempty)
    (hT_gt : exitTime x x₀ ε < T)
    (hT : ∀ t ∈ Set.Ioc (exitTime x x₀ ε) T, ε < dist x₀ (x t)) :
    T < recTime x x₀ ε := by
  have hle : T ≤ recTime x x₀ ε := le_recTime_of_forall_gt hrec hT
  refine hle.lt_of_ne fun hEq ↦ ?_
  have hdist_le : dist x₀ (x T) ≤ ε := hEq ▸ dist_recTime_le hc hrec
  exact (hT T ⟨hT_gt, le_rfl⟩).not_ge hdist_le

/-- If `x` is continuous and has finite exit time, then at `exitTime x x₀ ε` the distance from
`x₀` is at least `ε`. -/
theorem le_dist_exitTime {x : ℝ → X} {x₀ : X} {ε : ℝ}
    (hc : Continuous x) (hfin : HasFiniteExitTime x x₀ ε) :
    ε ≤ dist x₀ (x (exitTime x x₀ ε)) := by
  have hclosed : IsClosed { t : ℝ | ε ≤ dist x₀ (x t) } :=
    isClosed_le continuous_const (continuous_const.dist hc)
  have hsub : exitTimeSet x x₀ ε ⊆ { t : ℝ | ε ≤ dist x₀ (x t) } := fun _ ht ↦ ht.2
  exact hclosed.closure_subset_iff.mpr hsub
    ((isGLB_csInf hfin (bddBelow_exitTimeSet x x₀ ε)).mem_closure hfin)

/-- If `x` is continuous, `x 0 = x₀`, `0 < ε`, and `x` has finite exit time, then
`0 < exitTime x x₀ ε`. -/
theorem exitTime_pos {x : ℝ → X} {x₀ : X} {ε : ℝ}
    (hc : Continuous x) (hx0 : x 0 = x₀) (hε : 0 < ε) (hfin : HasFiniteExitTime x x₀ ε) :
    0 < exitTime x x₀ ε := by
  refine (exitTime_nonneg x x₀ ε).lt_of_ne' fun hEq ↦ ?_
  have hle : ε ≤ dist x₀ (x 0) := hEq ▸ le_dist_exitTime hc hfin
  rw [hx0, dist_self] at hle
  exact hε.not_ge hle

/-- If `x 0 = x₀` and `0 < ε`, then at any nonnegative time `t < exitTime x x₀ ε` we have
`dist x₀ (x t) < ε`. -/
theorem dist_lt_of_lt_exitTime {x : ℝ → X} {x₀ : X} {ε t : ℝ}
    (hx0 : x 0 = x₀) (hε : 0 < ε) (ht0 : 0 ≤ t) (ht : t < exitTime x x₀ ε) :
    dist x₀ (x t) < ε := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simpa [hx0] using hε
  · by_contra! hge
    exact ht.not_ge (exitTime_le_of_mem ht_pos hge)

/-- If `x` is continuous, `x 0 = x₀`, `0 < ε`, and `x` has finite exit time, then for every
`t ∈ [0, exitTime x x₀ ε]` we have `dist x₀ (x t) ≤ ε`. -/
theorem dist_le_of_le_exitTime {x : ℝ → X} {x₀ : X} {ε t : ℝ}
    (hc : Continuous x) (hx0 : x 0 = x₀) (hε : 0 < ε)
    (ht0 : 0 ≤ t) (ht : t ≤ exitTime x x₀ ε) :
    dist x₀ (x t) ≤ ε := by
  rcases ht.lt_or_eq with hlt | rfl
  · exact (dist_lt_of_lt_exitTime hx0 hε ht0 hlt).le
  · rcases ht0.eq_or_lt with hEq | hpos
    · rw [← hEq, hx0, dist_self]
      exact hε.le
    · have hclosed : IsClosed { s : ℝ | dist x₀ (x s) ≤ ε } :=
        isClosed_le (continuous_const.dist hc) continuous_const
      have hsub : Set.Ico 0 (exitTime x x₀ ε) ⊆ { s : ℝ | dist x₀ (x s) ≤ ε } :=
        fun s hs ↦ (dist_lt_of_lt_exitTime hx0 hε hs.1 hs.2).le
      have hmem : exitTime x x₀ ε ∈ closure (Set.Ico 0 (exitTime x x₀ ε)) := by
        rw [closure_Ico hpos.ne]
        exact ⟨hpos.le, le_rfl⟩
      exact hclosed.closure_subset_iff.mpr hsub hmem

/-- If `x` is continuous, `x 0 = x₀`, `0 < ε`, and `x` has finite exit time, then
`dist x₀ (x (exitTime x x₀ ε)) = ε`. -/
theorem dist_exitTime_eq {x : ℝ → X} {x₀ : X} {ε : ℝ}
    (hc : Continuous x) (hx0 : x 0 = x₀) (hε : 0 < ε) (hfin : HasFiniteExitTime x x₀ ε) :
    dist x₀ (x (exitTime x x₀ ε)) = ε :=
  le_antisymm
    (dist_le_of_le_exitTime hc hx0 hε (exitTime_nonneg x x₀ ε) le_rfl)
    (le_dist_exitTime hc hfin)

/-- Finiteness of exit time is downward-monotone in the threshold `ε`. -/
theorem hasFiniteExitTime_of_le {x : ℝ → X} {x₀ : X} {ε₁ ε₂ : ℝ}
    (h12 : ε₁ ≤ ε₂) (hfin2 : HasFiniteExitTime x x₀ ε₂) :
    HasFiniteExitTime x x₀ ε₁ := by
  rcases hfin2 with ⟨t, ht0, htd⟩
  exact ⟨t, ht0, h12.trans htd⟩

/-- The exit time is monotone in the scale `ε` on the domain where the larger scale has finite
exit time. -/
theorem exitTime_mono {x : ℝ → X} {x₀ : X} {ε₁ ε₂ : ℝ}
    (h12 : ε₁ ≤ ε₂) (hfin2 : HasFiniteExitTime x x₀ ε₂) :
    exitTime x x₀ ε₁ ≤ exitTime x x₀ ε₂ :=
  csInf_le_csInf (bddBelow_exitTimeSet x x₀ ε₁) hfin2 fun _ ht ↦ ⟨ht.1, h12.trans ht.2⟩

/-- If `x` does not have finite `ε`-exit time around `x₀`, then `exitTime x x₀ ε = 0`. -/
theorem exitTime_eq_zero_of_not_hasFiniteExitTime {x : ℝ → X} {x₀ : X} {ε : ℝ}
    (hfin : ¬ HasFiniteExitTime x x₀ ε) :
    exitTime x x₀ ε = 0 := by
  rw [hasFiniteExitTime_iff, Set.not_nonempty_iff_eq_empty] at hfin
  rw [exitTime_def, hfin, Real.sInf_empty]

/-- If `x` does not have finite `ε`-exit time around `x₀`, then `recTime x x₀ ε = 0`. -/
theorem recTime_eq_zero_of_not_hasFiniteExitTime {x : ℝ → X} {x₀ : X} {ε : ℝ}
    (hfin : ¬ HasFiniteExitTime x x₀ ε) :
    recTime x x₀ ε = 0 := by
  have hempty : exitTimeSet x x₀ ε = ∅ := Set.not_nonempty_iff_eq_empty.mp hfin
  have hexit0 : exitTime x x₀ ε = 0 := exitTime_eq_zero_of_not_hasFiniteExitTime hfin
  have hrec_eq : recTimeSet x x₀ ε = Set.Ioi 0 := by
    ext t
    rw [mem_recTimeSet, hexit0, Set.mem_Ioi, and_iff_left_iff_imp]
    intro ht
    by_contra! hgt
    have hmem : t ∈ exitTimeSet x x₀ ε := ⟨ht, hgt.le⟩
    rw [hempty] at hmem
    exact hmem
  rw [recTime_def, hrec_eq, csInf_Ioi]

end ExitAndRecurrenceTimes

section PackingAndCovering

variable {X : Type*} [PseudoMetricSpace X]

/-- A finite subset `A : Finset X` is `ε`-separated if every pair of distinct elements of `A` is at
distance at least `ε`. -/
def IsSeparated (ε : ℝ) (A : Finset X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ε ≤ dist x y

theorem isSeparated_def (ε : ℝ) (A : Finset X) :
    IsSeparated ε A = (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ε ≤ dist x y) :=
  rfl

@[simp, grind =]
theorem isSeparated_iff (ε : ℝ) (A : Finset X) :
    IsSeparated ε A ↔ ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ε ≤ dist x y :=
  Iff.rfl

/-- A finite set `A : Finset X` is an `ε`-packing of `S : Set X` if `A ⊆ S` and `A` is
`ε`-separated. -/
def IsPackingOf (S : Set X) (ε : ℝ) (A : Finset X) : Prop :=
  (↑A : Set X) ⊆ S ∧ IsSeparated ε A

theorem isPackingOf_def (S : Set X) (ε : ℝ) (A : Finset X) :
    IsPackingOf S ε A = ((↑A : Set X) ⊆ S ∧ IsSeparated ε A) :=
  rfl

@[simp, grind =]
theorem isPackingOf_iff (S : Set X) (ε : ℝ) (A : Finset X) :
    IsPackingOf S ε A ↔ (↑A : Set X) ⊆ S ∧ IsSeparated ε A :=
  Iff.rfl

/-- The set of cardinalities of finite `ε`-packings of `S`. -/
def packingCardSet (S : Set X) (ε : ℝ) : Set ℕ :=
  { n : ℕ | ∃ A : Finset X, IsPackingOf S ε A ∧ A.card = n }

theorem packingCardSet_def (S : Set X) (ε : ℝ) :
    packingCardSet S ε = { n : ℕ | ∃ A : Finset X, IsPackingOf S ε A ∧ A.card = n } :=
  rfl

@[simp, grind =]
theorem mem_packingCardSet {S : Set X} {ε : ℝ} {n : ℕ} :
    n ∈ packingCardSet S ε ↔ ∃ A : Finset X, IsPackingOf S ε A ∧ A.card = n :=
  Iff.rfl

/-- The packing number `N_pack(S, ε)` of `S : Set X` at scale `ε`, defined as the supremum of
cardinalities of finite `ε`-packings of `S`. -/
noncomputable def packingNumber (S : Set X) (ε : ℝ) : ℕ :=
  sSup (packingCardSet S ε)

theorem packingNumber_def (S : Set X) (ε : ℝ) :
    packingNumber S ε = sSup (packingCardSet S ε) :=
  rfl

/-- A finite set `A : Finset X` is an internal `ε`-covering of `S : Set X` if `A ⊆ S` and the open
`ε`-balls centered at `A` cover `S`. -/
def IsCoveringOf (S : Set X) (ε : ℝ) (A : Finset X) : Prop :=
  (↑A : Set X) ⊆ S ∧ S ⊆ ⋃ x ∈ A, Metric.ball x ε

theorem isCoveringOf_def (S : Set X) (ε : ℝ) (A : Finset X) :
  IsCoveringOf S ε A = ((↑A : Set X) ⊆ S ∧ S ⊆ ⋃ x ∈ A, Metric.ball x ε) :=
  rfl

@[simp, grind =]
theorem isCoveringOf_iff (S : Set X) (ε : ℝ) (A : Finset X) :
    IsCoveringOf S ε A ↔ (↑A : Set X) ⊆ S ∧ S ⊆ ⋃ x ∈ A, Metric.ball x ε :=
  Iff.rfl

/-- The set of cardinalities of finite internal `ε`-coverings of `S`. -/
def coveringCardSet (S : Set X) (ε : ℝ) : Set ℕ :=
  { n : ℕ | ∃ A : Finset X, IsCoveringOf S ε A ∧ A.card = n }

theorem coveringCardSet_def (S : Set X) (ε : ℝ) :
    coveringCardSet S ε = { n : ℕ | ∃ A : Finset X, IsCoveringOf S ε A ∧ A.card = n } :=
  rfl

@[simp, grind =]
theorem mem_coveringCardSet {S : Set X} {ε : ℝ} {n : ℕ} :
    n ∈ coveringCardSet S ε ↔ ∃ A : Finset X, IsCoveringOf S ε A ∧ A.card = n :=
  Iff.rfl

/-- The covering number `N_cov(S, ε)` of `S : Set X` at scale `ε`, defined as the infimum of
cardinalities of finite internal `ε`-coverings of `S`. -/
noncomputable def coveringNumber (S : Set X) (ε : ℝ) : ℕ :=
  sInf (coveringCardSet S ε)

theorem coveringNumber_def (S : Set X) (ε : ℝ) :
    coveringNumber S ε = sInf (coveringCardSet S ε) :=
  rfl

/-- The empty finset is always an `ε`-packing of `S`. -/
theorem isPackingOf_empty (S : Set X) (ε : ℝ) :
    IsPackingOf S ε ∅ :=
  ⟨by simp, fun _ hx ↦ by simp at hx⟩

/-- `0` always belongs to `packingCardSet S ε`. -/
theorem zero_mem_packingCardSet (S : Set X) (ε : ℝ) :
    0 ∈ packingCardSet S ε :=
  ⟨∅, isPackingOf_empty S ε, Finset.card_empty⟩

/-- `packingCardSet S ε` is always nonempty. -/
theorem packingCardSet_nonempty (S : Set X) (ε : ℝ) :
    (packingCardSet S ε).Nonempty :=
  ⟨0, zero_mem_packingCardSet S ε⟩

/-- Any finite `ε`-packing of `S` has cardinality at most `packingNumber S ε` provided
`packingCardSet S ε` is bounded above. -/
theorem card_le_packingNumber {S : Set X} {ε : ℝ} {A : Finset X}
    (hA : IsPackingOf S ε A) (hbdd : BddAbove (packingCardSet S ε)) :
    A.card ≤ packingNumber S ε :=
  le_csSup hbdd ⟨A, hA, rfl⟩

/-- When `packingCardSet S ε` is bounded above, there exists a finite `ε`-packing of `S` attaining
the cardinality `packingNumber S ε`. -/
theorem exists_isPackingOf_card_eq_packingNumber {S : Set X} {ε : ℝ}
    (hbdd : BddAbove (packingCardSet S ε)) :
    ∃ A : Finset X, IsPackingOf S ε A ∧ A.card = packingNumber S ε :=
  Nat.sSup_mem (packingCardSet_nonempty S ε) hbdd

/-- If `S` is nonempty and `packingCardSet S ε` is bounded above, then `1 ≤ packingNumber S ε`. -/
theorem one_le_packingNumber_of_nonempty {S : Set X} {ε : ℝ}
    (hS : S.Nonempty) (hbdd : BddAbove (packingCardSet S ε)) :
    1 ≤ packingNumber S ε := by
  rcases hS with ⟨x, hx⟩
  have hA : IsPackingOf S ε {x} := by
    refine ⟨by simpa using hx, fun a ha b hb hab ↦ ?_⟩
    rw [Finset.mem_singleton] at ha hb
    exact False.elim (hab (ha.trans hb.symm))
  simpa using card_le_packingNumber hA hbdd

/-- If a map `f : X → α` into a finite type `α` assigns distinct values to any two points of `S`
at distance at least `ε` (equivalently, any two points of `S` in the same fiber of `f` have
distance `< ε`), then any `ε`-packing `A` of `S` has cardinality at most `Fintype.card α`. -/
theorem card_le_of_isPackingOf_of_partition {α : Type*} [Fintype α]
    {S : Set X} {ε : ℝ} {f : X → α}
    (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y → dist x y < ε)
    {A : Finset X} (hA : IsPackingOf S ε A) :
    A.card ≤ Fintype.card α := by
  have hinj : Set.InjOn f (↑A : Set X) := by
    intro x hx y hy hxy
    by_contra hne
    exact (hf x (hA.1 hx) y (hA.1 hy) hxy).not_ge (hA.2 x hx y hy hne)
  exact Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) hinj

/-- If `f : X → α` into a finite type `α` has fibers on `S` of diameter `< ε`, then
`packingCardSet S ε` is bounded above. -/
theorem bddAbove_packingCardSet_of_partition {α : Type*} [Finite α]
    {S : Set X} {ε : ℝ} {f : X → α}
    (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y → dist x y < ε) :
    BddAbove (packingCardSet S ε) := by
  have := Fintype.ofFinite α
  exact ⟨Fintype.card α, fun _ ⟨_, hA, hcard⟩ ↦
    hcard ▸ card_le_of_isPackingOf_of_partition hf hA⟩

/-- If `f : X → α` into a finite type `α` has fibers on `S` of diameter `< ε`, then
`packingNumber S ε ≤ Fintype.card α`. -/
theorem packingNumber_le_of_partition {α : Type*} [Fintype α]
    {S : Set X} {ε : ℝ} {f : X → α}
    (hf : ∀ x ∈ S, ∀ y ∈ S, f x = f y → dist x y < ε) :
    packingNumber S ε ≤ Fintype.card α :=
  csSup_le (packingCardSet_nonempty S ε) fun _ ⟨_, hA, hcard⟩ ↦
    hcard ▸ card_le_of_isPackingOf_of_partition hf hA

/-- If a finite set `C : Finset X` covers `S` by open balls of radius `ε / 2`, then every
`ε`-packing `A` of `S` has cardinality at most `C.card`. -/
theorem card_le_of_isPackingOf_of_ball_cover {S : Set X} {ε : ℝ} {C : Finset X}
    (hC : S ⊆ ⋃ z ∈ C, Metric.ball z (ε / 2))
    {A : Finset X} (hA : IsPackingOf S ε A) :
    A.card ≤ C.card := by
  classical
  have hex : ∀ x : A, ∃ z : C, dist x.1 z.1 < ε / 2 := by
    intro x
    have hxS : x.1 ∈ S := hA.1 x.2
    have hxU := hC hxS
    rw [Set.mem_iUnion₂] at hxU
    rcases hxU with ⟨z, hzC, hxz⟩
    exact ⟨⟨z, hzC⟩, Metric.mem_ball.mp hxz⟩
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro x y hxy
    ext
    by_contra hne
    have hsep : ε ≤ dist x.1 y.1 := hA.2 x.1 x.2 y.1 y.2 hne
    have htri : dist x.1 y.1 < ε := by
      calc
        dist x.1 y.1 ≤ dist x.1 (g x).1 + dist (g x).1 y.1 := dist_triangle _ _ _
        _ = dist x.1 (g y).1 + dist y.1 (g y).1 := by rw [hxy, dist_comm (g y).1 y.1]
        _ < ε / 2 + ε / 2 := add_lt_add (hxy ▸ hg x) (hg y)
        _ = ε := add_halves ε
    exact htri.not_ge hsep
  simpa using Fintype.card_le_of_injective g hinj

/-- If `C : Finset X` covers `S` by open balls of radius `ε / 2`, then `packingCardSet S ε` is
bounded above. -/
theorem bddAbove_packingCardSet_of_ball_cover {S : Set X} {ε : ℝ} {C : Finset X}
    (hC : S ⊆ ⋃ z ∈ C, Metric.ball z (ε / 2)) :
    BddAbove (packingCardSet S ε) :=
  ⟨C.card, fun _ ⟨_, hA, hcard⟩ ↦ hcard ▸ card_le_of_isPackingOf_of_ball_cover hC hA⟩

/-- If `C : Finset X` covers `S` by open balls of radius `ε / 2`, then
`packingNumber S ε ≤ C.card`. -/
theorem packingNumber_le_card_of_ball_cover {S : Set X} {ε : ℝ} {C : Finset X}
    (hC : S ⊆ ⋃ z ∈ C, Metric.ball z (ε / 2)) :
    packingNumber S ε ≤ C.card :=
  csSup_le (packingCardSet_nonempty S ε) fun _ ⟨_, hA, hcard⟩ ↦
    hcard ▸ card_le_of_isPackingOf_of_ball_cover hC hA

/-- If `coveringCardSet S (ε / 2)` is nonempty, then
`packingNumber S ε ≤ coveringNumber S (ε / 2)`. -/
theorem packingNumber_le_coveringNumber_half {S : Set X} {ε : ℝ}
    (hcov : (coveringCardSet S (ε / 2)).Nonempty) :
    packingNumber S ε ≤ coveringNumber S (ε / 2) := by
  rcases Nat.sInf_mem hcov with ⟨C, hC, hcard⟩
  rw [coveringNumber_def, ← hcard]
  exact packingNumber_le_card_of_ball_cover hC.2

/-- When `packingCardSet S ε` is bounded above and `0 < ε`, any maximal `ε`-packing of `S` is also
an internal `ε`-covering of `S`. -/
theorem exists_isPackingOf_and_isCoveringOf_card_eq_packingNumber {S : Set X} {ε : ℝ}
    (hbdd : BddAbove (packingCardSet S ε)) (hε : 0 < ε) :
    ∃ A : Finset X, IsPackingOf S ε A ∧ IsCoveringOf S ε A ∧ A.card = packingNumber S ε := by
  classical
  rcases exists_isPackingOf_card_eq_packingNumber hbdd with ⟨A, hA, hcard⟩
  refine ⟨A, hA, ⟨hA.1, fun y hyS ↦ ?_⟩, hcard⟩
  by_contra hyCov
  rw [Set.mem_iUnion₂] at hyCov
  push Not at hyCov
  have hyA : y ∉ A := by
    intro hyA
    have hlt : dist y y < ε := by simpa using hε
    exact hyCov y hyA (Metric.mem_ball.mpr hlt)
  have hA' : IsPackingOf S ε (insert y A) := by
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_insert]
      exact Set.insert_subset hyS hA.1
    · intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | huA <;> rcases hv with rfl | hvA
      · exact False.elim (huv rfl)
      · have hnot : u ∉ Metric.ball v ε := hyCov v hvA
        rw [Metric.mem_ball, not_lt] at hnot
        exact hnot
      · have hnot : v ∉ Metric.ball u ε := hyCov u huA
        rw [Metric.mem_ball, dist_comm, not_lt] at hnot
        exact hnot
      · exact hA.2 u huA v hvA huv
  have hle : (insert y A).card ≤ packingNumber S ε := card_le_packingNumber hA' hbdd
  rw [Finset.card_insert_of_notMem hyA, hcard] at hle
  omega

/-- If `packingCardSet S ε` is bounded above and `0 < ε`, then
`coveringNumber S ε ≤ packingNumber S ε`. -/
theorem coveringNumber_le_packingNumber {S : Set X} {ε : ℝ}
    (hbdd : BddAbove (packingCardSet S ε)) (hε : 0 < ε) :
    coveringNumber S ε ≤ packingNumber S ε := by
  rcases exists_isPackingOf_and_isCoveringOf_card_eq_packingNumber hbdd hε with
    ⟨A, _, hAcov, hcard⟩
  exact hcard ▸ Nat.sInf_le ⟨A, hAcov, rfl⟩

/-- If `coveringCardSet S ε₁` is nonempty and `ε₁ ≤ ε₂`, then
`coveringNumber S ε₂ ≤ coveringNumber S ε₁`. -/
theorem coveringNumber_le_of_le {S : Set X} {ε₁ ε₂ : ℝ}
    (hcov : (coveringCardSet S ε₁).Nonempty) (h12 : ε₁ ≤ ε₂) :
    coveringNumber S ε₂ ≤ coveringNumber S ε₁ := by
  rcases Nat.sInf_mem hcov with ⟨C, hC, hcard⟩
  rw [coveringNumber_def, coveringNumber_def, ← hcard]
  refine Nat.sInf_le ⟨C, ⟨hC.1, fun y hy ↦ ?_⟩, rfl⟩
  rcases Set.mem_iUnion₂.mp (hC.2 hy) with ⟨x, hxC, hyx⟩
  exact Set.mem_iUnion₂.mpr ⟨x, hxC, Metric.ball_subset_ball h12 hyx⟩

/-- Left inequality of `\eqref{eq:pack-cov}` (`PRL_appendix.tex:14`): if `packingCardSet S ε` is
bounded above and `0 < ε`, then `coveringNumber S (2 * ε) ≤ packingNumber S ε`. -/
theorem coveringNumber_two_mul_le_packingNumber {S : Set X} {ε : ℝ}
    (hbdd : BddAbove (packingCardSet S ε)) (hε : 0 < ε) :
    coveringNumber S (2 * ε) ≤ packingNumber S ε := by
  rcases exists_isPackingOf_and_isCoveringOf_card_eq_packingNumber hbdd hε with
    ⟨A, _, hAcov, hcard⟩
  have hcov1 : (coveringCardSet S ε).Nonempty := ⟨A.card, A, hAcov, rfl⟩
  exact (coveringNumber_le_of_le hcov1 (by linarith)).trans
    (coveringNumber_le_packingNumber hbdd hε)

/-- Distance-nonincreasing maps do not increase internal covering numbers
(, `PRL_appendix.tex:155-158`): if `f : X → Y` satisfies
`dist (f x) (f y) ≤ dist x y` for all `x, y` and `coveringCardSet S ε` is nonempty, then
`coveringNumber (f '' S) ε ≤ coveringNumber S ε`. -/
theorem coveringNumber_image_le {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    {S : Set X} {ε : ℝ} (hcov : (coveringCardSet S ε).Nonempty) :
    coveringNumber (f '' S) ε ≤ coveringNumber S ε := by
  classical
  rcases Nat.sInf_mem hcov with ⟨C, hC, hcard⟩
  have hImg : IsCoveringOf (f '' S) ε (C.image f) := by
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_image]
      exact Set.image_mono hC.1
    · rintro y ⟨x, hxS, rfl⟩
      rcases Set.mem_iUnion₂.mp (hC.2 hxS) with ⟨c, hcC, hxc⟩
      refine Set.mem_iUnion₂.mpr ⟨f c, Finset.mem_image_of_mem f hcC, ?_⟩
      exact Metric.mem_ball.mpr ((hf x c).trans_lt (Metric.mem_ball.mp hxc))
  calc
    coveringNumber (f '' S) ε ≤ (C.image f).card :=
      Nat.sInf_le ⟨C.image f, hImg, rfl⟩
    _ ≤ C.card := Finset.card_image_le
    _ = coveringNumber S ε := hcard

end PackingAndCovering

section PackCovCounterexample

/-- Counterexample in `ℝ` to the right inequality `N_pack(X, ε) ≤ N_cov(X, ε)` of
`\eqref{eq:pack-cov}` (`PRL_appendix.tex:14`): for the compact interval `S = Set.Icc (0 : ℝ) 1`
and `ε = 1`, `{1 / 2}` is an internal `1`-covering (`coveringNumber S 1 = 1`) and `{0, 1}` is a
`1`-packing (`packingNumber S 1 = 2`), so `¬ (packingNumber S 1 ≤ coveringNumber S 1)`. -/
theorem counterexample_packingNumber_le_coveringNumber :
    let S : Set ℝ := Set.Icc 0 1
    let ε : ℝ := 1
    S.Nonempty ∧ (coveringCardSet S ε).Nonempty ∧ BddAbove (packingCardSet S ε) ∧
      coveringNumber S ε = 1 ∧ packingNumber S ε = 2 ∧
      ¬ (packingNumber S ε ≤ coveringNumber S ε) := by
  intro S ε
  have hS_ne : S.Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hcov_ball : IsCoveringOf S ε ({1 / 2} : Finset ℝ) := by
    refine ⟨by simp [S]; norm_num, fun x hx ↦ ?_⟩
    rw [Set.mem_iUnion₂]
    refine ⟨1 / 2, Finset.mem_singleton_self _, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcov_ne : (coveringCardSet S ε).Nonempty := ⟨1, {1 / 2}, hcov_ball, by simp⟩
  have hcov_le : coveringNumber S ε ≤ 1 := by
    rw [coveringNumber_def]
    exact Nat.sInf_le (show 1 ∈ coveringCardSet S ε from ⟨{1 / 2}, hcov_ball, by simp⟩)
  have hcov_ge : 1 ≤ coveringNumber S ε := by
    rcases Nat.sInf_mem hcov_ne with ⟨C, hC, hcard⟩
    rw [coveringNumber_def, ← hcard]
    have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
    have hmem := hC.2 h0
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨z, hzC, _⟩
    exact Finset.card_pos.mpr ⟨z, hzC⟩
  have hcov_eq : coveringNumber S ε = 1 := le_antisymm hcov_le hcov_ge
  have hpart : ∀ x ∈ S, ∀ y ∈ S,
      (fun z : ℝ ↦ if z = 1 then (1 : Fin 2) else 0) x =
      (fun z : ℝ ↦ if z = 1 then (1 : Fin 2) else 0) y → dist x y < ε := by
    intro x hx y hy hxy
    by_cases hx1 : x = 1 <;> by_cases hy1 : y = 1
    · subst hx1 hy1; simp [ε]
    · simp [hx1, hy1] at hxy
    · simp [hx1, hy1] at hxy
    · have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
      have hylt : y < 1 := lt_of_le_of_ne hy.2 hy1
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hy.1]⟩
  have hbdd : BddAbove (packingCardSet S ε) := bddAbove_packingCardSet_of_partition hpart
  have hpack_le : packingNumber S ε ≤ 2 := by
    simpa using packingNumber_le_of_partition hpart
  have hpack_set : IsPackingOf S ε ({0, 1} : Finset ℝ) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    · intro x hx y hy hxy
      rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · simp [ε, Real.dist_eq]
      · simp [ε, Real.dist_eq]
      · exact absurd rfl hxy
  have hpack_ge : 2 ≤ packingNumber S ε := by
    have hcard2 : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
    simpa [hcard2] using card_le_packingNumber hpack_set hbdd
  have hpack_eq : packingNumber S ε = 2 := le_antisymm hpack_le hpack_ge
  refine ⟨hS_ne, hcov_ne, hbdd, hcov_eq, hpack_eq, by omega⟩

end PackCovCounterexample

section IsometricFlows

variable {X : Type*} [PseudoMetricSpace X]

/-- A one-parameter action `φ : ℝ → X → X` is an isometric flow if `φ 0 = id`,
`φ (s + t) x = φ s (φ t x)`, and each `φ t` preserves distances. -/
structure IsIsometricFlow (φ : ℝ → X → X) : Prop where
  /-- The flow at time `0` is the identity. -/
  map_zero : ∀ x, φ 0 x = x
  /-- The one-parameter additive composition law `φ (s + t) x = φ s (φ t x)`. -/
  map_add : ∀ s t x, φ (s + t) x = φ s (φ t x)
  /-- Each time-`t` map preserves the pseudo-metric distance. -/
  isometry : ∀ t x y, dist (φ t x) (φ t y) = dist x y

/-- Iterating an isometry `f : X → X` preserves distances. -/
theorem dist_iterate_eq_of_isometry {f : X → X}
    (hf : ∀ x y, dist (f x) (f y) = dist x y) (n : ℕ) (x y : X) :
    dist (f^[n] x) (f^[n] y) = dist x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]

/-- For an isometry `f : X → X` and `i ≤ j`,
`dist (f^[i] x₀) (f^[j] x₀) = dist x₀ (f^[j - i] x₀)`. -/
theorem dist_iterate_sub_eq_of_isometry {f : X → X}
    (hf : ∀ x y, dist (f x) (f y) = dist x y) {i j : ℕ} (hij : i ≤ j) (x₀ : X) :
    dist (f^[i] x₀) (f^[j] x₀) = dist x₀ (f^[j - i] x₀) := by
  have hj : j = i + (j - i) := (Nat.add_sub_of_le hij).symm
  conv_lhs => rw [hj, Function.iterate_add_apply]
  simpa using dist_iterate_eq_of_isometry hf i x₀ (f^[j - i] x₀)

/-- Discrete isometry single-return lemma (`PRL_appendix.tex:41-55`): if `f : X → X` preserves
distances, the forward orbit of `x₀` stays in `S`, `0 < ε`, and `packingCardSet S ε` is bounded
above, then there exists `1 ≤ k ≤ packingNumber S ε` such that `dist x₀ (f^[k] x₀) < ε`. -/
theorem exists_iterate_dist_lt_of_isPacking_bdd {f : X → X} {S : Set X} {x₀ : X} {ε : ℝ}
    (hf : ∀ x y, dist (f x) (f y) = dist x y) (hS : ∀ k : ℕ, f^[k] x₀ ∈ S)
    (hε : 0 < ε) (hbdd : BddAbove (packingCardSet S ε)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ packingNumber S ε ∧ dist x₀ (f^[k] x₀) < ε := by
  classical
  let N := packingNumber S ε
  let g : Fin (N + 1) → X := fun i ↦ f^[i.1] x₀
  by_contra! hno
  have hsep_pair : ∀ i j : Fin (N + 1), i ≠ j → ε ≤ dist (g i) (g j) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · rw [Fin.lt_def] at hlt
      have hk1 : 1 ≤ j.1 - i.1 := Nat.le_sub_of_add_le' hlt
      have hkN : j.1 - i.1 ≤ N := by omega
      have hge := hno (j.1 - i.1) hk1 hkN
      rwa [← dist_iterate_sub_eq_of_isometry hf (Nat.le_of_lt hlt) x₀] at hge
    · exact False.elim (hij rfl)
    · rw [Fin.lt_def] at hgt
      have hk1 : 1 ≤ i.1 - j.1 := Nat.le_sub_of_add_le' hgt
      have hkN : i.1 - j.1 ≤ N := by omega
      have hge := hno (i.1 - j.1) hk1 hkN
      rw [dist_comm]
      rwa [← dist_iterate_sub_eq_of_isometry hf (Nat.le_of_lt hgt) x₀] at hge
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hge := hsep_pair i j hne
    rw [hij, dist_self] at hge
    exact hε.not_ge hge
  let A : Finset X := Finset.univ.image g
  have hA : IsPackingOf S ε A := by
    refine ⟨?_, ?_⟩
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      rcases hy with ⟨i, _, rfl⟩
      exact hS i.1
    · intro x hx y hy hxy
      rw [Finset.mem_image] at hx hy
      rcases hx with ⟨i, _, rfl⟩
      rcases hy with ⟨j, _, rfl⟩
      exact hsep_pair i j fun hij ↦ hxy (congrArg g hij)
  have hle : A.card ≤ N := card_le_packingNumber hA hbdd
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- Discrete isometry multiple-return lemma (`PRL_supplement.tex:26`): if `f : X → X` preserves
distances, the forward orbit of `x₀` stays in `S`, `0 < ε`, and `packingCardSet S (ε / 2)` is
bounded above, then for every `k : ℕ` there exists a strictly increasing sequence of `k + 1`
indices `idx : Fin (k + 1) → ℕ` with `idx 0 = 0`,
`idx (Fin.last k) ≤ k * packingNumber S (ε / 2)`, and `dist x₀ (f^[idx j] x₀) < ε` for all `j`. -/
theorem exists_strictMono_iterate_dist_lt_of_isPacking_bdd {f : X → X} {S : Set X} {x₀ : X} {ε : ℝ}
    (hf : ∀ x y, dist (f x) (f y) = dist x y) (hS : ∀ n : ℕ, f^[n] x₀ ∈ S)
    (hε : 0 < ε) (hbdd : BddAbove (packingCardSet S (ε / 2))) (k : ℕ) :
    ∃ idx : Fin (k + 1) → ℕ,
      idx 0 = 0 ∧
      StrictMono idx ∧
      idx (Fin.last k) ≤ k * packingNumber S (ε / 2) ∧
      ∀ j : Fin (k + 1), dist x₀ (f^[idx j] x₀) < ε := by
  classical
  let N := packingNumber S (ε / 2)
  rcases exists_isPackingOf_and_isCoveringOf_card_eq_packingNumber hbdd (half_pos hε) with
    ⟨A, _, hAcov, hAcard⟩
  change A.card = N at hAcard
  have hex : ∀ l : Fin (k * N + 1), ∃ z ∈ A, dist (f^[l.1] x₀) z < ε / 2 := by
    intro l
    have hl := hAcov.2 (hS l.1)
    rw [Set.mem_iUnion₂] at hl
    rcases hl with ⟨z, hzA, hlz⟩
    exact ⟨z, hzA, Metric.mem_ball.mp hlz⟩
  choose g hgA hgdist using hex
  have hlt_card :
      A.card * k < (Finset.univ : Finset (Fin (k * N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin, hAcard, mul_comm]
    omega
  rcases Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun l _ ↦ hgA l) hlt_card with ⟨z, _, hz_card⟩
  let F : Finset (Fin (k * N + 1)) := Finset.univ.filter (fun l ↦ g l = z)
  have hF_card : k + 1 ≤ F.card := hz_card
  let emb := F.orderEmbOfFin rfl
  let l : Fin (k + 1) → Fin (k * N + 1) :=
    fun j ↦ emb (Fin.castLE hF_card j)
  have hl_mono : StrictMono l :=
    emb.strictMono.comp (Fin.strictMono_castLE hF_card)
  have hl_mem : ∀ j : Fin (k + 1), l j ∈ F :=
    fun j ↦ F.orderEmbOfFin_mem rfl (Fin.castLE hF_card j)
  refine ⟨fun j ↦ (l j).1 - (l 0).1, Nat.sub_self _, ?_, ?_, ?_⟩
  · intro j₁ j₂ hj
    exact Nat.sub_lt_sub_right (hl_mono.monotone (Fin.zero_le j₁)) (hl_mono hj)
  · exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ (l (Fin.last k)).2)
  · intro j
    have h0j : (l 0).1 ≤ (l j).1 := hl_mono.monotone (Fin.zero_le j)
    rw [← dist_iterate_sub_eq_of_isometry hf h0j x₀]
    have h0F : g (l 0) = z := (Finset.mem_filter.mp (hl_mem 0)).2
    have hjF : g (l j) = z := (Finset.mem_filter.mp (hl_mem j)).2
    calc
      dist (f^[(l 0).1] x₀) (f^[(l j).1] x₀)
          ≤ dist (f^[(l 0).1] x₀) z + dist z (f^[(l j).1] x₀) := dist_triangle _ _ _
      _ = dist (f^[(l 0).1] x₀) (g (l 0)) + dist (f^[(l j).1] x₀) (g (l j)) := by
        rw [h0F, hjF, dist_comm z (f^[(l j).1] x₀)]
      _ < ε / 2 + ε / 2 := add_lt_add (hgdist (l 0)) (hgdist (l j))
      _ = ε := add_halves ε

/-- For an isometric flow `φ`, iterating `φ t` `k` times equals `φ ((k : ℝ) * t)`. -/
theorem IsIsometricFlow.iterate_eq {φ : ℝ → X → X} (hφ : IsIsometricFlow φ)
    (t : ℝ) (k : ℕ) (x : X) :
    (φ t)^[k] x = φ ((k : ℝ) * t) x := by
  induction k with
  | zero =>
    simp [hφ.map_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← hφ.map_add]
    push_cast
    ring_nf

/-- Under an isometric flow `φ`, shifting both points along `φ s` preserves the distance from `x₀`
to `φ t x₀`. -/
theorem IsIsometricFlow.dist_shift_eq {φ : ℝ → X → X} (hφ : IsIsometricFlow φ)
    (s t : ℝ) (x₀ : X) :
    dist (φ s x₀) (φ t (φ s x₀)) = dist x₀ (φ t x₀) := by
  rw [← hφ.map_add, add_comm t s, hφ.map_add, hφ.isometry]

/-- Under an isometric flow `φ` with continuous orbit staying in `S`, `0 < ε`,
`BddAbove (packingCardSet S ε)`, and `HasFiniteExitTime`, there exists a return time `t` strictly
after `exitTime` and at most `exitTime * packingNumber S ε` with `dist x₀ (φ t x₀) < ε`. -/
theorem exists_recurrence_le_exitTime_mul_packingNumber {φ : ℝ → X → X} {S : Set X}
    {x₀ : X} {ε : ℝ}
    (hφ : IsIsometricFlow φ) (hS : ∀ t : ℝ, φ t x₀ ∈ S)
    (hc : Continuous (fun t ↦ φ t x₀)) (hε : 0 < ε)
    (hbdd : BddAbove (packingCardSet S ε))
    (hfin : HasFiniteExitTime (fun t ↦ φ t x₀) x₀ ε) :
    ∃ t : ℝ,
      exitTime (fun t ↦ φ t x₀) x₀ ε < t ∧
      t ≤ exitTime (fun t ↦ φ t x₀) x₀ ε * (packingNumber S ε : ℝ) ∧
      dist x₀ (φ t x₀) < ε := by
  let τ := exitTime (fun t ↦ φ t x₀) x₀ ε
  have hτ_pos : 0 < τ := exitTime_pos hc (hφ.map_zero x₀) hε hfin
  have hτ_dist : dist x₀ (φ τ x₀) = ε := dist_exitTime_eq hc (hφ.map_zero x₀) hε hfin
  rcases exists_iterate_dist_lt_of_isPacking_bdd (hφ.isometry τ)
    (fun k ↦ by rw [hφ.iterate_eq]; exact hS _) hε hbdd with ⟨k, hk1, hkN, hk_dist⟩
  rw [hφ.iterate_eq] at hk_dist
  have hk_ne_one : k ≠ 1 := by
    rintro rfl
    simp [hτ_dist] at hk_dist
  have hk2 : 2 ≤ k := by omega
  have h1lt : (1 : ℝ) < (k : ℝ) := by
    exact_mod_cast (by omega : 1 < k)
  refine ⟨(k : ℝ) * τ, ?_, ?_, hk_dist⟩
  · simpa using mul_lt_mul_of_pos_right h1lt hτ_pos
  · rw [mul_comm τ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkN) hτ_pos.le

/-- Isometric-flow recurrence bound in terms of exit time and packing number (,
`PRL_appendix.tex:19-23`): for a continuous isometric flow `φ` whose orbit through `x₀` lies in
`S` with `0 < ε` and `BddAbove (packingCardSet S ε)`, the first recurrence time satisfies
`recTime (fun t ↦ φ t x₀) x₀ ε ≤ exitTime (fun t ↦ φ t x₀) x₀ ε * (packingNumber S ε : ℝ)`. -/
theorem recTime_le_exitTime_mul_packingNumber {φ : ℝ → X → X} {S : Set X}
    {x₀ : X} {ε : ℝ}
    (hφ : IsIsometricFlow φ) (hS : ∀ t : ℝ, φ t x₀ ∈ S)
    (hc : Continuous (fun t ↦ φ t x₀)) (hε : 0 < ε)
    (hbdd : BddAbove (packingCardSet S ε)) :
    recTime (fun t ↦ φ t x₀) x₀ ε ≤
      exitTime (fun t ↦ φ t x₀) x₀ ε * (packingNumber S ε : ℝ) := by
  by_cases hfin : HasFiniteExitTime (fun t ↦ φ t x₀) x₀ ε
  · rcases exists_recurrence_le_exitTime_mul_packingNumber hφ hS hc hε hbdd hfin with
      ⟨t, ht_gt, ht_le, ht_dist⟩
    exact (recTime_le_of_mem ht_gt ht_dist.le).trans ht_le
  · rw [recTime_eq_zero_of_not_hasFiniteExitTime hfin,
      exitTime_eq_zero_of_not_hasFiniteExitTime hfin, zero_mul]

/-- Invariance of the exit-time set under time shift along an isometric flow. -/
theorem exitTimeSet_shift_eq {φ : ℝ → X → X} (hφ : IsIsometricFlow φ)
    (x₀ : X) (s r : ℝ) :
    exitTimeSet (fun t ↦ φ t (φ s x₀)) (φ s x₀) r =
      exitTimeSet (fun t ↦ φ t x₀) x₀ r := by
  ext t
  simp only [mem_exitTimeSet, hφ.dist_shift_eq]

/-- Invariance of the exit time under time shift along an isometric flow (`PRL_supplement.tex:30`):
`exitTime (fun t ↦ φ t (φ s x₀)) (φ s x₀) r = exitTime (fun t ↦ φ t x₀) x₀ r`. -/
theorem exitTime_shift_eq {φ : ℝ → X → X} (hφ : IsIsometricFlow φ)
    (x₀ : X) (s r : ℝ) :
    exitTime (fun t ↦ φ t (φ s x₀)) (φ s x₀) r =
      exitTime (fun t ↦ φ t x₀) x₀ r := by
  rw [exitTime_def, exitTime_def, exitTimeSet_shift_eq hφ]

/-- If `dist x₀ (φ s x₀) ≤ ε` and `φ · x₀` has finite `(2 * ε)`-exit time around `x₀`, then the
shifted trajectory `t ↦ φ t (φ s x₀)` has finite `ε`-exit time around `x₀`. -/
theorem hasFiniteExitTime_from_near_of_two_mul {φ : ℝ → X → X}
    (hφ : IsIsometricFlow φ) {x₀ : X} {s ε : ℝ}
    (hs : dist x₀ (φ s x₀) ≤ ε)
    (hfin : HasFiniteExitTime (fun t ↦ φ t x₀) x₀ (2 * ε)) :
    HasFiniteExitTime (fun t ↦ φ t (φ s x₀)) x₀ ε := by
  rcases hfin with ⟨t, ht_pos, ht_dist⟩
  refine ⟨t, ht_pos, ?_⟩
  have hiso := hφ.dist_shift_eq s t x₀
  have htri : dist (φ s x₀) (φ t (φ s x₀)) ≤ dist x₀ (φ s x₀) + dist x₀ (φ t (φ s x₀)) := by
    simpa [dist_comm] using dist_triangle (φ s x₀) x₀ (φ t (φ s x₀))
  linarith

/-- Shifted exit time bound (`PRL_supplement.tex:30`): if `dist x₀ (φ s x₀) ≤ ε` and `φ · x₀` has
finite `(2 * ε)`-exit time around `x₀`, then the time for `t ↦ φ t (φ s x₀)` to exit the `ε`-ball
around `x₀` is at most `exitTime (fun t ↦ φ t x₀) x₀ (2 * ε)`. -/
theorem exitTime_from_near_le_exitTime_two_mul {φ : ℝ → X → X}
    (hφ : IsIsometricFlow φ) {x₀ : X} {s ε : ℝ}
    (hs : dist x₀ (φ s x₀) ≤ ε)
    (hfin : HasFiniteExitTime (fun t ↦ φ t x₀) x₀ (2 * ε)) :
    exitTime (fun t ↦ φ t (φ s x₀)) x₀ ε ≤
      exitTime (fun t ↦ φ t x₀) x₀ (2 * ε) := by
  refine csInf_le_csInf (bddBelow_exitTimeSet _ _ _) hfin fun t ⟨ht_pos, ht_dist⟩ ↦ ⟨ht_pos, ?_⟩
  have hiso := hφ.dist_shift_eq s t x₀
  have htri : dist (φ s x₀) (φ t (φ s x₀)) ≤ dist x₀ (φ s x₀) + dist x₀ (φ t (φ s x₀)) := by
    simpa [dist_comm] using dist_triangle (φ s x₀) x₀ (φ t (φ s x₀))
  linarith

/-- Subsequent recurrence bound (, `PRL_supplement.tex:21-32`): for a
continuous isometric flow `φ` whose orbit through `x₀` lies in `S`, with `0 < ε`,
`BddAbove (packingCardSet S (ε / 2))`, and finite `(2 * ε)`-exit time, the `k`-th recurrence time
satisfies
`kthRecTime (fun t ↦ φ t x₀) x₀ ε k ≤
  (k : ℝ) * exitTime (fun t ↦ φ t x₀) x₀ (2 * ε) * (packingNumber S (ε / 2) : ℝ)`. -/
theorem kthRecTime_le_mul_exitTime_two_mul_packingNumber {φ : ℝ → X → X} {S : Set X}
    {x₀ : X} {ε : ℝ}
    (hφ : IsIsometricFlow φ) (hS : ∀ t : ℝ, φ t x₀ ∈ S)
    (hc : Continuous (fun t ↦ φ t x₀)) (hε : 0 < ε)
    (hbdd : BddAbove (packingCardSet S (ε / 2)))
    (hfin : HasFiniteExitTime (fun t ↦ φ t x₀) x₀ (2 * ε)) (k : ℕ) :
    kthRecTime (fun t ↦ φ t x₀) x₀ ε k ≤
      (k : ℝ) * exitTime (fun t ↦ φ t x₀) x₀ (2 * ε) * (packingNumber S (ε / 2) : ℝ) := by
  let x : ℝ → X := fun t ↦ φ t x₀
  let τ₂ : ℝ := exitTime x x₀ (2 * ε)
  have h2ε : 0 < 2 * ε := by linarith
  have hτ₂_pos : 0 < τ₂ := exitTime_pos hc (hφ.map_zero x₀) h2ε hfin
  have hτ₂_dist : dist x₀ (x τ₂) = 2 * ε := dist_exitTime_eq hc (hφ.map_zero x₀) h2ε hfin
  rcases exists_strictMono_iterate_dist_lt_of_isPacking_bdd (hφ.isometry τ₂)
    (fun n ↦ by rw [hφ.iterate_eq]; exact hS _) hε hbdd k with
    ⟨idx, hidx0, hidx_mono, hidx_last, hidx_dist⟩
  have hidx_dist' : ∀ j : Fin (k + 1), dist x₀ (x ((idx j : ℝ) * τ₂)) < ε := by
    intro j
    simpa [x, hφ.iterate_eq] using hidx_dist j
  have hclosed_ge : IsClosed { t : ℝ | ε ≤ dist x₀ (x t) } :=
    isClosed_le continuous_const (continuous_const.dist hc)
  have hclosed_le : IsClosed { t : ℝ | dist x₀ (x t) ≤ ε } :=
    isClosed_le (continuous_const.dist hc) continuous_const
  have hind : ∀ (m : ℕ) (hm : m < k + 1),
      kthRecTime x x₀ ε m ≤ (idx ⟨m, hm⟩ : ℝ) * τ₂ ∧
      dist x₀ (x (kthRecTime x x₀ ε m)) ≤ ε := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨?_, ?_⟩
      · simp [hidx0]
      · simp [x, hφ.map_zero, hε.le]
    | succ m ih =>
      intro hm1
      have hm : m < k + 1 := Nat.lt_of_succ_lt hm1
      rcases ih hm with ⟨hr_le, hr_dist⟩
      let rm := kthRecTime x x₀ ε m
      let Eset := { t : ℝ | rm < t ∧ ε ≤ dist x₀ (x t) }
      have hE_bdd : BddBelow Eset := ⟨rm, fun _ ht ↦ ht.1.le⟩
      have hrτ_mem : rm + τ₂ ∈ Eset := by
        refine ⟨by linarith, ?_⟩
        have hiso : dist (x rm) (x (rm + τ₂)) = dist x₀ (x τ₂) := by
          change dist (φ rm x₀) (φ (rm + τ₂) x₀) = dist x₀ (φ τ₂ x₀)
          rw [add_comm rm τ₂, hφ.map_add, hφ.dist_shift_eq]
        have htri : dist (x rm) (x (rm + τ₂)) ≤ dist x₀ (x rm) + dist x₀ (x (rm + τ₂)) := by
          simpa [dist_comm] using dist_triangle (x rm) x₀ (x (rm + τ₂))
        linarith
      have hE_nonempty : Eset.Nonempty := ⟨rm + τ₂, hrτ_mem⟩
      let em1 := kthExitTime x x₀ ε (m + 1)
      have he_le_rτ : em1 ≤ rm + τ₂ := csInf_le hE_bdd hrτ_mem
      have hE_sub : Eset ⊆ { t : ℝ | ε ≤ dist x₀ (x t) } := fun _ ht ↦ ht.2
      have he_dist : ε ≤ dist x₀ (x em1) :=
        hclosed_ge.closure_subset_iff.mpr hE_sub
          ((isGLB_csInf hE_nonempty hE_bdd).mem_closure hE_nonempty)
      have hidx_step : idx ⟨m, hm⟩ + 1 ≤ idx ⟨m + 1, hm1⟩ :=
        hidx_mono (by simp [Fin.lt_def])
      have hidx_step_real : ((idx ⟨m, hm⟩ : ℝ) + 1) * τ₂ ≤ (idx ⟨m + 1, hm1⟩ : ℝ) * τ₂ := by
        refine mul_le_mul_of_nonneg_right ?_ hτ₂_pos.le
        exact_mod_cast hidx_step
      let tm1 := (idx ⟨m + 1, hm1⟩ : ℝ) * τ₂
      have he_le_t : em1 ≤ tm1 := by
        calc
          em1 ≤ rm + τ₂ := he_le_rτ
          _ ≤ (idx ⟨m, hm⟩ : ℝ) * τ₂ + τ₂ := by linarith
          _ = ((idx ⟨m, hm⟩ : ℝ) + 1) * τ₂ := by ring
          _ ≤ tm1 := hidx_step_real
      have ht_dist : dist x₀ (x tm1) < ε := hidx_dist' ⟨m + 1, hm1⟩
      have he_lt_t : em1 < tm1 := by
        refine he_le_t.lt_of_ne fun hEq ↦ ?_
        have : ε ≤ dist x₀ (x tm1) := hEq ▸ he_dist
        exact ht_dist.not_ge this
      let Rset := { t : ℝ | em1 < t ∧ dist x₀ (x t) ≤ ε }
      have hR_bdd : BddBelow Rset := ⟨em1, fun _ ht ↦ ht.1.le⟩
      have ht_mem : tm1 ∈ Rset := ⟨he_lt_t, ht_dist.le⟩
      have hR_nonempty : Rset.Nonempty := ⟨tm1, ht_mem⟩
      have hR_sub : Rset ⊆ { t : ℝ | dist x₀ (x t) ≤ ε } := fun _ ht ↦ ht.2
      refine ⟨csInf_le hR_bdd ht_mem, ?_⟩
      exact hclosed_le.closure_subset_iff.mpr hR_sub
        ((isGLB_csInf hR_nonempty hR_bdd).mem_closure hR_nonempty)
  have hk_le := (hind k (Nat.lt_succ_self k)).1
  have hlast_le : (idx (Fin.last k) : ℝ) * τ₂ ≤
      (k : ℝ) * τ₂ * (packingNumber S (ε / 2) : ℝ) := by
    have h1 : (idx (Fin.last k) : ℝ) ≤ (k : ℝ) * (packingNumber S (ε / 2) : ℝ) := by
      exact_mod_cast hidx_last
    calc
      (idx (Fin.last k) : ℝ) * τ₂
          ≤ ((k : ℝ) * (packingNumber S (ε / 2) : ℝ)) * τ₂ :=
        mul_le_mul_of_nonneg_right h1 hτ₂_pos.le
      _ = (k : ℝ) * τ₂ * (packingNumber S (ε / 2) : ℝ) := by ring
  exact hk_le.trans hlast_le

end IsometricFlows

end Papers.arxiv_2601_10409

end
