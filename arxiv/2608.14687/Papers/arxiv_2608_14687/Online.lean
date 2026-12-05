module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Christian Clemen, Pawel Pralat,
   "Triangle-Saturated Graphs in the Semi-Random Graph Process", arXiv:2608.14687,
   https://arxiv.org/abs/2608.14687. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2608_14687.OnlinePhase
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Online Triangle-Saturation Threshold Bounds in the Semi-Random Graph Process

This module completes the online upper and lower bounds for constructing a triangle-saturated
($K_3$-saturated) graph in the semi-random graph process on `Fin n` (`arXiv:2608.14687`), proved
under standard Lean axioms:

1. **Online upper bound and adaptive-star comparison**: for any diverging function `ω : ℕ → ℝ`, the
   constant online star strategy `onUpperStarStrategy ω n` constructs a triangle-saturated star
   graph in `onUpperRounds ω n = ⌊n * (log n + ω n)⌋₊` rounds with probability tending to `1`
   (`onUpper_constStarStrategy_whp`), yielding `on_upper_nat` and `on_upper`. We also formalize the
   adaptive star strategy (`adaptiveOnStarStrategy`) via `onlineStrategyOfStep`, prove the exact
   harmonic waiting-time sums (`sum_div_Ico_eq_mul_harmonic_sub`,
   `sum_div_add_one_Ico_eq_mul_harmonic_sub`), and establish the `O(1)` Euler–Mascheroni expansions
   (`isBigO_static_star_expect_sub`, `isBigO_adaptive_star_expect_sub`).
2. **Initial and newly closed cross-pairs across `J'`**: using the Phase-1/Phase-2 vertex sets from
   `OnlinePhase`, we prove that at time `T₁` the number of edge and closed cross-pairs between `J'`
   and `J'ᶜ` is `o(n * #J')` (`claim_initial_bad_pairs_whp`), and that during rounds `T₁ + 1`
   through `T` the number of newly closed cross-pairs `newlyClosedCrossPairsCount σ u` is
   `O(n * log n * (log (log n))²)` with high probability (`lemma_newly_closed_cross_pairs_whp`),
   uniformly over all online strategies (`newlyClosedCrossPairsCount_uniform_bound`).
3. **Online lower bound, gap remark, and leading-order law**: combining the `σ`-uniform probability
   estimates shows that uniformly across all online strategies, triangle-saturation at
   `onLowerRounds n` fails with probability tending to `1`
   (`onLower_prob_isTriangleSaturated_le_whp`), giving `on_lower_lt_nat`, the exact unrounded real
   lower bound `on_lower`, the `(1 + o(1))` expansion `on_lower_one_add_littleO`, the
   `ω = o(log (log n))` upper bound `on_upper_littleO_log_log`, the online sandwich `on_sandwich`,
   and `tendsto_wOn_triangle_div_mul_log`.

## Main declarations

* `Papers.arxiv_2608_14687.onUpperRounds`, `Papers.arxiv_2608_14687.onUpperStarStrategy`,
  `Papers.arxiv_2608_14687.isOnlineStrategy_onUpperStarStrategy`,
  `Papers.arxiv_2608_14687.onUpper_constStarStrategy_whp`,
  `Papers.arxiv_2608_14687.on_upper_nat`, `Papers.arxiv_2608_14687.on_upper`:
  online upper-bound schedule, constant star strategy, and upper bounds on
  $w_{\mathrm{on}}(n, K_3)$.
* `Papers.arxiv_2608_14687.adaptiveOnStarStrategy`,
  `Papers.arxiv_2608_14687.isOnlineStrategy_adaptiveOnStarStrategy`,
  `Papers.arxiv_2608_14687.sum_div_Ico_eq_mul_harmonic_sub`,
  `Papers.arxiv_2608_14687.sum_div_add_one_Ico_eq_mul_harmonic_sub`,
  `Papers.arxiv_2608_14687.isBigO_static_star_expect_sub`,
  `Papers.arxiv_2608_14687.isBigO_adaptive_star_expect_sub`:
  adaptive online star strategy, exact harmonic waiting-time identities, and Euler–Mascheroni `O(1)`
  expansions.
* `Papers.arxiv_2608_14687.card_initial_bad_crossPairs_le`,
  `Papers.arxiv_2608_14687.claim_initial_bad_pairs_whp`,
  `Papers.arxiv_2608_14687.newlyClosedCrossPairsCount`,
  `Papers.arxiv_2608_14687.card_closedCrossPairs_le_phaseOne_add_newlyClosed`,
  `Papers.arxiv_2608_14687.lemma_newly_closed_cross_pairs_whp`:
  Phase-1 cross-pair bound on `J'` and Phase-2 newly closed cross-pair bound.
* `Papers.arxiv_2608_14687.onLower_prob_isTriangleSaturated_le_whp`,
  `Papers.arxiv_2608_14687.on_lower_lt_nat`, `Papers.arxiv_2608_14687.on_lower`,
  `Papers.arxiv_2608_14687.on_lower_asymptotic_eq`,
  `Papers.arxiv_2608_14687.on_lower_one_add_littleO`,
  `Papers.arxiv_2608_14687.on_upper_littleO_log_log`,
  `Papers.arxiv_2608_14687.on_sandwich`,
  `Papers.arxiv_2608_14687.tendsto_wOn_triangle_div_mul_log`:
  uniform online non-saturation bound, online lower bounds on $w_{\mathrm{on}}(n, K_3)$,
  `(1 + o(1))` gap corollary, sandwich bounds, and `wOn n K_3 / (n * log n) → 1`.

## Source correspondence

Corresponds to `arXiv:2608.14687` (`main.tex`):

* Subsection 1.1 (lines 206–227) and Section 2 (line 256):  (`on_upper_nat`,
  `on_upper`),  (`on_lower_lt_nat`, `on_lower`, `on_lower_asymptotic_eq`,
  `on_lower_one_add_littleO`), and the `ω = o(log (log n))` gap observation
  (`on_upper_littleO_log_log`, `on_sandwich`).
* Section 4 (lines 376–395, 501–614): online upper-bound proof (`onUpper_constStarStrategy_whp`),
  adaptive-star comparison remark (`adaptiveOnStarStrategy`, `sum_div_Ico_eq_mul_harmonic_sub`,
  `sum_div_add_one_Ico_eq_mul_harmonic_sub`, `isBigO_static_star_expect_sub`,
  `isBigO_adaptive_star_expect_sub`),
  (`claim_initial_bad_pairs_whp`),  (`lemma_newly_closed_cross_pairs_whp`), and
  completion of the proof of  (`onLower_prob_isTriangleSaturated_le_whp`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_14687

open Finset Filter MeasureTheory ProbabilityTheory Asymptotics
open scoped ENNReal Topology

/-! ### Online Upper Bound and Adaptive-Star Harmonic Comparison -/

section OnlineUpper

/-- Round schedule `⌊n * (log n + ω n)⌋₊` for the online upper bound. -/
noncomputable def onUpperRounds (ω : ℕ → ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * (Real.log (n : ℝ) + ω n)⌋₊

theorem onUpperRounds_def (ω : ℕ → ℝ) (n : ℕ) :
    onUpperRounds ω n = ⌊(n : ℝ) * (Real.log (n : ℝ) + ω n)⌋₊ := by
  rfl

/-- Constant online star strategy for the online upper bound: when `0 < n`, connects every presented
vertex to vertex `⟨n - 1, _⟩` (corresponding to vertex `n` in $1$-indexed `[n]`). -/
noncomputable def onUpperStarStrategy (ω : ℕ → ℝ) (n : ℕ) :
    OfflineStrategy n (onUpperRounds ω n) :=
  if hn : 0 < n then constStarStrategy (onUpperRounds ω n) ⟨n - 1, by omega⟩
  else fun u t ↦ u t

theorem onUpperStarStrategy_def (ω : ℕ → ℝ) (n : ℕ) :
    onUpperStarStrategy ω n =
      if hn : 0 < n then constStarStrategy (onUpperRounds ω n) ⟨n - 1, by omega⟩
      else fun u t ↦ u t := by
  rfl

/-- `onUpperStarStrategy ω n` is an online strategy, realized by a history-independent step rule
`onlineStrategyOfStep`. -/
theorem onUpperStarStrategy_eq_onlineStrategyOfStep (ω : ℕ → ℝ) (n : ℕ) :
    onUpperStarStrategy ω n =
      onlineStrategyOfStep (fun _ _ x ↦ if hn : 0 < n then ⟨n - 1, by omega⟩ else x) := by
  ext u t
  rw [onUpperStarStrategy_def, onlineStrategyOfStep_eq]
  split_ifs with hn
  · rw [constStarStrategy_def]
  · rfl

/-- `onUpperStarStrategy ω n` satisfies `IsOnlineStrategy`. -/
theorem isOnlineStrategy_onUpperStarStrategy (ω : ℕ → ℝ) (n : ℕ) :
    IsOnlineStrategy (onUpperStarStrategy ω n) := by
  rw [onUpperStarStrategy_eq_onlineStrategyOfStep]
  exact isOnlineStrategy_onlineStrategyOfStep _

private lemma onUpperRounds_div_sub_log_tendsto_atTop (ω : ℕ → ℝ)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ (onUpperRounds ω n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
  have hsub : Filter.Tendsto (fun n : ℕ ↦ ω n - 1 / (n : ℝ)) Filter.atTop Filter.atTop := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ -((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).neg
    simpa only [sub_eq_add_neg] using Filter.Tendsto.atTop_add hω hinv
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hsub
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    hω.eventually (eventually_ge_atTop (0 : ℝ))] with n hn _hω0
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : (n : ℝ) * (Real.log (n : ℝ) + ω n) - 1 < (onUpperRounds ω n : ℝ) := by
    rw [onUpperRounds_def]
    linarith [Nat.lt_floor_add_one ((n : ℝ) * (Real.log (n : ℝ) + ω n))]
  have hdiv : ((n : ℝ) * (Real.log (n : ℝ) + ω n) - 1) / (n : ℝ) ≤
      (onUpperRounds ω n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hlt.le hnpos.le
  have halg : ((n : ℝ) * (Real.log (n : ℝ) + ω n) - 1) / (n : ℝ) - Real.log (n : ℝ) =
      ω n - 1 / (n : ℝ) := by
    field_simp [hnpos.ne']
    ring
  linarith

/-- For any diverging `ω`, the constant online star strategy `onUpperStarStrategy ω n` constructs a
triangle-saturated graph in `onUpperRounds ω n` rounds with probability tending to `1`. -/
theorem onUpper_constStarStrategy_whp (ω : ℕ → ℝ)
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (onUpperRounds ω n)).real
        {u | IsTriangleSaturated (processGraph (onUpperStarStrategy ω n) u)})
      Filter.atTop (nhds 1) := by
  have hall := coupon_collector_all_presented_whp (onUpperRounds ω)
    (onUpperRounds_div_sub_log_tendsto_atTop ω hω)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hall tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    have hpos : 0 < n := hn
    refine measureReal_mono fun u hu ↦ ?_
    simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [onUpperStarStrategy_def, dite_eq_left_of_eq_true (eq_true hpos)]
    have hall_pres : ∀ i : Fin n, i ≠ ⟨n - 1, by omega⟩ → i ∉ unpresentedSet u := by
      intro i _
      rw [mem_unpresentedSet_iff]
      push Not
      exact unpresentedCount_eq_zero_iff.mp hu i
    rw [processGraph_constStarStrategy_eq_starGraph ⟨n - 1, by omega⟩ u hall_pres]
    exact isTriangleSaturated_starGraph (⟨n - 1, by omega⟩ : Fin n)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Natural-number online upper bound: for any `ω → ∞`, eventually
`wOn n K_3 ≤ onUpperRounds ω n`. -/
theorem on_upper_nat (ω : ℕ → ℝ) (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∀ᶠ n : ℕ in Filter.atTop, wOn n (⊤ : SimpleGraph (Fin 3)) ≤ onUpperRounds ω n :=
  eventually_wOn_triangle_le_of_whp (onUpperRounds ω)
    ⟨onUpperStarStrategy ω, isOnlineStrategy_onUpperStarStrategy ω,
      onUpper_constStarStrategy_whp ω hω⟩

/-- Online upper bound on $w_{\mathrm{on}}(n, K_3)$: for any `ω → ∞`, eventually
`wOn n K_3 ≤ n * log n + n * ω n`. -/
theorem on_upper (ω : ℕ → ℝ) (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (wOn n (⊤ : SimpleGraph (Fin 3)) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * ω n := by
  filter_upwards [on_upper_nat ω hω, eventually_ge_atTop (1 : ℕ),
    hω.eventually (eventually_ge_atTop (0 : ℝ))] with n hle hn hω0
  have hnpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have harg0 : 0 ≤ (n : ℝ) * (Real.log (n : ℝ) + ω n) := mul_nonneg hnpos (add_nonneg hlog0 hω0)
  have hfl : (onUpperRounds ω n : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) + ω n) := by
    rw [onUpperRounds_def]
    exact Nat.floor_le harg0
  have hw : (wOn n (⊤ : SimpleGraph (Fin 3)) : ℝ) ≤ (onUpperRounds ω n : ℝ) := by
    exact_mod_cast hle
  linarith

/-- Adaptive online star strategy: connects every presented vertex `x ≠ r` to center `r`, and when
`r` itself is presented, connects `r` to the smallest vertex in `Fin n` not yet adjacent to `r` in
the current multigraph history (or `r` once all non-center vertices are covered). -/
def adaptiveOnStarStrategy {n : ℕ} (m : ℕ) (r : Fin n) : OfflineStrategy n m :=
  onlineStrategyOfStep fun _ H x ↦
    if x = r then
      let missing := Finset.univ.filter (fun y : Fin n ↦ y ≠ r ∧ s(r, y) ∉ H)
      if hne : missing.Nonempty then missing.min' hne else r
    else r

/-- `adaptiveOnStarStrategy m r` is an online strategy. -/
theorem isOnlineStrategy_adaptiveOnStarStrategy {n : ℕ} (m : ℕ) (r : Fin n) :
    IsOnlineStrategy (adaptiveOnStarStrategy m r) :=
  isOnlineStrategy_onlineStrategyOfStep _

/-- Every edge added by `adaptiveOnStarStrategy m r` is incident to `r`, so its underlying simple
graph is always a subgraph of `SimpleGraph.starGraph r`. -/
theorem processGraph_adaptiveOnStarStrategy_le_starGraph {n m : ℕ} (r : Fin n)
    (u : Fin m → Fin n) :
    processGraph (adaptiveOnStarStrategy m r) u ≤ SimpleGraph.starGraph r := by
  intro x y hadj
  obtain ⟨hne, t, hor⟩ := processGraph_adj_iff.mp hadj
  rw [SimpleGraph.starGraph_adj]
  refine ⟨hne, ?_⟩
  have hstep : adaptiveOnStarStrategy m r u t =
      if u t = r then
        let missing := Finset.univ.filter
          (fun z : Fin n ↦ z ≠ r ∧ s(r, z) ∉ multigraphEdges (adaptiveOnStarStrategy m r u) u t.val)
        if hne : missing.Nonempty then missing.min' hne else r
      else r := onlineStrategyOfStep_eq _ u t
  by_cases hut : u t = r
  · rcases hor with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact .inl hut
    · exact .inr hut
  · rw [ite_eq_right hut] at hstep
    rcases hor with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact .inr hstep
    · exact .inl hstep

/-- Every edge added by `constStarStrategy m r` is also added by `adaptiveOnStarStrategy m r`,
since non-center presentations `u_t ≠ r` connect `u_t` to `r` in both strategies. -/
theorem processGraph_constStarStrategy_le_adaptiveOnStarStrategy {n m : ℕ} (r : Fin n)
    (u : Fin m → Fin n) :
    processGraph (constStarStrategy m r) u ≤ processGraph (adaptiveOnStarStrategy m r) u := by
  intro x y hadj
  obtain ⟨hne, t, hor⟩ := processGraph_adj_iff.mp hadj
  rw [constStarStrategy_def] at hor
  have hut : u t ≠ r := by
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hne; exact hne.symm]
  have hstep : adaptiveOnStarStrategy m r u t = r := by
    rw [adaptiveOnStarStrategy, onlineStrategyOfStep_eq]
    exact ite_eq_right hut
  refine processGraph_adj_iff.mpr ⟨hne, t, ?_⟩
  rw [hstep]
  exact hor

/-- Whenever every vertex `i ≠ r` is presented at least once in `u`, `adaptiveOnStarStrategy m r`
produces the exact star graph `SimpleGraph.starGraph r`. -/
theorem processGraph_adaptiveOnStarStrategy_eq_starGraph {n m : ℕ} (r : Fin n)
    (u : Fin m → Fin n) (hu : ∀ i : Fin n, i ≠ r → i ∉ unpresentedSet u) :
    processGraph (adaptiveOnStarStrategy m r) u = SimpleGraph.starGraph r :=
  le_antisymm (processGraph_adaptiveOnStarStrategy_le_starGraph r u)
    ((processGraph_constStarStrategy_eq_starGraph r u hu).symm.trans_le
      (processGraph_constStarStrategy_le_adaptiveOnStarStrategy r u))

/-- Exact harmonic-number identity for the static star expected waiting time:
`∑ i ∈ Ico 1 n, n / i = n * H_n - 1` for `1 ≤ n`. -/
theorem sum_div_Ico_eq_mul_harmonic_sub {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / (i : ℝ)) = (n : ℝ) * (harmonic n : ℝ) - 1 := by
  have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hharm : (harmonic n : ℝ) = ∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹ := by
    rw [harmonic]; push_cast; rfl
  have hshift : (∑ i ∈ Finset.range n, ((i : ℝ) + 1)⁻¹) =
      (∑ i ∈ Finset.Ico 1 n, ((i : ℝ))⁻¹) + ((n : ℝ))⁻¹ := by
    have hr : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hr, Finset.sum_range_succ]
    have hsub : (∑ x ∈ Finset.range (n - 1), ((x : ℝ) + 1)⁻¹) =
        ∑ i ∈ Finset.Ico 1 n, ((i : ℝ))⁻¹ := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      push_cast; ring
    rw [hsub]
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hr.symm
    rw [hcast]
  calc
    (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / (i : ℝ))
        = (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, ((i : ℝ))⁻¹ := by
          simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    _ = (n : ℝ) * ((harmonic n : ℝ) - ((n : ℝ))⁻¹) := by rw [hharm, hshift]; ring
    _ = (n : ℝ) * (harmonic n : ℝ) - 1 := by rw [mul_sub, mul_inv_cancel₀ hnpos]

/-- Exact harmonic-number identity for the adaptive star expected waiting time:
`∑ i ∈ Ico 1 n, n / (i + 1) = n * H_n - n` for `1 ≤ n`. -/
theorem sum_div_add_one_Ico_eq_mul_harmonic_sub {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / ((i : ℝ) + 1)) = (n : ℝ) * (harmonic n : ℝ) - (n : ℝ) := by
  have hharm : (harmonic n : ℝ) = 1 + ∑ i ∈ Finset.Ico 1 n, ((i : ℝ) + 1)⁻¹ := by
    rw [harmonic]; push_cast; rw [Finset.sum_range_eq_add_Ico _ hn]; simp
  calc
    (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / ((i : ℝ) + 1))
        = (n : ℝ) * ∑ i ∈ Finset.Ico 1 n, ((i : ℝ) + 1)⁻¹ := by
          simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    _ = (n : ℝ) * ((harmonic n : ℝ) - 1) := by rw [hharm]; ring
    _ = (n : ℝ) * (harmonic n : ℝ) - (n : ℝ) := by ring

private lemma harmonic_sub_log_sub_eulerMascheroni_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant ∧
      (harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant ≤ 1 / (n : ℝ) := by
  have hmono : Monotone (fun k : ℕ ↦ (harmonic k : ℝ) - Real.log ((k : ℝ) + 1)) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog : Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ ((k : ℝ) + 1)⁻¹ := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
      have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = ((k : ℝ) + 1)⁻¹ := by
        field_simp [hk1.ne']; ring
      rwa [hsub] at h
    rw [Real.log_div hk2.ne' hk1.ne'] at hlog
    rw [harmonic_succ]
    push_cast
    have hlog2 : Real.log ((k : ℝ) + 1 + 1) = Real.log ((k : ℝ) + 2) := by congr 1; ring
    linarith
  have hanti : Antitone (fun k : ℕ ↦ (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog : Real.log (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤ -(((k : ℝ) + 2)⁻¹) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
      have hsub : ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 = -(((k : ℝ) + 2)⁻¹) := by
        field_simp [hk2.ne']; ring
      rwa [hsub] at h
    rw [Real.log_div hk1.ne' hk2.ne'] at hlog
    rw [harmonic_succ (k + 1)]
    push_cast
    have h1 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [h1]
    linarith
  have hlo_lim : Filter.Tendsto (fun k : ℕ ↦ (harmonic k : ℝ) - Real.log ((k : ℝ) + 1))
      Filter.atTop (nhds Real.eulerMascheroniConstant) := Real.tendsto_harmonic_sub_log_add_one
  have hhi_lim : Filter.Tendsto
      (fun k : ℕ ↦ (harmonic (k + 1) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ))
      Filter.atTop (nhds Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp (Filter.tendsto_add_atTop_nat 1)
  have hle_gamma : (harmonic n : ℝ) - Real.log ((n : ℝ) + 1) ≤ Real.eulerMascheroniConstant :=
    hmono.ge_of_tendsto hlo_lim n
  have hgamma_le : Real.eulerMascheroniConstant ≤ (harmonic n : ℝ) - Real.log (n : ℝ) := by
    have h := hanti.le_of_tendsto hhi_lim (n - 1)
    rwa [Nat.sub_add_cancel hn] at h
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog_diff : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1pos.ne' hnpos.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hn1pos hnpos)
    have hsub : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp [hnpos.ne']; ring
    rwa [hsub] at h
  exact ⟨by linarith, by linarith⟩

/-- Euler–Mascheroni asymptotic expansion for the static star expected waiting time:
`(∑_{i=1}^{n-1} n / i) - (n * log n + γ * n) = O(1)` as `n → ∞`. -/
theorem isBigO_static_star_expect_sub :
    (fun n : ℕ ↦
      (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / (i : ℝ)) -
        ((n : ℝ) * Real.log (n : ℝ) + Real.eulerMascheroniConstant * (n : ℝ))) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨hlo, hhi⟩ := harmonic_sub_log_sub_eulerMascheroni_bounds hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul_lo : 0 ≤ (n : ℝ) * ((harmonic n : ℝ) - Real.log (n : ℝ) -
      Real.eulerMascheroniConstant) := mul_nonneg hnpos.le hlo
  have hmul_hi : (n : ℝ) * ((harmonic n : ℝ) - Real.log (n : ℝ) -
      Real.eulerMascheroniConstant) ≤ 1 := by
    calc (n : ℝ) * ((harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant)
        ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hhi hnpos.le
      _ = 1 := mul_one_div_cancel hnpos.ne'
  rw [sum_div_Ico_eq_mul_harmonic_sub hn, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, one_mul,
    abs_le]
  constructor <;> linarith

/-- Euler–Mascheroni asymptotic expansion for the adaptive star expected waiting time:
`(∑_{i=1}^{n-1} n / (i + 1)) - (n * log n - (1 - γ) * n) = O(1)` as `n → ∞`. -/
theorem isBigO_adaptive_star_expect_sub :
    (fun n : ℕ ↦
      (∑ i ∈ Finset.Ico 1 n, (n : ℝ) / ((i : ℝ) + 1)) -
        ((n : ℝ) * Real.log (n : ℝ) -
          (1 - Real.eulerMascheroniConstant) * (n : ℝ))) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  obtain ⟨hlo, hhi⟩ := harmonic_sub_log_sub_eulerMascheroni_bounds hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul_lo : 0 ≤ (n : ℝ) * ((harmonic n : ℝ) - Real.log (n : ℝ) -
      Real.eulerMascheroniConstant) := mul_nonneg hnpos.le hlo
  have hmul_hi : (n : ℝ) * ((harmonic n : ℝ) - Real.log (n : ℝ) -
      Real.eulerMascheroniConstant) ≤ 1 := by
    calc (n : ℝ) * ((harmonic n : ℝ) - Real.log (n : ℝ) - Real.eulerMascheroniConstant)
        ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hhi hnpos.le
      _ = 1 := mul_one_div_cancel hnpos.ne'
  rw [sum_div_add_one_Ico_eq_mul_harmonic_sub hn, Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
    one_mul, abs_le]
  constructor <;> linarith

end OnlineUpper

/-! ### Phase-1 Bad Cross-Pairs Across `J'` and Phase-2 Newly Closed Cross-Pairs -/

section OnlineCrossPairs

private lemma tendsto_log_nat :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

private lemma tendsto_log_log_log_nat :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ))))
      Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_nat

private lemma tendsto_log_log_div_log :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) :=
  (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_log_nat).tendsto_div_nhds_zero

private lemma tendsto_log_log_log_div_log_log :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))
      Filter.atTop (nhds 0) :=
  (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_log_log_nat).tendsto_div_nhds_zero

private lemma tendsto_pow_log_div_nat (k : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ k / (n : ℝ)) Filter.atTop (nhds 0) :=
  (Real.isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

/-- Deterministic bound on cross-pairs between `J'` and `J'ᶜ` that are edges or closed at time
`T₁`: splitting `b ∈ J'ᶜ` into `b ∈ Iᶜ` (bounded via `c(a) ≤ n / log (log n)` since `J' ⊆ I'`) and
`b ∈ I` yields at most `#J' * (n / log (log n) + #I)` bad cross-pairs. -/
theorem card_initial_bad_crossPairs_le {n : ℕ} (σ : OfflineStrategy n (onLowerRounds n))
    (u : Fin (onLowerRounds n) → Fin n) :
    (#(edgeCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n))
          (phaseTwoGoodUnpresented σ u)) +
        #(closedCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n))
          (phaseTwoGoodUnpresented σ u)) : ℝ) ≤
      (#(phaseTwoGoodUnpresented σ u) : ℝ) *
        ((n : ℝ) / Real.log (Real.log (n : ℝ)) + (#(phaseOneUnpresented u) : ℝ)) := by
  set G₁ := processGraphPrefix σ u (onPhaseOneRounds n)
  set I := phaseOneUnpresented u
  set J' := phaseTwoGoodUnpresented σ u
  let badIc : Fin n → Finset (Fin n × Fin n) := fun a ↦
    (Iᶜ.filter (fun b ↦ G₁.Adj a b ∨ IsClosedPair G₁ a b)).image (fun b ↦ (a, b))
  have hsub : edgeCrossPairs G₁ J' ∪ closedCrossPairs G₁ J' ⊆
      (J'.biUnion badIc) ∪ (J' ×ˢ I) := by
    intro ⟨a, b⟩ hp
    have hbad : a ∈ J' ∧ (G₁.Adj a b ∨ IsClosedPair G₁ a b) := by
      rcases mem_union.mp hp with he | hc
      · obtain ⟨ha, _, hadj⟩ := mem_edgeCrossPairs_iff.mp he
        exact ⟨ha, .inl hadj⟩
      · obtain ⟨ha, _, hcl⟩ := mem_closedCrossPairs_iff.mp hc
        exact ⟨ha, .inr hcl⟩
    by_cases hbI : b ∈ I
    · exact mem_union_right _ (mem_product.mpr ⟨hbad.1, hbI⟩)
    · refine mem_union_left _ (mem_biUnion.mpr ⟨a, hbad.1, ?_⟩)
      exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_compl.mpr hbI, hbad.2⟩, rfl⟩
  have hnat : #(edgeCrossPairs G₁ J') + #(closedCrossPairs G₁ J') ≤
      (∑ a ∈ J', phaseOneBadCrossCount σ u a) + #J' * #I := by
    rw [← card_edgeCrossPairs_union_closedCrossPairs]
    calc #(edgeCrossPairs G₁ J' ∪ closedCrossPairs G₁ J')
        ≤ #(J'.biUnion badIc ∪ J' ×ˢ I) := card_le_card hsub
      _ ≤ #(J'.biUnion badIc) + #(J' ×ˢ I) := card_union_le _ _
      _ ≤ (∑ a ∈ J', #(badIc a)) + #J' * #I := by
        rw [card_product]; exact Nat.add_le_add_right card_biUnion_le _
      _ = (∑ a ∈ J', phaseOneBadCrossCount σ u a) + #J' * #I := by
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [badIc]
        rw [card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).2, phaseOneBadCrossCount_def]
  have hsum_real : (∑ a ∈ J', (phaseOneBadCrossCount σ u a : ℝ)) ≤
      (#J' : ℝ) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) := by
    calc (∑ a ∈ J', (phaseOneBadCrossCount σ u a : ℝ))
        ≤ ∑ _a ∈ J', ((n : ℝ) / Real.log (Real.log (n : ℝ))) := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have haI' := phaseTwoGoodUnpresented_subset_phaseOneGoodUnpresented σ u ha
          exact (mem_phaseOneGoodUnpresented_iff.mp haI').2
      _ = (#J' : ℝ) * ((n : ℝ) / Real.log (Real.log (n : ℝ))) := by
        rw [sum_const, nsmul_eq_mul]
  have hcast : (#(edgeCrossPairs G₁ J') + #(closedCrossPairs G₁ J') : ℝ) ≤
      (∑ a ∈ J', (phaseOneBadCrossCount σ u a : ℝ)) + (#J' : ℝ) * (#I : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Initial bad cross-pair bound across `J'` (`o(n * #J')` at time `T₁`): for any strategy family
`σ` and any `ε > 0`, with high probability the number of pairs between `J'` and `J'ᶜ` that are
edges or closed in `G_{T₁}` is at most `ε * (n * #J')`. -/
theorem claim_initial_bad_pairs_whp (σ : ∀ n, OfflineStrategy n (onLowerRounds n))
    (ε : ℝ) (hε : 0 < ε) :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
        {u | (#(edgeCrossPairs (processGraphPrefix (σ n) u (onPhaseOneRounds n))
              (phaseTwoGoodUnpresented (σ n) u)) +
            #(closedCrossPairs (processGraphPrefix (σ n) u (onPhaseOneRounds n))
              (phaseTwoGoodUnpresented (σ n) u)) : ℝ) ≤
          ε * ((n : ℝ) * (#(phaseTwoGoodUnpresented (σ n) u) : ℝ))})
      Filter.atTop (nhds 1) := by
  have hinv_ll : Filter.Tendsto (fun n : ℕ ↦ 1 / Real.log (Real.log (n : ℝ)))
      Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_log_nat
  have hlog3_div : Filter.Tendsto (fun n : ℕ ↦ 3 * (Real.log (n : ℝ) ^ 3 / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul (tendsto_pow_log_div_nat 3)
  have hsum_zero : Filter.Tendsto
      (fun n : ℕ ↦ 1 / Real.log (Real.log (n : ℝ)) + 3 * (Real.log (n : ℝ) ^ 3 / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using hinv_ll.add hlog3_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    phaseOneUnpresented_card_bounds_whp tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℕ),
      hsum_zero.eventually (gt_mem_nhds hε)] with n hn hsmall
    let _ : NeZero n := ⟨by omega⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    refine measureReal_mono fun u hu ↦ ?_
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have hdet := card_initial_bad_crossPairs_le (σ n) u
    have hcoeff : (n : ℝ) / Real.log (Real.log (n : ℝ)) + (#(phaseOneUnpresented u) : ℝ) ≤
        ε * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hsmall) hnpos.le
      have halg : (1 / Real.log (Real.log (n : ℝ)) +
          3 * (Real.log (n : ℝ) ^ 3 / (n : ℝ))) * (n : ℝ) =
          (n : ℝ) / Real.log (Real.log (n : ℝ)) + 3 * Real.log (n : ℝ) ^ 3 := by
        field_simp [hnpos.ne']
      linarith [hu.2]
    have hJ'_nn : (0 : ℝ) ≤ (#(phaseTwoGoodUnpresented (σ n) u) : ℝ) := Nat.cast_nonneg _
    calc (#(edgeCrossPairs (processGraphPrefix (σ n) u (onPhaseOneRounds n))
            (phaseTwoGoodUnpresented (σ n) u)) +
          #(closedCrossPairs (processGraphPrefix (σ n) u (onPhaseOneRounds n))
            (phaseTwoGoodUnpresented (σ n) u)) : ℝ)
        ≤ (#(phaseTwoGoodUnpresented (σ n) u) : ℝ) *
            ((n : ℝ) / Real.log (Real.log (n : ℝ)) + (#(phaseOneUnpresented u) : ℝ)) := hdet
      _ ≤ (#(phaseTwoGoodUnpresented (σ n) u) : ℝ) * (ε * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoeff hJ'_nn
      _ = ε * ((n : ℝ) * (#(phaseTwoGoodUnpresented (σ n) u) : ℝ)) := by ring
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Total number $C_{\mathrm{new}}$ of cross-pairs between `J'` and `J'ᶜ` that become newly closed
during rounds `T₁ + 1, …, T` (indexed as $0$-based steps `s ∈ Finset.Ico T₁ T`). -/
noncomputable def newlyClosedCrossPairsCount {n : ℕ}
    (σ : OfflineStrategy n (onLowerRounds n)) (u : Fin (onLowerRounds n) → Fin n) : ℕ :=
  ∑ s ∈ Finset.Ico (onPhaseOneRounds n) (onLowerRounds n),
    #(closedCrossPairs (processGraphPrefix σ u (s + 1)) (phaseTwoGoodUnpresented σ u) \
      closedCrossPairs (processGraphPrefix σ u s) (phaseTwoGoodUnpresented σ u))

theorem newlyClosedCrossPairsCount_def {n : ℕ}
    (σ : OfflineStrategy n (onLowerRounds n)) (u : Fin (onLowerRounds n) → Fin n) :
    newlyClosedCrossPairsCount σ u =
      ∑ s ∈ Finset.Ico (onPhaseOneRounds n) (onLowerRounds n),
        #(closedCrossPairs (processGraphPrefix σ u (s + 1)) (phaseTwoGoodUnpresented σ u) \
          closedCrossPairs (processGraphPrefix σ u s) (phaseTwoGoodUnpresented σ u)) := by
  rfl

private lemma card_sdiff_le_sum_Ico {α : Type*} [DecidableEq α] (F : ℕ → Finset α)
    {a b : ℕ} (hab : a ≤ b) :
    #(F b \ F a) ≤ ∑ s ∈ Finset.Ico a b, #(F (s + 1) \ F s) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : F (a + (k + 1)) \ F a ⊆
        (F (a + k) \ F a) ∪ (F (a + k + 1) \ F (a + k)) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      by_cases hxk : x ∈ F (a + k)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxk, hx2⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨by simpa only [Nat.add_assoc] using hx1, hxk⟩)
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right a k)]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (ih (Nat.le_add_right a k)) _))

/-- Telescoping bound on closed cross-pairs at time `T`: whenever `T₁ ≤ T`, every closed cross-pair
between `J'` and `J'ᶜ` in `processGraph σ u` was either already closed in `G_{T₁}` or became newly
closed during some step `s ∈ [T₁, T)`. -/
theorem card_closedCrossPairs_le_phaseOne_add_newlyClosed {n : ℕ}
    (hm : onPhaseOneRounds n ≤ onLowerRounds n)
    (σ : OfflineStrategy n (onLowerRounds n)) (u : Fin (onLowerRounds n) → Fin n) :
    #(closedCrossPairs (processGraph σ u) (phaseTwoGoodUnpresented σ u)) ≤
      #(closedCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n))
          (phaseTwoGoodUnpresented σ u)) +
        newlyClosedCrossPairsCount σ u := by
  let F : ℕ → Finset (Fin n × Fin n) :=
    fun s ↦ closedCrossPairs (processGraphPrefix σ u s) (phaseTwoGoodUnpresented σ u)
  have hunion : F (onLowerRounds n) ⊆
      F (onPhaseOneRounds n) ∪ (F (onLowerRounds n) \ F (onPhaseOneRounds n)) := by
    intro x hx
    by_cases hx0 : x ∈ F (onPhaseOneRounds n)
    · exact Finset.mem_union_left _ hx0
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hx0⟩)
  rw [← closedCrossPairs_congr (processGraphPrefix_self σ u) (phaseTwoGoodUnpresented σ u),
    newlyClosedCrossPairsCount_def]
  exact (card_le_card hunion).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_sdiff_le_sum_Ico F hm) _))

private noncomputable def phaseTwoRoundFinset (n : ℕ) : Finset (Fin (onLowerRounds n)) :=
  Finset.univ.filter (fun t : Fin (onLowerRounds n) ↦ onPhaseOneRounds n ≤ t.val)

private lemma card_phaseTwoRoundFinset_eq {n : ℕ} :
    #(phaseTwoRoundFinset n) = onLowerRounds n - onPhaseOneRounds n := by
  rw [← Nat.card_Ico (onPhaseOneRounds n) (onLowerRounds n)]
  refine Finset.card_bij (fun (t : Fin (onLowerRounds n)) _ ↦ t.val) ?_ ?_ ?_
  · intro t ht
    exact mem_Ico.mpr ⟨(mem_filter.mp ht).2, t.isLt⟩
  · intro _ _ _ _ h; exact Fin.ext h
  · intro s hs
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hs
    exact ⟨⟨s, hhi⟩, mem_filter.mpr ⟨mem_univ _, hlo⟩, rfl⟩

private lemma newlyClosedCrossPairsCount_step_bound {n : ℕ}
    (σ : OfflineStrategy n (onLowerRounds n)) (u : Fin (onLowerRounds n) → Fin n) :
    newlyClosedCrossPairsCount σ u ≤
      (∑ t ∈ phaseTwoRoundFinset n, (processGraphPrefix σ u t.val).degree (u t)) +
        ∑ t ∈ phaseTwoRoundFinset n,
          (presentationCount u (u t) + presentationCount u (σ u t)) := by
  rw [newlyClosedCrossPairsCount_def, ← Finset.sum_add_distrib]
  have hbij :
      (∑ s ∈ Finset.Ico (onPhaseOneRounds n) (onLowerRounds n),
          #(closedCrossPairs (processGraphPrefix σ u (s + 1)) (phaseTwoGoodUnpresented σ u) \
            closedCrossPairs (processGraphPrefix σ u s) (phaseTwoGoodUnpresented σ u))) =
        ∑ t ∈ phaseTwoRoundFinset n,
          #(closedCrossPairs (processGraphPrefix σ u (t.val + 1)) (phaseTwoGoodUnpresented σ u) \
            closedCrossPairs (processGraphPrefix σ u t.val) (phaseTwoGoodUnpresented σ u)) := by
    refine Finset.sum_bij (fun s hs ↦ (⟨s, (mem_Ico.mp hs).2⟩ : Fin (onLowerRounds n))) ?_ ?_ ?_ ?_
    · intro s hs; exact mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hs).1⟩
    · intro _ _ _ _ h; exact congrArg Fin.val h
    · intro t ht
      exact ⟨t.val, mem_Ico.mpr ⟨(mem_filter.mp ht).2, t.isLt⟩, Fin.ext rfl⟩
    · intro _ _; rfl
  rw [hbij]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  set J' := phaseTwoGoodUnpresented σ u
  set Gt := processGraphPrefix σ u t.val
  have hsucc : processGraphPrefix σ u (t.val + 1) =
      Gt ⊔ SimpleGraph.edge (u t) (σ u t) := by
    simpa only [Fin.eta] using processGraphPrefix_succ σ u t.isLt
  rw [closedCrossPairs_congr hsucc J']
  have hut_not : u t ∉ J' := fun hmem ↦
    notMem_unpresentedSet_apply u t (phaseTwoGoodUnpresented_subset_unpresentedSet σ u hmem)
  have hstep := card_sdiff_closedCrossPairs_sup_edge_le Gt (v₀ := σ u t) hut_not
  have hdeg : (if σ u t ∈ J' then Gt.degree (u t) else 0) ≤ Gt.degree (u t) := by
    split_ifs <;> [exact le_rfl; exact Nat.zero_le _]
  have hpres : ∀ x : Fin n, #(Gt.neighborFinset x ∩ J') ≤ presentationCount u x := by
    intro x
    have hJ'_sub : J' ⊆ unpresentedSetPrefix u t.val :=
      (phaseTwoGoodUnpresented_subset_unpresentedSet σ u).trans
        (by rw [← unpresentedSetPrefix_self u]; exact unpresentedSetPrefix_anti u t.isLt.le)
    exact (card_neighborFinset_inter_le_presentationCountPrefix σ u t.val hJ'_sub x).trans
      ((presentationCountPrefix_mono u t.isLt.le x).trans_eq (presentationCountPrefix_self u x))
  have h1 := hpres (u t)
  have h2 := hpres (σ u t)
  dsimp only [Gt] at hstep hdeg h1 h2 ⊢
  omega

private lemma integral_finset_sum_semiRandomMeasure {n m : ℕ} [NeZero n] {ι : Type*}
    (s : Finset ι) (f : ι → (Fin m → Fin n) → ℝ) :
    ∫ u, (∑ i ∈ s, f i u) ∂(semiRandomMeasure n m) =
      ∑ i ∈ s, ∫ u, f i u ∂(semiRandomMeasure n m) := by
  simp only [integral_semiRandomMeasure, ← Finset.sum_div]
  rw [Finset.sum_comm]

private lemma local_markov_compl_ge {n m : ℕ} [NeZero n] {f : (Fin m → Fin n) → ℝ}
    (hf : ∀ u, 0 ≤ f u) {a b : ℝ} (ha : 0 < a)
    (hb : (∫ u, f u ∂(semiRandomMeasure n m)) / a ≤ b) :
    1 - b ≤ (semiRandomMeasure n m).real {u | f u < a} := by
  classical
  have hcompl : {u : Fin m → Fin n | f u < a} = {u | a ≤ f u}ᶜ := by ext u; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have hnpos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) m
  have hm_le : (semiRandomMeasure n m).real {u | a ≤ f u} ≤
      (∫ u, f u ∂(semiRandomMeasure n m)) / a := by
    rw [semiRandomMeasure_real_apply, integral_semiRandomMeasure, div_div,
      mul_comm ((n : ℝ) ^ m) a, ← div_div]
    refine div_le_div_of_nonneg_right ((le_div_iff₀ ha).mpr ?_) hnpos.le
    calc (#(Finset.univ.filter (fun u ↦ a ≤ f u)) : ℝ) * a
        = ∑ _u ∈ Finset.univ.filter (fun u ↦ a ≤ f u), a := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Finset.univ.filter (fun u ↦ a ≤ f u), f u :=
        sum_le_sum fun u hu ↦ (mem_filter.mp hu).2
      _ ≤ ∑ u : Fin m → Fin n, f u := sum_le_univ_sum_of_nonneg fun u ↦ hf u
  linarith

private lemma semiRandomMeasure_ge_of_inter_subset {n m : ℕ} [NeZero n]
    {A B C : Set (Fin m → Fin n)} {pA pB : ℝ}
    (hA : pA ≤ (semiRandomMeasure n m).real A)
    (hB : pB ≤ (semiRandomMeasure n m).real B)
    (hsub : A ∩ B ⊆ C) :
    1 - ((1 - pA) + (1 - pB)) ≤ (semiRandomMeasure n m).real C := by
  have hA_m : MeasurableSet A := (Set.toFinite A).measurableSet
  have hB_m : MeasurableSet B := (Set.toFinite B).measurableSet
  have hbound : (semiRandomMeasure n m).real (Aᶜ ∪ Bᶜ) ≤
      (semiRandomMeasure n m).real Aᶜ + (semiRandomMeasure n m).real Bᶜ :=
    measureReal_union_le Aᶜ Bᶜ
  rw [probReal_compl_eq_one_sub hA_m, probReal_compl_eq_one_sub hB_m, ← Set.compl_inter A B,
    probReal_compl_eq_one_sub (hA_m.inter hB_m)] at hbound
  have hmono : (semiRandomMeasure n m).real (A ∩ B) ≤ (semiRandomMeasure n m).real C :=
    measureReal_mono hsub
  linarith

private lemma semiRandomMeasure_le_of_subset_compl_inter {n m : ℕ} [NeZero n]
    {S A B : Set (Fin m → Fin n)} {pA pB : ℝ}
    (hA : pA ≤ (semiRandomMeasure n m).real A)
    (hB : pB ≤ (semiRandomMeasure n m).real B)
    (hsub : S ⊆ (A ∩ B)ᶜ) :
    (semiRandomMeasure n m).real S ≤ (1 - pA) + (1 - pB) := by
  have hA_m : MeasurableSet A := (Set.toFinite A).measurableSet
  have hB_m : MeasurableSet B := (Set.toFinite B).measurableSet
  have hbound : (semiRandomMeasure n m).real (Aᶜ ∪ Bᶜ) ≤
      (semiRandomMeasure n m).real Aᶜ + (semiRandomMeasure n m).real Bᶜ :=
    measureReal_union_le Aᶜ Bᶜ
  rw [probReal_compl_eq_one_sub hA_m, probReal_compl_eq_one_sub hB_m, ← Set.compl_inter A B]
    at hbound
  have hmono : (semiRandomMeasure n m).real S ≤ (semiRandomMeasure n m).real (A ∩ B)ᶜ :=
    measureReal_mono hsub
  linarith

/-- `σ`-uniform probability bound on `newlyClosedCrossPairsCount`: there exists a sequence
`p₃ → 1` independent of `σ` such that eventually, for *every* online strategy `σ`,
`newlyClosedCrossPairsCount σ u ≤ n * log n * (log (log n))²` holds with probability at least
`p₃ n`. -/
theorem newlyClosedCrossPairsCount_uniform_bound :
    ∃ p₃ : ℕ → ℝ, Filter.Tendsto p₃ Filter.atTop (nhds 1) ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ σ : OfflineStrategy n (onLowerRounds n),
        IsOnlineStrategy σ →
          p₃ n ≤ (semiRandomMeasure n (onLowerRounds n)).real
            {u | (newlyClosedCrossPairsCount σ u : ℝ) ≤
              (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2} := by
  let pmax : ℕ → ℝ := fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
    {u | ∀ i : Fin n, (presentationCount u i : ℝ) ≤ 3 * Real.log (n : ℝ)}
  have hpmax_lim : Filter.Tendsto pmax Filter.atTop (nhds 1) :=
    coupon_collector_max_presentation_whp onLowerRounds onLowerRounds_div_n_log_tendsto_one
  let errA : ℕ → ℝ := fun n ↦ 8 / Real.log (Real.log (n : ℝ))
  have herrA_lim : Filter.Tendsto errA Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := (8 : ℝ))).div_atTop tendsto_log_log_nat
  let p₃ : ℕ → ℝ := fun n ↦ 1 - ((1 - pmax n) + errA n)
  have hp₃_lim : Filter.Tendsto p₃ Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n ↦ 1 - pmax n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpmax_lim
    simpa [p₃] using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.add herrA_lim)
  refine ⟨p₃, hp₃_lim, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ), onPhaseOneRounds_le_onLowerRounds,
    onLowerRounds_upper_and_phase_diff,
    tendsto_log_nat.eventually (eventually_ge_atTop (2 : ℝ)),
    tendsto_log_log_nat.eventually (eventually_ge_atTop (24 : ℝ))] with
      n hn hm ⟨hT_le, hdiff_le⟩ hlog hll σ hσ
  let _ : NeZero n := ⟨by omega⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  let A_deg : (Fin (onLowerRounds n) → Fin n) → ℝ := fun u ↦
    ∑ t ∈ phaseTwoRoundFinset n, ((processGraphPrefix σ u t.val).degree (u t) : ℝ)
  let thresh : ℝ := (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2
  have hthresh_pos : 0 < thresh := by positivity
  have hcard_le : (#(phaseTwoRoundFinset n) : ℝ) ≤ 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
    rw [card_phaseTwoRoundFinset_eq, Nat.cast_sub hm]
    exact hdiff_le
  have hexp_A : ∫ u, A_deg u ∂(semiRandomMeasure n (onLowerRounds n)) ≤
      4 * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
    rw [integral_finset_sum_semiRandomMeasure]
    have hterm : ∀ t ∈ phaseTwoRoundFinset n,
        ∫ u, ((processGraphPrefix σ u t.val).degree (u t) : ℝ)
            ∂(semiRandomMeasure n (onLowerRounds n)) ≤ 2 * Real.log (n : ℝ) := by
      intro t _
      have ht_le : (t.val : ℝ) ≤ (onLowerRounds n : ℝ) := by exact_mod_cast t.isLt.le
      calc ∫ u, ((processGraphPrefix σ u t.val).degree (u t) : ℝ)
              ∂(semiRandomMeasure n (onLowerRounds n))
          ≤ 2 * (t.val : ℝ) / (n : ℝ) := expect_degree_processGraphPrefix_le hσ t
        _ ≤ 2 * ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hnpos.le
        _ = 2 * Real.log (n : ℝ) := by field_simp [hnpos.ne']
    calc ∑ t ∈ phaseTwoRoundFinset n,
            ∫ u, ((processGraphPrefix σ u t.val).degree (u t) : ℝ)
              ∂(semiRandomMeasure n (onLowerRounds n))
        ≤ ∑ _t ∈ phaseTwoRoundFinset n, (2 * Real.log (n : ℝ)) := Finset.sum_le_sum hterm
      _ = (#(phaseTwoRoundFinset n) : ℝ) * (2 * Real.log (n : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) * (2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = 4 * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by ring
  let E_max : Set (Fin (onLowerRounds n) → Fin n) :=
    {u | ∀ i : Fin n, (presentationCount u i : ℝ) ≤ 3 * Real.log (n : ℝ)}
  let E_deg : Set (Fin (onLowerRounds n) → Fin n) := {u | A_deg u < thresh}
  have hdeg_prob : 1 - errA n ≤ (semiRandomMeasure n (onLowerRounds n)).real E_deg := by
    refine local_markov_compl_ge (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      hthresh_pos ?_
    have hdiv := div_le_div_of_nonneg_right hexp_A hthresh_pos.le
    have halg : 4 * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) / thresh =
        errA n := by
      dsimp [thresh, errA]; field_simp [hnpos.ne', hlogpos.ne', hllpos.ne']; ring
    exact hdiv.trans_eq halg
  have hsub_ev : E_max ∩ E_deg ⊆
      {u | (newlyClosedCrossPairsCount σ u : ℝ) ≤
        (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2} := by
    rintro u ⟨hu_max, hu_deg⟩
    simp only [Set.mem_ofPred_eq, E_max, E_deg] at hu_max hu_deg ⊢
    have hstep_real : (newlyClosedCrossPairsCount σ u : ℝ) ≤
        A_deg u + ∑ t ∈ phaseTwoRoundFinset n,
          ((presentationCount u (u t) : ℝ) + (presentationCount u (σ u t) : ℝ)) := by
      have hnat := newlyClosedCrossPairsCount_step_bound σ u
      have hcast : (newlyClosedCrossPairsCount σ u : ℝ) ≤
          ((∑ t ∈ phaseTwoRoundFinset n, (processGraphPrefix σ u t.val).degree (u t)) +
            ∑ t ∈ phaseTwoRoundFinset n,
              (presentationCount u (u t) + presentationCount u (σ u t)) : ℕ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_add, Nat.cast_sum] using hcast
    have hpres_sum :
        (∑ t ∈ phaseTwoRoundFinset n,
            ((presentationCount u (u t) : ℝ) + (presentationCount u (σ u t) : ℝ))) ≤
          12 * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      calc (∑ t ∈ phaseTwoRoundFinset n,
              ((presentationCount u (u t) : ℝ) + (presentationCount u (σ u t) : ℝ)))
          ≤ ∑ _t ∈ phaseTwoRoundFinset n, (6 * Real.log (n : ℝ)) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            linarith [hu_max (u t), hu_max (σ u t)]
        _ = (#(phaseTwoRoundFinset n) : ℝ) * (6 * Real.log (n : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) * (6 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = 12 * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by ring
    have h12_le_half :
        12 * (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤ thresh := by
      dsimp only [thresh]
      have h24 : (12 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2 := by nlinarith
      nlinarith [mul_pos hnpos hlogpos]
    dsimp only [thresh] at hu_deg h12_le_half
    linarith
  have hfin := semiRandomMeasure_ge_of_inter_subset (le_rfl : pmax n ≤ _) hdeg_prob hsub_ev
  dsimp only [p₃]
  linarith

/-- Phase-2 newly closed cross-pair bound (`O(n * log n * (log (log n))²)`): for any family of
online strategies `σ`, with probability tending to `1` the number of cross-pairs between `J'` and
`J'ᶜ` that become closed during rounds `T₁ + 1` through `T` is at most
`n * log n * (log (log n))²`. -/
theorem lemma_newly_closed_cross_pairs_whp
    (σ : ∀ n, OfflineStrategy n (onLowerRounds n)) (hσ : ∀ n, IsOnlineStrategy (σ n)) :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (onLowerRounds n)).real
        {u | (newlyClosedCrossPairsCount (σ n) u : ℝ) ≤
          (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2})
      Filter.atTop (nhds 1) := by
  obtain ⟨p₃, hp₃_lim, hp₃_ev⟩ := newlyClosedCrossPairsCount_uniform_bound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hp₃_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hp₃_ev] with n h; exact h (σ n) (hσ n)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let _ : NeZero n := ⟨by omega⟩
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

end OnlineCrossPairs

/-! ### Online Lower Bound, `(1 + o(1))` Expansion, and Joint Sandwich -/

section OnlineLower

/-- Uniform high-probability non-saturation at `onLowerRounds n`: there exists `q → 0` such that
eventually, for *every* online strategy `σ` on `Fin n` over `onLowerRounds n` rounds, the
probability that `processGraph σ u` is triangle-saturated is at most `q n`. -/
theorem onLower_prob_isTriangleSaturated_le_whp :
    ∃ q : ℕ → ℝ, Filter.Tendsto q Filter.atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∀ σ : OfflineStrategy n (onLowerRounds n),
        IsOnlineStrategy σ →
          (semiRandomMeasure n (onLowerRounds n)).real
            {u | IsTriangleSaturated (processGraph σ u)} ≤ q n := by
  obtain ⟨p₂, hp₂_lim, hp₂_ev⟩ := phaseTwoGoodUnpresented_uniform_bound (1 / 2) (by norm_num)
  obtain ⟨p₃, hp₃_lim, hp₃_ev⟩ := newlyClosedCrossPairsCount_uniform_bound
  let q : ℕ → ℝ := fun n ↦ (1 - p₂ n) + (1 - p₃ n)
  have hq_lim : Filter.Tendsto q Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n ↦ 1 - p₂ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp₂_lim
    have h2 : Filter.Tendsto (fun n ↦ 1 - p₃ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp₃_lim
    simpa [q] using h1.add h2
  have hlog4_div : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 4 / (n : ℝ))
      Filter.atTop (nhds 0) := tendsto_pow_log_div_nat 4
  refine ⟨q, hq_lim, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ), onPhaseOneRounds_le_onLowerRounds,
    onLowerRounds_upper_and_phase_diff, hp₂_ev, hp₃_ev,
    tendsto_log_nat.eventually (eventually_ge_atTop (4 : ℝ)),
    tendsto_log_log_nat.eventually (eventually_ge_atTop (20 : ℝ)),
    tendsto_log_log_div_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hlog4_div.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100))] with
      n hn hm ⟨hT_le, _⟩ h2 h3 hlog hll hll_rat hlog4 σ hσ
  let _ : NeZero n := ⟨by omega⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  let M_T : ℝ := Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3
  have hMT_pos : 0 < M_T := mul_pos hlogpos (pow_pos hllpos 3)
  let E₂ : Set (Fin (onLowerRounds n) → Fin n) :=
    {u | |(#(phaseTwoGoodUnpresented σ u) : ℝ) - M_T| ≤ (1 / 2 : ℝ) * M_T ∧
      |(#(phaseTwoGoodUnpresented σ u) : ℝ) - (unpresentedCount u : ℝ)| ≤
        (1 / 2 : ℝ) * (unpresentedCount u : ℝ) ∧
      (#(phaseOneUnpresented u) : ℝ) ≤ 3 * Real.log (n : ℝ) ^ 3}
  let E₃ : Set (Fin (onLowerRounds n) → Fin n) :=
    {u | (newlyClosedCrossPairsCount σ u : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2}
  have hdisj_sat : {u | IsTriangleSaturated (processGraph σ u)} ⊆ (E₂ ∩ E₃)ᶜ := by
    rintro u hsat ⟨hu₂, hu₃⟩
    simp only [Set.mem_ofPred_eq, E₂, E₃] at hsat hu₂ hu₃
    set J' := phaseTwoGoodUnpresented σ u
    set G := processGraph σ u
    have hJ'_lo : (1 / 2 : ℝ) * M_T ≤ (#J' : ℝ) := by linarith [(abs_sub_le_iff.mp hu₂.1).2]
    have hJ'_hi : (#J' : ℝ) ≤ (3 / 2 : ℝ) * M_T := by linarith [(abs_sub_le_iff.mp hu₂.1).1]
    have hll_le_log : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      linarith [(div_lt_iff₀ hlogpos).mp hll_rat]
    have hMT_le_log4 : M_T ≤ Real.log (n : ℝ) ^ 4 := by
      dsimp only [M_T]
      have hp3 : Real.log (Real.log (n : ℝ)) ^ 3 ≤ Real.log (n : ℝ) ^ 3 :=
        pow_le_pow_left₀ hllpos.le hll_le_log 3
      calc Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3
          ≤ Real.log (n : ℝ) * Real.log (n : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hp3 hlogpos.le
        _ = Real.log (n : ℝ) ^ 4 := by ring
    have hlog4_le : Real.log (n : ℝ) ^ 4 ≤ (1 / 100 : ℝ) * (n : ℝ) :=
      le_of_lt ((div_lt_iff₀ hnpos).mp hlog4)
    have hJ'_le_n : #J' ≤ n := (card_le_univ J').trans_eq (by simp)
    have hJ'c_ge : (4 / 5 : ℝ) * (n : ℝ) ≤ (#(J'ᶜ) : ℝ) := by
      rw [card_compl, Fintype.card_fin, Nat.cast_sub hJ'_le_n]
      linarith
    have hprod_ge : (4 / 5 : ℝ) * (n : ℝ) * (#J' : ℝ) ≤ (#J' : ℝ) * (#(J'ᶜ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hJ'c_ge (Nat.cast_nonneg #J')
      linarith
    have hedge_le : (#(edgeCrossPairs G J') : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      have hnat : #(edgeCrossPairs G J') ≤ onLowerRounds n :=
        (card_edgeCrossPairs_le_card_edgeFinset G J').trans (card_edgeFinset_processGraph_le σ u)
      exact (by exact_mod_cast hnat : (#(edgeCrossPairs G J') : ℝ) ≤ _).trans hT_le
    have hinit_closed_le :
        (#(closedCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n)) J') : ℝ) ≤
          (1 / 10 : ℝ) * (n : ℝ) * (#J' : ℝ) := by
      have hdet := card_initial_bad_crossPairs_le σ u
      have hdiv20 : (n : ℝ) / Real.log (Real.log (n : ℝ)) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
        rw [div_le_iff₀ hllpos]; nlinarith
      have hI_bound : (#(phaseOneUnpresented u) : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) := by
        have h3_le : 3 * Real.log (n : ℝ) ^ 3 ≤ Real.log (n : ℝ) ^ 4 := by
          nlinarith [pow_nonneg hlogpos.le 3]
        linarith [hu₂.2.2]
      have hcoeff : (n : ℝ) / Real.log (Real.log (n : ℝ)) + (#(phaseOneUnpresented u) : ℝ) ≤
          (1 / 10 : ℝ) * (n : ℝ) := by linarith
      have hnn_edge : (0 : ℝ) ≤
          (#(edgeCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n)) J') : ℝ) :=
        Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg #J')
      linarith
    have hclosed_T_le :
        (#(closedCrossPairs G J') : ℝ) ≤
          (#(closedCrossPairs (processGraphPrefix σ u (onPhaseOneRounds n)) J') : ℝ) +
            (newlyClosedCrossPairsCount σ u : ℝ) := by
      exact_mod_cast card_closedCrossPairs_le_phaseOne_add_newlyClosed hm σ u
    have hnew_le :
        (newlyClosedCrossPairsCount σ u : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) * (#J' : ℝ) := by
      have hll_sq : (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2 ≤
          (1 / 20 : ℝ) * (n : ℝ) * M_T := by
        have h20 : Real.log (Real.log (n : ℝ)) ^ 2 ≤
            (1 / 20 : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3 := by
          calc Real.log (Real.log (n : ℝ)) ^ 2
              = (1 : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2 := (one_mul _).symm
            _ ≤ ((1 / 20 : ℝ) * Real.log (Real.log (n : ℝ))) * Real.log (Real.log (n : ℝ)) ^ 2 := by
              gcongr; linarith
            _ = (1 / 20 : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3 := by ring
        calc (n : ℝ) * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) ^ 2
            ≤ ((n : ℝ) * Real.log (n : ℝ)) * ((1 / 20 : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3) := by
              gcongr
          _ = (1 / 20 : ℝ) * (n : ℝ) * M_T := by dsimp only [M_T]; ring
      have hMT_J' : (n : ℝ) * M_T ≤ 2 * (n : ℝ) * (#J' : ℝ) := by
        calc (n : ℝ) * M_T = 2 * (n : ℝ) * ((1 / 20 : ℝ) * (10 * M_T)) := by ring
          _ ≤ 2 * (n : ℝ) * (#J' : ℝ) := by
            have : (1 / 2 : ℝ) * M_T ≤ (#J' : ℝ) := hJ'_lo
            nlinarith [hnpos]
      linarith
    have hedge_small : (#(edgeCrossPairs G J') : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) * (#J' : ℝ) := by
      have h20 : (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 20 : ℝ) * (n : ℝ) * M_T := by
        have hcube : (20 : ℝ) ≤ Real.log (Real.log (n : ℝ)) ^ 3 := by
          have hpow : (20 : ℝ) ^ 3 ≤ Real.log (Real.log (n : ℝ)) ^ 3 := by gcongr
          linarith
        calc (n : ℝ) * Real.log (n : ℝ)
            = ((n : ℝ) * Real.log (n : ℝ)) * 1 := (mul_one _).symm
          _ ≤ ((n : ℝ) * Real.log (n : ℝ)) * ((1 / 20 : ℝ) * Real.log (Real.log (n : ℝ)) ^ 3) := by
            gcongr; linarith
          _ = (1 / 20 : ℝ) * (n : ℝ) * M_T := by dsimp only [M_T]; ring
      have hMT_J' : (n : ℝ) * M_T ≤ 2 * (n : ℝ) * (#J' : ℝ) := by
        have hmul : (n : ℝ) * ((1 / 2 : ℝ) * M_T) ≤ (n : ℝ) * (#J' : ℝ) :=
          mul_le_mul_of_nonneg_left hJ'_lo hnpos.le
        linarith
      linarith
    have hsum_lt_real :
        (#(edgeCrossPairs G J') : ℝ) + (#(closedCrossPairs G J') : ℝ) <
          (#J' : ℝ) * (#(J'ᶜ) : ℝ) := by
      have hpos_prod : 0 < (n : ℝ) * (#J' : ℝ) := mul_pos hnpos (by linarith)
      linarith
    have hsum_lt : #(edgeCrossPairs G J') + #(closedCrossPairs G J') < #J' * #(J'ᶜ) := by
      exact_mod_cast hsum_lt_real
    exact not_isTriangleSaturated_of_edge_add_closed_lt G J' hsum_lt hsat
  exact semiRandomMeasure_le_of_subset_compl_inter (h2 σ hσ) (h3 σ hσ) hdisj_sat

/-- Strict natural-number schedule lower bound on $w_{\mathrm{on}}(n, K_3)$: for all sufficiently
large `n`, `onLowerRounds n < wOn n K_3`. -/
theorem on_lower_lt_nat :
    ∀ᶠ n : ℕ in Filter.atTop, onLowerRounds n < wOn n (⊤ : SimpleGraph (Fin 3)) := by
  obtain ⟨q, hq_lim, hq_ev⟩ := onLower_prob_isTriangleSaturated_le_whp
  refine eventually_lt_wOn_triangle_of_whp onLowerRounds ?_
  filter_upwards [hq_ev, hq_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    n hle hlt σ hσ
  exact (hle σ hσ).trans_lt hlt

/-- Online lower bound on $w_{\mathrm{on}}(n, K_3)$: for all sufficiently large `n`,
`n * log n - n * log (log n) - 3 * n * log (log (log n)) ≤ wOn n K_3`. -/
theorem on_lower :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) -
          3 * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) ≤
        (wOn n (⊤ : SimpleGraph (Fin 3)) : ℝ) := by
  filter_upwards [on_lower_lt_nat] with n hlt
  have hsucc : ((onLowerRounds n + 1 : ℕ) : ℝ) ≤ (wOn n (⊤ : SimpleGraph (Fin 3)) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hfloor := Nat.lt_floor_add_one
    ((n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) -
      3 * Real.log (Real.log (Real.log (n : ℝ)))))
  rw [← onLowerRounds_def] at hfloor
  push_cast at hsucc
  linarith

/-- Asymptotic expansion identity for the online lower bound: the triple-logarithmic remainder
`- 3 * n * log (log (log n))` is `o(n * log (log n))` as `n → ∞`. -/
theorem on_lower_asymptotic_eq :
    (fun n : ℕ ↦
      ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) -
          3 * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ)))) -
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)))) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [tendsto_log_log_nat.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_log_log_nat.eventually (eventually_ge_atTop (0 : ℝ)),
    tendsto_log_log_log_div_log_log.eventually
      (gt_mem_nhds (div_pos hc (by norm_num : (0 : ℝ) < 3)))] with n hll hlll hrat
  have hnpos : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
  have hsub : ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) -
      3 * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ)))) -
      ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ))) =
      -(3 * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ)))) := by ring
  rw [hsub, norm_neg,
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) hnpos) hlll),
    Real.norm_of_nonneg (mul_nonneg hnpos hllpos.le)]
  have hmul : 3 * Real.log (Real.log (Real.log (n : ℝ))) ≤ c * Real.log (Real.log (n : ℝ)) := by
    have := (div_lt_iff₀ hllpos).mp hrat
    linarith
  nlinarith

/-- `(1 + o(1))` asymptotic form of the online lower bound: there exists `r = o(1)` such that
eventually `n * log n - (1 + r n) * n * log (log n) ≤ wOn n K_3`. -/
theorem on_lower_one_add_littleO :
    ∃ r : ℕ → ℝ,
      r =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) * Real.log (n : ℝ) -
              (1 + r n) * (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
            (wOn n (⊤ : SimpleGraph (Fin 3)) : ℝ) := by
  refine ⟨fun n ↦
    3 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ 3 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul tendsto_log_log_log_div_log_log
    filter_upwards [hlim.eventually (Metric.closedBall_mem_nhds 0 hc)] with n hn
    simpa [Real.dist_eq] using hn
  · filter_upwards [tendsto_log_log_nat.eventually (eventually_ge_atTop (1 : ℝ)), on_lower] with
      n hll hlo
    have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have heq : (n : ℝ) * Real.log (n : ℝ) -
        (1 + 3 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)))) *
          (n : ℝ) * Real.log (Real.log (n : ℝ)) =
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) -
          3 * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by
      field_simp [hllpos.ne']; ring
    rwa [heq]

/-- Choosing `ω n = log (log (log n)) = o(log (log n))` in `on_upper` yields an online upper bound
`wOn n K_3 ≤ n * log n + r n * n * log (log n)` with `r = o(1)`, showing that the gap between the
online upper and lower bounds is at most `(1 + o(1)) * n * log (log n)`. -/
theorem on_upper_littleO_log_log :
    ∃ r : ℕ → ℝ,
      r =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          (wOn n (⊤ : SimpleGraph (Fin 3)) : ℝ) ≤
            (n : ℝ) * Real.log (n : ℝ) +
              r n * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  refine ⟨fun n ↦ Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [tendsto_log_log_log_div_log_log.eventually
      (Metric.closedBall_mem_nhds 0 hc)] with n hn
    simpa [Real.dist_eq] using hn
  · filter_upwards [tendsto_log_log_nat.eventually (eventually_ge_atTop (1 : ℝ)),
      on_upper (fun n ↦ Real.log (Real.log (Real.log (n : ℝ)))) tendsto_log_log_log_nat] with
        n hll hup
    have hllpos : 0 < Real.log (Real.log (n : ℝ)) := by linarith
    have heq : (n : ℝ) * Real.log (n : ℝ) +
        (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))) *
          (n : ℝ) * Real.log (Real.log (n : ℝ)) =
        (n : ℝ) * Real.log (n : ℝ) +
          (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by
      field_simp [hllpos.ne']
    rwa [heq]

/-- Joint online upper and lower sandwich for $w_{\mathrm{on}}(n, K_3)$: for every `ω → ∞`,
eventually
`n * log n - n * log (log n) - 3 * n * log (log (log n)) ≤ wOn n K_3 ≤ n * log n + n * ω n`. -/
theorem on_sandwich (ω : ℕ → ℝ) (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) -
          3 * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) ≤
        (wOn n (⊤ : SimpleGraph (Fin 3)) : ℝ) ∧
        (wOn n (⊤ : SimpleGraph (Fin 3)) : ℝ) ≤
          (n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * ω n :=
  on_lower.and (on_upper ω hω)

/-- Leading-order asymptotic law for the online triangle-saturation threshold:
`wOn n K_3 / (n * log n) → 1` as `n → ∞`. -/
theorem tendsto_wOn_triangle_div_mul_log :
    Filter.Tendsto
      (fun n : ℕ ↦ (wOn n (⊤ : SimpleGraph (Fin 3)) : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hrat3 : Filter.Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto
        (fun n : ℕ ↦ (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))) *
          (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using tendsto_log_log_log_div_log_log.mul tendsto_log_log_div_log
    refine hmul.congr' ?_
    filter_upwards [tendsto_log_log_nat.eventually (eventually_ge_atTop (1 : ℝ))] with n hll
    have hllne : Real.log (Real.log (n : ℝ)) ≠ 0 := by linarith
    field_simp [hllne]
  have hlo_lim : Filter.Tendsto
      (fun n : ℕ ↦ 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) -
        3 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
    have hmul3 : Filter.Tendsto
        (fun n : ℕ ↦ 3 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul hrat3
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_log_div_log).sub hmul3
  have hhi_lim : Filter.Tendsto
      (fun n : ℕ ↦ 1 + Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_log_log_div_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℕ),
      tendsto_log_nat.eventually (eventually_ge_atTop (1 : ℝ)), on_lower] with n hn hlog hlo
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    rw [le_div_iff₀ (mul_pos hnpos hlogpos)]
    have halg : (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) -
        3 * (Real.log (Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ))) *
        ((n : ℝ) * Real.log (n : ℝ)) =
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) -
          3 * (n : ℝ) * Real.log (Real.log (Real.log (n : ℝ))) := by
      field_simp [hnpos.ne', hlogpos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop (3 : ℕ),
      tendsto_log_nat.eventually (eventually_ge_atTop (1 : ℝ)),
      on_upper (fun n ↦ Real.log (Real.log (n : ℝ))) tendsto_log_log_nat] with n hn hlog hhi
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    rw [div_le_iff₀ (mul_pos hnpos hlogpos)]
    have halg : (1 + Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) *
        ((n : ℝ) * Real.log (n : ℝ)) =
        (n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      field_simp [hnpos.ne', hlogpos.ne']
    linarith

end OnlineLower

end Papers.arxiv_2608_14687
