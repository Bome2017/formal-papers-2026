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
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2608_14687.Process
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Offline Triangle-Saturation Threshold Bounds in the Semi-Random Graph Process

This module formalizes the offline upper and lower bounds for constructing a triangle-saturated
($K_3$-saturated) graph in the semi-random graph process on `Fin n` under standard Lean axioms:

1. **Offline upper bound via the adaptive star strategy**: we define the floor round schedule
   `offUpperRounds n = ⌊n * (log n - log (log n) + 1)⌋₊` and construct the explicit offline
   strategy `offStarStrategy n m` centered at vertex `0`, which connects every presented vertex
   `u_t ≠ 0` to `0` and pairs the `k`-th presentation of `0` with the `k`-th unpresented vertex in
   `(unpresentedSet u).sort (· ≤ ·)`. Whenever `#(unpresentedSet u) ≤ presentationCount u 0`, the
   resulting simple graph is the exact star `SimpleGraph.starGraph 0` and hence triangle-saturated
   (`processGraph_offStarStrategy_eq_starGraph`). Combining sub-threshold coupon collector
   concentration (`Z_T = (1 + o(1)) e⁻¹ log n`) with single-vertex binomial concentration
   (`Y_T = (1 + o(1)) log n`) proves that `offStarStrategy` succeeds with high probability
   (`offStarStrategy_isTriangleSaturated_whp`), yielding `off_upper_nat`, the exact real bound
   `off_upper`, and the asymptotic expansion forms `off_upper_asymptotic_eq` and
   `off_upper_one_add_littleO`.
2. **Offline lower bound via closed cross-pair counting**: we define the floor round schedule
   `offLowerRounds n = ⌊n * (log n - 2 * log (log n) - log 7)⌋₊`. Using sub-threshold coupon
   collector concentration (`Z_T = (7 + o(1)) (log n)²`) and the uniform maximum presentation
   bound (`max_i X_i ≤ 3 log n`), we prove that with probability tending to `1`, for *every*
   offline strategy `σ` the number of edge cross-pairs plus closed cross-pairs across
   `I = unpresentedSet u` is at most `(6 + o(1)) n (log n)² < (7 + o(1)) n (log n)² = |I| |Iᶜ|`,
   precluding triangle-saturation (`offLower_not_isTriangleSaturated_whp`). From the strict integer
   inequality `offLowerRounds n < wOff n K_3` (`off_lower_lt_nat`) and `x < ⌊x⌋₊ + 1`, we deduce
   the exact unrounded real lower bound `off_lower` together with `off_lower_asymptotic_eq`,
   `off_lower_one_add_littleO`, the joint asymptotic sandwich `off_sandwich`, and leading-order
   convergence `tendsto_wOff_triangle_div_mul_log`.

## Main declarations

* `Papers.arxiv_2608_14687.offUpperRounds`, `Papers.arxiv_2608_14687.offUpperRounds_def`:
  floor round schedule `⌊n * (log n - log (log n) + 1)⌋₊` for the offline upper bound.
* `Papers.arxiv_2608_14687.offStarStrategy`, `Papers.arxiv_2608_14687.offStarStrategy_def`,
  `Papers.arxiv_2608_14687.processGraph_offStarStrategy_eq_starGraph`,
  `Papers.arxiv_2608_14687.isTriangleSaturated_processGraph_offStarStrategy`:
  explicit offline star strategy and deterministic correctness when vertex `0` is presented at least
  `#(unpresentedSet u)` times.
* `Papers.arxiv_2608_14687.offStarStrategy_isTriangleSaturated_whp`,
  `Papers.arxiv_2608_14687.off_upper_nat`, `Papers.arxiv_2608_14687.off_upper`,
  `Papers.arxiv_2608_14687.off_upper_asymptotic_eq`,
  `Papers.arxiv_2608_14687.off_upper_one_add_littleO`:
  high-probability success of `offStarStrategy` and upper bounds on $w_{\mathrm{off}}(n, K_3)$.
* `Papers.arxiv_2608_14687.offStarCenterLowerRounds`,
  `Papers.arxiv_2608_14687.offStarCenterLowerRounds_no_star_whp`,
  `Papers.arxiv_2608_14687.offStarCenterLowerRounds_diff_offUpperRounds_le`:
  Remark 1 obstruction showing no offline star strategy centered at any vertex (even a maximally
  presented vertex) succeeds in `⌊n * (log n - log (log n) - log 4)⌋₊` rounds w.h.p., capping
  any center-choice improvement over `offUpperRounds` by `(1 + log 4) * n + 1 = O(n)`.
* `Papers.arxiv_2608_14687.offLowerRounds`, `Papers.arxiv_2608_14687.offLowerRounds_def`,
  `Papers.arxiv_2608_14687.offLower_not_isTriangleSaturated_whp`,
  `Papers.arxiv_2608_14687.off_lower_lt_nat`, `Papers.arxiv_2608_14687.off_lower`,
  `Papers.arxiv_2608_14687.off_lower_asymptotic_eq`,
  `Papers.arxiv_2608_14687.off_lower_one_add_littleO`:
  floor round schedule `⌊n * (log n - 2 * log (log n) - log 7)⌋₊`, high-probability universal
  non-saturation across all offline strategies, and lower bounds on $w_{\mathrm{off}}(n, K_3)$.
* `Papers.arxiv_2608_14687.off_sandwich_nat`, `Papers.arxiv_2608_14687.off_sandwich`,
  `Papers.arxiv_2608_14687.tendsto_wOff_triangle_div_mul_log`:
  joint upper and lower sandwich bounds and `wOff n K_3 / (n * log n) → 1`.

## Source correspondence

Corresponds to `arXiv:2608.14687` (`main.tex`):

* Subsection 1.1 (lines 184–203) and Section 2 (line 256): floor convention on round schedules and
  main offline upper and lower bound theorems.
* Section 3 (lines 316–368): offline star strategy and binomial-vs-coupon-collector proof of
   (lines 321–329), Remark 1 maximally presented center limitation
  (lines 330–332), and closed cross-pair counting proof of  (lines 337–367).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_14687

open Asymptotics Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### Shared Asymptotic and High-Probability Intersection Helpers -/

section Helpers

/-- Combining two high-probability events on finite trajectory spaces: if `E₁ n` and `E₂ n` each
hold with probability tending to `1` under `semiRandomMeasure n (T n)` and `E₁ n ∩ E₂ n ⊆ E n`
eventually, then `E n` holds with probability tending to `1`. -/
private theorem tendsto_prob_one_of_inter (T : ℕ → ℕ)
    {E₁ E₂ E : ∀ n, Set (Fin (T n) → Fin n)}
    (h₁ : Filter.Tendsto (fun n ↦ (semiRandomMeasure n (T n)).real (E₁ n))
      Filter.atTop (nhds 1))
    (h₂ : Filter.Tendsto (fun n ↦ (semiRandomMeasure n (T n)).real (E₂ n))
      Filter.atTop (nhds 1))
    (hsub : ∀ᶠ n in Filter.atTop, E₁ n ∩ E₂ n ⊆ E n) :
    Filter.Tendsto (fun n ↦ (semiRandomMeasure n (T n)).real (E n))
      Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (T n)).real (E₁ n) +
        (semiRandomMeasure n (T n)).real (E₂ n) - 1)
      Filter.atTop (nhds 1) := by
    have h := (h₁.add h₂).sub (tendsto_const_nhds (x := (1 : ℝ)))
    norm_num at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hsub] with n hn hsub_n
    let _ : NeZero n := ⟨by omega⟩
    have hcompl_inter : (E₁ n ∩ E₂ n)ᶜ = (E₁ n)ᶜ ∪ (E₂ n)ᶜ := Set.compl_inter (E₁ n) (E₂ n)
    have hunion : (semiRandomMeasure n (T n)).real ((E₁ n)ᶜ ∪ (E₂ n)ᶜ) ≤
        (semiRandomMeasure n (T n)).real (E₁ n)ᶜ +
          (semiRandomMeasure n (T n)).real (E₂ n)ᶜ :=
      measureReal_union_le _ _
    rw [← hcompl_inter, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
      probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
      probReal_compl_eq_one_sub (Set.toFinite _).measurableSet] at hunion
    have hmono : (semiRandomMeasure n (T n)).real (E₁ n ∩ E₂ n) ≤
        (semiRandomMeasure n (T n)).real (E n) :=
      measureReal_mono hsub_n
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    let _ : NeZero n := ⟨by omega⟩
    exact (measureReal_mono (Set.subset_univ (E n))).trans_eq probReal_univ

private theorem tendsto_log_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem tendsto_log_log_natCast_atTop :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_natCast_atTop

private theorem tendsto_log_log_div_log_zero :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hbase : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact hbase.comp tendsto_log_natCast_atTop

private theorem isLittleO_one_of_tendsto_zero {r : ℕ → ℝ}
    (hr : Filter.Tendsto r Filter.atTop (nhds 0)) :
    r =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hr.eventually (Metric.closedBall_mem_nhds 0 hc)] with n hn
  simpa [Real.dist_eq] using hn

private theorem log_pos_and_log_log_pos_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    1 < Real.log (n : ℝ) ∧ 0 < Real.log (Real.log (n : ℝ)) ∧
      Real.log (Real.log (n : ℝ)) + 1 ≤ Real.log (n : ℝ) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he3 : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog1 : 1 < Real.log (n : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at h
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
  have hle : Real.log (Real.log (n : ℝ)) + 1 ≤ Real.log (n : ℝ) := by
    have hexp := Real.add_one_le_exp (Real.log (Real.log (n : ℝ)))
    rwa [Real.exp_log (by linarith : 0 < Real.log (n : ℝ))] at hexp
  exact ⟨hlog1, hloglog_pos, hle⟩

end Helpers

/-! ### Offline Upper Bound: Star Strategy and Asymptotic Analysis -/

section OfflineUpper

/-- Round schedule `⌊n * (log n - log (log n) + 1)⌋₊` for the offline triangle-saturation upper
bound, taking the floor in accordance with the standing round-count convention. -/
noncomputable def offUpperRounds (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) + 1)⌋₊

/-- Definitional unfolding of `offUpperRounds`. -/
theorem offUpperRounds_def (n : ℕ) :
    offUpperRounds n = ⌊(n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) + 1)⌋₊ := by
  rfl

/-- Explicit offline star strategy on `Fin n` over `m` rounds: when `0 < n`, centers a star at
vertex `0 = ⟨0, hn⟩`, connecting every presented vertex `u t ≠ 0` to `0` and pairing the `k`-th
presentation of `0` with the `k`-th element of `(unpresentedSet u).sort (· ≤ ·)`, adding a
self-loop once all unpresented vertices have been covered. -/
def offStarStrategy (n m : ℕ) : OfflineStrategy n m :=
  fun u t ↦
    if hn : 0 < n then
      if u t = ⟨0, hn⟩ then
        if hk : presentationCountPrefix u t.val ⟨0, hn⟩ < #(unpresentedSet u) then
          ((unpresentedSet u).sort (· ≤ ·))[presentationCountPrefix u t.val ⟨0, hn⟩]'(by
            rwa [Finset.length_sort])
        else
          ⟨0, hn⟩
      else
        ⟨0, hn⟩
    else
      u t

/-- Definitional unfolding of `offStarStrategy`. -/
theorem offStarStrategy_def (n m : ℕ) :
    offStarStrategy n m =
      fun u t ↦
        if hn : 0 < n then
          if u t = ⟨0, hn⟩ then
            if hk : presentationCountPrefix u t.val ⟨0, hn⟩ < #(unpresentedSet u) then
              ((unpresentedSet u).sort (· ≤ ·))[presentationCountPrefix u t.val ⟨0, hn⟩]'(by
                rwa [Finset.length_sort])
            else
              ⟨0, hn⟩
          else
            ⟨0, hn⟩
        else
          u t := by
  rfl

@[simp]
theorem offStarStrategy_apply_of_ne {n m : ℕ} (h : 0 < n) (u : Fin m → Fin n) (t : Fin m)
    (hut : u t ≠ ⟨0, h⟩) :
    offStarStrategy n m u t = ⟨0, h⟩ := by
  simp [offStarStrategy_def, h, hut]

@[simp]
theorem offStarStrategy_apply_of_eq_of_lt {n m : ℕ} (h : 0 < n) (u : Fin m → Fin n) (t : Fin m)
    (hut : u t = ⟨0, h⟩) (hk : presentationCountPrefix u t.val ⟨0, h⟩ < #(unpresentedSet u)) :
    offStarStrategy n m u t =
      ((unpresentedSet u).sort (· ≤ ·))[presentationCountPrefix u t.val ⟨0, h⟩]'(by
        rwa [Finset.length_sort]) := by
  simp [offStarStrategy_def, h, hut, hk]

@[simp]
theorem offStarStrategy_apply_of_eq_of_ge {n m : ℕ} (h : 0 < n) (u : Fin m → Fin n) (t : Fin m)
    (hut : u t = ⟨0, h⟩) (hk : #(unpresentedSet u) ≤ presentationCountPrefix u t.val ⟨0, h⟩) :
    offStarStrategy n m u t = ⟨0, h⟩ := by
  simp [offStarStrategy_def, h, hut, not_lt.mpr hk]

/-- Discrete intermediate-value property for `presentationCountPrefix`: for every index
`k < presentationCount u i`, there is a round `t : Fin m` at which `u t = i` and `i` was presented
exactly `k` times prior to round `t`. -/
private theorem exists_round_presentationCountPrefix_eq {n m : ℕ} (u : Fin m → Fin n)
    (i : Fin n) {k : ℕ} (hk : k < presentationCount u i) :
    ∃ t : Fin m, u t = i ∧ presentationCountPrefix u t.val i = k := by
  suffices ∀ s : ℕ, s ≤ m → k < presentationCountPrefix u s i →
      ∃ t : Fin m, t.val < s ∧ u t = i ∧ presentationCountPrefix u t.val i = k by
    rw [← presentationCountPrefix_self u i] at hk
    obtain ⟨t, _, hut, hpref⟩ := this m le_rfl hk
    exact ⟨t, hut, hpref⟩
  intro s
  induction s with
  | zero =>
    intro _ h0
    rw [presentationCountPrefix_zero] at h0
    omega
  | succ s ih =>
    intro hs hlt
    let t₀ : Fin m := ⟨s, hs⟩
    have hstep := presentationCountPrefix_succ u t₀ i
    change presentationCountPrefix u (s + 1) i =
      presentationCountPrefix u s i + if u t₀ = i then 1 else 0 at hstep
    by_cases hks : k < presentationCountPrefix u s i
    · obtain ⟨t, hts, hut, hpref⟩ := ih (Nat.le_of_succ_le hs) hks
      exact ⟨t, Nat.lt_succ_of_lt hts, hut, hpref⟩
    · split_ifs at hstep with hut₀
      · have heq : presentationCountPrefix u s i = k := by omega
        exact ⟨t₀, Nat.lt_succ_self s, hut₀, heq⟩
      · omega

/-- Every edge added by `offStarStrategy` when `0 < n` is incident to the center `⟨0, h⟩`, so the
process graph is always a subgraph of `SimpleGraph.starGraph ⟨0, h⟩`. -/
theorem processGraph_offStarStrategy_le_starGraph {n m : ℕ} (h : 0 < n) (u : Fin m → Fin n) :
    processGraph (offStarStrategy n m) u ≤ SimpleGraph.starGraph ⟨0, h⟩ := by
  intro x y hadj
  obtain ⟨hne, t, hor⟩ := processGraph_adj_iff.mp hadj
  rw [SimpleGraph.starGraph_adj]
  refine ⟨hne, ?_⟩
  by_cases hut : u t = ⟨0, h⟩
  · rcases hor with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact .inl hut
    · exact .inr hut
  · have hchoice : offStarStrategy n m u t = ⟨0, h⟩ := offStarStrategy_apply_of_ne h u t hut
    rcases hor with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact .inr hchoice
    · exact .inl hchoice

/-- Deterministic correctness of `offStarStrategy`: if `0 < n` and vertex `⟨0, h⟩` is presented at
least `#(unpresentedSet u)` times in `u`, then `offStarStrategy n m` constructs the exact star graph
`SimpleGraph.starGraph ⟨0, h⟩`. -/
theorem processGraph_offStarStrategy_eq_starGraph {n m : ℕ} (h : 0 < n) (u : Fin m → Fin n)
    (hcov : #(unpresentedSet u) ≤ presentationCount u ⟨0, h⟩) :
    processGraph (offStarStrategy n m) u = SimpleGraph.starGraph ⟨0, h⟩ := by
  apply le_antisymm (processGraph_offStarStrategy_le_starGraph h u)
  have hadj_center : ∀ x : Fin n, x ≠ ⟨0, h⟩ →
      (processGraph (offStarStrategy n m) u).Adj ⟨0, h⟩ x := by
    intro x hx
    by_cases hmem : x ∈ unpresentedSet u
    · have hsort : x ∈ (unpresentedSet u).sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hmem
      obtain ⟨k, hk_len, hget⟩ := List.mem_iff_getElem.mp hsort
      have hk_card : k < #(unpresentedSet u) := by rwa [Finset.length_sort] at hk_len
      obtain ⟨t, hut, hpref⟩ :=
        exists_round_presentationCountPrefix_eq u ⟨0, h⟩ (hk_card.trans_le hcov)
      refine processGraph_adj_iff.mpr ⟨hx.symm, t, .inl ⟨hut.symm, ?_⟩⟩
      rw [offStarStrategy_apply_of_eq_of_lt h u t hut (hpref.symm ▸ hk_card)]
      simpa [hpref] using hget.symm
    · rw [mem_unpresentedSet_iff] at hmem
      push Not at hmem
      obtain ⟨t, rfl⟩ := hmem
      exact processGraph_adj_iff.mpr
        ⟨hx.symm, t, .inr ⟨(offStarStrategy_apply_of_ne h u t hx).symm, rfl⟩⟩
  intro x y hstar
  rw [SimpleGraph.starGraph_adj] at hstar
  rcases hstar with ⟨hne, rfl | rfl⟩
  · exact hadj_center y hne.symm
  · exact (hadj_center x hne).symm

/-- Whenever `0 < n` and `#(unpresentedSet u) ≤ presentationCount u ⟨0, h⟩`, `offStarStrategy`
produces a triangle-saturated graph. -/
theorem isTriangleSaturated_processGraph_offStarStrategy {n m : ℕ} (h : 0 < n)
    (u : Fin m → Fin n) (hcov : #(unpresentedSet u) ≤ presentationCount u ⟨0, h⟩) :
    IsTriangleSaturated (processGraph (offStarStrategy n m) u) := by
  rw [processGraph_offStarStrategy_eq_starGraph h u hcov]
  exact isTriangleSaturated_starGraph (⟨0, h⟩ : Fin n)

private theorem offUpperRounds_bounds_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) + 1) - 1 <
        (offUpperRounds n : ℝ) ∧
      (offUpperRounds n : ℝ) ≤
        (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) + 1) := by
  obtain ⟨_, _, hle⟩ := log_pos_and_log_log_pos_of_ge_three hn
  set x : ℝ := (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) + 1)
  have hnn : 0 ≤ x := mul_nonneg (Nat.cast_nonneg n) (by linarith)
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  rw [offUpperRounds_def]
  exact ⟨by linarith, Nat.floor_le hnn⟩

private theorem offUpperRounds_sub_threshold :
    Filter.Tendsto (fun n ↦ (offUpperRounds n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
      Filter.atTop Filter.atBot := by
  have hbot : Filter.Tendsto (fun n : ℕ ↦ 1 - Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atBot := by
    have hneg := Filter.tendsto_neg_atTop_atBot.comp tendsto_log_log_natCast_atTop
    simpa [sub_eq_add_neg, add_comm] using Filter.Tendsto.atBot_add hneg tendsto_const_nhds
  refine Filter.tendsto_atBot_mono' Filter.atTop ?_ hbot
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hup := (offUpperRounds_bounds_of_ge_three hn).2
  have hdiv : (offUpperRounds n : ℝ) / (n : ℝ) ≤
      Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) + 1 :=
    (div_le_iff₀ hnpos).mpr (by linarith)
  linarith

private theorem offUpperRounds_div_tendsto_atTop :
    Filter.Tendsto (fun n ↦ (offUpperRounds n : ℝ) / (n : ℝ))
      Filter.atTop Filter.atTop := by
  have hhalf : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * Real.log (n : ℝ))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_log_natCast_atTop
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hhalf
  filter_upwards [eventually_ge_atTop 3,
      tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with n hn hrat
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) :=
    le_of_lt ((div_lt_iff₀ hlogpos).mp hrat)
  have hlo := (offUpperRounds_bounds_of_ge_three hn).1
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  rw [le_div_iff₀ hnpos]
  nlinarith

/-- With probability tending to `1` as `n → ∞`, the explicit offline star strategy `offStarStrategy`
constructs a triangle-saturated graph on `Fin n` in `offUpperRounds n` rounds. -/
theorem offStarStrategy_isTriangleSaturated_whp :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (offUpperRounds n)).real
        {u | IsTriangleSaturated (processGraph (offStarStrategy n (offUpperRounds n)) u)})
      Filter.atTop (nhds 1) := by
  set M : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.exp (-(offUpperRounds n : ℝ) / (n : ℝ))
  set μ : ℕ → ℝ := fun n ↦ (offUpperRounds n : ℝ) / (n : ℝ)
  have h₁ := coupon_collector_unpresented_whp offUpperRounds offUpperRounds_sub_threshold
    (1 / 4) (by norm_num)
  have h₂ := presentationCount_concentration_whp offUpperRounds offUpperRounds_div_tendsto_atTop
    (1 / 8) (by norm_num)
  refine tendsto_prob_one_of_inter offUpperRounds h₁ h₂ ?_
  filter_upwards [eventually_ge_atTop 3,
      tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9))]
    with n hn hrat u ⟨hu₁, hu₂⟩
  have hpos : 0 < n := by omega
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  simp only [Set.mem_ofPred_eq] at hu₁ hu₂ ⊢
  have hlo_T := (offUpperRounds_bounds_of_ge_three hn).1
  have hμ_ge : Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) + 2 / 3 ≤ μ n := by
    dsimp only [μ]
    rw [le_div_iff₀ hnpos]
    nlinarith
  have hexp_bound : Real.exp (-(2 / 3 : ℝ)) ≤ 3 / 5 := by
    rw [Real.exp_neg]
    have hge : (5 / 3 : ℝ) ≤ Real.exp (2 / 3) := by linarith [Real.add_one_le_exp (2 / 3 : ℝ)]
    exact (inv_anti₀ (by norm_num) hge).trans_eq (by norm_num)
  have hM_le : M n ≤ (3 / 5 : ℝ) * Real.log (n : ℝ) := by
    have hexp_le : Real.exp (-μ n) ≤
        Real.exp (-Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 2 / 3) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      M n = (n : ℝ) * Real.exp (-μ n) := by dsimp [M, μ]; ring_nf
      _ ≤ (n : ℝ) * Real.exp (-Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) - 2 / 3) :=
        mul_le_mul_of_nonneg_left hexp_le hnpos.le
      _ = (n : ℝ) * ((Real.exp (Real.log (n : ℝ)))⁻¹ *
            Real.exp (Real.log (Real.log (n : ℝ))) * Real.exp (-(2 / 3 : ℝ))) := by
        rw [← Real.exp_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, mul_assoc]
      _ = Real.log (n : ℝ) * Real.exp (-(2 / 3 : ℝ)) := by
        rw [Real.exp_log hnpos, Real.exp_log hlogpos]
        field_simp [hnpos.ne']
      _ ≤ (3 / 5 : ℝ) * Real.log (n : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hexp_bound hlogpos.le]
  have hunp_le : (unpresentedCount u : ℝ) ≤ (3 / 4 : ℝ) * Real.log (n : ℝ) := by
    have habs : (unpresentedCount u : ℝ) - M n ≤ (1 / 4 : ℝ) * M n := (abs_le.mp hu₁).2
    linarith
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ (1 / 9 : ℝ) * Real.log (n : ℝ) :=
    le_of_lt ((div_lt_iff₀ hlogpos).mp hrat)
  have hμ_low : (8 / 9 : ℝ) * Real.log (n : ℝ) ≤ μ n := by linarith
  have hpres_ge : (7 / 9 : ℝ) * Real.log (n : ℝ) ≤ (presentationCount u ⟨0, hpos⟩ : ℝ) := by
    have habs : -(1 / 8 : ℝ) * μ n ≤ (presentationCount u ⟨0, hpos⟩ : ℝ) - μ n := by
      have h := (abs_le.mp (hu₂ hpos)).1
      linarith
    linarith
  have hcov_real : (#(unpresentedSet u) : ℝ) ≤ (presentationCount u ⟨0, hpos⟩ : ℝ) := by
    rw [← unpresentedCount_def]
    linarith
  exact isTriangleSaturated_processGraph_offStarStrategy hpos u (by exact_mod_cast hcov_real)

/-- Natural-number schedule upper bound on $w_{\mathrm{off}}(n, K_3)$: for all sufficiently large
`n`, `wOff n K_3 ≤ offUpperRounds n`. -/
theorem off_upper_nat :
    ∀ᶠ n : ℕ in Filter.atTop, wOff n (⊤ : SimpleGraph (Fin 3)) ≤ offUpperRounds n :=
  eventually_wOff_triangle_le_of_whp offUpperRounds
    ⟨fun n ↦ offStarStrategy n (offUpperRounds n), offStarStrategy_isTriangleSaturated_whp⟩

/-- Sub-upper round schedule `⌊n * (log n - log (log n) - log 4)⌋₊` for Remark 1 (`main.tex` lines
330–332): even choosing a vertex presented the most often (`argmax_i X_i`, which has `X_i ≤ 3 log n`
w.h.p. by Lemma 2.1(c)) fails to build a star in `offStarCenterLowerRounds n` rounds w.h.p. -/
noncomputable def offStarCenterLowerRounds (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) - Real.log 4)⌋₊

/-- Definitional unfolding of `offStarCenterLowerRounds`. -/
theorem offStarCenterLowerRounds_def (n : ℕ) :
    offStarCenterLowerRounds n =
      ⌊(n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) - Real.log 4)⌋₊ := by
  rfl

private theorem eventually_offStarCenterLowerRounds_bounds :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) - Real.log 4) - 1 <
          (offStarCenterLowerRounds n : ℝ) ∧
        (offStarCenterLowerRounds n : ℝ) ≤
          (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) - Real.log 4) := by
  have hrat := tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [eventually_ge_atTop 3,
      tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (2 * Real.log 4)),
      hrat] with n hn hlog4 hdiv
  obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
  have hll_le : Real.log (Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) :=
    le_of_lt ((div_lt_iff₀ (by linarith)).mp hdiv)
  have harg_nn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) - Real.log 4) :=
    mul_nonneg (Nat.cast_nonneg n) (by linarith)
  have hlt := Nat.lt_floor_add_one
    ((n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) - Real.log 4))
  rw [offStarCenterLowerRounds_def]
  exact ⟨by linarith, Nat.floor_le harg_nn⟩

private theorem offStarCenterLowerRounds_sub_threshold :
    Filter.Tendsto (fun n ↦ (offStarCenterLowerRounds n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
      Filter.atTop Filter.atBot := by
  have hbot : Filter.Tendsto (fun n : ℕ ↦ -Real.log (Real.log (n : ℝ)) - Real.log 4)
      Filter.atTop Filter.atBot := by
    have hneg := Filter.tendsto_neg_atTop_atBot.comp tendsto_log_log_natCast_atTop
    simpa [sub_eq_add_neg] using Filter.Tendsto.atBot_add hneg tendsto_const_nhds
  refine Filter.tendsto_atBot_mono' Filter.atTop ?_ hbot
  filter_upwards [eventually_ge_atTop 3, eventually_offStarCenterLowerRounds_bounds] with n hn hbd
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv : (offStarCenterLowerRounds n : ℝ) / (n : ℝ) ≤
      Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) - Real.log 4 :=
    (div_le_iff₀ hnpos).mpr (by linarith [hbd.2])
  linarith

private theorem offStarCenterLowerRounds_div_mul_log_tendsto_one :
    Filter.Tendsto
      (fun n ↦ (offStarCenterLowerRounds n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hinv_log : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_natCast_atTop
  have hinv_n : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv_nlog : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹ * (Real.log (n : ℝ))⁻¹)
        Filter.atTop (nhds 0) := by simpa only [mul_zero] using hinv_n.mul hinv_log
    exact hmul.congr fun n ↦ (mul_inv (n : ℝ) (Real.log (n : ℝ))).symm
  have hlo : Filter.Tendsto
      (fun n : ℕ ↦ 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) -
        Real.log 4 * (Real.log (n : ℝ))⁻¹ - ((n : ℝ) * Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_log_div_log_zero
    have h2 := h1.sub ((tendsto_const_nhds (x := Real.log 4)).mul hinv_log)
    have h3 := h2.sub hinv_nlog
    simpa only [sub_zero, mul_zero] using h3
  have hhi : Filter.Tendsto
      (fun n : ℕ ↦ 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) -
        Real.log 4 * (Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_log_div_log_zero
    have h2 := h1.sub ((tendsto_const_nhds (x := Real.log 4)).mul hinv_log)
    norm_num at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 3, eventually_offStarCenterLowerRounds_bounds] with n hn hbd
    obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    rw [le_div_iff₀ (mul_pos hnpos hlogpos)]
    have halg : (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) -
        Real.log 4 * (Real.log (n : ℝ))⁻¹ - ((n : ℝ) * Real.log (n : ℝ))⁻¹) *
        ((n : ℝ) * Real.log (n : ℝ)) =
        (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) - Real.log 4) - 1 := by
      field_simp [hnpos.ne', hlogpos.ne']
    linarith [hbd.1]
  · filter_upwards [eventually_ge_atTop 3, eventually_offStarCenterLowerRounds_bounds] with n hn hbd
    obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    rw [div_le_iff₀ (mul_pos hnpos hlogpos)]
    have halg : (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) -
        Real.log 4 * (Real.log (n : ℝ))⁻¹) * ((n : ℝ) * Real.log (n : ℝ)) =
        (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) - Real.log 4) := by
      field_simp [hnpos.ne', hlogpos.ne']
    linarith [hbd.2]

/-- Remark 1 (`main.tex` lines 330–332): replacing vertex `0` by any vertex `r : Fin n` — including
a vertex presented the maximum number of times (`argmax_i X_i`) — still fails to construct a star
`SimpleGraph.starGraph r` (or any graph with all edges to `unpresentedSet u` covered by `r`) in
`offStarCenterLowerRounds n = ⌊n * (log n - log (log n) - log 4)⌋₊` rounds w.h.p. -/
theorem offStarCenterLowerRounds_no_star_whp :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (offStarCenterLowerRounds n)).real
        {u | ∀ (σ : OfflineStrategy n (offStarCenterLowerRounds n)) (r : Fin n),
          processGraph σ u ≠ SimpleGraph.starGraph r})
      Filter.atTop (nhds 1) := by
  set M : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.exp (-(offStarCenterLowerRounds n : ℝ) / (n : ℝ))
  have h₁ := coupon_collector_unpresented_whp offStarCenterLowerRounds
    offStarCenterLowerRounds_sub_threshold (1 / 8) (by norm_num)
  have h₂ := coupon_collector_max_presentation_whp offStarCenterLowerRounds
    offStarCenterLowerRounds_div_mul_log_tendsto_one
  refine tendsto_prob_one_of_inter offStarCenterLowerRounds h₁ h₂ ?_
  filter_upwards [eventually_ge_atTop 3,
      tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (3 : ℝ)),
      eventually_offStarCenterLowerRounds_bounds] with n hn hlog3 hbd u ⟨hu₁, hu₂⟩ σ r hstar
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  simp only [Set.mem_ofPred_eq] at hu₁ hu₂
  have hM_ge : (4 : ℝ) * Real.log (n : ℝ) ≤ M n := by
    have hdiv_le : (offStarCenterLowerRounds n : ℝ) / (n : ℝ) ≤
        Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) - Real.log 4 :=
      (div_le_iff₀ hnpos).mpr (by linarith [hbd.2])
    have hexp_ge : 4 * (Real.log (n : ℝ) / (n : ℝ)) ≤
        Real.exp (-(offStarCenterLowerRounds n : ℝ) / (n : ℝ)) := by
      calc 4 * (Real.log (n : ℝ) / (n : ℝ))
          = Real.exp (Real.log 4 + Real.log (Real.log (n : ℝ)) - Real.log (n : ℝ)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_add,
              Real.exp_log (by norm_num : (0 : ℝ) < 4),
              Real.exp_log hlogpos, Real.exp_neg, Real.exp_log hnpos]
            ring
        _ ≤ Real.exp (-(offStarCenterLowerRounds n : ℝ) / (n : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            linarith [show -(offStarCenterLowerRounds n : ℝ) / (n : ℝ) =
              -((offStarCenterLowerRounds n : ℝ) / (n : ℝ)) from neg_div _ _]
    calc (4 : ℝ) * Real.log (n : ℝ)
        = (n : ℝ) * (4 * (Real.log (n : ℝ) / (n : ℝ))) := by field_simp [hnpos.ne']
      _ ≤ (n : ℝ) * Real.exp (-(offStarCenterLowerRounds n : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_ge hnpos.le
  have hZ_gt : 3 * Real.log (n : ℝ) + 1 < (unpresentedCount u : ℝ) := by
    have hlo : (7 / 8 : ℝ) * M n ≤ (unpresentedCount u : ℝ) := by
      have habs : -((1 / 8 : ℝ) * M n) ≤ (unpresentedCount u : ℝ) - M n := (abs_le.mp hu₁).1
      linarith
    linarith
  have hS_card : #(unpresentedSet u) ≤ presentationCount u r + 1 := by
    have hsub :
        unpresentedSet u \ {r} ⊆ (processGraph σ u).neighborFinset r ∩ unpresentedSet u := by
      intro x hx
      obtain ⟨hxI, hxr⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ r x).mpr ?_, hxI⟩
      rw [hstar, SimpleGraph.starGraph_adj]
      exact ⟨Ne.symm (Finset.mem_singleton.not.mp hxr), .inl rfl⟩
    have h1 := (Finset.card_le_card hsub).trans
      (card_neighborFinset_inter_le_presentationCount σ u Subset.rfl r)
    have h2 : #(unpresentedSet u) - 1 ≤ #(unpresentedSet u \ {r}) := by
      have := Finset.card_sdiff_add_card_inter (unpresentedSet u) ({r} : Finset (Fin n))
      have hle1 : #(unpresentedSet u ∩ {r}) ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_singleton r)
      omega
    omega
  have hXr := hu₂ r
  have hcontra : (unpresentedCount u : ℝ) ≤ 3 * Real.log (n : ℝ) + 1 := by
    rw [unpresentedCount_def]
    have hnat : (#(unpresentedSet u) : ℝ) ≤ (presentationCount u r : ℝ) + 1 := by
      exact_mod_cast hS_card
    linarith
  linarith

/-- Remark 1 additive `O(n)` bound: choosing a maximally presented vertex instead of vertex `0`
cannot beat `offUpperRounds n` by more than `(1 + log 4) * n + 1 = O(n)` rounds, since
`offUpperRounds n - offStarCenterLowerRounds n ≤ (1 + log 4) * n + 1`. -/
theorem offStarCenterLowerRounds_diff_offUpperRounds_le (n : ℕ) (hn : 3 ≤ n) :
    (offUpperRounds n : ℝ) - (offStarCenterLowerRounds n : ℝ) ≤ (1 + Real.log 4) * (n : ℝ) + 1 := by
  obtain ⟨_, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
  have hupper := (offUpperRounds_bounds_of_ge_three hn).2
  have hlt : (n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) - Real.log 4) - 1 <
      (offStarCenterLowerRounds n : ℝ) := by
    rw [offStarCenterLowerRounds_def]
    linarith [Nat.lt_floor_add_one
      ((n : ℝ) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ)) - Real.log 4))]
  linarith

/-- Offline upper bound on $w_{\mathrm{off}}(n, K_3)$: for all sufficiently large `n`,
`wOff n K_3 ≤ n * log n - n * log (log n) + n`. -/
theorem off_upper :
    ∀ᶠ n : ℕ in Filter.atTop,
      (wOff n (⊤ : SimpleGraph (Fin 3)) : ℝ) ≤
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) + (n : ℝ) := by
  filter_upwards [eventually_ge_atTop 3, off_upper_nat] with n hn hle
  have hcast : (wOff n (⊤ : SimpleGraph (Fin 3)) : ℝ) ≤ (offUpperRounds n : ℝ) := by
    exact_mod_cast hle
  have hfl := (offUpperRounds_bounds_of_ge_three hn).2
  linarith

/-- Asymptotic expansion identity for the offline upper bound: the linear remainder `+ n` is
`o(n * log (log n))` as `n → ∞`. -/
theorem off_upper_asymptotic_eq :
    (fun n : ℕ ↦
      ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) + (n : ℝ)) -
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)))) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop 3,
      tendsto_log_log_natCast_atTop.eventually (eventually_ge_atTop c⁻¹)] with n hn hll
  obtain ⟨_, hll_pos, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
  have hnpos : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsub : ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) + (n : ℝ)) -
      ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ))) = (n : ℝ) := by ring
  rw [hsub, Real.norm_of_nonneg hnpos, Real.norm_of_nonneg (mul_nonneg hnpos hll_pos.le)]
  have h1 : 1 ≤ c * Real.log (Real.log (n : ℝ)) := (inv_le_iff_one_le_mul₀' hc).mp hll
  nlinarith

/-- `(1 + o(1))` asymptotic form of the offline upper bound: there exists `r = o(1)` such that
eventually `wOff n K_3 ≤ n * log n - (1 + r n) * n * log (log n)`. -/
theorem off_upper_one_add_littleO :
    ∃ r : ℕ → ℝ,
      r =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          (wOff n (⊤ : SimpleGraph (Fin 3)) : ℝ) ≤
            (n : ℝ) * Real.log (n : ℝ) -
              (1 + r n) * (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
  refine ⟨fun n ↦ -(Real.log (Real.log (n : ℝ)))⁻¹, ?_, ?_⟩
  · refine isLittleO_one_of_tendsto_zero ?_
    simpa using (tendsto_inv_atTop_zero.comp tendsto_log_log_natCast_atTop).neg
  · filter_upwards [eventually_ge_atTop 3, off_upper] with n hn hup
    obtain ⟨_, hll_pos, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
    have heq : (n : ℝ) * Real.log (n : ℝ) -
        (1 + -(Real.log (Real.log (n : ℝ)))⁻¹) * (n : ℝ) * Real.log (Real.log (n : ℝ)) =
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) + (n : ℝ) := by
      field_simp [hll_pos.ne']
      ring
    rwa [heq]

end OfflineUpper

/-! ### Offline Lower Bound: Universal Non-Saturation and Cross-Pair Counting -/

section OfflineLower

/-- Round schedule `⌊n * (log n - 2 * log (log n) - log 7)⌋₊` for the offline triangle-saturation
lower bound, taking the floor in accordance with the standing round-count convention. -/
noncomputable def offLowerRounds (n : ℕ) : ℕ :=
  ⌊(n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7)⌋₊

/-- Definitional unfolding of `offLowerRounds`. -/
theorem offLowerRounds_def (n : ℕ) :
    offLowerRounds n =
      ⌊(n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7)⌋₊ := by
  rfl

private theorem eventually_offLowerRounds_arg_pos :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
        Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7 := by
  filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (4 * Real.log 7)),
      tendsto_log_log_div_log_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
      eventually_ge_atTop 3] with n hlog7 hrat hn
  obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hll : Real.log (Real.log (n : ℝ)) ≤ (1 / 8 : ℝ) * Real.log (n : ℝ) :=
    le_of_lt ((div_lt_iff₀ hlogpos).mp hrat)
  linarith

private theorem offLowerRounds_sub_threshold :
    Filter.Tendsto (fun n ↦ (offLowerRounds n : ℝ) / (n : ℝ) - Real.log (n : ℝ))
      Filter.atTop Filter.atBot := by
  have hbot : Filter.Tendsto
      (fun n : ℕ ↦ -2 * Real.log (Real.log (n : ℝ)) - Real.log 7)
      Filter.atTop Filter.atBot := by
    have hmul : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) * Real.log (Real.log (n : ℝ)))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) tendsto_log_log_natCast_atTop
    have hneg : Filter.Tendsto (fun n : ℕ ↦ -((2 : ℝ) * Real.log (Real.log (n : ℝ))))
        Filter.atTop Filter.atBot := Filter.tendsto_neg_atTop_atBot.comp hmul
    simpa [sub_eq_add_neg, neg_mul] using Filter.Tendsto.atBot_add hneg tendsto_const_nhds
  refine Filter.tendsto_atBot_mono' Filter.atTop ?_ hbot
  filter_upwards [eventually_ge_atTop 3, eventually_offLowerRounds_arg_pos] with n hn harg
  obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7) :=
    mul_nonneg hnpos.le (by linarith)
  have hfl : (offLowerRounds n : ℝ) ≤
      (n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7) := by
    rw [offLowerRounds_def]; exact Nat.floor_le hnn
  have hdiv : (offLowerRounds n : ℝ) / (n : ℝ) ≤
      Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7 :=
    (div_le_iff₀ hnpos).mpr (by linarith)
  linarith

private theorem offLowerRounds_div_mul_log_tendsto_one :
    Filter.Tendsto (fun n ↦ (offLowerRounds n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hinv_log : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_natCast_atTop
  have hinv_nlog : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop tendsto_log_natCast_atTop)
  have hlow : Filter.Tendsto
      (fun n : ℕ ↦ 1 - 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) -
        Real.log 7 * (Real.log (n : ℝ))⁻¹ - ((n : ℝ) * Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_log_div_log_zero)
    have h2 := h1.sub ((tendsto_const_nhds (x := Real.log 7)).mul hinv_log)
    simpa using h2.sub hinv_nlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hprod_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hnpos hlogpos
    have hlt := Nat.lt_floor_add_one
      ((n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7))
    rw [← offLowerRounds_def] at hlt
    rw [le_div_iff₀ hprod_pos]
    have halg : (1 - 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) -
        Real.log 7 * (Real.log (n : ℝ))⁻¹ - ((n : ℝ) * Real.log (n : ℝ))⁻¹) *
        ((n : ℝ) * Real.log (n : ℝ)) =
        (n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7) - 1 := by
      field_simp [hnpos.ne', hlogpos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 3, eventually_offLowerRounds_arg_pos] with n hn harg
    obtain ⟨hlog1, hll_pos, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hlog7_pos : 0 < Real.log 7 := Real.log_pos (by norm_num)
    have hnn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7) :=
      mul_nonneg hnpos.le (by linarith)
    have hfl : (offLowerRounds n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
      rw [offLowerRounds_def]
      exact (Nat.floor_le hnn).trans (by nlinarith)
    exact (div_le_one (mul_pos hnpos hlogpos)).mpr hfl

/-- Asymptotic unpresented-vertex scale at `offLowerRounds`:
`n * exp (-offLowerRounds n / n) / (7 * (log n)²) → 1` as `n → ∞`. -/
theorem offLowerRounds_unpresented_scale_tendsto :
    Filter.Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * Real.exp (-(offLowerRounds n : ℝ) / (n : ℝ)) /
          (7 * Real.log (n : ℝ) ^ 2))
      Filter.atTop (nhds 1) := by
  have hup_lim : Filter.Tendsto (fun n : ℕ ↦ Real.exp (1 / (n : ℝ)))
      Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, one_div] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hinv
  have hexp_x : ∀ {n : ℕ}, 3 ≤ n →
      (n : ℝ) * Real.exp
          (-((n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7)) /
            (n : ℝ)) =
        7 * Real.log (n : ℝ) ^ 2 := by
    intro n hn
    obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hdiv :
        -((n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7)) /
            (n : ℝ) =
          -Real.log (n : ℝ) + (2 : ℕ) * Real.log (Real.log (n : ℝ)) + Real.log 7 := by
      field_simp [hnpos.ne']; ring
    rw [hdiv, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hnpos,
      Real.exp_nat_mul, Real.exp_log hlogpos, Real.exp_log (by norm_num : (0 : ℝ) < 7)]
    field_simp [hnpos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 3, eventually_offLowerRounds_arg_pos] with n hn harg
    obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < 7 * Real.log (n : ℝ) ^ 2 := by positivity
    set x : ℝ := (n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7)
    have hfl : (offLowerRounds n : ℝ) ≤ x := by
      rw [offLowerRounds_def]; exact Nat.floor_le (mul_nonneg hnpos.le (by linarith))
    have hmono : Real.exp (-x / (n : ℝ)) ≤ Real.exp (-(offLowerRounds n : ℝ) / (n : ℝ)) :=
      Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hnpos).mpr (by linarith))
    rw [one_le_div hden_pos, ← hexp_x hn]
    exact mul_le_mul_of_nonneg_left hmono hnpos.le
  · filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hden_pos : 0 < 7 * Real.log (n : ℝ) ^ 2 := by positivity
    set x : ℝ := (n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7)
    have hlt : x - 1 < (offLowerRounds n : ℝ) := by
      rw [offLowerRounds_def]; linarith [Nat.lt_floor_add_one x]
    have hexp_le : Real.exp (-(offLowerRounds n : ℝ) / (n : ℝ)) ≤
        Real.exp (-x / (n : ℝ)) * Real.exp (1 / (n : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsum : -x / (n : ℝ) + 1 / (n : ℝ) = (-x + 1) / (n : ℝ) := by ring
      rw [hsum, div_le_div_iff_of_pos_right hnpos]
      linarith
    rw [div_le_iff₀ hden_pos]
    calc
      (n : ℝ) * Real.exp (-(offLowerRounds n : ℝ) / (n : ℝ))
          ≤ (n : ℝ) * (Real.exp (-x / (n : ℝ)) * Real.exp (1 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_le hnpos.le
      _ = ((n : ℝ) * Real.exp (-x / (n : ℝ))) * Real.exp (1 / (n : ℝ)) := (mul_assoc _ _ _).symm
      _ = Real.exp (1 / (n : ℝ)) * (7 * Real.log (n : ℝ) ^ 2) := by rw [hexp_x hn, mul_comm]

/-- With probability tending to `1` as `n → ∞`, *no* offline strategy constructs a
triangle-saturated graph on `Fin n` in `offLowerRounds n` rounds. -/
theorem offLower_not_isTriangleSaturated_whp :
    Filter.Tendsto
      (fun n ↦ (semiRandomMeasure n (offLowerRounds n)).real
        {u | ∀ σ : OfflineStrategy n (offLowerRounds n),
          ¬ IsTriangleSaturated (processGraph σ u)})
      Filter.atTop (nhds 1) := by
  set M : ℕ → ℝ := fun n ↦ (n : ℝ) * Real.exp (-(offLowerRounds n : ℝ) / (n : ℝ))
  have h₁ := coupon_collector_unpresented_whp offLowerRounds offLowerRounds_sub_threshold
    (1 / 28) (by norm_num)
  have h₂ := coupon_collector_max_presentation_whp offLowerRounds
    offLowerRounds_div_mul_log_tendsto_one
  have hlog_sq_div_n : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 2 / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hbase : Filter.Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) Filter.atTop (nhds 0) := by
      simpa only [one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    exact hbase.comp tendsto_natCast_atTop_atTop
  refine tendsto_prob_one_of_inter offLowerRounds h₁ h₂ ?_
  filter_upwards [eventually_ge_atTop 3, eventually_offLowerRounds_arg_pos,
      tendsto_log_natCast_atTop.eventually (eventually_ge_atTop 4),
      offLowerRounds_unpresented_scale_tendsto.eventually
        (Icc_mem_nhds (by norm_num : (27 / 28 : ℝ) < 1) (by norm_num : (1 : ℝ) < 29 / 28)),
      hlog_sq_div_n.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 900))]
    with n hn harg hlog4 hM_rat hsq u ⟨hu₁, hu₂⟩ σ
  simp only [Set.mem_ofPred_eq, unpresentedCount_def] at hu₁ hu₂
  obtain ⟨_, hll_pos, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hden_pos : 0 < 7 * Real.log (n : ℝ) ^ 2 := by positivity
  set I : Finset (Fin n) := unpresentedSet u
  set G : SimpleGraph (Fin n) := processGraph σ u
  have hM_lo : (27 / 28 : ℝ) * (7 * Real.log (n : ℝ) ^ 2) ≤ M n :=
    (le_div_iff₀ hden_pos).mp hM_rat.1
  have hM_hi : M n ≤ (29 / 28 : ℝ) * (7 * Real.log (n : ℝ) ^ 2) :=
    (div_le_iff₀ hden_pos).mp hM_rat.2
  have hu₁_lo : -(1 / 28 * M n) ≤ (#I : ℝ) - M n := (abs_le.mp hu₁).1
  have hu₁_hi : (#I : ℝ) - M n ≤ 1 / 28 * M n := (abs_le.mp hu₁).2
  have hI_lo : (13 / 2 : ℝ) * Real.log (n : ℝ) ^ 2 ≤ (#I : ℝ) := by linarith
  have hI_hi : (#I : ℝ) ≤ 9 * Real.log (n : ℝ) ^ 2 := by linarith
  have hsq_le : Real.log (n : ℝ) ^ 2 ≤ (1 / 900 : ℝ) * (n : ℝ) :=
    le_of_lt ((div_lt_iff₀ hnpos).mp hsq)
  have hI_le_n : #I ≤ n := (card_le_univ I).trans_eq (by simp)
  have hIc_ge : (99 / 100 : ℝ) * (n : ℝ) ≤ (#(Iᶜ) : ℝ) := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub hI_le_n]
    linarith
  have hprod_ge :
      (1287 / 200 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ^ 2 ≤ (#I : ℝ) * (#(Iᶜ) : ℝ) := by
    have h := mul_le_mul hI_lo hIc_ge (by positivity) (Nat.cast_nonneg _)
    linarith
  have hT_le : (offLowerRounds n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hlog7_pos : 0 < Real.log 7 := Real.log_pos (by norm_num)
    have hnn : 0 ≤ (n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7) :=
      mul_nonneg hnpos.le (by linarith)
    rw [offLowerRounds_def]
    exact (Nat.floor_le hnn).trans (by nlinarith)
  have hedge_le : (#(edgeCrossPairs G I) : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hnat : #(edgeCrossPairs G I) ≤ offLowerRounds n :=
      (card_edgeCrossPairs_le_card_edgeFinset G I).trans (card_edgeFinset_processGraph_le σ u)
    exact (by exact_mod_cast hnat : (#(edgeCrossPairs G I) : ℝ) ≤ _).trans hT_le
  have hclosed_le : (#(closedCrossPairs G I) : ℝ) ≤ 6 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
    have hreal := card_closedCrossPairs_processGraph_le_real σ u (S := I) Subset.rfl
      (by positivity : 0 ≤ 3 * Real.log (n : ℝ)) (fun w _ ↦ hu₂ w)
    calc
      (#(closedCrossPairs G I) : ℝ) ≤ (3 * Real.log (n : ℝ)) * (2 * (offLowerRounds n : ℝ)) := hreal
      _ ≤ (3 * Real.log (n : ℝ)) * (2 * ((n : ℝ) * Real.log (n : ℝ))) := by
        gcongr
      _ = 6 * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by ring
  have hlin_le_sq :
      (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by
    nlinarith
  have hsum_lt_real :
      (#(edgeCrossPairs G I) : ℝ) + (#(closedCrossPairs G I) : ℝ) < (#I : ℝ) * (#(Iᶜ) : ℝ) := by
    have hpos_scale : 0 < (n : ℝ) * Real.log (n : ℝ) ^ 2 := by positivity
    linarith
  have hsum_lt : #(edgeCrossPairs G I) + #(closedCrossPairs G I) < #I * #(Iᶜ) := by
    exact_mod_cast hsum_lt_real
  exact not_isTriangleSaturated_of_edge_add_closed_lt G I hsum_lt

/-- Strict natural-number schedule lower bound on $w_{\mathrm{off}}(n, K_3)$: for all sufficiently
large `n`, `offLowerRounds n < wOff n K_3`. -/
theorem off_lower_lt_nat :
    ∀ᶠ n : ℕ in Filter.atTop, offLowerRounds n < wOff n (⊤ : SimpleGraph (Fin 3)) :=
  eventually_lt_wOff_triangle_of_whp offLowerRounds
    ⟨fun n ↦ {u | ∀ σ : OfflineStrategy n (offLowerRounds n),
        ¬ IsTriangleSaturated (processGraph σ u)},
      offLower_not_isTriangleSaturated_whp,
      Eventually.of_forall fun _ _ hu σ ↦ hu σ⟩

/-- Offline lower bound on $w_{\mathrm{off}}(n, K_3)$: for all sufficiently large `n`,
`n * log n - 2 * n * log (log n) - n * log 7 ≤ wOff n K_3`. Because `offLowerRounds n < wOff n K_3`
holds between natural numbers (`offLowerRounds n + 1 ≤ wOff n K_3`) and `x < ⌊x⌋₊ + 1` holds for
every real `x`, no `- 1` rounding loss occurs. -/
theorem off_lower :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * Real.log (n : ℝ) - 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) -
          (n : ℝ) * Real.log 7 ≤
        (wOff n (⊤ : SimpleGraph (Fin 3)) : ℝ) := by
  filter_upwards [off_lower_lt_nat] with n hlt
  have hsucc : ((offLowerRounds n + 1 : ℕ) : ℝ) ≤ (wOff n (⊤ : SimpleGraph (Fin 3)) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hfloor := Nat.lt_floor_add_one
    ((n : ℝ) * (Real.log (n : ℝ) - 2 * Real.log (Real.log (n : ℝ)) - Real.log 7))
  rw [← offLowerRounds_def] at hfloor
  push_cast at hsucc
  linarith

/-- Asymptotic expansion identity for the offline lower bound: the linear term `- n * log 7` is
`o(n * log (log n))` as `n → ∞`. -/
theorem off_lower_asymptotic_eq :
    (fun n : ℕ ↦
      ((n : ℝ) * Real.log (n : ℝ) - 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) -
          (n : ℝ) * Real.log 7) -
        ((n : ℝ) * Real.log (n : ℝ) - 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlog7_pos : 0 < Real.log 7 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop 3,
      tendsto_log_log_natCast_atTop.eventually (eventually_ge_atTop (Real.log 7 / c))]
    with n hn hll
  obtain ⟨_, hll_pos, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
  have hnpos : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsub : ((n : ℝ) * Real.log (n : ℝ) - 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) -
      (n : ℝ) * Real.log 7) -
      ((n : ℝ) * Real.log (n : ℝ) - 2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) =
      -((n : ℝ) * Real.log 7) := by ring
  rw [hsub, norm_neg, Real.norm_of_nonneg (mul_nonneg hnpos hlog7_pos.le),
    Real.norm_of_nonneg (mul_nonneg hnpos hll_pos.le)]
  have hmul : Real.log 7 ≤ c * Real.log (Real.log (n : ℝ)) := by
    have h := (div_le_iff₀ hc).mp hll
    linarith
  nlinarith

/-- `(2 + o(1))` asymptotic form of the offline lower bound: there exists `r = o(1)` such that
eventually `n * log n - (2 + r n) * n * log (log n) ≤ wOff n K_3`. -/
theorem off_lower_one_add_littleO :
    ∃ r : ℕ → ℝ,
      r =o[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) * Real.log (n : ℝ) -
              (2 + r n) * (n : ℝ) * Real.log (Real.log (n : ℝ)) ≤
            (wOff n (⊤ : SimpleGraph (Fin 3)) : ℝ) := by
  refine ⟨fun n ↦ Real.log 7 / Real.log (Real.log (n : ℝ)), ?_, ?_⟩
  · refine isLittleO_one_of_tendsto_zero ?_
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := Real.log 7)).mul
        (tendsto_inv_atTop_zero.comp tendsto_log_log_natCast_atTop)
  · filter_upwards [eventually_ge_atTop 3, off_lower] with n hn hlo
    obtain ⟨_, hll_pos, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
    have heq : (n : ℝ) * Real.log (n : ℝ) -
        (2 + Real.log 7 / Real.log (Real.log (n : ℝ))) * (n : ℝ) *
          Real.log (Real.log (n : ℝ)) =
        (n : ℝ) * Real.log (n : ℝ) - 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) -
          (n : ℝ) * Real.log 7 := by
      field_simp [hll_pos.ne']
      ring
    rwa [heq]

end OfflineLower

/-! ### Joint Sandwich Corollaries and Leading-Order Asymptotics -/

section Sandwich

/-- Joint integer sandwich for $w_{\mathrm{off}}(n, K_3)$: for all sufficiently large `n`,
`offLowerRounds n < wOff n K_3 ≤ offUpperRounds n`. -/
theorem off_sandwich_nat :
    ∀ᶠ n : ℕ in Filter.atTop,
      offLowerRounds n < wOff n (⊤ : SimpleGraph (Fin 3)) ∧
        wOff n (⊤ : SimpleGraph (Fin 3)) ≤ offUpperRounds n :=
  off_lower_lt_nat.and off_upper_nat

/-- Joint real-valued sandwich for $w_{\mathrm{off}}(n, K_3)$: for all sufficiently large `n`,
`n * log n - 2 * n * log (log n) - n * log 7 ≤ wOff n K_3 ≤ n * log n - n * log (log n) + n`. -/
theorem off_sandwich :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) * Real.log (n : ℝ) - 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) -
          (n : ℝ) * Real.log 7 ≤
        (wOff n (⊤ : SimpleGraph (Fin 3)) : ℝ) ∧
        (wOff n (⊤ : SimpleGraph (Fin 3)) : ℝ) ≤
          (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) + (n : ℝ) :=
  off_lower.and off_upper

/-- Leading-order asymptotic law for the offline triangle-saturation threshold:
`wOff n K_3 / (n * log n) → 1` as `n → ∞`. -/
theorem tendsto_wOff_triangle_div_mul_log :
    Filter.Tendsto
      (fun n : ℕ ↦ (wOff n (⊤ : SimpleGraph (Fin 3)) : ℝ) / ((n : ℝ) * Real.log (n : ℝ)))
      Filter.atTop (nhds 1) := by
  have hinv_log : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_natCast_atTop
  have hlo_lim : Filter.Tendsto
      (fun n : ℕ ↦ 1 - 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) -
        Real.log 7 * (Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_log_div_log_zero)
    have h2 := h1.sub ((tendsto_const_nhds (x := Real.log 7)).mul hinv_log)
    norm_num at h2
    exact h2
  have hhi_lim : Filter.Tendsto
      (fun n : ℕ ↦ 1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) +
        (Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds 1) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_log_log_div_log_zero
    have h2 := h1.add hinv_log
    norm_num at h2
    exact h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 3, off_lower] with n hn hlo
    obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    rw [le_div_iff₀ (mul_pos hnpos hlogpos)]
    have halg : (1 - 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) -
        Real.log 7 * (Real.log (n : ℝ))⁻¹) * ((n : ℝ) * Real.log (n : ℝ)) =
        (n : ℝ) * Real.log (n : ℝ) - 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) -
          (n : ℝ) * Real.log 7 := by
      field_simp [hnpos.ne', hlogpos.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 3, off_upper] with n hn hhi
    obtain ⟨hlog1, _, _⟩ := log_pos_and_log_log_pos_of_ge_three hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    rw [div_le_iff₀ (mul_pos hnpos hlogpos)]
    have halg : (1 - Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ) +
        (Real.log (n : ℝ))⁻¹) * ((n : ℝ) * Real.log (n : ℝ)) =
        (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log (Real.log (n : ℝ)) + (n : ℝ) := by
      field_simp [hnpos.ne', hlogpos.ne']
    linarith

end Sandwich

end Papers.arxiv_2608_14687
