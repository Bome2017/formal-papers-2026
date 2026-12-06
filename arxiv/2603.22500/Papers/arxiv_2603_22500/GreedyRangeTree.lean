module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Chubet, Niyathi Kukkapalli, Anvi
   Kudaraya, Donald R. Sheehy, "Product Range Search Problem", arXiv:2603.22500,
   https://arxiv.org/abs/2603.22500. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_22500.SingleTreeQueryTime

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

/-!
# Greedy Range Trees: Construction, Space, and Multi-Metric Queries (Theorems 3.1 & 3.2)

Section 3 (`main.tex`, lines 303–428, `arXiv:2603.22500`):
recursive `GreedyRangeTree` data structure, bottom-up construction by repeated `mergeNetTrees`
calls (**Theorem 3.1**), cascading multi-metric query algorithm (**Theorem 3.2**), and concrete
intended-domain joint non-vacuity witnesses for all headline theorems.

## Main definitions

- `GreedyRangeTree`: inductive `(m + 1)`-metric greedy range tree (`main.tex:304-327`).
- `GreedyRangeTree.totalNodes`: total binary greedy-tree nodes stored across all levels.
- `buildGreedyRangeTreeFromPrimary`, `buildGreedyRangeTree`: bottom-up construction merging
  auxiliary trees of children (`main.tex:328-348`).
- `RangeQueryResult`, `queryGreedyRangeTree`: cascading multi-metric query algorithm
  (`main.tex:364-417`).

## Main results

- `buildGreedyRangeTree_space_le`: space bound
  $2 \cdot 2^{7\delta} |S| (\log_2 \Delta + 4)^m = 2^{O(\delta)} n \log^{m-1} \Delta$
  (**Theorem 3.1**, `main.tex:164, 191, 346`; note the $2^{O(\delta)}$ factor witnessed by
  `uniform_metric_caterpillar_height`).
- `buildGreedyRangeTree_time_le`: construction time bound
  $256 \cdot 2^{13\delta} |S| (\log_2 \Delta + 4)^m = 2^{O(\delta)} n \log^{m-1} \Delta$ for
  $m + 1 \ge 2$ metrics (**Theorem 3.1**, `main.tex:345`), plus `buildGreedyRangeTree_time_le_one`
  for a single metric.
- `queryGreedyRangeTree_correct`: $(1 + \varepsilon)$-approximate product range correctness with
  pairwise-disjoint output subtrees and zero duplicate point enumerations (`main.tex:364-417`).
- `queryGreedyRangeTree_time_le`: total query work
  $24 (288 (1 + 1/\varepsilon))^{2\delta} (\log_2 \Delta + 4) + k$ (**Theorem 3.2**,
  `main.tex:415-417`).
- `intended_domain_joint_witness`: concrete 4-point 2-metric instance (`d₀ ≠ d₁`, `A = 2`,
  `Δᵢ > 1`, `ε = 1/2`) jointly inhabiting Lemmas 2.2–2.3 and Theorems 3.1–4.2 with non-empty
  strict-subset query outputs.
-/

public section

namespace Papers.arxiv_2603_22500

/-! ### Recursive Greedy Range Tree Structure (`main.tex:304-327`) -/

/-- An `(m + 1)`-metric greedy range tree (`main.tex:304-327`) on a finite point set `S`.
At `m = 0` it stores a compressed net-tree on `d 0`; at `m + 1` it stores a primary net-tree on
`d 0` together with an auxiliary `m`-metric greedy range tree on `u.pts` for every subtree `u`
of `primary.toBallTree`. -/
public inductive GreedyRangeTree (P : Type*) [DecidableEq P] :
    (m : ℕ) → (Fin (m + 1) → MetricSpace P) → Finset P → Type _
  | base (d : Fin 1 → MetricSpace P) {S : Finset P}
      (T : @NetTree P (d 0) S) :
      GreedyRangeTree P 0 d S
  | layer {m : ℕ} (d : Fin (m + 2) → MetricSpace P) {S : Finset P}
      (primary : @NetTree P (d 0) S)
      (aux : ∀ u : BallTree P, u ∈ (@NetTree.toBallTree P (d 0) S primary).subtrees →
        GreedyRangeTree P m (Fin.tail d) u.pts) :
      GreedyRangeTree P (m + 1) d S

/-- Total number of binary greedy-tree nodes stored across all levels of a greedy range tree. -/
public noncomputable def GreedyRangeTree.totalNodes {P : Type*} [DecidableEq P] :
    {m : ℕ} → {d : Fin (m + 1) → MetricSpace P} → {S : Finset P} →
    GreedyRangeTree P m d S → ℕ
  | 0, d, _, .base _ T => (@NetTree.toBallTree P (d 0) _ T).nodeCount
  | _ + 1, d, _, .layer _ primary aux =>
      (@NetTree.toBallTree P (d 0) _ primary).nodeCount +
        ((@NetTree.toBallTree P (d 0) _ primary).subtrees.attach.map
          fun ⟨u, hu⟩ ↦ (aux u hu).totalNodes).sum

/-- Equation lemma for `GreedyRangeTree.totalNodes` at `base`. -/
@[simp] public theorem GreedyRangeTree.totalNodes_base {P : Type*} [DecidableEq P]
    (d : Fin 1 → MetricSpace P) {S : Finset P} (T : @NetTree P (d 0) S) :
    (GreedyRangeTree.base d T).totalNodes = (@NetTree.toBallTree P (d 0) S T).nodeCount := by
  rfl

/-- Equation lemma for `GreedyRangeTree.totalNodes` at `layer`. -/
@[simp] public theorem GreedyRangeTree.totalNodes_layer {P : Type*} [DecidableEq P]
    {m : ℕ} (d : Fin (m + 2) → MetricSpace P) {S : Finset P}
    (primary : @NetTree P (d 0) S)
    (aux : ∀ u : BallTree P, u ∈ (@NetTree.toBallTree P (d 0) S primary).subtrees →
      GreedyRangeTree P m (Fin.tail d) u.pts) :
    (GreedyRangeTree.layer d primary aux).totalNodes =
      (@NetTree.toBallTree P (d 0) S primary).nodeCount +
        ((@NetTree.toBallTree P (d 0) S primary).subtrees.attach.map
          fun ⟨u, hu⟩ ↦ (aux u hu).totalNodes).sum := by
  rfl

/-! ### Bottom-Up Construction via `mergeNetTrees` (`main.tex:328-348`) -/

/-- Bottom-up construction along a `Nodup` binary ball tree `bt` (`main.tex:333-335`): at each
leaf `p`, creates `NetTree.singleton p` in `1` step; at each internal node `u = node _ _ _ l rt`,
merges the children's `d₁`-net-trees via `mergeNetTrees` and accumulates total merge steps. -/
private noncomputable def buildBottomUpNetTrees {P : Type*} [DecidableEq P]
    (d₁ : MetricSpace P) :
    (bt : BallTree P) → bt.ptList.Nodup →
      (∀ u : BallTree P, u ∈ bt.subtrees → @NetTree P d₁ u.pts) × ℕ
  | .leaf p, _ =>
    (fun u hu ↦ by
      rw [BallTree.subtrees_leaf, List.mem_singleton] at hu
      rw [hu, BallTree.pts_leaf]
      exact @NetTree.singleton P d₁ p,
     1)
  | .node p rd s l rt, hnd =>
    let hnd_pair := List.nodup_append.1 (by rwa [BallTree.ptList_node] at hnd)
    let hdisj : Disjoint l.pts rt.pts := BallTree.disjoint_pts_of_nodup hnd
    let rL := buildBottomUpNetTrees d₁ l hnd_pair.1
    let rR := buildBottomUpNetTrees d₁ rt hnd_pair.2.1
    let tL : @NetTree P d₁ l.pts := rL.1 l (BallTree.self_mem_subtrees l)
    let tR : @NetTree P d₁ rt.pts := rR.1 rt (BallTree.self_mem_subtrees rt)
    let rm := @mergeNetTrees P d₁ _ _ _ tL tR hdisj
    let tU : @NetTree P d₁ (BallTree.node p rd s l rt).pts :=
      (BallTree.pts_node p rd s l rt).symm ▸ rm.1
    let lookup : ∀ u : BallTree P, u ∈ (BallTree.node p rd s l rt).subtrees →
        @NetTree P d₁ u.pts := fun u hu ↦ by
      classical
      exact if hEq : u = BallTree.node p rd s l rt then
        hEq ▸ tU
      else if hL : u ∈ l.subtrees then
        rL.1 u hL
      else
        rR.1 u (by
          rw [BallTree.subtrees_node, List.mem_cons, List.mem_append] at hu
          rcases hu with h1 | h2 | h3
          · exact absurd h1 hEq
          · exact absurd h2 hL
          · exact h3)
    (lookup, rL.2 + rR.2 + rm.2)

/-- Exact operation-count bound for `buildBottomUpNetTrees`: total steps across all subtrees of
`bt` is at most `64 * 2 ^ (10 * δ₁) * bt.sumLeafCounts`. -/
private lemma buildBottomUpNetTrees_steps_le {P : Type*} [Finite P] [DecidableEq P]
    (d₁ : MetricSpace P) :
    ∀ (bt : BallTree P) (hnd : bt.ptList.Nodup),
      ((buildBottomUpNetTrees d₁ bt hnd).2 : ℝ) ≤
        64 * (2 : ℝ) ^ (10 * @doublingDim P d₁) * (bt.sumLeafCounts : ℝ)
  | .leaf p, _ => by
    have : Nonempty P := ⟨p⟩
    have hδ : 0 ≤ @doublingDim P d₁ := @doublingDim_nonneg P d₁ _ _
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (10 * @doublingDim P d₁) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hsum : (BallTree.leaf p).sumLeafCounts = 1 := by
      rw [← (BallTree.leaf p).sum_subtrees_leafCount, BallTree.subtrees_leaf,
        List.map_singleton, List.sum_singleton, BallTree.leafCount_leaf]
    unfold buildBottomUpNetTrees
    rw [hsum]
    simp only [Nat.cast_one, mul_one]
    linarith
  | .node p rd s l rt, hnd => by
    have hnd_pair := List.nodup_append.1 (by rwa [BallTree.ptList_node] at hnd)
    have hdisj : Disjoint l.pts rt.pts := BallTree.disjoint_pts_of_nodup hnd
    have ihL := buildBottomUpNetTrees_steps_le d₁ l hnd_pair.1
    have ihR := buildBottomUpNetTrees_steps_le d₁ rt hnd_pair.2.1
    let rL := buildBottomUpNetTrees d₁ l hnd_pair.1
    let rR := buildBottomUpNetTrees d₁ rt hnd_pair.2.1
    have hm := @mergeNetTrees_steps_le P d₁ _ _ _ _
      (rL.1 l (BallTree.self_mem_subtrees l)) (rR.1 rt (BallTree.self_mem_subtrees rt)) hdisj
    rw [BallTree.card_pts_eq_leafCount hnd_pair.1,
      BallTree.card_pts_eq_leafCount hnd_pair.2.1] at hm
    have hstep : (buildBottomUpNetTrees d₁ (BallTree.node p rd s l rt) hnd).2 =
        rL.2 + rR.2 + (@mergeNetTrees P d₁ _ _ _
          (rL.1 l (BallTree.self_mem_subtrees l))
          (rR.1 rt (BallTree.self_mem_subtrees rt)) hdisj).2 := rfl
    rw [hstep]
    have hsum_nat : (BallTree.node p rd s l rt).sumLeafCounts =
        (l.leafCount + rt.leafCount) + l.sumLeafCounts + rt.sumLeafCounts := by
      rw [← (BallTree.node p rd s l rt).sum_subtrees_leafCount, BallTree.subtrees_node,
        List.map_cons, List.sum_cons, List.map_append, List.sum_append, BallTree.leafCount_node,
        l.sum_subtrees_leafCount, rt.sum_subtrees_leafCount]
      omega
    have hsum : ((BallTree.node p rd s l rt).sumLeafCounts : ℝ) =
        ((l.leafCount : ℝ) + (rt.leafCount : ℝ)) +
          (l.sumLeafCounts : ℝ) + (rt.sumLeafCounts : ℝ) := by
      rw [hsum_nat]; push_cast; ring
    rw [hsum]
    push_cast
    linarith

/-- Given an already-built primary net-tree `T : @NetTree P (d 0) S`, construct the full
`(m + 1)`-metric `GreedyRangeTree P m d S` bottom-up along `T.toBallTree` and return
`(grt, extraBuildSteps)`. -/
public noncomputable def buildGreedyRangeTreeFromPrimary {P : Type*} [DecidableEq P] :
    (m : ℕ) → (d : Fin (m + 1) → MetricSpace P) → {S : Finset P} →
    @NetTree P (d 0) S → GreedyRangeTree P m d S × ℕ
  | 0, d, _, T => (GreedyRangeTree.base d T, 0)
  | m + 1, d, _, T =>
    let bt := @NetTree.toBallTree P (d 0) _ T
    let hnd := @NetTree.toBallTree_nodup P (d 0) _ T
    let bu := buildBottomUpNetTrees (d 1) bt hnd
    let recAux : ∀ u : BallTree P, u ∈ bt.subtrees →
        GreedyRangeTree P m (Fin.tail d) u.pts × ℕ :=
      fun u hu ↦ buildGreedyRangeTreeFromPrimary m (Fin.tail d) (bu.1 u hu)
    let grt := GreedyRangeTree.layer d T (fun u hu ↦ (recAux u hu).1)
    let subCost := (bt.subtrees.attach.map fun ⟨u, hu⟩ ↦ (recAux u hu).2).sum
    (grt, bu.2 + subCost)

/-- **Bottom-up greedy range tree construction (`main.tex:328-348`)**:
Builds the primary greedy tree on `d 0` via `buildNetTree` and constructs all remaining metric
layers bottom-up via `mergeNetTrees`, returning `(tree, totalBuildSteps)`. -/
public noncomputable def buildGreedyRangeTree {P : Type*} [DecidableEq P]
    {m : ℕ} (d : Fin (m + 1) → MetricSpace P) (S : Finset P) (hS : S.Nonempty) :
    GreedyRangeTree P m d S × ℕ :=
  let primary := @buildNetTree P (d 0) _ S hS
  let res := buildGreedyRangeTreeFromPrimary m d primary.1
  (res.1, primary.2 + res.2)

/-! ### Theorem 3.1: Space and Construction Time Bounds (`main.tex:342-348`) -/

/-- Helper: `sumLeafCounts` of `T.toBallTree` is bounded by
`3 * 2 ^ (4 * δ₀) * |S| * (log₂ Δ + 4)` for any `Δ ≥ metricSpread (P, d₀)`. -/
private lemma toBallTree_sumLeafCounts_le {P : Type*} [Fintype P] [Nontrivial P]
    (d₀ : MetricSpace P) {S : Finset P} (T : @NetTree P d₀ S)
    {Δ : ℝ} (hΔ : @metricSpread P d₀ _ _ ≤ Δ) :
    ((@NetTree.toBallTree P d₀ S T).sumLeafCounts : ℝ) ≤
      3 * (2 : ℝ) ^ (4 * @doublingDim P d₀) * (S.card : ℝ) * (Real.logb 2 Δ + 4) := by
  let _ : MetricSpace P := d₀
  have hsum : (T.toBallTree.sumLeafCounts : ℝ) ≤
      (S.card : ℝ) * ((T.toBallTree.height : ℝ) + 1) := by
    have h1 := T.toBallTree.sumLeafCounts_le
    rw [T.toBallTree_leafCount] at h1
    exact_mod_cast h1
  have hht := T.toBallTree_height_le
  have hsp_pos : 0 < metricSpread P := lt_of_lt_of_le zero_lt_one (one_le_metricSpread P)
  have hlog_le : Real.logb 2 (metricSpread P) ≤ Real.logb 2 Δ :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hsp_pos hΔ
  have hlog_nonneg : 0 ≤ Real.logb 2 Δ :=
    (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (one_le_metricSpread P)).trans hlog_le
  have h16_eq : (16 : ℝ) ^ doublingDim P = (2 : ℝ) ^ (4 * doublingDim P) := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h16, ← Real.rpow_mul (by norm_num)]
  have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * doublingDim P) :=
    Real.one_le_rpow (by norm_num) (by linarith [doublingDim_nonneg P])
  have hht1 : (T.toBallTree.height : ℝ) + 1 ≤
      3 * (2 : ℝ) ^ (4 * doublingDim P) * (Real.logb 2 Δ + 4) := by
    have h1 : ((16 : ℝ) ^ doublingDim P + 1) * (Real.logb 2 (metricSpread P) + 4) ≤
        ((2 : ℝ) ^ (4 * doublingDim P) + 1) * (Real.logb 2 Δ + 4) := by
      rw [h16_eq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  calc (T.toBallTree.sumLeafCounts : ℝ)
      ≤ (S.card : ℝ) * ((T.toBallTree.height : ℝ) + 1) := hsum
    _ ≤ (S.card : ℝ) * (3 * (2 : ℝ) ^ (4 * doublingDim P) * (Real.logb 2 Δ + 4)) :=
        mul_le_mul_of_nonneg_left hht1 (Nat.cast_nonneg _)
    _ = 3 * (2 : ℝ) ^ (4 * doublingDim P) * (S.card : ℝ) * (Real.logb 2 Δ + 4) := by ring

/-- Helper: sum of `(f u : ℝ)` over `L.attach` bounded pointwise by `C * u.leafCount`. -/
private lemma sum_attach_le_mul_sumLeafCounts {P : Type*} {bt : BallTree P}
    {f : ∀ u : BallTree P, u ∈ bt.subtrees → ℕ} {C : ℝ}
    (hf : ∀ u (hu : u ∈ bt.subtrees), (f u hu : ℝ) ≤ C * (u.leafCount : ℝ)) :
    (((bt.subtrees.attach.map fun ⟨u, hu⟩ ↦ f u hu).sum : ℕ) : ℝ) ≤
      C * (bt.sumLeafCounts : ℝ) := by
  have hsum_cast : ∀ (L : List (BallTree P)) (hL : ∀ u ∈ L, u ∈ bt.subtrees),
      (((L.attach.map fun ⟨u, hu⟩ ↦ f u (hL u hu)).sum : ℕ) : ℝ) ≤
        C * (((L.map BallTree.leafCount).sum : ℕ) : ℝ) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a as ih =>
      intro hL
      have h1 := hf a (hL a (List.mem_cons_self ..))
      have h2 := ih (fun u hu ↦ hL u (List.mem_cons_of_mem _ hu))
      have hmap : ((a :: as).attach.map fun ⟨u, hu⟩ ↦ f u (hL u hu)) =
          f a (hL a (List.mem_cons_self ..)) ::
          (as.attach.map fun ⟨u, hu⟩ ↦ f u (hL u (List.mem_cons_of_mem _ hu))) := by
        simp [List.attach_cons]
      rw [hmap, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_add]
      linarith
  have hmain := hsum_cast bt.subtrees (fun _ h ↦ h)
  rw [bt.sum_subtrees_leafCount] at hmain
  exact hmain

/-- Inductive space and extra-build-time bounds for `buildGreedyRangeTreeFromPrimary`. -/
private lemma buildGreedyRangeTreeFromPrimary_bounds {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] :
    ∀ (m : ℕ) (d : Fin (m + 1) → MetricSpace P) {S : Finset P} (T : @NetTree P (d 0) S)
      (Δ : ℝ), (∀ i : Fin (m + 1), @metricSpread P (d i) _ _ ≤ Δ) →
      let δ := ∑ i : Fin (m + 1), @doublingDim P (d i)
      let res := buildGreedyRangeTreeFromPrimary m d T
      (res.1.totalNodes : ℝ) ≤
        2 * (6 : ℝ) ^ m * (2 : ℝ) ^ (4 * δ) * (S.card : ℝ) * (Real.logb 2 Δ + 4) ^ m ∧
      (res.2 : ℝ) ≤
        64 * (6 : ℝ) ^ m * (2 : ℝ) ^ (10 * δ) * (S.card : ℝ) * (Real.logb 2 Δ + 4) ^ m
  | 0, d, S, T, Δ, hΔ => by
    dsimp only [buildGreedyRangeTreeFromPrimary]
    rw [GreedyRangeTree.totalNodes_base, pow_zero, pow_zero, mul_one, mul_one]
    have hδ0 : 0 ≤ ∑ i : Fin 1, @doublingDim P (d i) :=
      Finset.sum_nonneg fun i _ ↦ @doublingDim_nonneg P (d i) _ _
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * ∑ i : Fin 1, @doublingDim P (d i)) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    have hnc : ((@NetTree.toBallTree P (d 0) S T).nodeCount : ℝ) ≤ 2 * (S.card : ℝ) := by
      have h1 := @NetTree.toBallTree_nodeCount P (d 0) S T
      exact_mod_cast (by omega : (@NetTree.toBallTree P (d 0) S T).nodeCount ≤ 2 * S.card)
    refine ⟨?_, by simp only [Nat.cast_zero]; positivity⟩
    calc ((@NetTree.toBallTree P (d 0) S T).nodeCount : ℝ)
        ≤ 2 * (S.card : ℝ) := hnc
      _ ≤ 2 * (2 : ℝ) ^ (4 * ∑ i : Fin 1, @doublingDim P (d i)) * (S.card : ℝ) := by
          have : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
          nlinarith
  | m + 1, d, S, T, Δ, hΔ => by
    dsimp only [buildGreedyRangeTreeFromPrimary]
    rw [GreedyRangeTree.totalNodes_layer]
    set bt := @NetTree.toBallTree P (d 0) S T
    set hnd := @NetTree.toBallTree_nodup P (d 0) S T
    set bu := buildBottomUpNetTrees (d 1) bt hnd
    set δ₀ := @doublingDim P (d 0)
    set δTail := ∑ j : Fin (m + 1), @doublingDim P (Fin.tail d j)
    set L := Real.logb 2 Δ + 4
    have hδ_split : ∑ i : Fin (m + 2), @doublingDim P (d i) = δ₀ + δTail := by
      rw [Fin.sum_univ_succ]; rfl
    have hδ₀_nonneg : 0 ≤ δ₀ := @doublingDim_nonneg P (d 0) _ _
    have hδTail_nonneg : 0 ≤ δTail :=
      Finset.sum_nonneg fun j _ ↦ @doublingDim_nonneg P (Fin.tail d j) _ _
    have hL_ge4 : 4 ≤ L := by
      have h1 : 1 ≤ Δ := (@one_le_metricSpread P (d 0) _ _).trans (hΔ 0)
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
      dsimp [L]; linarith
    have hsumLC := toBallTree_sumLeafCounts_le (d 0) T (hΔ 0)
    have hih : ∀ u (hu : u ∈ bt.subtrees),
        ((buildGreedyRangeTreeFromPrimary m (Fin.tail d) (bu.1 u hu)).1.totalNodes : ℝ) ≤
          (2 * (6 : ℝ) ^ m * (2 : ℝ) ^ (4 * δTail) * L ^ m) * (u.leafCount : ℝ) ∧
        ((buildGreedyRangeTreeFromPrimary m (Fin.tail d) (bu.1 u hu)).2 : ℝ) ≤
          (64 * (6 : ℝ) ^ m * (2 : ℝ) ^ (10 * δTail) * L ^ m) * (u.leafCount : ℝ) := by
      intro u hu
      have hrec := buildGreedyRangeTreeFromPrimary_bounds m (Fin.tail d) (bu.1 u hu) Δ
        (fun j ↦ hΔ j.succ)
      have hcard_u : u.pts.card = u.leafCount :=
        BallTree.card_pts_eq_leafCount (BallTree.nodup_of_mem_subtrees hnd hu)
      rw [hcard_u] at hrec
      exact ⟨by linarith [hrec.1], by linarith [hrec.2]⟩
    have hpow4 : (2 : ℝ) ^ (4 * (δ₀ + δTail)) = (2 : ℝ) ^ (4 * δ₀) * (2 : ℝ) ^ (4 * δTail) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hpow10 : (2 : ℝ) ^ (10 * (δ₀ + δTail)) =
        (2 : ℝ) ^ (10 * δ₀) * (2 : ℝ) ^ (10 * δTail) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have h4_le_10 : (2 : ℝ) ^ (4 * δ₀) ≤ (2 : ℝ) ^ (10 * δ₀) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hL_pow : 1 ≤ L ^ m := one_le_pow₀ (by linarith)
    have h6_pow : 1 ≤ (6 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have h2_4_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * (δ₀ + δTail)) :=
      Real.one_le_rpow (by norm_num) (by linarith)
    rw [hδ_split]
    constructor
    · -- Space bound
      have hsub_sum := sum_attach_le_mul_sumLeafCounts
        (f := fun u hu ↦ (buildGreedyRangeTreeFromPrimary m (Fin.tail d) (bu.1 u hu)).1.totalNodes)
        (C := 2 * (6 : ℝ) ^ m * (2 : ℝ) ^ (4 * δTail) * L ^ m)
        (fun u hu ↦ (hih u hu).1)
      have hsub_le : (((bt.subtrees.attach.map fun ⟨u, hu⟩ ↦
            (buildGreedyRangeTreeFromPrimary m (Fin.tail d) (bu.1 u hu)).1.totalNodes).sum : ℕ) :
              ℝ) ≤
          (6 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (4 * (δ₀ + δTail)) * (S.card : ℝ) * L ^ (m + 1) := by
        calc (((bt.subtrees.attach.map fun ⟨u, hu⟩ ↦
              (buildGreedyRangeTreeFromPrimary m (Fin.tail d) (bu.1 u hu)).1.totalNodes).sum : ℕ) :
                ℝ)
            ≤ (2 * (6 : ℝ) ^ m * (2 : ℝ) ^ (4 * δTail) * L ^ m) * (bt.sumLeafCounts : ℝ) := hsub_sum
          _ ≤ (2 * (6 : ℝ) ^ m * (2 : ℝ) ^ (4 * δTail) * L ^ m) *
                (3 * (2 : ℝ) ^ (4 * δ₀) * (S.card : ℝ) * L) :=
              mul_le_mul_of_nonneg_left hsumLC (by positivity)
          _ = (6 * (6 : ℝ) ^ m) * ((2 : ℝ) ^ (4 * δ₀) * (2 : ℝ) ^ (4 * δTail)) *
                (S.card : ℝ) * (L * L ^ m) := by ring
          _ = (6 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (4 * (δ₀ + δTail)) * (S.card : ℝ) * L ^ (m + 1) := by
              rw [← pow_succ', ← pow_succ', ← hpow4]
      have hnc : (bt.nodeCount : ℝ) ≤ 2 * (S.card : ℝ) := by
        have h1 : bt.nodeCount = 2 * S.card - 1 := @NetTree.toBallTree_nodeCount P (d 0) S T
        exact_mod_cast (by omega : bt.nodeCount ≤ 2 * S.card)
      have hnc_le : (bt.nodeCount : ℝ) ≤
          (6 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (4 * (δ₀ + δTail)) * (S.card : ℝ) * L ^ (m + 1) := by
        have h61 : (2 : ℝ) ≤ (6 : ℝ) ^ (m + 1) := by
          rw [pow_succ']; linarith
        have hL1 : (1 : ℝ) ≤ L ^ (m + 1) := one_le_pow₀ (by linarith)
        have hprod : (2 : ℝ) ≤ (6 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (4 * (δ₀ + δTail)) * L ^ (m + 1) := by
          calc (2 : ℝ) ≤ (6 : ℝ) ^ (m + 1) := h61
            _ = (6 : ℝ) ^ (m + 1) * 1 * 1 := by ring
            _ ≤ (6 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (4 * (δ₀ + δTail)) * L ^ (m + 1) := by
                have ha : (6 : ℝ) ^ (m + 1) * 1 ≤
                    (6 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (4 * (δ₀ + δTail)) :=
                  mul_le_mul_of_nonneg_left h2_4_ge1 (by positivity)
                exact mul_le_mul ha hL1 (by norm_num) (by positivity)
        have hmul := mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg (α := ℝ) S.card)
        linarith
      rw [Nat.cast_add]
      linarith
    · -- Extra build steps bound
      have hbu := buildBottomUpNetTrees_steps_le (d 1) bt hnd
      have hδ1_le : @doublingDim P (d 1) ≤ δTail := by
        have h1 : @doublingDim P (d 1) = @doublingDim P (Fin.tail d 0) := rfl
        rw [h1]
        exact Finset.single_le_sum (fun j _ ↦ @doublingDim_nonneg P (Fin.tail d j) _ _)
          (Finset.mem_univ (0 : Fin (m + 1)))
      have h2_10_1 : (2 : ℝ) ^ (10 * @doublingDim P (d 1)) ≤ (2 : ℝ) ^ (10 * δTail) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hbu_le : (bu.2 : ℝ) ≤
          32 * (6 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (10 * (δ₀ + δTail)) * (S.card : ℝ) * L ^ (m + 1) := by
        calc (bu.2 : ℝ)
            ≤ 64 * (2 : ℝ) ^ (10 * @doublingDim P (d 1)) * (bt.sumLeafCounts : ℝ) := hbu
          _ ≤ 64 * (2 : ℝ) ^ (10 * δTail) * (3 * (2 : ℝ) ^ (4 * δ₀) * (S.card : ℝ) * L) :=
              mul_le_mul (by linarith) hsumLC (Nat.cast_nonneg _) (by positivity)
          _ ≤ 64 * (2 : ℝ) ^ (10 * δTail) * (3 * (2 : ℝ) ^ (10 * δ₀) * (S.card : ℝ) * L) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hsc : 0 ≤ (S.card : ℝ) * L := by positivity
              calc 3 * (2 : ℝ) ^ (4 * δ₀) * (S.card : ℝ) * L
                  = (3 * (2 : ℝ) ^ (4 * δ₀)) * ((S.card : ℝ) * L) := by ring
                _ ≤ (3 * (2 : ℝ) ^ (10 * δ₀)) * ((S.card : ℝ) * L) :=
                    mul_le_mul_of_nonneg_right (by linarith) hsc
                _ = 3 * (2 : ℝ) ^ (10 * δ₀) * (S.card : ℝ) * L := by ring
          _ = (32 * 6) * ((2 : ℝ) ^ (10 * δ₀) * (2 : ℝ) ^ (10 * δTail)) * (S.card : ℝ) * L := by
              ring
          _ = 32 * 6 * (2 : ℝ) ^ (10 * (δ₀ + δTail)) * (S.card : ℝ) * L := by rw [← hpow10]
          _ ≤ 32 * (6 * (6 : ℝ) ^ m) * (2 : ℝ) ^ (10 * (δ₀ + δTail)) *
                (S.card : ℝ) * (L * L ^ m) := by
              have h6m : (6 : ℝ) ≤ 6 * (6 : ℝ) ^ m := by linarith
              have hLm : L ≤ L * L ^ m := by nlinarith
              have hA : 32 * 6 * (2 : ℝ) ^ (10 * (δ₀ + δTail)) * (S.card : ℝ) ≤
                  32 * (6 * (6 : ℝ) ^ m) * (2 : ℝ) ^ (10 * (δ₀ + δTail)) * (S.card : ℝ) := by
                have hpos : 0 ≤ (2 : ℝ) ^ (10 * (δ₀ + δTail)) * (S.card : ℝ) := by positivity
                calc 32 * 6 * (2 : ℝ) ^ (10 * (δ₀ + δTail)) * (S.card : ℝ)
                    = (32 * 6) * ((2 : ℝ) ^ (10 * (δ₀ + δTail)) * (S.card : ℝ)) := by ring
                  _ ≤ (32 * (6 * (6 : ℝ) ^ m)) *
                        ((2 : ℝ) ^ (10 * (δ₀ + δTail)) * (S.card : ℝ)) :=
                      mul_le_mul_of_nonneg_right (by linarith) hpos
                  _ = 32 * (6 * (6 : ℝ) ^ m) * (2 : ℝ) ^ (10 * (δ₀ + δTail)) * (S.card : ℝ) := by
                      ring
              exact mul_le_mul hA hLm (by linarith) (by positivity)
          _ = 32 * (6 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (10 * (δ₀ + δTail)) * (S.card : ℝ) *
                L ^ (m + 1) := by
              rw [← pow_succ', ← pow_succ']
      have hsub_sum := sum_attach_le_mul_sumLeafCounts
        (f := fun u hu ↦ (buildGreedyRangeTreeFromPrimary m (Fin.tail d) (bu.1 u hu)).2)
        (C := 64 * (6 : ℝ) ^ m * (2 : ℝ) ^ (10 * δTail) * L ^ m)
        (fun u hu ↦ (hih u hu).2)
      have hsub_le : (((bt.subtrees.attach.map fun ⟨u, hu⟩ ↦
            (buildGreedyRangeTreeFromPrimary m (Fin.tail d) (bu.1 u hu)).2).sum : ℕ) : ℝ) ≤
          32 * (6 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (10 * (δ₀ + δTail)) * (S.card : ℝ) * L ^ (m + 1) := by
        calc (((bt.subtrees.attach.map fun ⟨u, hu⟩ ↦
              (buildGreedyRangeTreeFromPrimary m (Fin.tail d) (bu.1 u hu)).2).sum : ℕ) : ℝ)
            ≤ (64 * (6 : ℝ) ^ m * (2 : ℝ) ^ (10 * δTail) * L ^ m) * (bt.sumLeafCounts : ℝ) :=
              hsub_sum
          _ ≤ (64 * (6 : ℝ) ^ m * (2 : ℝ) ^ (10 * δTail) * L ^ m) *
                (3 * (2 : ℝ) ^ (4 * δ₀) * (S.card : ℝ) * L) :=
              mul_le_mul_of_nonneg_left hsumLC (by positivity)
          _ ≤ (64 * (6 : ℝ) ^ m * (2 : ℝ) ^ (10 * δTail) * L ^ m) *
                (3 * (2 : ℝ) ^ (10 * δ₀) * (S.card : ℝ) * L) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hsc : 0 ≤ (S.card : ℝ) * L := by positivity
              calc 3 * (2 : ℝ) ^ (4 * δ₀) * (S.card : ℝ) * L
                  = (3 * (2 : ℝ) ^ (4 * δ₀)) * ((S.card : ℝ) * L) := by ring
                _ ≤ (3 * (2 : ℝ) ^ (10 * δ₀)) * ((S.card : ℝ) * L) :=
                    mul_le_mul_of_nonneg_right (by linarith) hsc
                _ = 3 * (2 : ℝ) ^ (10 * δ₀) * (S.card : ℝ) * L := by ring
          _ = 32 * (6 * (6 : ℝ) ^ m) * ((2 : ℝ) ^ (10 * δ₀) * (2 : ℝ) ^ (10 * δTail)) *
                (S.card : ℝ) * (L * L ^ m) := by ring
          _ = 32 * (6 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (10 * (δ₀ + δTail)) * (S.card : ℝ) *
                L ^ (m + 1) := by
              rw [← pow_succ', ← pow_succ', ← hpow10]
      rw [Nat.cast_add]
      linarith

/-- **Theorem 3.1 (Space, `main.tex:164, 191, 346`)**:
An `(m + 1)`-metric greedy range tree built by `buildGreedyRangeTree d S hS` uses at most
`2 * 2 ^ (7 * δ) * |S| * (log₂ Δ + 4) ^ m = 2^{O(δ)} n log^{m} Δ` total tree nodes
(where `m = (#metrics) - 1`, `δ = ∑ i, δ_i`, and `Δ = max_i Δ_i`). -/
public theorem buildGreedyRangeTree_space_le {P : Type*} [Fintype P] [Nontrivial P] [DecidableEq P]
    {m : ℕ} (d : Fin (m + 1) → MetricSpace P) (S : Finset P) (hS : S.Nonempty) :
    let δ := ∑ i : Fin (m + 1), @doublingDim P (d i)
    let Δ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)
    ((buildGreedyRangeTree d S hS).1.totalNodes : ℝ) ≤
      2 * (2 : ℝ) ^ (7 * δ) * (S.card : ℝ) * (Real.logb 2 Δ + 4) ^ m := by
  dsimp only [buildGreedyRangeTree]
  set δ := ∑ i : Fin (m + 1), @doublingDim P (d i)
  set Δ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)
  have hbase := (buildGreedyRangeTreeFromPrimary_bounds m d (@buildNetTree P (d 0) _ S hS).1 Δ
    (fun i ↦ Finset.le_sup' (fun j : Fin (m + 1) ↦ @metricSpread P (d j) _ _)
      (Finset.mem_univ i))).1
  have hm_le_δ : (m : ℝ) ≤ δ := by
    have h1 : ∀ i : Fin (m + 1), (1 : ℝ) ≤ @doublingDim P (d i) :=
      fun i ↦ @one_le_doublingDim P (d i) _ _
    have h2 : ∑ _i : Fin (m + 1), (1 : ℝ) ≤ δ := Finset.sum_le_sum fun i _ ↦ h1 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    have hm1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    linarith
  have h6_le : (6 : ℝ) ^ m ≤ (2 : ℝ) ^ (3 * δ) := by
    calc (6 : ℝ) ^ m ≤ (8 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      _ = ((2 : ℝ) ^ (3 : ℝ)) ^ (m : ℝ) := by
          rw [← Real.rpow_natCast]; congr 1; norm_num
      _ = (2 : ℝ) ^ (3 * (m : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (3 * δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow7 : (2 : ℝ) ^ (3 * δ) * (2 : ℝ) ^ (4 * δ) = (2 : ℝ) ^ (7 * δ) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hL_nonneg : 0 ≤ Real.logb 2 Δ + 4 := by
    have h1 : 1 ≤ Δ := (@one_le_metricSpread P (d 0) _ _).trans
      (Finset.le_sup' (fun j : Fin (m + 1) ↦ @metricSpread P (d j) _ _) (Finset.mem_univ 0))
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
    linarith
  calc ((buildGreedyRangeTreeFromPrimary m d (@buildNetTree P (d 0) _ S hS).1).1.totalNodes : ℝ)
      ≤ 2 * (6 : ℝ) ^ m * (2 : ℝ) ^ (4 * δ) * (S.card : ℝ) * (Real.logb 2 Δ + 4) ^ m := hbase
    _ = 2 * ((6 : ℝ) ^ m * (2 : ℝ) ^ (4 * δ)) * ((S.card : ℝ) * (Real.logb 2 Δ + 4) ^ m) := by ring
    _ ≤ 2 * ((2 : ℝ) ^ (3 * δ) * (2 : ℝ) ^ (4 * δ)) *
          ((S.card : ℝ) * (Real.logb 2 Δ + 4) ^ m) := by
        have h1 : 2 * ((6 : ℝ) ^ m * (2 : ℝ) ^ (4 * δ)) ≤
            2 * ((2 : ℝ) ^ (3 * δ) * (2 : ℝ) ^ (4 * δ)) := by
          have := mul_le_mul_of_nonneg_right h6_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * δ))
          linarith
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 * (2 : ℝ) ^ (7 * δ) * (S.card : ℝ) * (Real.logb 2 Δ + 4) ^ m := by rw [hpow7]; ring

/-- **Theorem 3.1 (Construction time for `m + 1 ≥ 2` metrics, `main.tex:342-348`)**:
Constructing an `(m + 1)`-metric greedy range tree (`m ≥ 1`, i.e., at least `2` metrics) takes at
most `256 * 2 ^ (13 * δ) * |S| * (log₂ Δ + 4) ^ m = 2^{O(δ)} n log^{m} Δ` operations
(where `m = (#metrics) - 1`, `δ = ∑ i, δ_i`, and `Δ = max_i Δ_i`). -/
public theorem buildGreedyRangeTree_time_le {P : Type*} [Fintype P] [Nontrivial P] [DecidableEq P]
    {m : ℕ} (hm : 1 ≤ m) (d : Fin (m + 1) → MetricSpace P) (S : Finset P) (hS : S.Nonempty) :
    let δ := ∑ i : Fin (m + 1), @doublingDim P (d i)
    let Δ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)
    ((buildGreedyRangeTree d S hS).2 : ℝ) ≤
      256 * (2 : ℝ) ^ (13 * δ) * (S.card : ℝ) * (Real.logb 2 Δ + 4) ^ m := by
  dsimp only [buildGreedyRangeTree]
  set δ := ∑ i : Fin (m + 1), @doublingDim P (d i)
  set δ₀ := @doublingDim P (d 0)
  set Δ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)
  set L := Real.logb 2 Δ + 4
  have hΔ0 : @metricSpread P (d 0) _ _ ≤ Δ :=
    Finset.le_sup' (fun j : Fin (m + 1) ↦ @metricSpread P (d j) _ _) (Finset.mem_univ 0)
  have hL_ge4 : 4 ≤ L := by
    have h1 : 1 ≤ Δ := (@one_le_metricSpread P (d 0) _ _).trans hΔ0
    have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
    dsimp [L]; linarith
  have hδ₀_ge1 : 1 ≤ δ₀ := @one_le_doublingDim P (d 0) _ _
  have hδ₀_le : δ₀ ≤ δ :=
    Finset.single_le_sum (fun i _ ↦ @doublingDim_nonneg P (d i) _ _) (Finset.mem_univ 0)
  have hm_le_δ : (m : ℝ) ≤ δ := by
    have h1 : ∀ i : Fin (m + 1), (1 : ℝ) ≤ @doublingDim P (d i) :=
      fun i ↦ @one_le_doublingDim P (d i) _ _
    have h2 : ∑ _i : Fin (m + 1), (1 : ℝ) ≤ δ := Finset.sum_le_sum fun i _ ↦ h1 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    have hm1 : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    linarith
  have h6_le : (6 : ℝ) ^ m ≤ (2 : ℝ) ^ (3 * δ) := by
    calc (6 : ℝ) ^ m ≤ (8 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      _ = ((2 : ℝ) ^ (3 : ℝ)) ^ (m : ℝ) := by rw [← Real.rpow_natCast]; congr 1; norm_num
      _ = (2 : ℝ) ^ (3 * (m : ℝ)) := by rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (3 * δ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow13 : (2 : ℝ) ^ (3 * δ) * (2 : ℝ) ^ (10 * δ) = (2 : ℝ) ^ (13 * δ) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  -- Bound the extra bottom-up layers.
  have hextra_raw := (buildGreedyRangeTreeFromPrimary_bounds m d (@buildNetTree P (d 0) _ S hS).1 Δ
    (fun i ↦ Finset.le_sup' (fun j : Fin (m + 1) ↦ @metricSpread P (d j) _ _)
      (Finset.mem_univ i))).2
  have hextra : ((buildGreedyRangeTreeFromPrimary m d (@buildNetTree P (d 0) _ S hS).1).2 : ℝ) ≤
      64 * (2 : ℝ) ^ (13 * δ) * (S.card : ℝ) * L ^ m := by
    calc ((buildGreedyRangeTreeFromPrimary m d (@buildNetTree P (d 0) _ S hS).1).2 : ℝ)
        ≤ 64 * (6 : ℝ) ^ m * (2 : ℝ) ^ (10 * δ) * (S.card : ℝ) * L ^ m := hextra_raw
      _ = 64 * ((6 : ℝ) ^ m * (2 : ℝ) ^ (10 * δ)) * ((S.card : ℝ) * L ^ m) := by ring
      _ ≤ 64 * ((2 : ℝ) ^ (3 * δ) * (2 : ℝ) ^ (10 * δ)) * ((S.card : ℝ) * L ^ m) := by
          have h1 : 64 * ((6 : ℝ) ^ m * (2 : ℝ) ^ (10 * δ)) ≤
              64 * ((2 : ℝ) ^ (3 * δ) * (2 : ℝ) ^ (10 * δ)) := by
            have := mul_le_mul_of_nonneg_right h6_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (10 * δ))
            linarith
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 64 * (2 : ℝ) ^ (13 * δ) * (S.card : ℝ) * L ^ m := by rw [hpow13]; ring
  -- Bound the primary tree build (`buildNetTree`) via `|S| ≤ (4 Δ)^δ₀`, absorbing `log₂ |S|`.
  have hprim_raw := @buildNetTree_steps_le P (d 0) _ _ S hS
  have hlogS : 2 * Real.logb 2 (S.card : ℝ) + 1 ≤ 3 * (2 : ℝ) ^ (3 * δ) * L ^ m := by
    have hcard_le : (S.card : ℝ) ≤ (4 * Δ) ^ δ₀ := by
      have h1 : (S.card : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast Finset.card_le_univ S
      have h2 := @card_le_pow_spread P (d 0) _ _
      have h3 : (4 * @metricSpread P (d 0) _ _) ^ δ₀ ≤ (4 * Δ) ^ δ₀ :=
        Real.rpow_le_rpow
          (mul_nonneg (by norm_num) (zero_le_one.trans (@one_le_metricSpread P (d 0) _ _)))
          (by linarith) (by linarith)
      exact h1.trans (h2.trans h3)
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
    have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one ((@one_le_metricSpread P (d 0) _ _).trans hΔ0)
    have hlog_card : Real.logb 2 (S.card : ℝ) ≤ δ₀ * (Real.logb 2 Δ + 2) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hS_pos hcard_le
      rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
        Real.logb_mul (by norm_num) hΔ_pos.ne'] at h1
      have hlog4 : Real.logb 2 4 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        norm_num
      rw [hlog4] at h1
      linarith
    -- `δ₀ ≤ 2 ^ δ₀ ≤ 2 ^ (3 * δ)` via `Real.add_one_le_exp` (`x ≤ 2 ^ x` for `x ≥ 0`).
    have hδ₀_le_2 : δ₀ ≤ (2 : ℝ) ^ (3 * δ) := by
      have hln2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have h1 : -(1 / 2 : ℝ) + 1 ≤ Real.exp (-(1 / 2 : ℝ)) := Real.add_one_le_exp _
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2)).le
        have hexp0 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
          rw [← Real.exp_add]; norm_num
        linarith
      have hexp : (3 * δ) * Real.log 2 + 1 ≤ Real.exp ((3 * δ) * Real.log 2) :=
        Real.add_one_le_exp _
      have hrpow : (2 : ℝ) ^ (3 * δ) = Real.exp ((3 * δ) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
      rw [hrpow]
      nlinarith
    have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * δ) := Real.one_le_rpow (by norm_num) (by linarith)
    have hL_le_pow : L ≤ L ^ m := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ m := pow_le_pow_right₀ (by linarith) hm
    have hstep : 2 * Real.logb 2 (S.card : ℝ) + 1 ≤ 3 * (2 : ℝ) ^ (3 * δ) * L := by
      have h1 : Real.logb 2 Δ + 2 ≤ L := by dsimp [L]; linarith
      have h2 : δ₀ * (Real.logb 2 Δ + 2) ≤ (2 : ℝ) ^ (3 * δ) * L :=
        mul_le_mul hδ₀_le_2 h1 (by linarith) (by positivity)
      nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_left hL_le_pow (by positivity))
  have hprim : ((@buildNetTree P (d 0) _ S hS).2 : ℝ) ≤
      192 * (2 : ℝ) ^ (13 * δ) * (S.card : ℝ) * L ^ m := by
    have h2_10 : (2 : ℝ) ^ (10 * δ₀) ≤ (2 : ℝ) ^ (10 * δ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc ((@buildNetTree P (d 0) _ S hS).2 : ℝ)
        ≤ 64 * (2 : ℝ) ^ (10 * δ₀) * (S.card : ℝ) * (2 * Real.logb 2 (S.card : ℝ) + 1) := hprim_raw
      _ ≤ (64 * (2 : ℝ) ^ (10 * δ) * (S.card : ℝ)) * (3 * (2 : ℝ) ^ (3 * δ) * L ^ m) := by
          refine mul_le_mul ?_ hlogS ?_ (by positivity)
          · have := mul_le_mul_of_nonneg_right h2_10 (Nat.cast_nonneg (α := ℝ) S.card)
            nlinarith
          · have h1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
            have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h1
            linarith
      _ = 192 * ((2 : ℝ) ^ (3 * δ) * (2 : ℝ) ^ (10 * δ)) * (S.card : ℝ) * L ^ m := by ring
      _ = 192 * (2 : ℝ) ^ (13 * δ) * (S.card : ℝ) * L ^ m := by rw [hpow13]
  push_cast
  linarith

/-- **Theorem 3.1 (Single-metric case `m = 0`)**:
For `1` metric, `buildGreedyRangeTree` runs in `64 * 2 ^ (10 * δ₀) * |S| * (2 * log₂ |S| + 1)`
operations and uses exact `2 * |S| - 1` nodes. -/
public theorem buildGreedyRangeTree_time_le_one {P : Type*} [Finite P] [DecidableEq P]
    (d : Fin 1 → MetricSpace P) (S : Finset P) (hS : S.Nonempty) :
    ((buildGreedyRangeTree d S hS).2 : ℝ) ≤
      64 * (2 : ℝ) ^ (10 * @doublingDim P (d 0)) * (S.card : ℝ) *
        (2 * Real.logb 2 (S.card : ℝ) + 1) ∧
    (buildGreedyRangeTree d S hS).1.totalNodes = 2 * S.card - 1 := by
  dsimp only [buildGreedyRangeTree, buildGreedyRangeTreeFromPrimary]
  rw [GreedyRangeTree.totalNodes_base, Nat.add_zero]
  exact ⟨@buildNetTree_steps_le P (d 0) _ _ S hS, @buildNetTree_nodeCount P (d 0) _ S hS⟩

private lemma one_le_sup_metricSpread_add_four {P : Type*} [Fintype P] [Nontrivial P]
    {m : ℕ} (d : Fin (m + 1) → MetricSpace P) :
    1 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _) ∧
    0 ≤ Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)) + 4 := by
  have hsp : 1 ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _) :=
    le_trans (@one_le_metricSpread P (d 0) _ _)
      (Finset.le_sup' (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _) (Finset.mem_univ 0))
  exact ⟨hsp, by linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hsp]⟩

/-- **Theorem 3.1 (Space, diameter-doubling form)**:
Same space bound parameterized by `δ = ∑ i, diamDoublingDim (d i)`. -/
public theorem buildGreedyRangeTree_space_le_diam {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] {m : ℕ} (d : Fin (m + 1) → MetricSpace P) (S : Finset P) (hS : S.Nonempty) :
    let δ := ∑ i : Fin (m + 1), @diamDoublingDim P (d i)
    let Δ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)
    ((buildGreedyRangeTree d S hS).1.totalNodes : ℝ) ≤
      2 * (2 : ℝ) ^ (14 * δ) * (S.card : ℝ) * (Real.logb 2 Δ + 4) ^ m := by
  dsimp only
  have hbase := buildGreedyRangeTree_space_le d S hS
  have hdim : ∑ i : Fin (m + 1), @doublingDim P (d i) ≤
      2 * ∑ i : Fin (m + 1), @diamDoublingDim P (d i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ @doublingDim_le_two_mul_diamDoublingDim P (d i) _ _
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (show 7 * ∑ i : Fin (m + 1), @doublingDim P (d i) ≤
      14 * ∑ i : Fin (m + 1), @diamDoublingDim P (d i) by linarith)
  have hlog := (one_le_sup_metricSpread_add_four d).2
  have hnonneg : 0 ≤ (S.card : ℝ) * (Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)) + 4) ^ m := by positivity
  calc ((buildGreedyRangeTree d S hS).1.totalNodes : ℝ)
      ≤ (2 * (2 : ℝ) ^ (7 * ∑ i : Fin (m + 1), @doublingDim P (d i))) *
          ((S.card : ℝ) * (Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)) + 4) ^ m) := by
        linarith [hbase]
    _ ≤ (2 * (2 : ℝ) ^ (14 * ∑ i : Fin (m + 1), @diamDoublingDim P (d i))) *
          ((S.card : ℝ) * (Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)) + 4) ^ m) :=
        mul_le_mul_of_nonneg_right (by linarith) hnonneg
    _ = 2 * (2 : ℝ) ^ (14 * ∑ i : Fin (m + 1), @diamDoublingDim P (d i)) * (S.card : ℝ) *
          (Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)) + 4) ^ m := by ring

/-- **Theorem 3.1 (Construction time for `m + 1 ≥ 2` metrics, diameter-doubling form)**:
Same construction time bound parameterized by `δ = ∑ i, diamDoublingDim (d i)`. -/
public theorem buildGreedyRangeTree_time_le_diam {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] {m : ℕ} (hm : 1 ≤ m) (d : Fin (m + 1) → MetricSpace P)
    (S : Finset P) (hS : S.Nonempty) :
    let δ := ∑ i : Fin (m + 1), @diamDoublingDim P (d i)
    let Δ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)
    ((buildGreedyRangeTree d S hS).2 : ℝ) ≤
      256 * (2 : ℝ) ^ (26 * δ) * (S.card : ℝ) * (Real.logb 2 Δ + 4) ^ m := by
  dsimp only
  have hbase := buildGreedyRangeTree_time_le hm d S hS
  have hdim : ∑ i : Fin (m + 1), @doublingDim P (d i) ≤
      2 * ∑ i : Fin (m + 1), @diamDoublingDim P (d i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ @doublingDim_le_two_mul_diamDoublingDim P (d i) _ _
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (show 13 * ∑ i : Fin (m + 1), @doublingDim P (d i) ≤
      26 * ∑ i : Fin (m + 1), @diamDoublingDim P (d i) by linarith)
  have hlog := (one_le_sup_metricSpread_add_four d).2
  have hnonneg : 0 ≤ (S.card : ℝ) * (Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)) + 4) ^ m := by positivity
  calc ((buildGreedyRangeTree d S hS).2 : ℝ)
      ≤ (256 * (2 : ℝ) ^ (13 * ∑ i : Fin (m + 1), @doublingDim P (d i))) *
          ((S.card : ℝ) * (Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)) + 4) ^ m) := by
        linarith [hbase]
    _ ≤ (256 * (2 : ℝ) ^ (26 * ∑ i : Fin (m + 1), @diamDoublingDim P (d i))) *
          ((S.card : ℝ) * (Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)) + 4) ^ m) :=
        mul_le_mul_of_nonneg_right (by linarith) hnonneg
    _ = 256 * (2 : ℝ) ^ (26 * ∑ i : Fin (m + 1), @diamDoublingDim P (d i)) * (S.card : ℝ) *
          (Real.logb 2 (Finset.univ.sup' Finset.univ_nonempty
            (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)) + 4) ^ m := by ring

/-- **Theorem 3.1 (Single-metric case `m = 0`, diameter-doubling form)**:
Same bound parameterized by `diamDoublingDim (d 0)`. -/
public theorem buildGreedyRangeTree_time_le_one_diam {P : Type*} [Finite P] [DecidableEq P]
    (d : Fin 1 → MetricSpace P) (S : Finset P) (hS : S.Nonempty) :
    ((buildGreedyRangeTree d S hS).2 : ℝ) ≤
      64 * (2 : ℝ) ^ (20 * @diamDoublingDim P (d 0)) * (S.card : ℝ) *
        (2 * Real.logb 2 (S.card : ℝ) + 1) ∧
    (buildGreedyRangeTree d S hS).1.totalNodes = 2 * S.card - 1 := by
  dsimp only [buildGreedyRangeTree, buildGreedyRangeTreeFromPrimary]
  rw [GreedyRangeTree.totalNodes_base, Nat.add_zero]
  exact ⟨@buildNetTree_steps_le_diam P (d 0) _ _ S hS, @buildNetTree_nodeCount P (d 0) _ S hS⟩

/-! ### Multi-Metric Cascading Query Algorithm and Theorem 3.2 (`main.tex:364-417`) -/

/-- Output and work trace of a multi-level greedy range tree query (`main.tex:364-417`). -/
public structure RangeQueryResult (P : Type*) where
  /-- Pairwise-disjoint output subtrees from the final metric level whose leaves form the output. -/
  outNodes : List (BallTree P)
  /-- Total search operations (heap operations + distance checks) across all visited levels. -/
  searchWork : ℕ

/-- Finite set of all points enumerated by `res.outNodes`. -/
public def RangeQueryResult.outputPoints {P : Type*} [DecidableEq P]
    (res : RangeQueryResult P) : Finset P :=
  (res.outNodes.flatMap BallTree.ptList).toFinset

/-- Number of leaf enumerations performed to report all points in `res.outNodes`. -/
public def RangeQueryResult.outputSize {P : Type*} (res : RangeQueryResult P) : ℕ :=
  (res.outNodes.map BallTree.leafCount).sum

/-- Total query work: search work across all levels plus output enumeration (`k`). -/
public def RangeQueryResult.totalWork {P : Type*} (res : RangeQueryResult P) : ℕ :=
  res.searchWork + res.outputSize

/-- Membership in `res.outputPoints` iff membership in `u.pts` for some `u ∈ res.outNodes`. -/
public theorem RangeQueryResult.mem_outputPoints {P : Type*} [DecidableEq P]
    (res : RangeQueryResult P) (x : P) :
    x ∈ res.outputPoints ↔ ∃ u ∈ res.outNodes, x ∈ u.pts := by
  change x ∈ (res.outNodes.flatMap BallTree.ptList).toFinset ↔ _
  simp only [List.mem_toFinset, List.mem_flatMap, BallTree.mem_pts]

/-- **Cascading multi-metric query on a greedy range tree (`main.tex:364-417`)**:
Queries the primary greedy tree under `d 0` to collect disjoint covering subtrees within
`(1 + ε) * r 0`, then recursively queries the auxiliary greedy range tree of each returned
subtree on the remaining metrics `Fin.tail d`. -/
public noncomputable def queryGreedyRangeTree {P : Type*} [DecidableEq P] :
    {m : ℕ} → {d : Fin (m + 1) → MetricSpace P} → {S : Finset P} →
    GreedyRangeTree P m d S → P → (Fin (m + 1) → ℝ) → ℝ → RangeQueryResult P
  | 0, d, _, .base _ T, q, r, ε =>
    let res := productRangeQuery d (@NetTree.toBallTree P (d 0) _ T) q r ε
    { outNodes := res.outNodes, searchWork := res.heapOps + res.distChecks }
  | _ + 1, d, _, .layer _ primary aux, q, r, ε =>
    let bt := @NetTree.toBallTree P (d 0) _ primary
    let res₀ := productRangeQuery (fun _ : Fin 1 ↦ d 0) bt q (fun _ ↦ r 0) ε
    let subResults := res₀.outNodes.map fun u ↦
      @dite _ (u ∈ bt.subtrees) (Classical.propDecidable _)
        (fun hu ↦ queryGreedyRangeTree (aux u hu) q (Fin.tail r) ε)
        (fun _ ↦ { outNodes := [], searchWork := 0 })
    { outNodes := subResults.flatMap RangeQueryResult.outNodes
      searchWork := (res₀.heapOps + res₀.distChecks) +
        (subResults.map RangeQueryResult.searchWork).sum }

/-- Equation lemma for `queryGreedyRangeTree` at `base`. -/
private lemma queryGreedyRangeTree_base {P : Type*} [DecidableEq P]
    (d : Fin 1 → MetricSpace P) {S : Finset P} (T : @NetTree P (d 0) S)
    (q : P) (r : Fin 1 → ℝ) (ε : ℝ) :
    queryGreedyRangeTree (GreedyRangeTree.base d T) q r ε =
      let res := productRangeQuery d (@NetTree.toBallTree P (d 0) S T) q r ε
      { outNodes := res.outNodes, searchWork := res.heapOps + res.distChecks } := rfl

/-- Equation lemma for `queryGreedyRangeTree` at `layer`. -/
private lemma queryGreedyRangeTree_layer {P : Type*} [DecidableEq P]
    {m : ℕ} (d : Fin (m + 2) → MetricSpace P) {S : Finset P}
    (primary : @NetTree P (d 0) S)
    (aux : ∀ u : BallTree P, u ∈ (@NetTree.toBallTree P (d 0) S primary).subtrees →
      GreedyRangeTree P m (Fin.tail d) u.pts)
    (q : P) (r : Fin (m + 2) → ℝ) (ε : ℝ) :
    queryGreedyRangeTree (GreedyRangeTree.layer d primary aux) q r ε =
      let bt := @NetTree.toBallTree P (d 0) S primary
      let res₀ := productRangeQuery (fun _ : Fin 1 ↦ d 0) bt q (fun _ ↦ r 0) ε
      let subResults := res₀.outNodes.map fun u ↦
        @dite _ (u ∈ bt.subtrees) (Classical.propDecidable _)
          (fun hu ↦ queryGreedyRangeTree (aux u hu) q (Fin.tail r) ε)
          (fun _ ↦ { outNodes := [], searchWork := 0 })
      { outNodes := subResults.flatMap RangeQueryResult.outNodes
        searchWork := (res₀.heapOps + res₀.distChecks) +
          (subResults.map RangeQueryResult.searchWork).sum } := rfl

/-- Helper: flattening pairwise-disjoint lists of subtrees whose union sets are pairwise disjoint
yields a pairwise-disjoint list of subtrees with exact output size equal to `outputPoints.card`. -/
private lemma pairwise_flatMap_disjoint {P : Type*} [DecidableEq P]
    {L : List (BallTree P)} {f : BallTree P → List (BallTree P)}
    (hL : L.Pairwise (fun u v ↦ Disjoint u.pts v.pts))
    (hf_pw : ∀ u ∈ L, (f u).Pairwise (fun a b ↦ Disjoint a.pts b.pts))
    (hf_sub : ∀ u ∈ L, ∀ a ∈ f u, a.pts ⊆ u.pts) :
    (L.flatMap f).Pairwise (fun a b ↦ Disjoint a.pts b.pts) := by
  induction L with
  | nil => simp
  | cons u us ih =>
    rw [List.pairwise_cons] at hL
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hf_pw u (List.mem_cons_self ..),
      ih hL.2 (fun v hv ↦ hf_pw v (List.mem_cons_of_mem _ hv))
        (fun v hv ↦ hf_sub v (List.mem_cons_of_mem _ hv)), ?_⟩
    intro a ha b hb
    rw [List.mem_flatMap] at hb
    obtain ⟨v, hv, hbv⟩ := hb
    have huv := hL.1 v hv
    exact huv.mono (hf_sub u (List.mem_cons_self ..) a ha)
      (hf_sub v (List.mem_cons_of_mem _ hv) b hbv)

/-- Helper: `Nodup` + pairwise-disjoint `outNodes` implies `outputPoints.card = outputSize`. -/
private lemma rangeQuery_card_eq_outputSize {P : Type*} [DecidableEq P]
    {L : List (BallTree P)} (hnd : ∀ u ∈ L, u.ptList.Nodup)
    (hpw : L.Pairwise (fun u v ↦ Disjoint u.pts v.pts)) :
    (L.flatMap BallTree.ptList).toFinset.card = (L.map BallTree.leafCount).sum := by
  have haux : (L.flatMap BallTree.ptList).Nodup ∧
      (L.flatMap BallTree.ptList).toFinset.card = (L.map BallTree.leafCount).sum := by
    induction L with
    | nil => simp
    | cons u us ih =>
      rw [List.pairwise_cons] at hpw
      have ⟨ih_nd, ih_card⟩ := ih (fun v hv ↦ hnd v (List.mem_cons_of_mem _ hv)) hpw.2
      have hu_nd : u.ptList.Nodup := hnd u (List.mem_cons_self ..)
      have hflat_nd : (u.ptList ++ us.flatMap BallTree.ptList).Nodup := by
        rw [List.nodup_append]
        refine ⟨hu_nd, ih_nd, ?_⟩
        intro x hxu y hys hxy
        subst hxy
        rw [List.mem_flatMap] at hys
        obtain ⟨v, hv, hxv⟩ := hys
        exact Finset.disjoint_left.1 (hpw.1 v hv)
          ((BallTree.mem_pts u x).2 hxu) ((BallTree.mem_pts v x).2 hxv)
      refine ⟨by simpa [List.flatMap_cons] using hflat_nd, ?_⟩
      rw [List.flatMap_cons, List.toFinset_card_of_nodup hflat_nd, List.length_append,
        BallTree.ptList_length, ← List.toFinset_card_of_nodup ih_nd, ih_card, List.map_cons,
        List.sum_cons]
  exact haux.2

/-- **Theorem 3.2 (Correctness and zero-duplicate enumeration, `main.tex:364-417`)**:
For any `(m + 1)`-metric greedy range tree `grt` on `S`, any query `q`, radii `r_i ≥ 0`, and
`ε ≥ 0`, `queryGreedyRangeTree grt q r ε` returns a pairwise-disjoint collection of `Nodup`
subtrees whose points satisfy `IsApproxProductRangeOutput d S q r ε res.outputPoints` with
`res.outputPoints.card = res.outputSize`. -/
public theorem queryGreedyRangeTree_correct {P : Type*} [DecidableEq P] :
    ∀ {m : ℕ} {d : Fin (m + 1) → MetricSpace P} {S : Finset P}
      (grt : GreedyRangeTree P m d S) (q : P) (r : Fin (m + 1) → ℝ)
      (_hr : ∀ i : Fin (m + 1), 0 ≤ r i) {ε : ℝ} (_hε : 0 ≤ ε),
      let res := queryGreedyRangeTree grt q r ε
      (∀ u ∈ res.outNodes, u.ptList.Nodup ∧ u.pts ⊆ S) ∧
      res.outNodes.Pairwise (fun u v ↦ Disjoint u.pts v.pts) ∧
      IsApproxProductRangeOutput d S q r ε res.outputPoints ∧
      res.outputPoints.card = res.outputSize
  | 0, d, S, .base _ T, q, r, hr, ε, hε => by
    let _ : MetricSpace P := d 0
    rw [queryGreedyRangeTree_base]
    dsimp only
    set res := productRangeQuery d T.toBallTree q r ε
    have hcorr := productRangeQuery_correct d T.toBallTree T.toBallTree_nodup
      (fun u hu x hx i ↦ by
        fin_cases i
        exact ((BallTree.isGreedyBallTree_iff.1 T.toBallTree_isGreedyBallTree).2 u hu).2.2.1 x hx)
      q r hr hε
    rw [T.toBallTree_pts] at hcorr
    have hpts_eq : RangeQueryResult.outputPoints
        { outNodes := res.outNodes, searchWork := res.heapOps + res.distChecks } =
        res.outputPoints := by
      ext x; rw [RangeQueryResult.mem_outputPoints, QueryResult.mem_outputPoints]
    have hsize_eq : RangeQueryResult.outputSize
        { outNodes := res.outNodes, searchWork := res.heapOps + res.distChecks } =
        res.outputSize := by
      dsimp only [RangeQueryResult.outputSize]; exact (QueryResult.outputSize_eq res).symm
    refine ⟨fun u hu ↦ ⟨BallTree.nodup_of_mem_subtrees T.toBallTree_nodup (hcorr.1 u hu), ?_⟩,
      hcorr.2.1, hpts_eq.symm ▸ hcorr.2.2.1, by rw [hpts_eq, hsize_eq]; exact hcorr.2.2.2⟩
    intro x hx
    rw [← T.toBallTree_pts, BallTree.mem_pts]
    exact BallTree.mem_ptList_of_mem_subtrees (hcorr.1 u hu) ((BallTree.mem_pts u x).1 hx)
  | m + 1, d, S, .layer _ primary aux, q, r, hr, ε, hε => by
    classical
    let _ : MetricSpace P := d 0
    rw [queryGreedyRangeTree_layer]
    dsimp only
    let bt := primary.toBallTree
    let res₀ := productRangeQuery (fun _ : Fin 1 ↦ d 0) bt q (fun _ ↦ r 0) ε
    have hcorr₀ := productRangeQuery_correct (fun _ : Fin 1 ↦ d 0) bt primary.toBallTree_nodup
      (fun u hu x hx _ ↦
        ((BallTree.isGreedyBallTree_iff.1 primary.toBallTree_isGreedyBallTree).2 u hu).2.2.1 x hx)
      q (fun _ ↦ r 0) (fun _ ↦ hr 0) hε
    rw [primary.toBallTree_pts] at hcorr₀
    let stepRes : BallTree P → RangeQueryResult P := fun u ↦
      @dite _ (u ∈ bt.subtrees) (Classical.propDecidable _)
        (fun hu ↦ queryGreedyRangeTree (aux u hu) q (Fin.tail r) ε)
        (fun _ ↦ { outNodes := [], searchWork := 0 })
    let f : BallTree P → List (BallTree P) := fun u ↦
      @dite _ (u ∈ bt.subtrees) (Classical.propDecidable _)
        (fun hu ↦ (queryGreedyRangeTree (aux u hu) q (Fin.tail r) ε).outNodes)
        (fun _ ↦ [])
    have hflat_eq :
        ((res₀.outNodes.map stepRes).flatMap RangeQueryResult.outNodes) =
          res₀.outNodes.flatMap f := by
      rw [List.flatMap_map]
      congr 1; ext u; dsimp [stepRes, f]; split_ifs <;> rfl
    have hih : ∀ u (hu : u ∈ bt.subtrees),
        (∀ a ∈ (queryGreedyRangeTree (aux u hu) q (Fin.tail r) ε).outNodes,
          a.ptList.Nodup ∧ a.pts ⊆ u.pts) ∧
        (queryGreedyRangeTree (aux u hu) q (Fin.tail r) ε).outNodes.Pairwise
          (fun a b ↦ Disjoint a.pts b.pts) ∧
        IsApproxProductRangeOutput (Fin.tail d) u.pts q (Fin.tail r) ε
          (queryGreedyRangeTree (aux u hu) q (Fin.tail r) ε).outputPoints := by
      intro u hu
      have h := queryGreedyRangeTree_correct (aux u hu) q (Fin.tail r) (fun j ↦ hr j.succ) hε
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    have hnd_sub : ∀ a ∈ res₀.outNodes.flatMap f, a.ptList.Nodup ∧ a.pts ⊆ S := by
      intro a ha
      rw [List.mem_flatMap] at ha
      obtain ⟨u, hu₀, haf⟩ := ha
      have hu_sub : u ∈ bt.subtrees := hcorr₀.1 u hu₀
      dsimp [f] at haf
      simp only [hu_sub, ↓reduceDIte] at haf
      have h1 := (hih u hu_sub).1 a haf
      refine ⟨h1.1, h1.2.trans ?_⟩
      intro x hx
      rw [← primary.toBallTree_pts, BallTree.mem_pts]
      exact BallTree.mem_ptList_of_mem_subtrees hu_sub ((BallTree.mem_pts u x).1 hx)
    have hpw_flat : (res₀.outNodes.flatMap f).Pairwise (fun a b ↦ Disjoint a.pts b.pts) := by
      refine pairwise_flatMap_disjoint hcorr₀.2.1 ?_ ?_
      · intro u hu₀
        have hu_sub := hcorr₀.1 u hu₀
        dsimp [f]; simp only [hu_sub, ↓reduceDIte]
        exact (hih u hu_sub).2.1
      · intro u hu₀ a ha
        have hu_sub := hcorr₀.1 u hu₀
        dsimp [f] at ha; simp only [hu_sub, ↓reduceDIte] at ha
        exact ((hih u hu_sub).1 a ha).2
    let w : ℕ := (res₀.heapOps + res₀.distChecks) +
      ((res₀.outNodes.map stepRes).map RangeQueryResult.searchWork).sum
    have hcard : (RangeQueryResult.outputPoints
        { outNodes := res₀.outNodes.flatMap f, searchWork := w }).card =
        (RangeQueryResult.outputSize
        { outNodes := res₀.outNodes.flatMap f, searchWork := w }) :=
      rangeQuery_card_eq_outputSize (fun a ha ↦ (hnd_sub a ha).1) hpw_flat
    have happrox : IsApproxProductRangeOutput d S q r ε
        (RangeQueryResult.outputPoints
          { outNodes := res₀.outNodes.flatMap f, searchWork := w }) := by
      rw [isApproxProductRangeOutput_iff]
      have h0 := (isApproxProductRangeOutput_iff ..).1 hcorr₀.2.2.1
      constructor
      · intro x hx
        rw [mem_exactProductRange] at hx
        have hx0 : x ∈ exactProductRange (fun _ : Fin 1 ↦ d 0) S q (fun _ ↦ r 0) := by
          rw [mem_exactProductRange]; exact ⟨hx.1, fun _ ↦ hx.2 0⟩
        have hmem0 : x ∈ res₀.outputPoints := h0.1 hx0
        rw [QueryResult.mem_outputPoints] at hmem0
        obtain ⟨u, hu₀, hxu⟩ := hmem0
        have hu_sub := hcorr₀.1 u hu₀
        have hxtail : x ∈ exactProductRange (Fin.tail d) u.pts q (Fin.tail r) := by
          rw [mem_exactProductRange]; exact ⟨hxu, fun j ↦ hx.2 j.succ⟩
        have hsub_mem : x ∈ (queryGreedyRangeTree (aux u hu_sub) q (Fin.tail r) ε).outputPoints :=
          ((isApproxProductRangeOutput_iff ..).1 (hih u hu_sub).2.2).1 hxtail
        rw [RangeQueryResult.mem_outputPoints] at hsub_mem
        obtain ⟨a, ha, hxa⟩ := hsub_mem
        rw [Finset.mem_coe, RangeQueryResult.mem_outputPoints]
        refine ⟨a, List.mem_flatMap.2 ⟨u, hu₀, ?_⟩, hxa⟩
        dsimp [f]; simp only [hu_sub, ↓reduceDIte]; exact ha
      · intro x hx
        rw [Finset.mem_coe, RangeQueryResult.mem_outputPoints] at hx
        obtain ⟨a, ha, hxa⟩ := hx
        rw [List.mem_flatMap] at ha
        obtain ⟨u, hu₀, haf⟩ := ha
        have hu_sub := hcorr₀.1 u hu₀
        dsimp [f] at haf; simp only [hu_sub, ↓reduceDIte] at haf
        have hsub_mem : x ∈ (queryGreedyRangeTree (aux u hu_sub) q (Fin.tail r) ε).outputPoints :=
          (RangeQueryResult.mem_outputPoints _ x).2 ⟨a, haf, hxa⟩
        have hxtail := (mem_approxProductRange (Fin.tail d) u.pts q (Fin.tail r) ε x).1
          (((isApproxProductRangeOutput_iff ..).1 (hih u hu_sub).2.2).2 hsub_mem)
        have hmem0 : x ∈ res₀.outputPoints :=
          (QueryResult.mem_outputPoints res₀ x).2 ⟨u, hu₀, hxtail.1⟩
        have hx0 := (mem_approxProductRange (fun _ : Fin 1 ↦ d 0) S q (fun _ ↦ r 0) ε x).1
          (h0.2 hmem0)
        rw [mem_approxProductRange]
        refine ⟨hx0.1, fun i ↦ ?_⟩
        refine Fin.cases (hx0.2 0) (fun j ↦ hxtail.2 j) i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hflat_eq]; exact hnd_sub
    · rw [hflat_eq]; exact hpw_flat
    · rw [hflat_eq]; exact happrox
    · rw [hflat_eq]; exact hcard

/-- Inductive search-work bound for `queryGreedyRangeTree`:
`res.searchWork ≤ 24 * (288 * (1 + 1 / ε)) ^ (2 * ∑ i, δ_i) * (log₂ Δ + 4)`. -/
private lemma queryGreedyRangeTree_searchWork_le {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] :
    ∀ {m : ℕ} {d : Fin (m + 1) → MetricSpace P} {S : Finset P}
      (grt : GreedyRangeTree P m d S) (q : P) (r : Fin (m + 1) → ℝ)
      (_hr : ∀ i : Fin (m + 1), 0 < r i) {ε : ℝ} (_hε : 0 < ε)
      (Δ : ℝ) (_hΔ : ∀ i : Fin (m + 1), @metricSpread P (d i) _ _ ≤ Δ),
      let δ := ∑ i : Fin (m + 1), @doublingDim P (d i)
      ((queryGreedyRangeTree grt q r ε).searchWork : ℝ) ≤
        24 * (288 * (1 + 1 / ε)) ^ (2 * δ) * (Real.logb 2 Δ + 4)
  | 0, d, S, .base _ T, q, r, hr, ε, hε, Δ, hΔ => by
    rw [queryGreedyRangeTree_base]
    dsimp only
    have hsm := singleMetricQuery_bounds (d 0) T q (hr 0) hε
    have hr_eq : (fun _ : Fin 1 ↦ r 0) = r := by ext i; fin_cases i; rfl
    have hd_eq : (fun _ : Fin 1 ↦ d 0) = d := by ext i; fin_cases i; rfl
    rw [hr_eq, hd_eq] at hsm
    have hsp_pos : 0 < @metricSpread P (d 0) _ _ :=
      lt_of_lt_of_le zero_lt_one (@one_le_metricSpread P (d 0) _ _)
    have hlog_le : Real.logb 2 (@metricSpread P (d 0) _ _) ≤ Real.logb 2 Δ :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hsp_pos (hΔ 0)
    have hsum1 : ∑ i : Fin 1, @doublingDim P (d i) = @doublingDim P (d 0) := by simp
    rw [hsum1]
    have hB : 0 ≤ (288 * (1 + 1 / ε)) ^ (2 * @doublingDim P (d 0)) := by positivity
    have hL : 0 ≤ Real.logb 2 Δ + 4 := by
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        ((@one_le_metricSpread P (d 0) _ _).trans (hΔ 0))
      linarith
    calc (((productRangeQuery d (@NetTree.toBallTree P (d 0) S T) q r ε).heapOps +
            (productRangeQuery d (@NetTree.toBallTree P (d 0) S T) q r ε).distChecks : ℕ) : ℝ)
        ≤ 12 * (288 * (1 + 1 / ε)) ^ (2 * @doublingDim P (d 0)) *
            (Real.logb 2 (@metricSpread P (d 0) _ _) + 4) := hsm.2.2.2.2.2
      _ ≤ 12 * (288 * (1 + 1 / ε)) ^ (2 * @doublingDim P (d 0)) * (Real.logb 2 Δ + 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 24 * (288 * (1 + 1 / ε)) ^ (2 * @doublingDim P (d 0)) * (Real.logb 2 Δ + 4) := by
          have : 0 ≤ (288 * (1 + 1 / ε)) ^ (2 * @doublingDim P (d 0)) * (Real.logb 2 Δ + 4) := by
            positivity
          linarith
  | m + 1, d, S, .layer _ primary aux, q, r, hr, ε, hε, Δ, hΔ => by
    classical
    rw [queryGreedyRangeTree_layer]
    dsimp only
    let bt := @NetTree.toBallTree P (d 0) S primary
    let res₀ := productRangeQuery (fun _ : Fin 1 ↦ d 0) bt q (fun _ ↦ r 0) ε
    set B : ℝ := 288 * (1 + 1 / ε)
    set δ₀ : ℝ := @doublingDim P (d 0)
    set δTail : ℝ := ∑ j : Fin (m + 1), @doublingDim P (Fin.tail d j)
    set L : ℝ := Real.logb 2 Δ + 4
    have hδ_split : ∑ i : Fin (m + 2), @doublingDim P (d i) = δ₀ + δTail := by
      rw [Fin.sum_univ_succ]; rfl
    have hsm := singleMetricQuery_bounds (d 0) primary q (hr 0) hε
    have hB_ge : 288 ≤ B := by dsimp [B]; nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hε]
    have hδ₀_ge1 : 1 ≤ δ₀ := @one_le_doublingDim P (d 0) _ _
    have hδTail_ge1 : 1 ≤ δTail := by
      have h1 : (1 : ℝ) ≤ @doublingDim P (Fin.tail d 0) := @one_le_doublingDim P (Fin.tail d 0) _ _
      exact h1.trans (Finset.single_le_sum
        (fun j _ ↦ @doublingDim_nonneg P (Fin.tail d j) _ _) (Finset.mem_univ 0))
    have hL_pos : 0 ≤ L := by
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        ((@one_le_metricSpread P (d 0) _ _).trans (hΔ 0))
      dsimp [L]; linarith
    have hsp_pos : 0 < @metricSpread P (d 0) _ _ :=
      lt_of_lt_of_le zero_lt_one (@one_le_metricSpread P (d 0) _ _)
    have hlog_le : Real.logb 2 (@metricSpread P (d 0) _ _) ≤ Real.logb 2 Δ :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hsp_pos (hΔ 0)
    have hwork0 : ((res₀.heapOps + res₀.distChecks : ℕ) : ℝ) ≤ 12 * B ^ (2 * δ₀) * L :=
      hsm.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left (by dsimp [L]; linarith) (by positivity))
    have hout0_len : (res₀.outNodes.length : ℝ) ≤ B ^ δ₀ := by
      have h1 : (256 * (1 + 1 / ε)) ^ δ₀ ≤ B ^ δ₀ :=
        Real.rpow_le_rpow (by positivity)
          (by dsimp [B]; nlinarith [div_pos (by norm_num : (0 : ℝ) < 1) hε]) (by linarith)
      exact hsm.2.2.2.2.1.trans h1
    -- Sum of recursive searchWork over `res₀.outNodes`.
    let stepRes : BallTree P → RangeQueryResult P := fun u ↦
      @dite _ (u ∈ bt.subtrees) (Classical.propDecidable _)
        (fun hu ↦ queryGreedyRangeTree (aux u hu) q (Fin.tail r) ε)
        (fun _ ↦ { outNodes := [], searchWork := 0 })
    have hsub_each : ∀ u ∈ res₀.outNodes,
        ((stepRes u).searchWork : ℝ) ≤ 24 * B ^ (2 * δTail) * L := by
      intro u hu₀
      have hu_sub : u ∈ bt.subtrees := hsm.1 u hu₀
      dsimp [stepRes]
      simp only [hu_sub, ↓reduceDIte]
      exact queryGreedyRangeTree_searchWork_le (aux u hu_sub) q (Fin.tail r)
        (fun j ↦ hr j.succ) hε Δ (fun j ↦ hΔ j.succ)
    have hsum_le : ∀ (K : List (BallTree P)) (f : BallTree P → ℕ) (M : ℝ),
        (∀ u ∈ K, (f u : ℝ) ≤ M) → (((K.map f).sum : ℕ) : ℝ) ≤ (K.length : ℝ) * M := by
      intro K f M hM
      induction K with
      | nil => simp
      | cons a as ih =>
        have h1 := hM a (List.mem_cons_self ..)
        have h2 := ih (fun u hu ↦ hM u (List.mem_cons_of_mem _ hu))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
    have hsub_sum :
        ((((res₀.outNodes.map stepRes).map RangeQueryResult.searchWork).sum : ℕ) : ℝ) ≤
        B ^ δ₀ * (24 * B ^ (2 * δTail) * L) := by
      rw [List.map_map]
      have h1 := hsum_le res₀.outNodes _ (24 * B ^ (2 * δTail) * L) hsub_each
      exact h1.trans (mul_le_mul_of_nonneg_right hout0_len (by positivity))
    -- Combine `12 * B^(2 δ₀) * L + 24 * B^(δ₀ + 2 δTail) * L ≤ 24 * B^(2 (δ₀ + δTail)) * L`.
    have hB_tail : 2 ≤ B ^ (2 * δTail) := by
      have h1 : (288 : ℝ) ^ (1 : ℝ) ≤ B ^ (2 * δTail) :=
        (Real.rpow_le_rpow (by norm_num) hB_ge (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
      rw [Real.rpow_one] at h1; linarith
    have hB_0 : 2 ≤ B ^ δ₀ := by
      have h1 : (288 : ℝ) ^ (1 : ℝ) ≤ B ^ δ₀ :=
        (Real.rpow_le_rpow (by norm_num) hB_ge (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hδ₀_ge1)
      rw [Real.rpow_one] at h1; linarith
    have hpow_tot : B ^ (2 * (δ₀ + δTail)) = B ^ (2 * δ₀) * B ^ (2 * δTail) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have hpow_mid : B ^ (2 * (δ₀ + δTail)) = B ^ δ₀ * B ^ δ₀ * B ^ (2 * δTail) := by
      rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; congr 1; ring
    have hterm1 : 12 * B ^ (2 * δ₀) ≤ 6 * B ^ (2 * (δ₀ + δTail)) := by
      rw [hpow_tot]
      have h0 : 0 ≤ B ^ (2 * δ₀) := by positivity
      nlinarith
    have hterm2 : 24 * B ^ δ₀ * B ^ (2 * δTail) ≤ 12 * B ^ (2 * (δ₀ + δTail)) := by
      rw [hpow_mid]
      have h0 : 0 ≤ B ^ δ₀ * B ^ (2 * δTail) := by positivity
      nlinarith
    rw [hδ_split, Nat.cast_add]
    calc ((res₀.heapOps + res₀.distChecks : ℕ) : ℝ) +
          ((((res₀.outNodes.map stepRes).map RangeQueryResult.searchWork).sum : ℕ) : ℝ)
        ≤ 12 * B ^ (2 * δ₀) * L + B ^ δ₀ * (24 * B ^ (2 * δTail) * L) := by linarith
      _ = (12 * B ^ (2 * δ₀) + 24 * B ^ δ₀ * B ^ (2 * δTail)) * L := by ring
      _ ≤ (24 * B ^ (2 * (δ₀ + δTail))) * L :=
          mul_le_mul_of_nonneg_right
            (by have : 0 ≤ B ^ (2 * (δ₀ + δTail)) := (by positivity); linarith) hL_pos
      _ = 24 * B ^ (2 * (δ₀ + δTail)) * L := by ring

/-- **Theorem 3.2 (`main.tex:415-417`)**:
An `(m + 1)`-metric product range query on a greedy range tree runs in total time
`24 * (288 * (1 + 1 / ε)) ^ (2 * δ) * (log₂ Δ + 4) + k = (2 + 1/ε)^{O(δ)} log Δ + k`,
where `δ = ∑ i, δ_i`, `Δ = max_i Δ_i`, and `k = outputPoints.card` is the exact output size. -/
public theorem queryGreedyRangeTree_time_le {P : Type*} [Fintype P] [Nontrivial P] [DecidableEq P]
    {m : ℕ} {d : Fin (m + 1) → MetricSpace P} {S : Finset P}
    (grt : GreedyRangeTree P m d S) (q : P) (r : Fin (m + 1) → ℝ)
    (hr : ∀ i : Fin (m + 1), 0 < r i) {ε : ℝ} (hε : 0 < ε) :
    let δ := ∑ i : Fin (m + 1), @doublingDim P (d i)
    let Δ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)
    let res := queryGreedyRangeTree grt q r ε
    (res.totalWork : ℝ) ≤
      24 * (288 * (1 + 1 / ε)) ^ (2 * δ) * (Real.logb 2 Δ + 4) + (res.outputPoints.card : ℝ) := by
  dsimp only
  have hcorr := queryGreedyRangeTree_correct grt q r (fun i ↦ (hr i).le) hε.le
  have hsw := queryGreedyRangeTree_searchWork_le grt q r hr hε
    (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _))
    (fun i ↦ Finset.le_sup' (fun j : Fin (m + 1) ↦ @metricSpread P (d j) _ _) (Finset.mem_univ i))
  have htot : ((queryGreedyRangeTree grt q r ε).totalWork : ℝ) =
      ((queryGreedyRangeTree grt q r ε).searchWork : ℝ) +
      ((queryGreedyRangeTree grt q r ε).outputSize : ℝ) := by
    dsimp [RangeQueryResult.totalWork]; push_cast; ring
  have hout : ((queryGreedyRangeTree grt q r ε).outputSize : ℝ) =
      ((queryGreedyRangeTree grt q r ε).outputPoints.card : ℝ) := by
    exact_mod_cast hcorr.2.2.2.symm
  rw [htot, hout]
  linarith

/-- **Theorem 3.2 (diameter-doubling form)**:
Same query time bound parameterized by `δ = ∑ i, diamDoublingDim (d i)`. -/
public theorem queryGreedyRangeTree_time_le_diam {P : Type*} [Fintype P] [Nontrivial P]
    [DecidableEq P] {m : ℕ} {d : Fin (m + 1) → MetricSpace P} {S : Finset P}
    (grt : GreedyRangeTree P m d S) (q : P) (r : Fin (m + 1) → ℝ)
    (hr : ∀ i : Fin (m + 1), 0 < r i) {ε : ℝ} (hε : 0 < ε) :
    let δ := ∑ i : Fin (m + 1), @diamDoublingDim P (d i)
    let Δ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) ↦ @metricSpread P (d i) _ _)
    let res := queryGreedyRangeTree grt q r ε
    (res.totalWork : ℝ) ≤
      24 * (288 * (1 + 1 / ε)) ^ (4 * δ) * (Real.logb 2 Δ + 4) + (res.outputPoints.card : ℝ) := by
  dsimp only
  have hbase := queryGreedyRangeTree_time_le grt q r hr hε
  have hdim : ∑ i : Fin (m + 1), @doublingDim P (d i) ≤
      2 * ∑ i : Fin (m + 1), @diamDoublingDim P (d i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ @doublingDim_le_two_mul_diamDoublingDim P (d i) _ _
  have hB : 1 ≤ 288 * (1 + 1 / ε) := by nlinarith [div_pos (one_pos : (0 : ℝ) < 1) hε]
  have hpow := Real.rpow_le_rpow_of_exponent_le hB
    (show 2 * ∑ i : Fin (m + 1), @doublingDim P (d i) ≤
      4 * ∑ i : Fin (m + 1), @diamDoublingDim P (d i) by linarith)
  have hlog := (one_le_sup_metricSpread_add_four d).2
  nlinarith

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

/-- **Intended-domain joint non-vacuity witness for Theorems 3.1, 3.2, 4.1, and 4.2**:
Constructs a concrete 4-point space `Fin 4` with two distinct non-uniform metrics `d₀ ≠ d₁`
(`1 < metricSpread` and `1 ≤ doublingDim` for both), asymmetric query radii `r = ![2, 4]`
(`A = 2 > 1`), `ε = 1 / 2`, and query `q = 0`, verifying that both the `GreedyRangeTree` and the
single-tree `prodMetric` pipelines satisfy all headline hypotheses and theorems simultaneously
and return non-empty strict subsets (`0 ∈ out`, `3 ∉ out`). -/
public theorem intended_domain_joint_witness :
    ∃ (d : Fin 2 → MetricSpace (Fin 4)) (q : Fin 4) (r : Fin 2 → ℝ) (ε : ℝ),
      (∃ x y : Fin 4, @dist (Fin 4) (d 0).toDist x y ≠ @dist (Fin 4) (d 1).toDist x y) ∧
      (∀ i : Fin 2, 1 < @metricSpread (Fin 4) (d i) _ _ ∧ 1 ≤ @doublingDim (Fin 4) (d i)) ∧
      (∀ i : Fin 2, 0 < r i) ∧
      1 < Finset.univ.sup' Finset.univ_nonempty r / Finset.univ.inf' Finset.univ_nonempty r ∧
      0 < ε ∧
      let grt := (buildGreedyRangeTree d Finset.univ Finset.univ_nonempty).1
      let gres := queryGreedyRangeTree grt q r ε
      IsApproxProductRangeOutput d Finset.univ q r ε gres.outputPoints ∧
      (0 : Fin 4) ∈ gres.outputPoints ∧ (3 : Fin 4) ∉ gres.outputPoints ∧
      let st := (@buildNetTree (Fin 4) (prodMetric d) _ Finset.univ Finset.univ_nonempty).1
      let sres := productRangeQuery d (@NetTree.toBallTree (Fin 4) (prodMetric d) Finset.univ st)
        q r ε
      IsApproxProductRangeOutput d Finset.univ q r ε sres.outputPoints ∧
      (0 : Fin 4) ∈ sres.outputPoints ∧ (3 : Fin 4) ∉ sres.outputPoints := by
  let c₀ : Fin 4 → ℝ := ![0, 1, 4, 5]
  let c₁ : Fin 4 → ℝ := ![0, 3, 1, 7]
  have hinj₀ : Function.Injective c₀ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [c₀] at hab ⊢
  have hinj₁ : Function.Injective c₁ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [c₁] at hab ⊢
  let d₀ : MetricSpace (Fin 4) := MetricSpace.induced c₀ hinj₀ inferInstance
  let d₁ : MetricSpace (Fin 4) := MetricSpace.induced c₁ hinj₁ inferInstance
  let d : Fin 2 → MetricSpace (Fin 4) := ![d₀, d₁]
  let r : Fin 2 → ℝ := ![2, 4]
  have hd0_val : ∀ a b : Fin 4, @dist (Fin 4) (d 0).toDist a b = |c₀ a - c₀ b| := fun _ _ ↦ rfl
  have hd1_val : ∀ a b : Fin 4, @dist (Fin 4) (d 1).toDist a b = |c₁ a - c₁ b| := fun _ _ ↦ rfl
  have hsp0 : 1 < @metricSpread (Fin 4) (d 0) _ _ := by
    rw [metricSpread_eq]
    have hmin_pos : 0 < @minPairwiseDist (Fin 4) (d 0) _ _ := @minPairwiseDist_pos (Fin 4) (d 0) _ _
    have hmin_le : @minPairwiseDist (Fin 4) (d 0) _ _ ≤ 1 := by
      calc @minPairwiseDist (Fin 4) (d 0) _ _ ≤ @dist (Fin 4) (d 0).toDist 0 1 :=
            @minPairwiseDist_le_dist (Fin 4) (d 0) _ _ 0 1 (by decide)
        _ = 1 := by rw [hd0_val]; simp [c₀]
    have hdiam_ge : 5 ≤ @metricDiam (Fin 4) (d 0) _ _ := by
      calc (5 : ℝ) = @dist (Fin 4) (d 0).toDist 0 3 := by rw [hd0_val]; simp [c₀]
        _ ≤ @metricDiam (Fin 4) (d 0) _ _ := @dist_le_metricDiam (Fin 4) (d 0) _ _ 0 3
    rw [one_lt_div hmin_pos]; linarith
  have hsp1 : 1 < @metricSpread (Fin 4) (d 1) _ _ := by
    rw [metricSpread_eq]
    have hmin_pos : 0 < @minPairwiseDist (Fin 4) (d 1) _ _ := @minPairwiseDist_pos (Fin 4) (d 1) _ _
    have hmin_le : @minPairwiseDist (Fin 4) (d 1) _ _ ≤ 1 := by
      calc @minPairwiseDist (Fin 4) (d 1) _ _ ≤ @dist (Fin 4) (d 1).toDist 0 2 :=
            @minPairwiseDist_le_dist (Fin 4) (d 1) _ _ 0 2 (by decide)
        _ = 1 := by rw [hd1_val]; simp [c₁]
    have hdiam_ge : 7 ≤ @metricDiam (Fin 4) (d 1) _ _ := by
      calc (7 : ℝ) = @dist (Fin 4) (d 1).toDist 0 3 := by rw [hd1_val]; simp [c₁]
        _ ≤ @metricDiam (Fin 4) (d 1) _ _ := @dist_le_metricDiam (Fin 4) (d 1) _ _ 0 3
    rw [one_lt_div hmin_pos]; linarith
  have hr_pos : ∀ i : Fin 2, 0 < r i := fun i ↦ by fin_cases i <;> simp [r]
  have hA_gt1 : 1 < Finset.univ.sup' Finset.univ_nonempty r /
      Finset.univ.inf' Finset.univ_nonempty r := by
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty r ≤ 2 :=
      (Finset.inf'_le r (Finset.mem_univ (0 : Fin 2))).trans (by simp [r])
    have hsup_ge : 4 ≤ Finset.univ.sup' Finset.univ_nonempty r :=
      (by simp [r] : (4 : ℝ) ≤ r 1).trans (Finset.le_sup' r (Finset.mem_univ (1 : Fin 2)))
    have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty r := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
      exact hi ▸ hr_pos i
    rw [one_lt_div hinf_pos]; linarith
  have h0_exact : (0 : Fin 4) ∈ exactProductRange d Finset.univ 0 r := by
    rw [mem_exactProductRange]
    refine ⟨Finset.mem_univ 0, fun i ↦ ?_⟩
    rw [@dist_self (Fin 4) (d i).toPseudoMetricSpace]
    exact (hr_pos i).le
  have h3_not_approx : (3 : Fin 4) ∉ approxProductRange d Finset.univ 0 r (1 / 2) := by
    intro h
    have h0 := ((mem_approxProductRange d Finset.univ 0 r (1 / 2) 3).1 h).2 0
    rw [hd0_val] at h0
    simp [c₀, r] at h0
    norm_num at h0
  refine ⟨d, 0, r, 1 / 2, ?_, ?_, hr_pos, hA_gt1, by norm_num, ?_⟩
  · refine ⟨0, 1, ?_⟩
    rw [hd0_val, hd1_val]; simp [c₀, c₁]
  · intro i
    fin_cases i
    · exact ⟨hsp0, @one_le_doublingDim (Fin 4) (d 0) _ _⟩
    · exact ⟨hsp1, @one_le_doublingDim (Fin 4) (d 1) _ _⟩
  · dsimp only
    set grt := (buildGreedyRangeTree d Finset.univ Finset.univ_nonempty).1
    set gres := queryGreedyRangeTree grt 0 r (1 / 2)
    have hgcorr :=
      (queryGreedyRangeTree_correct grt 0 r (fun i ↦ (hr_pos i).le) (ε := 1 / 2)
        (by norm_num)).2.2.1
    have hg_iff := (isApproxProductRangeOutput_iff ..).1 hgcorr
    set st := (@buildNetTree (Fin 4) (prodMetric d) _ Finset.univ Finset.univ_nonempty).1
    set sres := productRangeQuery d (@NetTree.toBallTree (Fin 4) (prodMetric d) Finset.univ st)
      0 r (1 / 2)
    have hscorr := (productRangeQuery_correct d
      (@NetTree.toBallTree (Fin 4) (prodMetric d) Finset.univ st)
      (@NetTree.toBallTree_nodup (Fin 4) (prodMetric d) Finset.univ st)
      (fun u hu x hx i ↦ by
        have h1 := ((@BallTree.isGreedyBallTree_iff (Fin 4) (prodMetric d) _).1
          (@NetTree.toBallTree_isGreedyBallTree (Fin 4) (prodMetric d) Finset.univ st)).2 u hu
        exact (dist_le_dist_prodMetric d i u.pt x).trans (h1.2.2.1 x hx))
      0 r (fun i ↦ (hr_pos i).le) (ε := 1 / 2) (by norm_num)).2.2.1
    rw [@NetTree.toBallTree_pts (Fin 4) (prodMetric d) _ Finset.univ st] at hscorr
    have hs_iff := (isApproxProductRangeOutput_iff ..).1 hscorr
    refine ⟨hgcorr, hg_iff.1 h0_exact, fun h3 ↦ h3_not_approx (hg_iff.2 h3),
      hscorr, hs_iff.1 h0_exact, fun h3 ↦ h3_not_approx (hs_iff.2 h3)⟩

end Papers.arxiv_2603_22500
