module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Jonathan Conroy, Arnold
   Filtser, "Dynamic Light Spanners in Doubling Metrics", arXiv:2603.23490,
   https://arxiv.org/abs/2603.23490. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23490.FastDistOracle

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Dynamic Updates and Main Theorem (Section 4 and Theorem 1.2)

This module completes the formalization of Sujoy Bhore, Jonathan Conroy, and Arnold Filtser,
*Dynamic Light Spanners in Doubling Metrics* (`arXiv:2603.23490`):

* **Lemma 4.1 (`lem:basic-runtime`)**: `lemma_basic_runtime` — bounds the non-oracle work and the
  number of `distStar` queries made by `RecourseDS.insert` / `RecourseDS.delete`.
* `FastDS`, `updateDistEstimates` (`fig:update-dists`), `recomputeFast` (`fig:recompute-fast`),
  `FastDS.insertFast`, `FastDS.deleteFast`.
* **Lemma 4.3 (`lem:dist-fast`)**: `lemma_dist_fast` — explicit `(ε⁻¹ · (k + 1))^{O(d)}` step
  bound for `updateDistEstimates`.
* **Lemma 4.4 (`lem:dist-correct`)**: `lemma_dist_correct` — correctness of `estStar` (coarse) and
  `estLight` (exact-range) estimates after `updateDistEstimates(x, i)`.
* **Lemma 4.5 (`lem:fast-invariants`)**: `FastDS.insertFast_valid`, `FastDS.deleteFast_valid`,
  `FastDS.insertFast_cost_le`, `FastDS.deleteFast_cost_le`.
* **Theorem 1.2 (`thm:main`)**: `dynamic_light_spanner_main` — fully dynamic `(1 + ε)`-spanner of
  lightness `≤ (160000 / min ε 1)^{22 d}` and explicit worst-case update time
  `≤ (10¹² · ((⌈log₂ ⌈Φ⌉⌉ + 1) / min ε 1))^{5 d + 2}` for all `ε > 0`, `Φ > 0`, and any
  insertion/deletion sequence preserving `(1, Φ)`-boundedness.
* **Non-degenerate intended-domain witness**: `dynamic_light_spanner_real_witness` on `ℝ`
  (`HasDoublingDim ℝ 1`, `ε = 1 / 2`, `Φ = 8`, concrete insertion/deletion sequence).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2603_23490

/-! ### Lemma 4.1: Basic Runtime Reduction to `distStar` Queries (`lem:basic-runtime`) -/

section BasicRuntime

variable {X : Type*} [MetricSpace X]

/-- **Lemma 4.1 (`lem:basic-runtime`)**: for a valid `RecourseDS`, each `insert` (when the updated
set remains `(1, 2^k)`-bounded) or `delete` updates the net tree and discovers all local edges in
`O((k + 1) · (512 · (max c_ε 2 + 4))^{2d})` steps (`ε^{-O(d)} · (k + 1)`), and queries `distStar`
only on a finite set `E_qry` of at most `(k + 1) · (128 · c_ε)^{2d}` edges covering all scale-`i`
edges of `S_new` in `B(x, 4 · 2^i)`. -/
theorem lemma_basic_runtime [DecidableEq X] {d k : ℕ} (hd : HasDoublingDim X d)
    {ε : ℝ} (hε : 0 < ε) (ds : RecourseDS X k ε) (hval : ds.Valid) (x : X) :
    (IsBoundedPointSet (Insert.insert x ds.points) 1 ((2 : ℝ) ^ k) →
      ∃ (overheadCost : ℕ) (E_qry : Finset (Sym2 X)),
        (∀ ⦃u v : X⦄, (ds.insert x).sparse.Adj u v →
          dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v →
          dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v → s(u, v) ∈ E_qry) ∧
        (E_qry.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (128 * netSpannerConst ε) ^ (2 * d) ∧
        (overheadCost : ℝ) ≤
          4 * ((k + 1 : ℕ) : ℝ) * ((512 * max (netSpannerConst ε) 2) ^ (2 * d) + 1)) ∧
    (∃ (overheadCost : ℕ) (E_qry : Finset (Sym2 X)),
      (∀ ⦃u v : X⦄, (ds.delete x).sparse.Adj u v →
        dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v →
        dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v → s(u, v) ∈ E_qry) ∧
      (E_qry.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (128 * netSpannerConst ε) ^ (2 * d) ∧
      (overheadCost : ℝ) ≤
        4 * ((k + 1 : ℕ) : ℝ) * ((512 * (max (netSpannerConst ε) 2 + 4)) ^ (2 * d) + 1)) := by
  have hc4 : 4 < netSpannerConst ε := four_lt_netSpannerConst hε
  have hr2 : (2 : ℝ) ≤ 4 * max (netSpannerConst ε) 2 := by
    have := le_max_right (netSpannerConst ε) 2; linarith
  constructor
  · intro hbnd
    have hnet' := ds.net.insertPoint_valid hbnd
    have hbnd_ins : IsBoundedPointSet (ds.insert x).net.hier.points 1 ((2 : ℝ) ^ k) := by
      change IsBoundedPointSet (ds.insert x).points 1 ((2 : ℝ) ^ k)
      rwa [ds.insert_points]
    obtain ⟨E_qry, hmem, hcard⟩ :=
      RecourseDS.card_local_netTreeSpanner_edges_le hd (ds.insert x).net.hier hε hbnd_ins x
    let q := (ds.net.insertPoint x).1.topDownBallQuery x (4 * max (netSpannerConst ε) 2)
    refine ⟨(ds.net.insertPoint x).2 + q.2, E_qry, hmem, hcard, ?_⟩
    have hc1 := ds.net.insertPoint_cost hd hval.1 x
    have hc2 := NetTreeDS.topDownBallQuery_cost hd hnet' x hr2
    have h1 : (128 * max (netSpannerConst ε) 2) ^ d ≤
        (512 * max (netSpannerConst ε) 2) ^ (2 * d) := by
      have hge1 : (1 : ℝ) ≤ 512 * max (netSpannerConst ε) 2 := by
        have := le_max_right (netSpannerConst ε) 2; linarith
      exact (pow_le_pow_left₀ (by positivity)
          (by linarith [le_max_right (netSpannerConst ε) 2]) d).trans
        (pow_le_pow_right₀ hge1 (by omega : d ≤ 2 * d))
    have h2 : (128 * (4 * max (netSpannerConst ε) 2)) ^ d ≤
        (512 * max (netSpannerConst ε) 2) ^ (2 * d) := by
      have heq : 128 * (4 * max (netSpannerConst ε) 2) = 512 * max (netSpannerConst ε) 2 := by ring
      rw [heq]
      have hge1 : (1 : ℝ) ≤ 512 * max (netSpannerConst ε) 2 := by
        have := le_max_right (netSpannerConst ε) 2; linarith
      exact pow_le_pow_right₀ hge1 (by omega : d ≤ 2 * d)
    have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_add]
    have hq1 : ((ds.net.insertPoint x).2 : ℝ) ≤
        2 * ((k + 1 : ℕ) : ℝ) * ((512 * max (netSpannerConst ε) 2) ^ (2 * d) + 1) :=
      hc1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hq2 : (q.2 : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * ((512 * max (netSpannerConst ε) 2) ^ (2 * d) + 1) :=
      hc2.trans (mul_le_mul_of_nonneg_left (by linarith) hk_nn)
    have hterm_nn :
        (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((512 * max (netSpannerConst ε) 2) ^ (2 * d) + 1) :=
      by positivity
    linarith
  · have hnet' := ds.net.deletePoint_valid hval.1 x
    have hbnd_del : IsBoundedPointSet (ds.delete x).net.hier.points 1 ((2 : ℝ) ^ k) := by
      change IsBoundedPointSet (ds.delete x).points 1 ((2 : ℝ) ^ k)
      rw [ds.delete_points]
      exact ⟨fun u hu v hv hne ↦ hval.1.1.1 u (Finset.mem_of_mem_erase hu) v
          (Finset.mem_of_mem_erase hv) hne,
        fun u hu v hv ↦ hval.1.1.2 u (Finset.mem_of_mem_erase hu) v
          (Finset.mem_of_mem_erase hv)⟩
    obtain ⟨E_qry, hmem, hcard⟩ :=
      RecourseDS.card_local_netTreeSpanner_edges_le hd (ds.delete x).net.hier hε hbnd_del x
    let q := (ds.net.deletePoint x).1.topDownBallQuery x (4 * max (netSpannerConst ε) 2)
    refine ⟨(ds.net.deletePoint x).2 + q.2, E_qry, hmem, hcard, ?_⟩
    have hc1 := ds.net.deletePoint_cost hd hval.1 x
    have hc2 := NetTreeDS.topDownBallQuery_cost hd hnet' x hr2
    have hmax_le : 128 * (max (netSpannerConst ε) 2 + 4) ≤
        512 * (max (netSpannerConst ε) 2 + 4) := by
      have := le_max_right (netSpannerConst ε) 2; linarith
    have hmax_ge1 : (1 : ℝ) ≤ 512 * (max (netSpannerConst ε) 2 + 4) := by
      have := le_max_right (netSpannerConst ε) 2; linarith
    have h1 : (128 * (max (netSpannerConst ε) 2 + 4)) ^ (2 * d) ≤
        (512 * (max (netSpannerConst ε) 2 + 4)) ^ (2 * d) :=
      pow_le_pow_left₀ (by have := le_max_right (netSpannerConst ε) 2; positivity) hmax_le _
    have h2 : (128 * (4 * max (netSpannerConst ε) 2)) ^ d ≤
        (512 * (max (netSpannerConst ε) 2 + 4)) ^ (2 * d) := by
      have hbase : 128 * (4 * max (netSpannerConst ε) 2) ≤
          512 * (max (netSpannerConst ε) 2 + 4) := by linarith
      have hnn : (0 : ℝ) ≤ 128 * (4 * max (netSpannerConst ε) 2) := by
        have := le_max_right (netSpannerConst ε) 2; positivity
      exact (pow_le_pow_left₀ hnn hbase d).trans
        (pow_le_pow_right₀ hmax_ge1 (by omega : d ≤ 2 * d))
    have hk_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_add]
    have hq1 : ((ds.net.deletePoint x).2 : ℝ) ≤
        2 * ((k + 1 : ℕ) : ℝ) * ((512 * (max (netSpannerConst ε) 2 + 4)) ^ (2 * d) + 1) :=
      hc1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hq2 : (q.2 : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * ((512 * (max (netSpannerConst ε) 2 + 4)) ^ (2 * d) + 1) :=
      hc2.trans (mul_le_mul_of_nonneg_left (by linarith) hk_nn)
    have hterm_nn :
        (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((512 * (max (netSpannerConst ε) 2 + 4)) ^ (2 * d) + 1) := by
      have := le_max_right (netSpannerConst ε) 2; positivity
    linarith

end BasicRuntime

/-! ### Fast Dynamic Data Structure `FastDS` and `updateDistEstimates` (Section 4) -/

section FastAlgorithm

/-- Fast dynamic light spanner data structure of Section 4 (`\DS`): maintains a dynamic net tree
supporting both `S` (`ε`-net-tree spanner) and `S_small` (`ε_small`-net-tree spanner), the light
spanner `L`, and approximate distance tables `estStar` (`\tilde{\delta}^*`) and `estLight`
(`\tilde{\delta}_L`). -/
structure FastDS (X : Type*) [MetricSpace X] (k : ℕ) (ε : ℝ) where
  /-- Dynamic net tree `DS.N` supporting expanded ball queries at parameter `ε_small / 20`. -/
  net : NetTreeDS X k (2 * netSpannerConst (epsSmall k ε / 20))
  /-- Maintained delayed-greedy light spanner `DS.L`. -/
  light : SimpleGraph X
  /-- Maintained coarse `(1 + κ · i · ε_small)`-approx of `distStar` on `S_small` edges. -/
  estStar : X → X → ℝ≥0∞
  /-- Maintained `(1 + κ · (s + 2) · ε_small)`-approx of `geoDist L` on `S_small` edges. -/
  estLight : X → X → ℝ≥0∞

variable {X : Type*} [MetricSpace X]

namespace FastDS

variable {k : ℕ} {ε : ℝ}

/-- Active point set `DS.X`. -/
@[expose] def points (ds : FastDS X k ε) : Finset X :=
  ds.net.hier.points

/-- Underlying `ε`-net-tree spanner `DS.S`. -/
@[expose] def sparse (ds : FastDS X k ε) : SimpleGraph X :=
  netTreeSpanner ds.net.hier ε

/-- Fine `ε_small`-net-tree spanner `DS.S_small`. -/
@[expose] noncomputable def sparseSmall (ds : FastDS X k ε) : SimpleGraph X :=
  netTreeSpanner ds.net.hier (epsSmall k ε)

/-- Full invariant of `FastDS` (Section 4, lines 521–527): valid net tree, `L ≤ S`, Invariants
2.7 and 2.8, symmetric distance tables, coarse `(1 + κ · i · ε_small)`-approximation of `distStar`
for every `S_small`-edge of scale `i`, and `(1 + κ · (s + 2) · ε_small)`-approximation of
`geoDist L` for every `S_small`-edge of scale `s` with `s + 2 ≤ k`. -/
@[expose] def Valid (ds : FastDS X k ε) : Prop :=
  ds.net.Valid ∧
    ds.light ≤ ds.sparse ∧
    InvStretch ds.sparse ds.light ε ∧
    InvLight ds.light ε ∧
    (∀ u v, ds.estStar u v = ds.estStar v u) ∧
    (∀ u v, ds.estLight u v = ds.estLight v u) ∧
    (∀ ⦃u v : X⦄, ds.sparseSmall.Adj u v →
      IsCoarseApprox (1 + kappaConst * (edgeScale u v : ℝ) * epsSmall k ε)
        (dist u v) (distStar ds.light u v) (ds.estStar u v)) ∧
    (∀ ⦃u v : X⦄, ds.sparseSmall.Adj u v → edgeScale u v + 2 ≤ k →
      IsApprox (1 + kappaConst * ((edgeScale u v + 2 : ℕ) : ℝ) * epsSmall k ε)
        (geoDist ds.light u v) (ds.estLight u v))

/-- Initial empty `FastDS` (`X = ∅`, `L = ⊥`). -/
noncomputable def empty (k : ℕ) (ε : ℝ) : FastDS X k ε where
  net := NetTreeDS.empty k (2 * netSpannerConst (epsSmall k ε / 20))
  light := ⊥
  estStar := fun _ _ ↦ ⊤
  estLight := fun _ _ ↦ ⊤

theorem empty_points (k : ℕ) (ε : ℝ) : (empty (X := X) k ε).points = ∅ :=
  NetTreeDS.empty_points k _

theorem valid_empty (k : ℕ) (ε : ℝ) : (empty (X := X) k ε).Valid := by
  have hempty : (empty (X := X) k ε).net.hier.points = ∅ := NetTreeDS.empty_points k _
  refine ⟨NetTreeDS.valid_empty k _, bot_le, ?_, ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro u v hadj _
    exfalso
    have hu := (netTreeSpanner_adj_mem_points _ hadj).1
    rw [hempty] at hu; exact Finset.notMem_empty u hu
  · intro u v hadj; exact hadj.elim
  · intro u v hadj
    exfalso
    have hu := (netTreeSpanner_adj_mem_points _ hadj).1
    rw [hempty] at hu; exact Finset.notMem_empty u hu
  · intro u v hadj _
    exfalso
    have hu := (netTreeSpanner_adj_mem_points _ hadj).1
    rw [hempty] at hu; exact Finset.notMem_empty u hu

/-- **Explicit `DS.UpdateDistEstimates(x, i)`** (`fig:update-dists`): finds the sketch vertex set
`V(H) = N_{i'} ∩ B(x, 7 · 2^i)` via `topDownBallQuery`, updates `estLight` on scale-`(i - 2)` edges
of `S_small` inside `B(x, 4 · 2^i)`, and updates `estStar` on scale-`i` edges of `S_small` inside
`B(x, 4 · 2^i)`, returning `(estStar', estLight', stepCount)`. -/
noncomputable def updateDistEstimates [DecidableEq X]
    (net : NetTreeDS X k (2 * netSpannerConst (epsSmall k ε / 20)))
    (L : SimpleGraph X) (estStar estLight : X → X → ℝ≥0∞)
    (x : X) (i : Fin (k + 1)) :
    (X → X → ℝ≥0∞) × (X → X → ℝ≥0∞) × ℕ := by
  classical
  let Ssmall := netTreeSpanner net.hier (epsSmall k ε)
  let V := sketchVerts net.hier ε x i
  let ballCost := (net.topDownBallQuery x (112 * netSpannerConst (epsSmall k ε))).2
  let estVal : X → X → ℝ≥0∞ := fun u v ↦
    min (estimate net.hier L ε estLight x u v i).1 (estimate net.hier L ε estLight x v u i).1
  let estLight' : X → X → ℝ≥0∞ := fun u v ↦
    if Ssmall.Adj u v ∧ edgeScale u v + 2 = i.1 ∧
        dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1
    then estVal u v
    else estLight u v
  let estStar' : X → X → ℝ≥0∞ := fun u v ↦
    if Ssmall.Adj u v ∧ edgeScale u v = i.1 ∧
        dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1
    then estVal u v
    else estStar u v
  let stepCost := ballCost + V.card * V.card * (2 * (V.card ^ 3 + 1)) + 1
  exact (estStar', estLight', stepCost)

theorem updateDistEstimates_symm [DecidableEq X]
    (net : NetTreeDS X k (2 * netSpannerConst (epsSmall k ε / 20)))
    (L : SimpleGraph X) {estStar estLight : X → X → ℝ≥0∞}
    (hstar : ∀ u v, estStar u v = estStar v u) (hlight : ∀ u v, estLight u v = estLight v u)
    (x : X) (i : Fin (k + 1)) :
    (∀ u v, (updateDistEstimates net L estStar estLight x i).1 u v =
        (updateDistEstimates net L estStar estLight x i).1 v u) ∧
      (∀ u v, (updateDistEstimates net L estStar estLight x i).2.1 u v =
        (updateDistEstimates net L estStar estLight x i).2.1 v u) := by
  classical
  unfold updateDistEstimates
  dsimp only
  constructor
  · intro u v
    have hcond : ((netTreeSpanner net.hier (epsSmall k ε)).Adj u v ∧ edgeScale u v = i.1 ∧
        dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1) ↔
      ((netTreeSpanner net.hier (epsSmall k ε)).Adj v u ∧ edgeScale v u = i.1 ∧
        dist v x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist u x ≤ 4 * (2 : ℝ) ^ i.1) := by
      rw [(netTreeSpanner net.hier (epsSmall k ε)).adj_comm, edgeScale_comm]; tauto
    by_cases hc : (netTreeSpanner net.hier (epsSmall k ε)).Adj u v ∧ edgeScale u v = i.1 ∧
        dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1
    · have hc' := hcond.mp hc
      simp only [hc, hc', and_self, ↓reduceIte, min_comm]
    · have hc' : ¬ ((netTreeSpanner net.hier (epsSmall k ε)).Adj v u ∧ edgeScale v u = i.1 ∧
          dist v x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist u x ≤ 4 * (2 : ℝ) ^ i.1) :=
        fun h ↦ hc (hcond.mpr h)
      simp only [hc, hc', ↓reduceIte, hstar u v]
  · intro u v
    have hcond : ((netTreeSpanner net.hier (epsSmall k ε)).Adj u v ∧ edgeScale u v + 2 = i.1 ∧
        dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1) ↔
      ((netTreeSpanner net.hier (epsSmall k ε)).Adj v u ∧ edgeScale v u + 2 = i.1 ∧
        dist v x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist u x ≤ 4 * (2 : ℝ) ^ i.1) := by
      rw [(netTreeSpanner net.hier (epsSmall k ε)).adj_comm, edgeScale_comm]; tauto
    by_cases hc : (netTreeSpanner net.hier (epsSmall k ε)).Adj u v ∧ edgeScale u v + 2 = i.1 ∧
        dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1
    · have hc' := hcond.mp hc
      simp only [hc, hc', and_self, ↓reduceIte, min_comm]
    · have hc' : ¬ ((netTreeSpanner net.hier (epsSmall k ε)).Adj v u ∧ edgeScale v u + 2 = i.1 ∧
          dist v x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist u x ≤ 4 * (2 : ℝ) ^ i.1) :=
        fun h ↦ hc (hcond.mpr h)
      simp only [hc, hc', ↓reduceIte, hlight u v]

/-- Algebraic helper bounding `netSpannerConst (epsSmall k ε)` and
`netSpannerConst (epsSmall k ε / 20)` by `10^7 · ((k + 1) / ε)`. -/
private theorem netSpannerConst_epsSmall_bounds (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    netSpannerConst (epsSmall k ε) ≤ 240004 * (((k + 1 : ℕ) : ℝ) / ε) ∧
      netSpannerConst (epsSmall k ε / 20) ≤ 4800004 * (((k + 1 : ℕ) : ℝ) / ε) ∧
      (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ε := by
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have h1le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ε := (one_le_div hε0).mpr (by linarith)
  refine ⟨?_, ?_, h1le⟩
  · rw [netSpannerConst_eq, epsSmall_eq, kappaConst_eq]
    have hrew : 16 / (ε / (3 * 5000 * ((k + 1 : ℕ) : ℝ))) =
        240000 * (((k + 1 : ℕ) : ℝ) / ε) := by field_simp; ring
    rw [hrew]; linarith
  · rw [netSpannerConst_eq, epsSmall_eq, kappaConst_eq]
    have hrew : 16 / (ε / (3 * 5000 * ((k + 1 : ℕ) : ℝ)) / 20) =
        4800000 * (((k + 1 : ℕ) : ℝ) / ε) := by field_simp; ring
    rw [hrew]; linarith

/-- **Lemma 4.3 (`lem:dist-fast`)**: a single call `updateDistEstimates(x, i)` runs in at most
`7 · (k + 1) · (10¹⁰ · ((k + 1) / ε))^{5d}` steps (`(ε⁻¹ · log Φ)^{O(d)}`). -/
theorem lemma_dist_fast [DecidableEq X] {d : ℕ} (hd : HasDoublingDim X d)
    (net : NetTreeDS X k (2 * netSpannerConst (epsSmall k ε / 20))) (hnet : net.Valid)
    (L : SimpleGraph X) (estStar estLight : X → X → ℝ≥0∞)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (x : X) (i : Fin (k + 1)) :
    ((updateDistEstimates net L estStar estLight x i).2.2 : ℝ) ≤
      7 * ((k + 1 : ℕ) : ℝ) * ((10 : ℝ) ^ 10 * (((k + 1 : ℕ) : ℝ) / ε)) ^ (5 * d) := by
  unfold updateDistEstimates
  dsimp only
  set B : ℝ := (10 : ℝ) ^ 10 * (((k + 1 : ℕ) : ℝ) / ε)
  obtain ⟨hc1, _, h1le⟩ := netSpannerConst_epsSmall_bounds k hε0 hε4
  have hB1 : (1 : ℝ) ≤ B := by dsimp [B]; linarith
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hc_pos : 0 < netSpannerConst (epsSmall k ε) := by
    linarith [four_lt_netSpannerConst (epsSmall_pos k hε0)]
  have hr2 : (2 : ℝ) ≤ 112 * netSpannerConst (epsSmall k ε) := by
    linarith [four_lt_netSpannerConst (epsSmall_pos k hε0)]
  have hball := NetTreeDS.topDownBallQuery_cost hd hnet x hr2
  have hball_base : 128 * (112 * netSpannerConst (epsSmall k ε)) ≤ B := by
    dsimp [B]; linarith
  have hball_le :
      ((net.topDownBallQuery x (112 * netSpannerConst (epsSmall k ε))).2 : ℝ) ≤
        2 * ((k + 1 : ℕ) : ℝ) * B ^ (5 * d) := by
    have hp1 : (128 * (112 * netSpannerConst (epsSmall k ε))) ^ d ≤ B ^ d :=
      pow_le_pow_left₀ (by positivity) hball_base d
    have hp2 : B ^ d ≤ B ^ (5 * d) := pow_le_pow_right₀ hB1 (by omega : d ≤ 5 * d)
    have hp3 : (1 : ℝ) ≤ B ^ (5 * d) := one_le_pow₀ hB1
    refine hball.trans ?_
    have hmul := mul_le_mul_of_nonneg_left (show (128 * (112 * netSpannerConst (epsSmall k ε))) ^ d
        + 1 ≤ 2 * B ^ (5 * d) by linarith) (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
    linarith
  have hV_card : ((sketchVerts net.hier ε x i).card : ℝ) ≤ B ^ d := by
    refine (card_sketchVerts_le hd net.hier hε0 hε4 hnet.1 x i).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by dsimp [B]; linarith) d
  have hV_nn : (0 : ℝ) ≤ (sketchVerts net.hier ε x i).card := Nat.cast_nonneg _
  have hV2 : ((sketchVerts net.hier ε x i).card : ℝ) * ((sketchVerts net.hier ε x i).card : ℝ) ≤
      B ^ (2 * d) := by
    have hpow : B ^ d * B ^ d = B ^ (2 * d) := by rw [← pow_add, two_mul]
    rw [← hpow]; exact mul_le_mul hV_card hV_card hV_nn (by positivity)
  have hV3 : ((sketchVerts net.hier ε x i).card : ℝ) ^ 3 ≤ B ^ (3 * d) := by
    have hpow : (B ^ d) ^ 3 = B ^ (3 * d) := by rw [← pow_mul]; congr 1; ring
    rw [← hpow]; exact pow_le_pow_left₀ hV_nn hV_card 3
  have hscan_le :
      (((sketchVerts net.hier ε x i).card * (sketchVerts net.hier ε x i).card *
          (2 * ((sketchVerts net.hier ε x i).card ^ 3 + 1)) : ℕ) : ℝ) ≤
        4 * B ^ (5 * d) := by
    push_cast
    have h1 : (1 : ℝ) ≤ B ^ (3 * d) := one_le_pow₀ hB1
    have h2 : 2 * (((sketchVerts net.hier ε x i).card : ℝ) ^ 3 + 1) ≤ 4 * B ^ (3 * d) := by
      linarith
    have h3 : (((sketchVerts net.hier ε x i).card : ℝ) * ((sketchVerts net.hier ε x i).card : ℝ)) *
        (2 * (((sketchVerts net.hier ε x i).card : ℝ) ^ 3 + 1)) ≤
        B ^ (2 * d) * (4 * B ^ (3 * d)) :=
      mul_le_mul hV2 h2 (by positivity) (by positivity)
    have hpow : B ^ (2 * d) * (4 * B ^ (3 * d)) = 4 * B ^ (5 * d) := by
      have : B ^ (2 * d) * B ^ (3 * d) = B ^ (5 * d) := by rw [← pow_add]; congr 1; omega
      linarith
    linarith
  have hB5 : (1 : ℝ) ≤ B ^ (5 * d) := one_le_pow₀ hB1
  have h4k : 4 * B ^ (5 * d) + 1 ≤ 5 * ((k + 1 : ℕ) : ℝ) * B ^ (5 * d) := by nlinarith
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith

/-- Helper: coarse approximation transfers across `geoDist_edgesBelowScale_unchanged`. -/
private theorem isCoarseApprox_of_unchanged {r d₁ d₂ e : ℝ≥0∞} {αr rReal : ℝ}
    (hr : r = ENNReal.ofReal (2 * rReal))
    (hc : IsCoarseApprox αr rReal d₁ e)
    (hunch : d₂ = d₁ ∨ (r < d₂ ∧ r < d₁)) :
    IsCoarseApprox αr rReal d₂ e := by
  rcases hunch with rfl | ⟨hgt2, hgt1⟩
  · exact hc
  · rw [hr] at hgt2 hgt1
    refine ⟨fun hle ↦ (not_lt_of_ge hle hgt2).elim, fun _ ↦ hc.2 hgt1⟩

/-- Helper: monotone widening of `IsApprox` factor `α₁ ≤ α₂`. -/
private theorem isApprox_mono {α₁ α₂ : ℝ} {d e : ℝ≥0∞} (hle : α₁ ≤ α₂)
    (h : IsApprox α₁ d e) : IsApprox α₂ d e :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le)⟩

/-- Helper: monotone widening of `IsCoarseApprox` factor `α₁ ≤ α₂`. -/
private theorem isCoarseApprox_mono {α₁ α₂ r : ℝ} {d e : ℝ≥0∞} (hle : α₁ ≤ α₂)
    (h : IsCoarseApprox α₁ r d e) : IsCoarseApprox α₂ r d e :=
  ⟨fun hs ↦ isApprox_mono hle (h.1 hs), h.2⟩

/-- **Lemma 4.4 (`lem:dist-correct`)**: under the inductive hypotheses right before calling
`updateDistEstimates(x, i)` on `L`, after the call:
1. For every scale-`i` edge `(u, v)` of `S_small`, `estStar' u v` is a coarse
   `(1 + κ · i · ε_small)`-approximation of `distStar L u v`.
2. For every scale-`s` edge `(u, v)` of `S_small` with `s + 2 = i`, `estLight' u v` is a
   `(1 + κ · i · ε_small)`-approximation of `geoDist L u v`. -/
theorem lemma_dist_correct [DecidableEq X]
    {N_old : NetHierarchy X k} {L_old : SimpleGraph X}
    (net : NetTreeDS X k (2 * netSpannerConst (epsSmall k ε / 20))) (hnet : net.Valid)
    {L : SimpleGraph X} {estStar estLight estStar_old estLight_old : X → X → ℝ≥0∞}
    {x : X} {i : Fin (k + 1)}
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hbnd_old : IsBoundedPointSet N_old.points 1 ((2 : ℝ) ^ k))
    (hLold_S : L_old ≤ netTreeSpanner N_old ε)
    (hstretch_old : InvStretch (netTreeSpanner N_old ε) L_old ε)
    (hLS : L ≤ netTreeSpanner net.hier ε)
    (hdiff : LocalDiffAt L_old L x)
    (hSsmall_diff : ∀ ⦃u v : X⦄, (netTreeSpanner net.hier (epsSmall k ε)).Adj u v →
      ¬ (netTreeSpanner N_old (epsSmall k ε)).Adj u v →
      dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v)
    (hstretch_below : InvStretchBelow (netTreeSpanner net.hier ε) L ε i.1)
    (hlight_symm : ∀ a b, estLight a b = estLight b a)
    (hlight_prev : ∀ ⦃a b : X⦄, (netTreeSpanner net.hier (epsSmall k ε)).Adj a b →
      edgeScale a b + 3 ≤ i.1 →
      IsApprox (1 + kappaConst * ((i.1 - 1 : ℕ) : ℝ) * epsSmall k ε)
        (geoDist L a b) (estLight a b))
    (hstar_out : ∀ ⦃u v : X⦄, (netTreeSpanner net.hier (epsSmall k ε)).Adj u v →
      edgeScale u v = i.1 →
      ¬ (dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1) →
      estStar u v = estStar_old u v)
    (hlight_out : ∀ ⦃u v : X⦄, (netTreeSpanner net.hier (epsSmall k ε)).Adj u v →
      edgeScale u v + 2 = i.1 →
      ¬ (dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1) →
      estLight u v = estLight_old u v)
    (hstar_old : ∀ ⦃u v : X⦄, (netTreeSpanner N_old (epsSmall k ε)).Adj u v →
      IsCoarseApprox (1 + kappaConst * (edgeScale u v : ℝ) * epsSmall k ε)
        (dist u v) (distStar L_old u v) (estStar_old u v))
    (hlight_old : ∀ ⦃u v : X⦄, (netTreeSpanner N_old (epsSmall k ε)).Adj u v →
      edgeScale u v + 2 ≤ k →
      IsApprox (1 + kappaConst * ((edgeScale u v + 2 : ℕ) : ℝ) * epsSmall k ε)
        (geoDist L_old u v) (estLight_old u v)) :
    let res := updateDistEstimates net L estStar estLight x i
    (∀ ⦃u v : X⦄, (netTreeSpanner net.hier (epsSmall k ε)).Adj u v → edgeScale u v = i.1 →
      IsCoarseApprox (1 + kappaConst * (i.1 : ℝ) * epsSmall k ε)
        (dist u v) (distStar L u v) (res.1 u v)) ∧
    (∀ ⦃u v : X⦄, (netTreeSpanner net.hier (epsSmall k ε)).Adj u v → edgeScale u v + 2 = i.1 →
      IsApprox (1 + kappaConst * (i.1 : ℝ) * epsSmall k ε)
        (geoDist L u v) (res.2.1 u v)) := by
  classical
  intro res
  have hP_old : ∀ ⦃a b : X⦄, L_old.Adj a b → a ∈ N_old.points ∧ b ∈ N_old.points := fun _ _ h ↦
    netTreeSpanner_adj_mem_points N_old (hLold_S h)
  have hP_new : ∀ ⦃a b : X⦄, L.Adj a b → a ∈ net.hier.points ∧ b ∈ net.hier.points := fun _ _ h ↦
    netTreeSpanner_adj_mem_points net.hier (hLS h)
  constructor
  · -- Part 1: scale-`i` edges of `S_small` (`estStar`).
    intro u v huv hsc
    by_cases hin : dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1
    · obtain ⟨huV, hvV⟩ := mem_sketchVerts_of_sparseSmall_adj net.hier hε0 hε4 hnet.1 x i huv
        (by omega) hin.1 hin.2
      have hval : res.1 u v = (estimate net.hier L ε estLight x u v i).1 := by
        dsimp [res]; unfold updateDistEstimates; dsimp only
        have hc : (netTreeSpanner net.hier (epsSmall k ε)).Adj u v ∧ edgeScale u v = i.1 ∧
            dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1 :=
          ⟨huv, hsc, hin.1, hin.2⟩
        simp only [hc, and_self, ↓reduceIte]
        rw [estimate_comm net.hier L ε hlight_symm x i huV hvV, min_self]
      rw [hval]
      have hlem := lemma_estimate_correct net.hier hε0 hε4 hnet.1 hLS hstretch_below hlight_symm
        hlight_prev huv (by omega) (by omega) hin.1 hin.2
      simpa only [distStar_eq_geoDist, hsc] using hlem
    · have hval : res.1 u v = estStar_old u v := by
        have h1 : res.1 u v = estStar u v := by
          dsimp [res]; unfold updateDistEstimates; dsimp only
          have hnc : ¬ ((netTreeSpanner net.hier (epsSmall k ε)).Adj u v ∧ edgeScale u v = i.1 ∧
              dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1) := fun h ↦
            hin ⟨h.2.2.1, h.2.2.2⟩
          simp only [hnc, ↓reduceIte]
        exact h1.trans (hstar_out huv hsc hin)
      rw [hval]
      have huv_old : (netTreeSpanner N_old (epsSmall k ε)).Adj u v := by
        by_contra hnot
        have hloc := hSsmall_diff huv hnot
        rw [hsc] at hloc; exact hin hloc
      have hout : 4 * (2 : ℝ) ^ i.1 < dist u x ∨ 4 * (2 : ℝ) ^ i.1 < dist v x := by
        rw [not_and_or, not_le, not_le] at hin; exact hin
      have hunch := geoDist_edgesBelowScale_unchanged hP_old hP_new hdiff
        (hsc ▸ dist_le_two_pow_edgeScale u v) hout
      have hold := hstar_old huv_old
      rw [hsc] at hold
      have hsymm_unch : distStar L u v = distStar L_old u v ∨
          (ENNReal.ofReal (2 * dist u v) < distStar L u v ∧
           ENNReal.ofReal (2 * dist u v) < distStar L_old u v) := by
        rcases hunch with heq | ⟨h1, h2⟩
        · left; change geoDist (edgesBelowScale L (edgeScale u v)) u v =
            geoDist (edgesBelowScale L_old (edgeScale u v)) u v
          rw [hsc, heq]
        · right
          refine ⟨?_, ?_⟩
          · change _ < geoDist (edgesBelowScale L (edgeScale u v)) u v; rw [hsc]; exact h2
          · change _ < geoDist (edgesBelowScale L_old (edgeScale u v)) u v; rw [hsc]; exact h1
      exact isCoarseApprox_of_unchanged rfl hold hsymm_unch
  · -- Part 2: scale-`(i - 2)` edges of `S_small` (`estLight`).
    intro u v huv hsc
    obtain ⟨hu_pts, hv_pts⟩ := netTreeSpanner_adj_mem_points net.hier huv
    have hobs_new := obs_small_L net.hier hε0 hε4 hnet.1 hLS hstretch_below (j := edgeScale u v)
      (by omega) hu_pts hv_pts (dist_le_two_pow_edgeScale u v)
    have hshort_new : geoDist L u v ≤ ENNReal.ofReal (2 * dist u v) :=
      hobs_new.1.trans (ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x := u) (y := v)]))
    by_cases hin : dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1
    · obtain ⟨huV, hvV⟩ := mem_sketchVerts_of_sparseSmall_adj net.hier hε0 hε4 hnet.1 x i huv
        (by omega) hin.1 hin.2
      have hval : res.2.1 u v = (estimate net.hier L ε estLight x u v i).1 := by
        dsimp [res]; unfold updateDistEstimates; dsimp only
        have hc : (netTreeSpanner net.hier (epsSmall k ε)).Adj u v ∧ edgeScale u v + 2 = i.1 ∧
            dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1 :=
          ⟨huv, hsc, hin.1, hin.2⟩
        simp only [hc, and_self, ↓reduceIte]
        rw [estimate_comm net.hier L ε hlight_symm x i huV hvV, min_self]
      rw [hval]
      have hlem := lemma_estimate_correct net.hier hε0 hε4 hnet.1 hLS hstretch_below hlight_symm
        hlight_prev huv (by omega) (by omega) hin.1 hin.2
      rw [← hobs_new.2.2] at hlem
      exact hlem.1 hshort_new
    · have hval : res.2.1 u v = estLight_old u v := by
        have h1 : res.2.1 u v = estLight u v := by
          dsimp [res]; unfold updateDistEstimates; dsimp only
          have hnc : ¬ ((netTreeSpanner net.hier (epsSmall k ε)).Adj u v ∧
              edgeScale u v + 2 = i.1 ∧
              dist u x ≤ 4 * (2 : ℝ) ^ i.1 ∧ dist v x ≤ 4 * (2 : ℝ) ^ i.1) := fun h ↦
            hin ⟨h.2.2.1, h.2.2.2⟩
          simp only [hnc, ↓reduceIte]
        exact h1.trans (hlight_out huv hsc hin)
      rw [hval]
      have hpow_le : (2 : ℝ) ^ edgeScale u v ≤ (2 : ℝ) ^ i.1 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have huv_old : (netTreeSpanner N_old (epsSmall k ε)).Adj u v := by
        by_contra hnot
        have hloc := hSsmall_diff huv hnot
        exact hin ⟨by linarith, by linarith⟩
      have hout : 4 * (2 : ℝ) ^ i.1 < dist u x ∨ 4 * (2 : ℝ) ^ i.1 < dist v x := by
        rw [not_and_or, not_le, not_le] at hin; exact hin
      have hduv_le : dist u v ≤ (2 : ℝ) ^ i.1 := (dist_le_two_pow_edgeScale u v).trans hpow_le
      have hunch := geoDist_edgesBelowScale_unchanged hP_old hP_new hdiff hduv_le hout
      have hstretch_old_i : InvStretchBelow (netTreeSpanner N_old ε) L_old ε i.1 :=
        fun _ _ hS _ hnot ↦ hstretch_old hS hnot
      obtain ⟨hu_old, hv_old⟩ := netTreeSpanner_adj_mem_points N_old huv_old
      have hobs_old := obs_small_L N_old hε0 hε4 hbnd_old hLold_S hstretch_old_i
        (j := edgeScale u v) (by omega) hu_old hv_old (dist_le_two_pow_edgeScale u v)
      have hgeo_eq : geoDist L u v = geoDist L_old u v := by
        rw [hobs_new.2.2, hobs_old.2.2]
        rcases hunch with heq | ⟨_, hgt_new⟩
        · exact heq.symm
        · rw [← hobs_new.2.2] at hgt_new
          exact (not_lt_of_ge hshort_new hgt_new).elim
      rw [hgeo_eq]
      have hold := hlight_old huv_old (by omega)
      rwa [hsc] at hold

/-- Single-loop state for `recomputeFastAux`: `(L, estStar, estLight, cost)`. -/
abbrev FastLoopState (X : Type*) :=
  SimpleGraph X × (X → X → ℝ≥0∞) × (X → X → ℝ≥0∞) × ℕ

/-- Scale-by-scale fast recomputation loop `DS.RecomputeFast(x)` (`fig:recompute-fast`),
processing scales `0, 1, ..., m - 1` (with `hm : m ≤ k + 1`). -/
noncomputable def recomputeFastAux [DecidableEq X]
    (net : NetTreeDS X k (2 * netSpannerConst (epsSmall k ε / 20)))
    (x : X) (L₀ : SimpleGraph X) (estStar₀ estLight₀ : X → X → ℝ≥0∞) :
    (m : ℕ) → m ≤ k + 1 → FastLoopState X
  | 0, _ => (L₀, estStar₀, estLight₀, 0)
  | m + 1, hm =>
    let prev := recomputeFastAux net x L₀ estStar₀ estLight₀ m (Nat.le_of_succ_le hm)
    let mFin : Fin (k + 1) := ⟨m, hm⟩
    let upd := updateDistEstimates net prev.1 prev.2.1 prev.2.2.1 x mFin
    let symmEst : X → X → ℝ≥0∞ := fun u v ↦ min (upd.1 u v) (upd.1 v u)
    let L_next := updateScaleEdges (netTreeSpanner net.hier ε) prev.1 x m ε
      symmEst (fun _ _ ↦ min_comm _ _)
    let V := sketchVerts net.hier ε x mFin
    let stepCost := upd.2.2 + (V.card * V.card + 1)
    (L_next, upd.1, upd.2.1, prev.2.2.2 + stepCost)

/-- Full fast recomputation `DS.RecomputeFast(x)` across scales `0, 1, ..., k`. -/
noncomputable def recomputeFast [DecidableEq X]
    (net : NetTreeDS X k (2 * netSpannerConst (epsSmall k ε / 20)))
    (x : X) (L₀ : SimpleGraph X) (estStar₀ estLight₀ : X → X → ℝ≥0∞) : FastLoopState X :=
  recomputeFastAux net x L₀ estStar₀ estLight₀ (k + 1) le_rfl

/-- **Fast insertion procedure** `DS.InsertFast(x)` (Section 4, line 537), returning
`(newDS, stepCount)`. -/
noncomputable def insertFast [DecidableEq X] (ds : FastDS X k ε) (x : X) :
    FastDS X k ε × ℕ :=
  let netStep := ds.net.insertPoint x
  let res := recomputeFast netStep.1 x ds.light ds.estStar ds.estLight
  ({ net := netStep.1, light := res.1, estStar := res.2.1, estLight := res.2.2.1 },
    netStep.2 + res.2.2.2)

/-- **Fast deletion procedure** `DS.DeleteFast(x)` (Section 4, line 537), returning
`(newDS, stepCount)`. -/
noncomputable def deleteFast [DecidableEq X] (ds : FastDS X k ε) (x : X) :
    FastDS X k ε × ℕ :=
  let netStep := ds.net.deletePoint x
  let L₀ := deleteIncident ds.light x
  let res := recomputeFast netStep.1 x L₀ ds.estStar ds.estLight
  ({ net := netStep.1, light := res.1, estStar := res.2.1, estLight := res.2.2.1 },
    netStep.2 + res.2.2.2)

theorem insertFast_points [DecidableEq X] (ds : FastDS X k ε) (x : X) :
    (ds.insertFast x).1.points = Insert.insert x ds.points :=
  ds.net.insertPoint_points

theorem deleteFast_points [DecidableEq X] (ds : FastDS X k ε) (x : X) :
    (ds.deleteFast x).1.points = ds.points.erase x :=
  ds.net.deletePoint_points x

/-- Shared inductive correctness core for `recomputeFastAux` (proves Lemma 4.5 for both
`insertFast` and `deleteFast`). -/
private theorem recomputeFastAux_invariants [DecidableEq X]
    {N_old : NetHierarchy X k} {L_old L₀ : SimpleGraph X}
    {estStar_old estLight_old : X → X → ℝ≥0∞}
    (net : NetTreeDS X k (2 * netSpannerConst (epsSmall k ε / 20))) (hnet : net.Valid)
    {x : X} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hbnd_old : IsBoundedPointSet N_old.points 1 ((2 : ℝ) ^ k))
    (hLold_S : L_old ≤ netTreeSpanner N_old ε)
    (hL₀_S : L₀ ≤ netTreeSpanner net.hier ε)
    (hL₀_diff : LocalDiffAt L_old L₀ x)
    (hL₀_outside : ∀ ⦃u v : X⦄, (netTreeSpanner net.hier ε).Adj u v →
      ¬ (dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v) →
      (L₀.Adj u v ↔ L_old.Adj u v))
    (hS_diff : ∀ ⦃u v : X⦄, (netTreeSpanner net.hier ε).Adj u v →
      ¬ (netTreeSpanner N_old ε).Adj u v →
      dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v)
    (hSsmall_diff : ∀ ⦃u v : X⦄, (netTreeSpanner net.hier (epsSmall k ε)).Adj u v →
      ¬ (netTreeSpanner N_old (epsSmall k ε)).Adj u v →
      dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v)
    (hstretch_old : InvStretch (netTreeSpanner N_old ε) L_old ε)
    (hlight_old : InvLight L_old ε)
    (hstar_symm_old : ∀ u v, estStar_old u v = estStar_old v u)
    (hlight_symm_old : ∀ u v, estLight_old u v = estLight_old v u)
    (hstar_old : ∀ ⦃u v : X⦄, (netTreeSpanner N_old (epsSmall k ε)).Adj u v →
      IsCoarseApprox (1 + kappaConst * (edgeScale u v : ℝ) * epsSmall k ε)
        (dist u v) (distStar L_old u v) (estStar_old u v))
    (hlight_old_est : ∀ ⦃u v : X⦄, (netTreeSpanner N_old (epsSmall k ε)).Adj u v →
      edgeScale u v + 2 ≤ k →
      IsApprox (1 + kappaConst * ((edgeScale u v + 2 : ℕ) : ℝ) * epsSmall k ε)
        (geoDist L_old u v) (estLight_old u v)) :
    ∀ (m : ℕ) (hm : m ≤ k + 1),
      let st := recomputeFastAux net x L₀ estStar_old estLight_old m hm
      let S_new := netTreeSpanner net.hier ε
      let Ssmall_new := netTreeSpanner net.hier (epsSmall k ε)
      st.1 ≤ S_new ∧
        LocalDiffAt L_old st.1 x ∧
        (∀ ⦃u v : X⦄, m ≤ edgeScale u v → (st.1.Adj u v ↔ L₀.Adj u v)) ∧
        InvStretchBelow S_new st.1 ε m ∧
        InvLightBelow st.1 ε m ∧
        (∀ u v, st.2.1 u v = st.2.1 v u) ∧
        (∀ u v, st.2.2.1 u v = st.2.2.1 v u) ∧
        (∀ ⦃u v : X⦄, Ssmall_new.Adj u v → edgeScale u v < m →
          IsCoarseApprox (1 + kappaConst * (edgeScale u v : ℝ) * epsSmall k ε)
            (dist u v) (distStar st.1 u v) (st.2.1 u v)) ∧
        (∀ ⦃u v : X⦄, Ssmall_new.Adj u v → m ≤ edgeScale u v →
          ¬ (dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v) →
          st.2.1 u v = estStar_old u v) ∧
        (∀ ⦃u v : X⦄, Ssmall_new.Adj u v → edgeScale u v + 2 < m →
          IsApprox (1 + kappaConst * ((edgeScale u v + 2 : ℕ) : ℝ) * epsSmall k ε)
            (geoDist st.1 u v) (st.2.2.1 u v)) ∧
        (∀ ⦃u v : X⦄, Ssmall_new.Adj u v → m ≤ edgeScale u v + 2 →
          ¬ (dist u x ≤ 4 * (2 : ℝ) ^ (edgeScale u v + 2) ∧
              dist v x ≤ 4 * (2 : ℝ) ^ (edgeScale u v + 2)) →
          st.2.2.1 u v = estLight_old u v) := by
  classical
  have hS_le_Ssmall : netTreeSpanner net.hier ε ≤ netTreeSpanner net.hier (epsSmall k ε) :=
    netTreeSpanner_mono_eps net.hier (epsSmall_pos k hε0) (epsSmall_le_eps k hε0)
  have hP_old : ∀ ⦃a b : X⦄, L_old.Adj a b → a ∈ N_old.points ∧ b ∈ N_old.points := fun _ _ h ↦
    netTreeSpanner_adj_mem_points N_old (hLold_S h)
  intro m
  induction m with
  | zero =>
    intro hm
    exact ⟨hL₀_S, hL₀_diff, fun _ _ _ ↦ Iff.rfl, fun _ _ _ hlt ↦ by omega,
      fun _ _ _ hlt ↦ by omega, hstar_symm_old, hlight_symm_old,
      fun _ _ _ hlt ↦ by omega, fun _ _ _ _ _ ↦ rfl,
      fun _ _ _ hlt ↦ by omega, fun _ _ _ _ _ ↦ rfl⟩
  | succ m ih =>
    intro hm
    have hm_le : m ≤ k := Nat.le_of_succ_le_succ hm
    obtain ⟨hLS_m, hdiff_m, hge_m, hstr_m, hlgt_m, hstar_sym_m, hlgt_sym_m,
        hstar_lt_m, hstar_out_m, hlgt_lt_m, hlgt_out_m⟩ := ih (Nat.le_of_succ_le hm)
    let prev := recomputeFastAux net x L₀ estStar_old estLight_old m (Nat.le_of_succ_le hm)
    let mFin : Fin (k + 1) := ⟨m, hm⟩
    let upd := updateDistEstimates net prev.1 prev.2.1 prev.2.2.1 x mFin
    let symmEst : X → X → ℝ≥0∞ := fun u v ↦ min (upd.1 u v) (upd.1 v u)
    let L_next := updateScaleEdges (netTreeSpanner net.hier ε) prev.1 x m ε
      symmEst (fun _ _ ↦ min_comm _ _)
    have hupd_symm := updateDistEstimates_symm net prev.1 hstar_sym_m hlgt_sym_m x mFin
    have hsymmEst_eq : ∀ u v, symmEst u v = upd.1 u v := fun u v ↦ by
      dsimp [symmEst]; rw [hupd_symm.1 u v, min_self]
    -- Apply Lemma 4.4 (`lemma_dist_correct`) at scale `mFin`.
    have hlight_prev : ∀ ⦃a b : X⦄, (netTreeSpanner net.hier (epsSmall k ε)).Adj a b →
        edgeScale a b + 3 ≤ m →
        IsApprox (1 + kappaConst * ((m - 1 : ℕ) : ℝ) * epsSmall k ε)
          (geoDist prev.1 a b) (prev.2.2.1 a b) := by
      intro a b hab hsc3
      have h1 := hlgt_lt_m hab (by omega)
      refine isApprox_mono ?_ h1
      have hnat : ((edgeScale a b + 2 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have heps : 0 < epsSmall k ε := epsSmall_pos k hε0
      rw [kappaConst_eq]; nlinarith
    have hdist_ok := lemma_dist_correct net hnet (i := mFin) hε0 hε4 hbnd_old hLold_S
      hstretch_old hLS_m hdiff_m hSsmall_diff hstr_m hlgt_sym_m hlight_prev
      (fun u v huv hsc hout ↦ hstar_out_m huv (by dsimp [mFin] at hsc; omega) (hsc ▸ hout))
      (fun u v huv hsc hout ↦ hlgt_out_m huv (by dsimp [mFin] at hsc; omega) (hsc ▸ hout))
      hstar_old hlight_old_est
    -- Basic structural facts for `L_next`.
    have hLS_next : L_next ≤ netTreeSpanner net.hier ε :=
      updateScaleEdges_le hLS_m x m ε symmEst (fun _ _ ↦ min_comm _ _)
    have hdiff_next : LocalDiffAt L_old L_next x :=
      localDiffAt_trans hdiff_m (localDiffAt_updateScaleEdges _ _ _ _ _ _ _)
    have hP_next : ∀ ⦃a b : X⦄, L_next.Adj a b → a ∈ net.hier.points ∧ b ∈ net.hier.points :=
      fun _ _ h ↦ netTreeSpanner_adj_mem_points net.hier (hLS_next h)
    have hbelow_eq : ∀ j ≤ m, edgesBelowScale L_next j = edgesBelowScale prev.1 j :=
      fun j hjm ↦ edgesBelowScale_updateScaleEdges_eq _ _ x m j hjm ε _ _
    have hge_next : ∀ ⦃u v : X⦄, m + 1 ≤ edgeScale u v → (L_next.Adj u v ↔ L₀.Adj u v) := by
      intro u v hge
      have hne : edgeScale u v ≠ m := by omega
      have h1 : L_next.Adj u v ↔ prev.1.Adj u v := by
        dsimp [L_next]; rw [updateScaleEdges_adj_iff]
        simp only [hne, false_and, and_false, ↓reduceIte]
      exact h1.trans (hge_m (by omega))
    -- Prove Invariants 2.7 and 2.8 for all scales `< m + 1` (Lemma 4.5 Cases 1 & 2!).
    have hstr_next : InvStretchBelow (netTreeSpanner net.hier ε) L_next ε (m + 1) := by
      intro u v huv_S hlt hnot
      by_cases hlt_m : edgeScale u v < m
      · have hnot_prev : ¬ prev.1.Adj u v := by
          intro hp; apply hnot
          dsimp [L_next]; rw [updateScaleEdges_adj_iff]
          have hne : edgeScale u v ≠ m := by omega
          simp only [hne, false_and, and_false, ↓reduceIte]; exact hp
        have h1 := hstr_m huv_S hlt_m hnot_prev
        change geoDist (edgesBelowScale L_next (edgeScale u v)) u v ≤ _
        rw [hbelow_eq _ (by omega)]; exact h1
      · have hsc : edgeScale u v = m := by omega
        by_cases hin : dist u x ≤ 4 * (2 : ℝ) ^ m ∧ dist v x ≤ 4 * (2 : ℝ) ^ m
        · -- Case 1 of Lemma 4.5: inside `B(x, 4 · 2^m)`.
          have hc : (netTreeSpanner net.hier ε).Adj u v ∧ edgeScale u v = m ∧
              dist u x ≤ 4 * (2 : ℝ) ^ m ∧ dist v x ≤ 4 * (2 : ℝ) ^ m := ⟨huv_S, hsc, hin.1, hin.2⟩
          have hle_est : upd.1 u v ≤ ENNReal.ofReal ((1 + ε) * dist u v) := by
            rw [← hsymmEst_eq u v]
            by_contra hgt; push Not at hgt
            apply hnot
            dsimp [L_next]; rw [updateScaleEdges_adj_iff]
            simp only [hc, and_self, ↓reduceIte]; exact hgt
          have hcoarse := hdist_ok.1 (hS_le_Ssmall huv_S) hsc
          have hstar_eq : distStar L_next u v = distStar prev.1 u v := by
            rw [distStar_eq_geoDist, distStar_eq_geoDist, hsc, hbelow_eq m le_rfl]
          rw [hstar_eq]
          by_cases hshort : distStar prev.1 u v ≤ ENNReal.ofReal (2 * dist u v)
          · exact (hcoarse.1 hshort).1.trans hle_est
          · push Not at hshort
            have h2le := hcoarse.2 hshort
            have hduv_pos : 0 < dist u v := dist_pos.mpr huv_S.ne
            have hlt2 : ENNReal.ofReal ((1 + ε) * dist u v) < ENNReal.ofReal (2 * dist u v) :=
              (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
            exact (not_lt_of_ge (h2le.trans hle_est) hlt2).elim
        · -- Outside `B(x, 4 · 2^m)`: transfer from `L_old` via `geoDist_edgesBelowScale_unchanged`.
          have huv_old : (netTreeSpanner N_old ε).Adj u v := by
            by_contra hnotS; have := hS_diff huv_S hnotS; rw [hsc] at this; exact hin this
          have hL_same : L_next.Adj u v ↔ L_old.Adj u v := by
            have h1 : L_next.Adj u v ↔ prev.1.Adj u v := by
              dsimp [L_next]; rw [updateScaleEdges_adj_iff]
              have hnc : ¬ ((netTreeSpanner net.hier ε).Adj u v ∧ edgeScale u v = m ∧
                  dist u x ≤ 4 * (2 : ℝ) ^ m ∧ dist v x ≤ 4 * (2 : ℝ) ^ m) :=
                fun h ↦ hin ⟨h.2.2.1, h.2.2.2⟩
              simp only [hnc, ↓reduceIte]
            exact h1.trans ((hge_m (by omega)).trans (hL₀_outside huv_S (hsc ▸ hin)))
          have hnot_old : ¬ L_old.Adj u v := fun h ↦ hnot (hL_same.mpr h)
          have hold_le := hstretch_old huv_old hnot_old
          have hout : 4 * (2 : ℝ) ^ m < dist u x ∨ 4 * (2 : ℝ) ^ m < dist v x := by
            rw [not_and_or, not_le, not_le] at hin; exact hin
          have hunch := geoDist_edgesBelowScale_unchanged hP_old hP_next hdiff_next
            (hsc ▸ dist_le_two_pow_edgeScale u v) hout
          rcases hunch with heq | ⟨hgt_old, _⟩
          · change geoDist (edgesBelowScale L_next (edgeScale u v)) u v ≤ _
            rw [hsc, ← heq]; simpa only [distStar_eq_geoDist, hsc] using hold_le
          · have hlt2 : ENNReal.ofReal ((1 + ε) * dist u v) ≤ ENNReal.ofReal (2 * dist u v) :=
              ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x := u) (y := v)])
            have h1 : geoDist (edgesBelowScale L_old m) u v ≤ ENNReal.ofReal (2 * dist u v) := by
              simpa only [distStar_eq_geoDist, hsc] using hold_le.trans hlt2
            exact (not_lt_of_ge h1 hgt_old).elim
    have hlgt_next : InvLightBelow L_next ε (m + 1) := by
      intro u v huv_L hlt
      by_cases hlt_m : edgeScale u v < m
      · have hp : prev.1.Adj u v := by
          dsimp [L_next] at huv_L; rw [updateScaleEdges_adj_iff] at huv_L
          have hne : edgeScale u v ≠ m := by omega
          simp only [hne, false_and, and_false, ↓reduceIte] at huv_L; exact huv_L
        have h1 := hlgt_m hp hlt_m
        change _ < geoDist (edgesBelowScale L_next (edgeScale u v)) u v
        rw [hbelow_eq _ (by omega)]; exact h1
      · have hsc : edgeScale u v = m := by omega
        have huv_S : (netTreeSpanner net.hier ε).Adj u v := hLS_next huv_L
        by_cases hin : dist u x ≤ 4 * (2 : ℝ) ^ m ∧ dist v x ≤ 4 * (2 : ℝ) ^ m
        · -- Case 2 of Lemma 4.5: inside `B(x, 4 · 2^m)`.
          have hc : (netTreeSpanner net.hier ε).Adj u v ∧ edgeScale u v = m ∧
              dist u x ≤ 4 * (2 : ℝ) ^ m ∧ dist v x ≤ 4 * (2 : ℝ) ^ m := ⟨huv_S, hsc, hin.1, hin.2⟩
          have hgt_est : ENNReal.ofReal ((1 + ε) * dist u v) < upd.1 u v := by
            rw [← hsymmEst_eq u v]
            dsimp [L_next] at huv_L; rw [updateScaleEdges_adj_iff] at huv_L
            simp only [hc, and_self, ↓reduceIte] at huv_L; exact huv_L
          have hcoarse_m := hdist_ok.1 (hS_le_Ssmall huv_S) hsc
          have hκ_le : 1 + kappaConst * (m : ℝ) * epsSmall k ε ≤ 1 + ε / 3 := by
            linarith [kappa_mul_le_eps_div_three k hε0 hm_le]
          have hcoarse := isCoarseApprox_mono hκ_le hcoarse_m
          have hstar_eq : distStar L_next u v = distStar prev.1 u v := by
            rw [distStar_eq_geoDist, distStar_eq_geoDist, hsc, hbelow_eq m le_rfl]
          rw [hstar_eq]
          by_contra hle; push Not at hle
          have hshort : distStar prev.1 u v ≤ ENNReal.ofReal (2 * dist u v) :=
            hle.trans (ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x := u) (y := v)]))
          have hup := (hcoarse.1 hshort).2
          have hmul : ENNReal.ofReal (1 + ε / 3) * distStar prev.1 u v ≤
              ENNReal.ofReal (1 + ε / 3) * ENNReal.ofReal ((1 + ε / 3) * dist u v) :=
            mul_le_mul_of_nonneg_left hle zero_le
          have hle_final : upd.1 u v ≤ ENNReal.ofReal ((1 + ε) * dist u v) := by
            refine (hup.trans hmul).trans ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            have hsq : (1 + ε / 3) * (1 + ε / 3) ≤ 1 + ε := by nlinarith
            have hle_mul : (1 + ε / 3) * ((1 + ε / 3) * dist u v) ≤ (1 + ε) * dist u v := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsq dist_nonneg
            exact ENNReal.ofReal_le_ofReal hle_mul
          exact not_lt_of_ge hle_final hgt_est
        · -- Outside `B(x, 4 · 2^m)`: transfer from `L_old`.
          have hL_same : L_next.Adj u v ↔ L_old.Adj u v := by
            have h1 : L_next.Adj u v ↔ prev.1.Adj u v := by
              dsimp [L_next]; rw [updateScaleEdges_adj_iff]
              have hnc : ¬ ((netTreeSpanner net.hier ε).Adj u v ∧ edgeScale u v = m ∧
                  dist u x ≤ 4 * (2 : ℝ) ^ m ∧ dist v x ≤ 4 * (2 : ℝ) ^ m) :=
                fun h ↦ hin ⟨h.2.2.1, h.2.2.2⟩
              simp only [hnc, ↓reduceIte]
            exact h1.trans ((hge_m (by omega)).trans (hL₀_outside huv_S (hsc ▸ hin)))
          have hold_gt := hlight_old (hL_same.mp huv_L)
          have hout : 4 * (2 : ℝ) ^ m < dist u x ∨ 4 * (2 : ℝ) ^ m < dist v x := by
            rw [not_and_or, not_le, not_le] at hin; exact hin
          have hunch := geoDist_edgesBelowScale_unchanged hP_old hP_next hdiff_next
            (hsc ▸ dist_le_two_pow_edgeScale u v) hout
          rcases hunch with heq | ⟨_, hgt_new⟩
          · change _ < geoDist (edgesBelowScale L_next (edgeScale u v)) u v
            rw [hsc, ← heq]; simpa only [distStar_eq_geoDist, hsc] using hold_gt
          · have hlt2 : ENNReal.ofReal ((1 + ε / 3) * dist u v) ≤ ENNReal.ofReal (2 * dist u v) :=
              ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x := u) (y := v)])
            change _ < geoDist (edgesBelowScale L_next (edgeScale u v)) u v
            rw [hsc]; exact lt_of_le_of_lt hlt2 hgt_new
    -- Verify the 4 estimate invariants after `L_m → L_next`.
    change L_next ≤ netTreeSpanner net.hier ε ∧
      LocalDiffAt L_old L_next x ∧
      (∀ ⦃u v : X⦄, m + 1 ≤ edgeScale u v → (L_next.Adj u v ↔ L₀.Adj u v)) ∧
      InvStretchBelow (netTreeSpanner net.hier ε) L_next ε (m + 1) ∧
      InvLightBelow L_next ε (m + 1) ∧
      (∀ u v, upd.1 u v = upd.1 v u) ∧
      (∀ u v, upd.2.1 u v = upd.2.1 v u) ∧
      (∀ ⦃u v : X⦄, (netTreeSpanner net.hier (epsSmall k ε)).Adj u v → edgeScale u v < m + 1 →
        IsCoarseApprox (1 + kappaConst * (edgeScale u v : ℝ) * epsSmall k ε)
          (dist u v) (distStar L_next u v) (upd.1 u v)) ∧
      (∀ ⦃u v : X⦄, (netTreeSpanner net.hier (epsSmall k ε)).Adj u v → m + 1 ≤ edgeScale u v →
        ¬ (dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v) →
        upd.1 u v = estStar_old u v) ∧
      (∀ ⦃u v : X⦄, (netTreeSpanner net.hier (epsSmall k ε)).Adj u v →
        edgeScale u v + 2 < m + 1 →
        IsApprox (1 + kappaConst * ((edgeScale u v + 2 : ℕ) : ℝ) * epsSmall k ε)
          (geoDist L_next u v) (upd.2.1 u v)) ∧
      (∀ ⦃u v : X⦄, (netTreeSpanner net.hier (epsSmall k ε)).Adj u v →
        m + 1 ≤ edgeScale u v + 2 →
        ¬ (dist u x ≤ 4 * (2 : ℝ) ^ (edgeScale u v + 2) ∧
            dist v x ≤ 4 * (2 : ℝ) ^ (edgeScale u v + 2)) →
        upd.2.1 u v = estLight_old u v)
    refine ⟨hLS_next, hdiff_next, hge_next, hstr_next, hlgt_next, hupd_symm.1, hupd_symm.2,
      ?_, ?_, ?_, ?_⟩
    · intro u v huv hlt
      have hstar_eq : distStar L_next u v = distStar prev.1 u v := by
        rw [distStar_eq_geoDist, distStar_eq_geoDist]
        exact congrArg (fun G ↦ geoDist G u v) (hbelow_eq _ (by omega))
      rw [hstar_eq]
      by_cases hlt_m : edgeScale u v < m
      · have heq : upd.1 u v = prev.2.1 u v := by
          dsimp [upd]; unfold updateDistEstimates; dsimp only
          have hne : edgeScale u v ≠ mFin.1 := by dsimp [mFin]; omega
          simp only [hne, false_and, and_false, ↓reduceIte]
        rw [heq]; exact hstar_lt_m huv hlt_m
      · have hsc : edgeScale u v = mFin.1 := by dsimp [mFin]; omega
        rw [hsc]; exact hdist_ok.1 huv hsc
    · intro u v huv hge hout
      have heq : upd.1 u v = prev.2.1 u v := by
        dsimp [upd]; unfold updateDistEstimates; dsimp only
        have hne : edgeScale u v ≠ mFin.1 := by dsimp [mFin]; omega
        simp only [hne, false_and, and_false, ↓reduceIte]
      rw [heq]; exact hstar_out_m huv (by omega) hout
    · intro u v huv hlt
      -- `geoDist L_next u v = geoDist prev.1 u v` via `obs_small_L` and `hbelow_eq`!
      obtain ⟨hu_pts, hv_pts⟩ := netTreeSpanner_adj_mem_points net.hier huv
      have hobs1 := obs_small_L net.hier hε0 hε4 hnet.1 hLS_next hstr_next (j := edgeScale u v)
        (by omega) hu_pts hv_pts (dist_le_two_pow_edgeScale u v)
      have hobs0 := obs_small_L net.hier hε0 hε4 hnet.1 hLS_m hstr_m (j := edgeScale u v)
        (by omega) hu_pts hv_pts (dist_le_two_pow_edgeScale u v)
      have hgeo_same : geoDist L_next u v = geoDist prev.1 u v := by
        rw [hobs1.2.1, hobs0.2.1, hbelow_eq _ (by omega)]
      rw [hgeo_same]
      by_cases hlt_m : edgeScale u v + 2 < m
      · have heq : upd.2.1 u v = prev.2.2.1 u v := by
          dsimp [upd]; unfold updateDistEstimates; dsimp only
          have hne : edgeScale u v + 2 ≠ mFin.1 := by dsimp [mFin]; omega
          simp only [hne, false_and, and_false, ↓reduceIte]
        rw [heq]; exact hlgt_lt_m huv hlt_m
      · have hsc : edgeScale u v + 2 = mFin.1 := by dsimp [mFin]; omega
        rw [hsc]; exact hdist_ok.2 huv hsc
    · intro u v huv hge hout
      have heq : upd.2.1 u v = prev.2.2.1 u v := by
        dsimp [upd]; unfold updateDistEstimates; dsimp only
        have hne : edgeScale u v + 2 ≠ mFin.1 := by dsimp [mFin]; omega
        simp only [hne, false_and, and_false, ↓reduceIte]
      rw [heq]; exact hlgt_out_m huv (by omega) hout

/-- **Lemma 4.5 (`lem:fast-invariants`, insertion correctness)**: `insertFast` maintains
`FastDS.Valid` whenever the updated point set remains `(1, 2^k)`-bounded. -/
theorem insertFast_valid [DecidableEq X] {ds : FastDS X k ε} {x : X}
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hval : ds.Valid)
    (hbnd : IsBoundedPointSet (Insert.insert x ds.points) 1 ((2 : ℝ) ^ k)) :
    (ds.insertFast x).1.Valid := by
  have hnet' : (ds.net.insertPoint x).1.Valid := ds.net.insertPoint_valid hbnd
  have hS_mono : ds.sparse ≤ (ds.insertFast x).1.sparse := fun _ _ ⟨hne, r, hu, hv, hd⟩ ↦
    ⟨hne, r, ds.net.insertPoint_level_subset r hu, ds.net.insertPoint_level_subset r hv, hd⟩
  have hS_diff : ∀ ⦃u v : X⦄, (ds.insertFast x).1.sparse.Adj u v → ¬ ds.sparse.Adj u v →
      dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v :=
    fun _ _ hnew hold ↦ netTreeSpanner_diff_local hε0 hnet'.1
      (fun r y hy hnot ↦ ds.net.insertPoint_local r (Finset.mem_symmDiff.mpr (Or.inl ⟨hy, hnot⟩)))
      hnew hold
  have hSsmall_diff : ∀ ⦃u v : X⦄, (ds.insertFast x).1.sparseSmall.Adj u v →
      ¬ ds.sparseSmall.Adj u v →
      dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v :=
    fun _ _ hnew hold ↦ netTreeSpanner_diff_local (epsSmall_pos k hε0) hnet'.1
      (fun r y hy hnot ↦ ds.net.insertPoint_local r (Finset.mem_symmDiff.mpr (Or.inl ⟨hy, hnot⟩)))
      hnew hold
  obtain ⟨hLS, _, _, hstr, hlgt, hstar_sym, hlgt_sym, hstar_lt, _, hlgt_lt, _⟩ :=
    recomputeFastAux_invariants (ds.net.insertPoint x).1 hnet' hε0 hε4 hval.1.1 hval.2.1
      (hval.2.1.trans hS_mono) (localDiffAt_refl ds.light x) (fun _ _ _ _ ↦ Iff.rfl)
      hS_diff hSsmall_diff hval.2.2.1 hval.2.2.2.1 hval.2.2.2.2.1 hval.2.2.2.2.2.1
      hval.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2 (k + 1) le_rfl
  refine ⟨hnet', hLS, ?_, ?_, hstar_sym, hlgt_sym, ?_, ?_⟩
  · intro u v huv hnot
    obtain ⟨hu, hv⟩ := netTreeSpanner_adj_mem_points _ huv
    have hsc : edgeScale u v ≤ k := edgeScale_le_iff.mpr (hnet'.1.2 u hu v hv)
    exact hstr huv (Nat.lt_succ_of_le hsc) hnot
  · intro u v huv
    obtain ⟨hu, hv⟩ := netTreeSpanner_adj_mem_points _ (hLS huv)
    have hsc : edgeScale u v ≤ k := edgeScale_le_iff.mpr (hnet'.1.2 u hu v hv)
    exact hlgt huv (Nat.lt_succ_of_le hsc)
  · intro u v huv
    obtain ⟨hu, hv⟩ := netTreeSpanner_adj_mem_points _ huv
    have hsc : edgeScale u v ≤ k := edgeScale_le_iff.mpr (hnet'.1.2 u hu v hv)
    exact hstar_lt huv (Nat.lt_succ_of_le hsc)
  · intro u v huv hle
    exact hlgt_lt huv (Nat.lt_succ_of_le hle)

/-- **Lemma 4.5 (`lem:fast-invariants`, deletion correctness)**: `deleteFast` maintains
`FastDS.Valid`. -/
theorem deleteFast_valid [DecidableEq X] {ds : FastDS X k ε} {x : X}
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hval : ds.Valid) :
    (ds.deleteFast x).1.Valid := by
  have hnet' : (ds.net.deletePoint x).1.Valid := ds.net.deletePoint_valid hval.1 x
  have hL₀_S : deleteIncident ds.light x ≤ (ds.deleteFast x).1.sparse := by
    intro u v ⟨huv_L, hux, hvx⟩
    obtain ⟨hne, r, hu, hv, hd⟩ := hval.2.1 huv_L
    exact ⟨hne, r, ds.net.deletePoint_erase_subset x r (Finset.mem_erase.mpr ⟨hux, hu⟩),
      ds.net.deletePoint_erase_subset x r (Finset.mem_erase.mpr ⟨hvx, hv⟩), hd⟩
  have hL₀_outside : ∀ ⦃u v : X⦄, (ds.deleteFast x).1.sparse.Adj u v →
      ¬ (dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v) →
      ((deleteIncident ds.light x).Adj u v ↔ ds.light.Adj u v) := by
    intro u v _ hout
    have hux : u ≠ x := by
      intro rfl; apply hout
      refine ⟨by rw [dist_self]; positivity, ?_⟩
      have := dist_le_two_pow_edgeScale u v
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ edgeScale u v := by positivity
      rw [dist_comm]; linarith
    have hvx : v ≠ x := by
      intro rfl; apply hout
      refine ⟨?_, by rw [dist_self]; positivity⟩
      have := dist_le_two_pow_edgeScale u v
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ edgeScale u v := by positivity
      linarith
    simp [deleteIncident_adj_iff, hux, hvx]
  have hS_diff : ∀ ⦃u v : X⦄, (ds.deleteFast x).1.sparse.Adj u v → ¬ ds.sparse.Adj u v →
      dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v :=
    fun _ _ hnew hold ↦ netTreeSpanner_diff_local hε0 hnet'.1
      (fun r y hy hnot ↦
        ds.net.deletePoint_local x r (Finset.mem_symmDiff.mpr (Or.inl ⟨hy, hnot⟩)))
      hnew hold
  have hSsmall_diff : ∀ ⦃u v : X⦄, (ds.deleteFast x).1.sparseSmall.Adj u v →
      ¬ ds.sparseSmall.Adj u v →
      dist u x ≤ 4 * (2 : ℝ) ^ edgeScale u v ∧ dist v x ≤ 4 * (2 : ℝ) ^ edgeScale u v :=
    fun _ _ hnew hold ↦ netTreeSpanner_diff_local (epsSmall_pos k hε0) hnet'.1
      (fun r y hy hnot ↦
        ds.net.deletePoint_local x r (Finset.mem_symmDiff.mpr (Or.inl ⟨hy, hnot⟩)))
      hnew hold
  obtain ⟨hLS, _, _, hstr, hlgt, hstar_sym, hlgt_sym, hstar_lt, _, hlgt_lt, _⟩ :=
    recomputeFastAux_invariants (ds.net.deletePoint x).1 hnet' hε0 hε4 hval.1.1 hval.2.1
      hL₀_S (localDiffAt_deleteIncident ds.light x) hL₀_outside
      hS_diff hSsmall_diff hval.2.2.1 hval.2.2.2.1 hval.2.2.2.2.1 hval.2.2.2.2.2.1
      hval.2.2.2.2.2.2.1 hval.2.2.2.2.2.2.2 (k + 1) le_rfl
  refine ⟨hnet', hLS, ?_, ?_, hstar_sym, hlgt_sym, ?_, ?_⟩
  · intro u v huv hnot
    obtain ⟨hu, hv⟩ := netTreeSpanner_adj_mem_points _ huv
    have hsc : edgeScale u v ≤ k := edgeScale_le_iff.mpr (hnet'.1.2 u hu v hv)
    exact hstr huv (Nat.lt_succ_of_le hsc) hnot
  · intro u v huv
    obtain ⟨hu, hv⟩ := netTreeSpanner_adj_mem_points _ (hLS huv)
    have hsc : edgeScale u v ≤ k := edgeScale_le_iff.mpr (hnet'.1.2 u hu v hv)
    exact hlgt huv (Nat.lt_succ_of_le hsc)
  · intro u v huv
    obtain ⟨hu, hv⟩ := netTreeSpanner_adj_mem_points _ huv
    have hsc : edgeScale u v ≤ k := edgeScale_le_iff.mpr (hnet'.1.2 u hu v hv)
    exact hstar_lt huv (Nat.lt_succ_of_le hsc)
  · intro u v huv hle
    exact hlgt_lt huv (Nat.lt_succ_of_le hle)

/-- Step-count bound for `recomputeFastAux`: `≤ 9 · m · (k + 1) · (10¹⁰ · ((k + 1) / ε))^{5d}`. -/
private theorem recomputeFastAux_cost_le [DecidableEq X] {d : ℕ} (hd : HasDoublingDim X d)
    (net : NetTreeDS X k (2 * netSpannerConst (epsSmall k ε / 20))) (hnet : net.Valid)
    (x : X) (L₀ : SimpleGraph X) (estStar₀ estLight₀ : X → X → ℝ≥0∞)
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∀ (m : ℕ) (hm : m ≤ k + 1),
      ((recomputeFastAux net x L₀ estStar₀ estLight₀ m hm).2.2.2 : ℝ) ≤
        9 * (m : ℝ) * ((k + 1 : ℕ) : ℝ) *
          ((10 : ℝ) ^ 10 * (((k + 1 : ℕ) : ℝ) / ε)) ^ (5 * d) := by
  set B : ℝ := (10 : ℝ) ^ 10 * (((k + 1 : ℕ) : ℝ) / ε)
  obtain ⟨hc1, _, h1le⟩ := netSpannerConst_epsSmall_bounds k hε0 hε4
  have hB1 : (1 : ℝ) ≤ B := by dsimp [B]; linarith
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hc_pos : 0 < netSpannerConst (epsSmall k ε) := by
    linarith [four_lt_netSpannerConst (epsSmall_pos k hε0)]
  intro m
  induction m with
  | zero => intro _; simp [recomputeFastAux]
  | succ m ih =>
    intro hm
    unfold recomputeFastAux
    dsimp only
    have hprev := ih (Nat.le_of_succ_le hm)
    let prev := recomputeFastAux net x L₀ estStar₀ estLight₀ m (Nat.le_of_succ_le hm)
    let mFin : Fin (k + 1) := ⟨m, hm⟩
    have hupd := lemma_dist_fast hd net hnet prev.1 prev.2.1 prev.2.2.1 hε0 hε4 x mFin
    change ((updateDistEstimates net prev.1 prev.2.1 prev.2.2.1 x mFin).2.2 : ℝ) ≤
      7 * ((k + 1 : ℕ) : ℝ) * B ^ (5 * d) at hupd
    have hV_card : ((sketchVerts net.hier ε x mFin).card : ℝ) ≤ B ^ d :=
      (card_sketchVerts_le hd net.hier hε0 hε4 hnet.1 x mFin).trans
        (pow_le_pow_left₀ (by positivity) (by dsimp [B]; linarith) d)
    have hV_nn : (0 : ℝ) ≤ (sketchVerts net.hier ε x mFin).card := Nat.cast_nonneg _
    have hV2 : (((sketchVerts net.hier ε x mFin).card *
        (sketchVerts net.hier ε x mFin).card + 1 : ℕ) : ℝ) ≤ 2 * B ^ (5 * d) := by
      push_cast
      have hsq : ((sketchVerts net.hier ε x mFin).card : ℝ) *
          ((sketchVerts net.hier ε x mFin).card : ℝ) ≤ B ^ (2 * d) := by
        have hpow : B ^ d * B ^ d = B ^ (2 * d) := by rw [← pow_add, two_mul]
        rw [← hpow]; exact mul_le_mul hV_card hV_card hV_nn (by positivity)
      have hp1 : B ^ (2 * d) ≤ B ^ (5 * d) := pow_le_pow_right₀ hB1 (by omega : 2 * d ≤ 5 * d)
      have hp2 : (1 : ℝ) ≤ B ^ (5 * d) := one_le_pow₀ hB1
      linarith
    have h2k : 2 * B ^ (5 * d) ≤ 2 * ((k + 1 : ℕ) : ℝ) * B ^ (5 * d) := by
      have : (0 : ℝ) ≤ B ^ (5 * d) := by positivity
      nlinarith
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [Nat.cast_add, Nat.cast_add, hm1]
    linarith

/-- **Lemma 4.5 (`lem:fast-invariants`, insertion runtime)**: `insertFast` runs in at most
`(10¹¹ · ((k + 1) / ε))^{5d + 2}` steps (`(ε⁻¹ · log Φ)^{O(d)}`). -/
theorem insertFast_cost_le [DecidableEq X] {d : ℕ} (hd : HasDoublingDim X d)
    {ds : FastDS X k ε} {x : X} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hval : ds.Valid)
    (hbnd : IsBoundedPointSet (Insert.insert x ds.points) 1 ((2 : ℝ) ^ k)) :
    ((ds.insertFast x).2 : ℝ) ≤
      ((10 : ℝ) ^ 11 * (((k + 1 : ℕ) : ℝ) / ε)) ^ (5 * d + 2) := by
  unfold insertFast recomputeFast
  dsimp only
  set B : ℝ := (10 : ℝ) ^ 10 * (((k + 1 : ℕ) : ℝ) / ε)
  set B' : ℝ := (10 : ℝ) ^ 11 * (((k + 1 : ℕ) : ℝ) / ε)
  obtain ⟨_, hc20, h1le⟩ := netSpannerConst_epsSmall_bounds k hε0 hε4
  have hB1 : (1 : ℝ) ≤ B := by dsimp [B]; linarith
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk_le_div : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ε := by
    exact le_div_self (by positivity) hε0 (by linarith)
  have hnet' := ds.net.insertPoint_valid hbnd
  have hnet_cost := ds.net.insertPoint_cost hd hval.1 x
  have hnet_base : 128 * max (2 * netSpannerConst (epsSmall k ε / 20)) 2 ≤ B := by
    have hmax : max (2 * netSpannerConst (epsSmall k ε / 20)) 2 =
        2 * netSpannerConst (epsSmall k ε / 20) :=
      max_eq_left (by linarith [four_lt_netSpannerConst (by have := epsSmall_pos k hε0; positivity :
        0 < epsSmall k ε / 20)])
    rw [hmax]; dsimp [B]; linarith
  have hnet_le : ((ds.net.insertPoint x).2 : ℝ) ≤ 4 * ((k + 1 : ℕ) : ℝ) * B ^ (5 * d) := by
    have hp1 : (128 * max (2 * netSpannerConst (epsSmall k ε / 20)) 2) ^ d ≤ B ^ d :=
      pow_le_pow_left₀ (by positivity) hnet_base d
    have hp2 : B ^ d ≤ B ^ (5 * d) := pow_le_pow_right₀ hB1 (by omega : d ≤ 5 * d)
    have hp3 : (1 : ℝ) ≤ B ^ (5 * d) := one_le_pow₀ hB1
    refine hnet_cost.trans ?_
    have hmul := mul_le_mul_of_nonneg_left
      (show (128 * max (2 * netSpannerConst (epsSmall k ε / 20)) 2) ^ d + 1 ≤ 2 * B ^ (5 * d) by
        linarith) (by positivity : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ))
    linarith
  have hrec := recomputeFastAux_cost_le hd (ds.net.insertPoint x).1 hnet' x ds.light
    ds.estStar ds.estLight hε0 hε4 (k + 1) le_rfl
  change ((recomputeFastAux (ds.net.insertPoint x).1 x ds.light ds.estStar ds.estLight
    (k + 1) le_rfl).2.2.2 : ℝ) ≤ 9 * ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * B ^ (5 * d) at hrec
  have htot : ((ds.net.insertPoint x).2 : ℝ) +
      ((recomputeFastAux (ds.net.insertPoint x).1 x ds.light ds.estStar ds.estLight
          (k + 1) le_rfl).2.2.2 : ℝ) ≤
      13 * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * B ^ (5 * d) := by
    have hB5_nn : (0 : ℝ) ≤ B ^ (5 * d) := by positivity
    have h4k : 4 * ((k + 1 : ℕ) : ℝ) * B ^ (5 * d) ≤
        4 * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * B ^ (5 * d) := by nlinarith
    linarith
  rw [Nat.cast_add]
  refine htot.trans ?_
  have h13 : 13 * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ B' ^ 2 := by
    have h1 : 4 * ((k + 1 : ℕ) : ℝ) ≤ B' := by dsimp [B']; linarith
    have h2 : (4 * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ B' ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have hBB' : B ^ (5 * d) ≤ B' ^ (5 * d) :=
    pow_le_pow_left₀ (by positivity) (by dsimp [B, B']; linarith) (5 * d)
  have hpow_split : B' ^ (5 * d + 2) = B' ^ 2 * B' ^ (5 * d) := by rw [pow_add]; ring
  rw [hpow_split]
  exact mul_le_mul h13 hBB' (by positivity) (by positivity)

/-- **Lemma 4.5 (`lem:fast-invariants`, deletion runtime)**: `deleteFast` runs in at most
`(10¹¹ · ((k + 1) / ε))^{5d + 2}` steps (`(ε⁻¹ · log Φ)^{O(d)}`). -/
theorem deleteFast_cost_le [DecidableEq X] {d : ℕ} (hd : HasDoublingDim X d)
    {ds : FastDS X k ε} {x : X} (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4) (hval : ds.Valid) :
    ((ds.deleteFast x).2 : ℝ) ≤
      ((10 : ℝ) ^ 11 * (((k + 1 : ℕ) : ℝ) / ε)) ^ (5 * d + 2) := by
  unfold deleteFast recomputeFast
  dsimp only
  set B : ℝ := (10 : ℝ) ^ 10 * (((k + 1 : ℕ) : ℝ) / ε)
  set B' : ℝ := (10 : ℝ) ^ 11 * (((k + 1 : ℕ) : ℝ) / ε)
  obtain ⟨_, hc20, h1le⟩ := netSpannerConst_epsSmall_bounds k hε0 hε4
  have hB1 : (1 : ℝ) ≤ B := by dsimp [B]; linarith
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk_le_div : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ε :=
    le_div_self (by positivity) hε0 (by linarith)
  have hnet' := ds.net.deletePoint_valid hval.1 x
  have hnet_cost := ds.net.deletePoint_cost hd hval.1 x
  have hnet_base : 128 * (max (2 * netSpannerConst (epsSmall k ε / 20)) 2 + 4) ≤ B := by
    have hmax : max (2 * netSpannerConst (epsSmall k ε / 20)) 2 =
        2 * netSpannerConst (epsSmall k ε / 20) :=
      max_eq_left (by linarith [four_lt_netSpannerConst (by have := epsSmall_pos k hε0; positivity :
        0 < epsSmall k ε / 20)])
    rw [hmax]; dsimp [B]; linarith
  have hnet_le : ((ds.net.deletePoint x).2 : ℝ) ≤ 4 * ((k + 1 : ℕ) : ℝ) * B ^ (5 * d) := by
    have hp1 : (128 * (max (2 * netSpannerConst (epsSmall k ε / 20)) 2 + 4)) ^ (2 * d) ≤
        B ^ (2 * d) := pow_le_pow_left₀ (by positivity) hnet_base (2 * d)
    have hp2 : B ^ (2 * d) ≤ B ^ (5 * d) := pow_le_pow_right₀ hB1 (by omega : 2 * d ≤ 5 * d)
    have hp3 : (1 : ℝ) ≤ B ^ (5 * d) := one_le_pow₀ hB1
    refine hnet_cost.trans ?_
    have hmul := mul_le_mul_of_nonneg_left
      (show (128 * (max (2 * netSpannerConst (epsSmall k ε / 20)) 2 + 4)) ^ (2 * d) + 1 ≤
          2 * B ^ (5 * d) by linarith) (by positivity : (0 : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ))
    linarith
  have hrec := recomputeFastAux_cost_le hd (ds.net.deletePoint x).1 hnet' x
    (deleteIncident ds.light x) ds.estStar ds.estLight hε0 hε4 (k + 1) le_rfl
  change ((recomputeFastAux (ds.net.deletePoint x).1 x (deleteIncident ds.light x)
    ds.estStar ds.estLight (k + 1) le_rfl).2.2.2 : ℝ) ≤
    9 * ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * B ^ (5 * d) at hrec
  have htot : ((ds.net.deletePoint x).2 : ℝ) +
      ((recomputeFastAux (ds.net.deletePoint x).1 x (deleteIncident ds.light x)
          ds.estStar ds.estLight (k + 1) le_rfl).2.2.2 : ℝ) ≤
      13 * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * B ^ (5 * d) := by
    have hB5_nn : (0 : ℝ) ≤ B ^ (5 * d) := by positivity
    have h4k : 4 * ((k + 1 : ℕ) : ℝ) * B ^ (5 * d) ≤
        4 * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * B ^ (5 * d) := by nlinarith
    linarith
  rw [Nat.cast_add]
  refine htot.trans ?_
  have h13 : 13 * (((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ B' ^ 2 := by
    have h1 : 4 * ((k + 1 : ℕ) : ℝ) ≤ B' := by dsimp [B']; linarith
    have h2 : (4 * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ B' ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  have hBB' : B ^ (5 * d) ≤ B' ^ (5 * d) :=
    pow_le_pow_left₀ (by positivity) (by dsimp [B, B']; linarith) (5 * d)
  have hpow_split : B' ^ (5 * d + 2) = B' ^ 2 * B' ^ (5 * d) := by rw [pow_add]; ring
  rw [hpow_split]
  exact mul_le_mul h13 hBB' (by positivity) (by positivity)

end FastDS

end FastAlgorithm

/-! ### Theorem 1.2 (`thm:main`) and Concrete Non-Degenerate Witness -/

section MainTheorem

variable {X : Type*} [MetricSpace X]

/-- A dynamic update operation on a point set `P ⊆ X`: either insert a point or delete a point. -/
inductive DynamicOp (X : Type*) where
  | insert (x : X)
  | delete (x : X)

/-- Apply one dynamic update to a finite point set. -/
@[expose] def applyOpSet [DecidableEq X] (P : Finset X) : DynamicOp X → Finset X
  | .insert x => Insert.insert x P
  | .delete x => P.erase x

/-- Apply a sequence of dynamic updates to a finite point set. -/
@[expose] def applyOpsSet [DecidableEq X] (P : Finset X) : List (DynamicOp X) → Finset X
  | [] => P
  | op :: ops => applyOpsSet (applyOpSet P op) ops

/-- Predicate asserting that a sequence of dynamic updates starting from `P` preserves
`(1, Φ)`-boundedness at every intermediate step. -/
@[expose] def IsBoundedOpSeq [DecidableEq X] (Φ : ℝ) : Finset X → List (DynamicOp X) → Prop
  | P, [] => IsBoundedPointSet P 1 Φ
  | P, op :: ops => IsBoundedPointSet P 1 Φ ∧ IsBoundedOpSeq Φ (applyOpSet P op) ops

/-- Apply one dynamic update to `FastDS`, returning `(newDS, stepCount)`. -/
noncomputable def applyOpFast [DecidableEq X] {k : ℕ} {ε : ℝ}
    (ds : FastDS X k ε) : DynamicOp X → FastDS X k ε × ℕ
  | .insert x => ds.insertFast x
  | .delete x => ds.deleteFast x

/-- Execute a list of dynamic updates starting from `ds`, returning the final data structure and
the list of per-update step counts. -/
noncomputable def runOpsFast [DecidableEq X] {k : ℕ} {ε : ℝ}
    (ds : FastDS X k ε) : List (DynamicOp X) → FastDS X k ε × List ℕ
  | [] => (ds, [])
  | op :: ops =>
    let step := applyOpFast ds op
    let rest := runOpsFast step.1 ops
    (rest.1, step.2 :: rest.2)

/-- Internal parameter rescaling `ε' := min (ε / 3) (1 / 4)` for Theorem 1.2 (`main.tex`,
line 595). -/
@[expose] noncomputable def rescaledEps (ε : ℝ) : ℝ :=
  min (ε / 3) (1 / 4)

/-- Aspect-ratio scale count `k := ⌈log₂ ⌈Φ⌉₊⌉` for Theorem 1.2. -/
@[expose] noncomputable def aspectScales (Φ : ℝ) : ℕ :=
  Nat.clog 2 ⌈Φ⌉₊

/-- **Theorem 1.2 (`thm:main`)**: Let `(X, dist)` be a metric space with doubling dimension `d`,
and let `ε > 0` and `Φ > 0`. For any sequence of insertions and deletions starting from `∅` that
keeps the active point set `(1, Φ)`-bounded at all times, `FastDS` (with `k = ⌈log₂ ⌈Φ⌉₊⌉` and
`ε' = min (ε / 3) (1 / 4)`) maintains on the resulting point set `P = applyOpsSet ∅ ops`:
1. a `(1 + ε)`-spanner `L` (`IsMetricSpanner P (1 + ε) L`),
2. lightness `≤ (160000 / min ε 1)^{22 d}` (`HasLightness P L _`, which equals
   `(160000 / ε)^{22 d}` whenever `ε ≤ 1`),
3. worst-case per-update step count `≤ (10¹² · ((⌈log₂ ⌈Φ⌉₊⌉ + 1) / min ε 1))^{5 d + 2}`
   (`(ε⁻¹ · log Φ)^{O(d)}`) for every update in `ops`. -/
theorem dynamic_light_spanner_main [DecidableEq X] {d : ℕ} (hd : HasDoublingDim X d)
    {ε Φ : ℝ} (hε : 0 < ε)
    (ops : List (DynamicOp X)) (hbnd : IsBoundedOpSeq Φ (∅ : Finset X) ops) :
    let k := aspectScales Φ
    let ε' := rescaledEps ε
    let run := runOpsFast (FastDS.empty (X := X) k ε') ops
    let P := applyOpsSet (∅ : Finset X) ops
    run.1.points = P ∧
      IsMetricSpanner P (1 + ε) run.1.light ∧
      HasLightness P run.1.light ((160000 / min ε 1) ^ (22 * d)) ∧
      (∀ c ∈ run.2,
        (c : ℝ) ≤ ((10 : ℝ) ^ 12 * (((k + 1 : ℕ) : ℝ) / min ε 1)) ^ (5 * d + 2)) := by
  intro k ε' run P
  have hε'_pos : 0 < ε' := by dsimp [ε', rescaledEps]; positivity
  have hε'_le4 : ε' ≤ 1 / 4 := min_le_right _ _
  have hε'_le3 : ε' ≤ ε / 3 := min_le_left _ _
  have hε'_ge : min ε 1 / 4 ≤ ε' := by
    dsimp [ε', rescaledEps]
    refine le_min ?_ ?_
    · have h1 := min_le_left ε 1; linarith
    · have h2 := min_le_right ε 1; linarith
  have hΦ_le_2k : Φ ≤ (2 : ℝ) ^ k := by
    have h1 : Φ ≤ (⌈Φ⌉₊ : ℝ) := Nat.le_ceil Φ
    have h2 : ⌈Φ⌉₊ ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) ⌈Φ⌉₊
    have h2r : (⌈Φ⌉₊ : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2
    exact h1.trans h2r
  have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hstep_cost_mono :
      ((10 : ℝ) ^ 11 * (((k + 1 : ℕ) : ℝ) / ε')) ^ (5 * d + 2) ≤
        ((10 : ℝ) ^ 12 * (((k + 1 : ℕ) : ℝ) / min ε 1)) ^ (5 * d + 2) := by
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hdiv : ((k + 1 : ℕ) : ℝ) / ε' ≤ ((k + 1 : ℕ) : ℝ) / (min ε 1 / 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hε'_ge
    have heq : ((k + 1 : ℕ) : ℝ) / (min ε 1 / 4) = 4 * (((k + 1 : ℕ) : ℝ) / min ε 1) := by
      field_simp
    have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / min ε 1 := by positivity
    rw [heq] at hdiv
    linarith
  -- Induction along `ops` maintaining `ds.Valid`, `ds.points = Q`, and per-step cost bounds.
  have hrun : ∀ (l : List (DynamicOp X)) (ds : FastDS X k ε') (Q : Finset X),
      ds.Valid → ds.points = Q → IsBoundedOpSeq Φ Q l →
      (runOpsFast ds l).1.Valid ∧
        (runOpsFast ds l).1.points = applyOpsSet Q l ∧
        (∀ c ∈ (runOpsFast ds l).2,
          (c : ℝ) ≤ ((10 : ℝ) ^ 12 * (((k + 1 : ℕ) : ℝ) / min ε 1)) ^ (5 * d + 2)) := by
    intro l
    induction l with
    | nil =>
      intro ds Q hval hpts _
      exact ⟨hval, hpts, fun _ h ↦ by simp [runOpsFast] at h⟩
    | cons op rest ih =>
      intro ds Q hval hpts hseq
      obtain ⟨_, hseq_next⟩ := hseq
      have hbnd_next_Φ : IsBoundedPointSet (applyOpSet Q op) 1 Φ := by
        cases rest with
        | nil => exact hseq_next
        | cons _ _ => exact hseq_next.1
      have hbnd_next_2k : IsBoundedPointSet (applyOpSet Q op) 1 ((2 : ℝ) ^ k) :=
        ⟨hbnd_next_Φ.1, fun u hu v hv ↦ (hbnd_next_Φ.2 u hu v hv).trans hΦ_le_2k⟩
      have hstep : (applyOpFast ds op).1.Valid ∧
          (applyOpFast ds op).1.points = applyOpSet Q op ∧
          ((applyOpFast ds op).2 : ℝ) ≤
            ((10 : ℝ) ^ 12 * (((k + 1 : ℕ) : ℝ) / min ε 1)) ^ (5 * d + 2) := by
        cases op with
        | insert y =>
          have hbnd' : IsBoundedPointSet (Insert.insert y ds.points) 1 ((2 : ℝ) ^ k) := by
            simpa [hpts, applyOpSet] using hbnd_next_2k
          exact ⟨ds.insertFast_valid hε'_pos hε'_le4 hval hbnd',
            by dsimp [applyOpFast, applyOpSet]; rw [ds.insertFast_points, hpts],
            (ds.insertFast_cost_le hd hε'_pos hε'_le4 hval hbnd').trans hstep_cost_mono⟩
        | delete y =>
          exact ⟨ds.deleteFast_valid hε'_pos hε'_le4 hval,
            by dsimp [applyOpFast, applyOpSet]; rw [ds.deleteFast_points, hpts],
            (ds.deleteFast_cost_le hd hε'_pos hε'_le4 hval).trans hstep_cost_mono⟩
      obtain ⟨hval_r, hpts_r, hcost_r⟩ := ih (applyOpFast ds op).1 (applyOpSet Q op)
        hstep.1 hstep.2.1 hseq_next
      refine ⟨hval_r, hpts_r, fun c hc ↦ ?_⟩
      simp only [runOpsFast, List.mem_cons] at hc
      rcases hc with rfl | hmem
      · exact hstep.2.2
      · exact hcost_r c hmem
  obtain ⟨hval_end, hpts_end, hcosts_end⟩ := hrun ops (FastDS.empty k ε') ∅
    (FastDS.valid_empty k ε') (FastDS.empty_points k ε') hbnd
  -- Apply Lemma 2.9 (`invStretch_implies_spanner`) and Lemma 2.10 (`inv_implies_lightness`).
  have hsp' : IsMetricSpanner run.1.points (1 + 3 * ε') run.1.light :=
    invStretch_implies_spanner run.1.net.hier hε'_pos (by linarith) hval_end.1.1
      hval_end.2.1 hval_end.2.2.1
  have hsp : IsMetricSpanner P (1 + ε) run.1.light := by
    rw [hpts_end] at hsp'
    exact ⟨hsp'.1, fun u hu v hv ↦ (hsp'.2 u hu v hv).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x := u) (y := v)]))⟩
  have hlight' : HasLightness run.1.points run.1.light ((40000 / ε') ^ (22 * d)) :=
    inv_implies_lightness hd run.1.net.hier hε'_pos (by linarith) hval_end.1.1
      hval_end.2.1 hval_end.2.2.1 hval_end.2.2.2.1
  have hlight : HasLightness P run.1.light ((160000 / min ε 1) ^ (22 * d)) := by
    rw [hpts_end] at hlight'
    refine hlight'.trans (mul_le_mul_of_nonneg_right ?_ (mstWeight_nonneg P))
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hdiv : 40000 / ε' ≤ 40000 / (min ε 1 / 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hε'_ge
    have heq : 40000 / (min ε 1 / 4) = 160000 / min ε 1 := by field_simp; norm_num
    linarith
  exact ⟨hpts_end, hsp, hlight, hcosts_end⟩

/-- Concrete non-degenerate intended-domain witness for Theorem 1.2 (`dynamic_light_spanner_main`)
on `(ℝ, dist)` (`d = 1`, `ε = 1 / 2`, `Φ = 8`) executing a 5-step insertion/deletion sequence
`∅ → {0} → {0, 2} → {0, 2, 5} → {0, 2, 5, 8} → {0, 2, 8}`. -/
theorem dynamic_light_spanner_real_witness :
    let ops : List (DynamicOp ℝ) :=
      [.insert 0, .insert 2, .insert 5, .insert 8, .delete 5]
    let run := runOpsFast (FastDS.empty (X := ℝ) (aspectScales 8) (rescaledEps (1 / 2))) ops
    let P : Finset ℝ := {0, 2, 8}
    run.1.points = P ∧
      IsMetricSpanner P (3 / 2) run.1.light ∧
      HasLightness P run.1.light ((320000 : ℝ) ^ 22) ∧
      (∀ c ∈ run.2, (c : ℝ) ≤ ((10 : ℝ) ^ 12 * 8) ^ 7) := by
  have hbnd : IsBoundedOpSeq (8 : ℝ) (∅ : Finset ℝ)
      [.insert 0, .insert 2, .insert 5, .insert 8, .delete 5] := by
    have hpt : ∀ S : Finset ℝ,
        (∀ u ∈ S, u = 0 ∨ u = 2 ∨ u = 5 ∨ u = 8) → IsBoundedPointSet S 1 8 := by
      intro S hS
      refine ⟨fun u hu v hv hne ↦ ?_, fun u hu v hv ↦ ?_⟩
      · rcases hS u hu with rfl | rfl | rfl | rfl <;>
        rcases hS v hv with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | (rw [Real.dist_eq]; norm_num)
      · rcases hS u hu with rfl | rfl | rfl | rfl <;>
        rcases hS v hv with rfl | rfl | rfl | rfl <;>
        (rw [Real.dist_eq]; norm_num)
    refine ⟨hpt _ (by simp), hpt _ (by simp [applyOpSet]),
      hpt _ (by intro u hu; simp [applyOpSet] at hu; tauto),
      hpt _ (by intro u hu; simp [applyOpSet] at hu; tauto),
      hpt _ (by intro u hu; simp [applyOpSet] at hu; tauto),
      hpt _ (by intro u hu; simp [applyOpSet] at hu; tauto)⟩
  have hmain := dynamic_light_spanner_main hasDoublingDim_real
    (by norm_num : (0 : ℝ) < 1 / 2)
    [.insert 0, .insert 2, .insert 5, .insert 8, .delete 5] hbnd
  have hP : applyOpsSet (∅ : Finset ℝ) [.insert 0, .insert 2, .insert 5, .insert 8, .delete 5] =
      ({0, 2, 8} : Finset ℝ) := by
    ext z
    simp only [applyOpsSet, applyOpSet, Finset.mem_erase, Finset.mem_insert,
      Finset.mem_singleton, Finset.notMem_empty, or_false]
    constructor
    · rintro ⟨h5, rfl | rfl | rfl | rfl⟩
      · right; right; rfl
      · exact (h5 rfl).elim
      · right; left; rfl
      · left; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨by norm_num, Or.inr (Or.inr (Or.inr rfl))⟩
      · exact ⟨by norm_num, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨by norm_num, Or.inl rfl⟩
  have hmin : min (1 / 2 : ℝ) 1 = 1 / 2 := min_eq_left (by norm_num)
  have hasp : aspectScales (8 : ℝ) = 3 := by
    unfold aspectScales
    have hc : ⌈(8 : ℝ)⌉₊ = 8 := by norm_num
    rw [hc]
    decide
  have h12 : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
  have h160 : (160000 / (1 / 2 : ℝ)) ^ (22 * 1) = (320000 : ℝ) ^ 22 := by norm_num
  have hcost : ((10 : ℝ) ^ 12 * (((aspectScales 8 + 1 : ℕ) : ℝ) / (1 / 2 : ℝ))) ^ (5 * 1 + 2) =
      ((10 : ℝ) ^ 12 * 8) ^ 7 := by rw [hasp]; norm_num
  dsimp only at hmain ⊢
  rw [hP, hmin, h12, h160, hcost] at hmain
  exact hmain

end MainTheorem

end Papers.arxiv_2603_23490
