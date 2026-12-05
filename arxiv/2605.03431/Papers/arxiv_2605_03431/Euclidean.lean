module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Xu, Mingdong Yang, "An Optimal
   Algorithm for Cardinality-Constrained Diameter Partitioning", arXiv:2605.03431,
   https://arxiv.org/abs/2605.03431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_03431.ExplicitAlg
public import Papers.arxiv_2605_03431.SingleCardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Euclidean Metric Reduction and Corollary 3.1 (`cor:euclidean`)

Formalizes Section 3 (`sec:euclidean`) and **Corollary 3.1** (`cor:euclidean`) of
`arXiv:2605.03431` (*An Optimal Algorithm for Cardinality-Constrained Diameter Partitioning* by
Chao Xu and Mingdong Yang) unconditionally under standard Lean axioms.

Because the four cited external geometric algorithms — planar Euclidean diameter/MIN-MST/closest
pair (Preparata–Shamos 1985), planar Euclidean MAX-MST (Monma–Paterson–Suri–Yao 1990), and
high-dimensional Euclidean MIN-MST / MAX-MST & diameter (Agarwal–Edelsbrunner–Schwarzkopf–Welzl
1991; Agarwal–Matoušek–Suri 1992) — are external literature algorithms outside Mathlib and
CslibFrontier, Section 3 is formalized as the exact `TimeM ℕ` oracle/subroutine reduction
(`euclideanDiamPartVia`, `euclideanMDCCVia`) together with:

* A proof that negating Euclidean distances fails to yield a metric on any non-trivial point set
  (`neg_euclidWeight_not_pseudoMetric`).
* Unconditional structural reductions for both diameter partitioning (via Euclidean MAX-MST and
  per-class diameters) and 2-MDCC (via Euclidean MIN-MST and per-class closest pairs).
* Unconditional correctness and additive runtime bounds combining any valid geometric MST and
  diameter / closest-pair subroutines with Theorem 2.1 (`bottleneckTreeSingleC` /
  `bottleneckTreeMaxMinSingleC`).
* Unconditional asymptotic combination theorems matching Corollary 3.1 (`cor:euclidean`):
  `O(n polylog n)` when `d = 2` (given `O(n log n)` geometric subroutines) and
  `O(n ^ (2 - 2 / (⌈d / 2⌉ + 1) + ε))` for fixed `d ≥ 3` and every `ε > 0` (proving explicitly
  that `O(n log³ n)` and `O(n log n)` are dominated by `n ^ (4 / 3) < n ^ α`).
* Unconditional concrete instantiations of the geometric subroutine contracts via Prim's algorithm
  and brute-force diameter / closest pair.

## Main definitions

* `euclidWeight`: Euclidean distance edge weights `dist (pts u) (pts v)` on `Fin n`.
* `euclidExponent`: the Agarwal et al. exponent `2 - 2 / (⌈d / 2⌉ + 1) + ε`.
* `euclideanDiamPartVia`, `euclideanMDCCVia`: explicit `TimeM ℕ` reductions to one Euclidean
  MAX-MST (resp. MIN-MST), two color-class diameter (resp. closest-pair) calls, and one Theorem 2.1
  bottleneck tree 2-coloring call.

## Main results

* `neg_euclidWeight_not_pseudoMetric`: negated Euclidean distances are not a metric whenever two
  points are distinct.
* `euclideanDiamPartVia_ret`, `euclideanDiamPartVia_time_le`: correctness and additive time bound
  for Euclidean diameter partitioning.
* `euclideanMDCCVia_ret`, `euclideanMDCCVia_time_le`: correctness and additive time bound for
  Euclidean 2-MDCC.
* `euclideanDiamPartVia_time_planar`, `euclideanMDCCVia_time_planar`: **Corollary 3.1 (`d = 2`)**
  `O(n log³ n) = O(n polylog n)` time bound.
* `euclideanDiamPartVia_time_highDim`, `euclideanMDCCVia_time_highDim`: **Corollary 3.1 (`d ≥ 3`)**
  `O(n ^ (2 - 2 / (⌈d / 2⌉ + 1) + ε))` time bound for every `ε > 0`.
-/

public section

namespace Papers.arxiv_2605_03431

open Cslib.Algorithms.Lean (TimeM)

section EuclideanWeights

/-- Pairwise Euclidean distance edge weight `w(uv) = ‖pts u - pts v‖₂` for `n` points in
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def euclidWeight {n d : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d)) :
    Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun u v => dist (pts u) (pts v), fun _ _ => dist_comm _ _⟩

@[simp]
theorem euclidWeight_mk {n d : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d)) (u v : Fin n) :
    euclidWeight pts s(u, v) = dist (pts u) (pts v) :=
  rfl

/-- **Failure of the negation reduction for Euclidean 2-MDCC** (`arXiv:2605.03431`, Section 3):
whenever `pts` contains two distinct points, negated Euclidean distances `-‖pts u - pts v‖₂` cannot
be realized as distances in any `PseudoMetricSpace` (in particular, not in `ℝ^d`). -/
theorem neg_euclidWeight_not_pseudoMetric.{u} {n d : ℕ}
    (pts : Fin n → EuclideanSpace ℝ (Fin d)) {u v : Fin n} (hne : pts u ≠ pts v) :
    ¬ ∃ (X : Type u) (_ : PseudoMetricSpace X) (q : Fin n → X),
        ∀ a b : Fin n, dist (q a) (q b) = -euclidWeight pts s(a, b) := by
  rintro ⟨X, _, q, hq⟩
  have hpos : 0 < dist (pts u) (pts v) := dist_pos.mpr hne
  have hnonneg : 0 ≤ dist (q u) (q v) := dist_nonneg
  have heq := hq u v
  simp only [euclidWeight_mk] at heq
  linarith

/-- Partition diameter equals the maximum of the two color-class diameters. -/
theorem partDiam_eq_sup {V : Type*} [Fintype V] (w : Sym2 V → ℝ) (φ : V → Bool) :
    partDiam w φ = subsetDiam w (colorClass φ false) ⊔ subsetDiam w (colorClass φ true) := by
  apply le_antisymm
  · rw [partDiam_le_iff]
    intro u v huv hcol
    cases hu : φ u
    · exact (le_subsetDiam (mem_colorClass.mpr hu)
        (mem_colorClass.mpr (hcol.symm.trans hu)) huv).trans le_sup_left
    · exact (le_subsetDiam (mem_colorClass.mpr hu)
        (mem_colorClass.mpr (hcol.symm.trans hu)) huv).trans le_sup_right
  · refine sup_le ?_ ?_ <;> rw [subsetDiam_le_iff] <;> intro u hu v hv huv
    · exact le_partDiam huv ((mem_colorClass.mp hu).trans (mem_colorClass.mp hv).symm)
    · exact le_partDiam huv ((mem_colorClass.mp hu).trans (mem_colorClass.mp hv).symm)

/-- Partition dispersion equals the minimum of the two color-class dispersions. -/
theorem partDisp_eq_inf {V : Type*} [Fintype V] (w : Sym2 V → ℝ) (φ : V → Bool) :
    partDisp w φ = subsetDisp w (colorClass φ false) ⊓ subsetDisp w (colorClass φ true) := by
  apply le_antisymm
  · refine le_inf ?_ ?_ <;> rw [le_subsetDisp_iff] <;> intro u hu v hv huv
    · exact le_partDisp_iff.mp le_rfl u v huv
        ((mem_colorClass.mp hu).trans (mem_colorClass.mp hv).symm)
    · exact le_partDisp_iff.mp le_rfl u v huv
        ((mem_colorClass.mp hu).trans (mem_colorClass.mp hv).symm)
  · rw [le_partDisp_iff]
    intro u v huv hcol
    cases hu : φ u
    · exact inf_le_left.trans (subsetDisp_le (mem_colorClass.mpr hu)
        (mem_colorClass.mpr (hcol.symm.trans hu)) huv)
    · exact inf_le_right.trans (subsetDisp_le (mem_colorClass.mpr hu)
        (mem_colorClass.mpr (hcol.symm.trans hu)) huv)

/-- Structural reduction for Euclidean diameter partitioning: for a Euclidean MAX-MST `T` and proper
2-coloring `χ` of `T`, `optDiam` reduces to the diameters of `χ⁻¹(0)` and `χ⁻¹(1)` plus `M*(c)`.
-/
theorem euclidean_diamPart_reduction {n d : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d))
    {T : SimpleGraph (Fin n)}
    (hT : IsMaxSpanningTree (⊤ : SimpleGraph (Fin n)) (euclidWeight pts) T)
    {χ : Fin n → Bool} (hχ : IsProperTwoColoring T χ) (c : ℕ) :
    optDiam (euclidWeight pts) c =
      ((subsetDiam (euclidWeight pts) (colorClass χ false) ⊔
        subsetDiam (euclidWeight pts) (colorClass χ true) : WithBot ℝ) :
        WithTop (WithBot ℝ)) ⊔ optTreeBottleneck T (euclidWeight pts) c := by
  rw [← partDiam_eq_sup]
  exact optDiam_eq_max_diam_chi_optTreeBottleneck hT hχ c

/-- Structural reduction for Euclidean 2-MDCC: for a Euclidean MIN-MST `T` and proper 2-coloring
`χ` of `T`, `optDisp` reduces to the closest-pair distances of `χ⁻¹(0)` and `χ⁻¹(1)` plus
`M_min*(c)`. -/
theorem euclidean_mdcc_reduction {n d : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d))
    {T : SimpleGraph (Fin n)} (hT : (⊤ : SimpleGraph (Fin n)).IsMST (euclidWeight pts) T)
    {χ : Fin n → Bool} (hχ : IsProperTwoColoring T χ) (c : ℕ) :
    optDisp (euclidWeight pts) c =
      ((subsetDisp (euclidWeight pts) (colorClass χ false) ⊓
        subsetDisp (euclidWeight pts) (colorClass χ true) : WithTop ℝ) :
        WithBot (WithTop ℝ)) ⊓ optTreeMaxMin T (euclidWeight pts) c := by
  rw [← partDisp_eq_inf]
  exact optDisp_eq_min_disp_chi_optTreeMaxMin hT hχ c

end EuclideanWeights

section PointPartitioning

/-- Extract the vertices in `colorClass χ b` as a list of indices in `Fin n`. -/
private def classList {n : ℕ} (χ : Fin n → Bool) (b : Bool) : List (Fin n) :=
  (List.finRange n).filter fun v => χ v == b

private theorem nodup_classList {n : ℕ} (χ : Fin n → Bool) (b : Bool) :
    (classList χ b).Nodup :=
  (List.nodup_finRange n).filter _

private theorem mem_classList_iff {n : ℕ} (χ : Fin n → Bool) (b : Bool) (v : Fin n) :
    v ∈ classList χ b ↔ v ∈ colorClass χ b := by
  simp [classList, mem_colorClass]

private theorem length_classList_add {n : ℕ} (χ : Fin n → Bool) :
    (classList χ false).length + (classList χ true).length = n := by
  have h0 : (classList χ false).length = (colorClass χ false).card := by
    rw [← List.toFinset_card_of_nodup (nodup_classList χ false)]
    congr 1
    ext v
    simp [mem_classList_iff]
  have h1 : (classList χ true).length = (colorClass χ true).card := by
    rw [← List.toFinset_card_of_nodup (nodup_classList χ true)]
    congr 1
    ext v
    simp [mem_classList_iff]
  rw [h0, h1, card_colorClass_add_card_colorClass, Fintype.card_fin]

/-- Re-index the subset of points with color `b` as `Fin (classList χ b).length → E`. -/
private def restrictPoints {n d : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (χ : Fin n → Bool) (b : Bool) :
    Fin (classList χ b).length → EuclideanSpace ℝ (Fin d) :=
  fun i => pts ((classList χ b)[i.val]'i.isLt)

private theorem subsetDiam_restrictPoints {n d : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (χ : Fin n → Bool) (b : Bool) :
    subsetDiam (euclidWeight (restrictPoints pts χ b)) Finset.univ =
      subsetDiam (euclidWeight pts) (colorClass χ b) := by
  have hnd := nodup_classList χ b
  apply le_antisymm
  · rw [subsetDiam_le_iff]
    intro i _ j _ hij
    have hne : (classList χ b)[i.val]'i.isLt ≠ (classList χ b)[j.val]'j.isLt := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact hij (Fin.ext hidx)
    have hw : euclidWeight (restrictPoints pts χ b) s(i, j) =
        euclidWeight pts s((classList χ b)[i.val]'i.isLt, (classList χ b)[j.val]'j.isLt) := rfl
    rw [hw]
    exact le_subsetDiam
      ((mem_classList_iff χ b _).mp (List.getElem_mem i.isLt))
      ((mem_classList_iff χ b _).mp (List.getElem_mem j.isLt)) hne
  · rw [subsetDiam_le_iff]
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((mem_classList_iff χ b u).mpr hu)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((mem_classList_iff χ b v).mpr hv)
    let fi : Fin (classList χ b).length := ⟨i, hi⟩
    let fj : Fin (classList χ b).length := ⟨j, hj⟩
    have hne : fi ≠ fj := by
      intro heq
      apply huv
      have : i = j := congrArg Fin.val heq
      subst this
      rfl
    have hw : euclidWeight pts s((classList χ b)[i]'hi, (classList χ b)[j]'hj) =
        euclidWeight (restrictPoints pts χ b) s(fi, fj) := rfl
    rw [hw]
    exact le_subsetDiam (Finset.mem_univ fi) (Finset.mem_univ fj) hne

private theorem subsetDisp_restrictPoints {n d : ℕ} (pts : Fin n → EuclideanSpace ℝ (Fin d))
    (χ : Fin n → Bool) (b : Bool) :
    subsetDisp (euclidWeight (restrictPoints pts χ b)) Finset.univ =
      subsetDisp (euclidWeight pts) (colorClass χ b) := by
  have hnd := nodup_classList χ b
  apply le_antisymm
  · rw [le_subsetDisp_iff]
    intro u hu v hv huv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((mem_classList_iff χ b u).mpr hu)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((mem_classList_iff χ b v).mpr hv)
    let fi : Fin (classList χ b).length := ⟨i, hi⟩
    let fj : Fin (classList χ b).length := ⟨j, hj⟩
    have hne : fi ≠ fj := by
      intro heq
      apply huv
      have : i = j := congrArg Fin.val heq
      subst this
      rfl
    have hw : euclidWeight pts s((classList χ b)[i]'hi, (classList χ b)[j]'hj) =
        euclidWeight (restrictPoints pts χ b) s(fi, fj) := rfl
    rw [hw]
    exact subsetDisp_le (Finset.mem_univ fi) (Finset.mem_univ fj) hne
  · rw [le_subsetDisp_iff]
    intro i _ j _ hij
    have hne : (classList χ b)[i.val]'i.isLt ≠ (classList χ b)[j.val]'j.isLt := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff hnd).mp heq
      exact hij (Fin.ext hidx)
    have hw : euclidWeight (restrictPoints pts χ b) s(i, j) =
        euclidWeight pts s((classList χ b)[i.val]'i.isLt, (classList χ b)[j.val]'j.isLt) := rfl
    rw [hw]
    exact subsetDisp_le
      ((mem_classList_iff χ b _).mp (List.getElem_mem i.isLt))
      ((mem_classList_iff χ b _).mp (List.getElem_mem j.isLt)) hne

end PointPartitioning

section EuclideanReductionAlgorithms

/-- **Section 3 reduction algorithm for Euclidean diameter partitioning**: given a Euclidean MAX-MST
subroutine `maxMSTAlg` and a Euclidean diameter subroutine `diamAlg`, computes the optimal
single-cardinality partition diameter using 1 MAX-MST call, 2 diameter calls (on the two color
classes of sizes summing to `n`), and 1 Theorem 2.1 bottleneck tree 2-coloring call. -/
noncomputable def euclideanDiamPartVia {d : ℕ}
    (maxMSTAlg : ∀ {k : ℕ}, (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →
      TimeM ℕ (RootedTree (Fin (k + 1))))
    (diamAlg : ∀ {k : ℕ}, (Fin k → EuclideanSpace ℝ (Fin d)) → TimeM ℕ (WithBot ℝ))
    {m : ℕ} (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : ℕ) :
    TimeM ℕ (WithBot ℝ) := do
  let t ← maxMSTAlg pts
  let χ ← treeProperColoring t
  TimeM.tick (m + 1)
  let d₀ ← diamAlg (restrictPoints pts χ false)
  let d₁ ← diamAlg (restrictPoints pts χ true)
  let mStar ← bottleneckTreeSingleC t (euclidWeight pts) c
  TimeM.tick 1
  return d₀ ⊔ d₁ ⊔ mStar

/-- **Section 3 reduction algorithm for Euclidean 2-MDCC**: given a Euclidean MIN-MST subroutine
`minMSTAlg` and a Euclidean closest-pair subroutine `closestPairAlg`, computes the optimal
single-cardinality 2-MDCC dispersion using 1 MIN-MST call, 2 closest-pair calls (on the two color
classes of sizes summing to `n`), and 1 dual Theorem 2.1 bottleneck tree 2-coloring call. -/
noncomputable def euclideanMDCCVia {d : ℕ}
    (minMSTAlg : ∀ {k : ℕ}, (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →
      TimeM ℕ (RootedTree (Fin (k + 1))))
    (closestPairAlg : ∀ {k : ℕ}, (Fin k → EuclideanSpace ℝ (Fin d)) → TimeM ℕ (WithTop ℝ))
    {m : ℕ} (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : ℕ) :
    TimeM ℕ (WithTop ℝ) := do
  let t ← minMSTAlg pts
  let χ ← treeProperColoring t
  TimeM.tick (m + 1)
  let p₀ ← closestPairAlg (restrictPoints pts χ false)
  let p₁ ← closestPairAlg (restrictPoints pts χ true)
  let mStar ← bottleneckTreeMaxMinSingleC t (euclidWeight pts) c
  TimeM.tick 1
  return p₀ ⊓ p₁ ⊓ mStar

/-- Correctness of `euclideanDiamPartVia` for any valid Euclidean MAX-MST and diameter subroutines.
-/
theorem euclideanDiamPartVia_ret {d : ℕ}
    (maxMSTAlg : ∀ {k : ℕ}, (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →
      TimeM ℕ (RootedTree (Fin (k + 1))))
    (diamAlg : ∀ {k : ℕ}, (Fin k → EuclideanSpace ℝ (Fin d)) → TimeM ℕ (WithBot ℝ))
    (hMST : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      let t := (maxMSTAlg q).ret
      t.Represents t.toSimpleGraph ∧
        IsMaxSpanningTree (⊤ : SimpleGraph (Fin (k + 1))) (euclidWeight q) t.toSimpleGraph)
    (hDiam : ∀ {k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin d)),
      (diamAlg q).ret = subsetDiam (euclidWeight q) Finset.univ)
    {m : ℕ} (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) {c : ℕ} (hc : c ≤ m + 1) :
    ((euclideanDiamPartVia maxMSTAlg diamAlg pts c).ret : WithTop (WithBot ℝ)) =
      optDiam (euclidWeight pts) c := by
  have ht := hMST pts
  set t := (maxMSTAlg pts).ret
  have hcol := treeProperColoring_spec ht.1
  set χ := (treeProperColoring t).ret
  have hbt := bottleneckTreeSingleC_ret ht.1 (euclidWeight pts) (by simpa using hc)
  simp only [euclideanDiamPartVia, TimeM.ret_bind, TimeM.ret_pure, hDiam,
    subsetDiam_restrictPoints]
  rw [euclidean_diamPart_reduction pts ht.2 hcol.2 c, ← hbt]
  rfl

/-- Correctness of `euclideanMDCCVia` for any valid Euclidean MIN-MST and closest-pair subroutines.
-/
theorem euclideanMDCCVia_ret {d : ℕ}
    (minMSTAlg : ∀ {k : ℕ}, (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →
      TimeM ℕ (RootedTree (Fin (k + 1))))
    (closestPairAlg : ∀ {k : ℕ}, (Fin k → EuclideanSpace ℝ (Fin d)) → TimeM ℕ (WithTop ℝ))
    (hMST : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      let t := (minMSTAlg q).ret
      t.Represents t.toSimpleGraph ∧
        (⊤ : SimpleGraph (Fin (k + 1))).IsMST (euclidWeight q) t.toSimpleGraph)
    (hCP : ∀ {k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin d)),
      (closestPairAlg q).ret = subsetDisp (euclidWeight q) Finset.univ)
    {m : ℕ} (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) {c : ℕ} (hc : c ≤ m + 1) :
    ((euclideanMDCCVia minMSTAlg closestPairAlg pts c).ret : WithBot (WithTop ℝ)) =
      optDisp (euclidWeight pts) c := by
  have ht := hMST pts
  set t := (minMSTAlg pts).ret
  have hcol := treeProperColoring_spec ht.1
  set χ := (treeProperColoring t).ret
  have hbt := bottleneckTreeMaxMinSingleC_ret ht.1 (euclidWeight pts) (by simpa using hc)
  simp only [euclideanMDCCVia, TimeM.ret_bind, TimeM.ret_pure, hCP, subsetDisp_restrictPoints]
  rw [euclidean_mdcc_reduction pts ht.2 hcol.2 c, ← hbt]
  rfl

/-- Exact additive time bound for `euclideanDiamPartVia` in terms of subroutine time bounds
`T_mst` and `T_diam`. -/
theorem euclideanDiamPartVia_time_le {d : ℕ}
    (maxMSTAlg : ∀ {k : ℕ}, (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →
      TimeM ℕ (RootedTree (Fin (k + 1))))
    (diamAlg : ∀ {k : ℕ}, (Fin k → EuclideanSpace ℝ (Fin d)) → TimeM ℕ (WithBot ℝ))
    (hRep : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      (maxMSTAlg q).ret.Represents (maxMSTAlg q).ret.toSimpleGraph)
    {T_mst T_diam : ℕ → ℕ}
    (hTmst : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      (maxMSTAlg q).time ≤ T_mst (k + 1))
    (hTdiam : ∀ {k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin d)),
      (diamAlg q).time ≤ T_diam k)
    {m : ℕ} (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : ℕ) :
    ∃ n₀ n₁ : ℕ, n₀ + n₁ = m + 1 ∧
      (euclideanDiamPartVia maxMSTAlg diamAlg pts c).time ≤
        T_mst (m + 1) + T_diam n₀ + T_diam n₁ +
          43 * (m + 1) * (Nat.log 2 (m + 1) + 1) ^ 3 + 13 * (m + 1) + 7 := by
  set t := (maxMSTAlg pts).ret
  have hrep := hRep pts
  have hsz : t.size = m + 1 := by simpa using hrep.size_eq_card
  have hcol : (treeProperColoring t).time = 2 * (m + 1) := (treeProperColoring_spec hrep).1
  set χ := (treeProperColoring t).ret
  refine ⟨(classList χ false).length, (classList χ true).length, length_classList_add χ, ?_⟩
  have htime_eq : (euclideanDiamPartVia maxMSTAlg diamAlg pts c).time =
      (maxMSTAlg pts).time + (treeProperColoring t).time + (m + 1) +
        (diamAlg (restrictPoints pts χ false)).time +
        (diamAlg (restrictPoints pts χ true)).time +
        (bottleneckTreeSingleC t (euclidWeight pts) c).time + 1 := by
    simp only [euclideanDiamPartVia, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      add_zero, t, χ]
    omega
  rw [htime_eq]
  have h1 := hTmst pts
  have h2 := hTdiam (restrictPoints pts χ false)
  have h3 := hTdiam (restrictPoints pts χ true)
  have h4 := bottleneckTreeSingleC_time_le t (euclidWeight pts) c
  rw [hsz] at h4
  omega

/-- Exact additive time bound for `euclideanMDCCVia` in terms of subroutine time bounds `T_mst`
and `T_cp`. -/
theorem euclideanMDCCVia_time_le {d : ℕ}
    (minMSTAlg : ∀ {k : ℕ}, (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →
      TimeM ℕ (RootedTree (Fin (k + 1))))
    (closestPairAlg : ∀ {k : ℕ}, (Fin k → EuclideanSpace ℝ (Fin d)) → TimeM ℕ (WithTop ℝ))
    (hRep : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      (minMSTAlg q).ret.Represents (minMSTAlg q).ret.toSimpleGraph)
    {T_mst T_cp : ℕ → ℕ}
    (hTmst : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      (minMSTAlg q).time ≤ T_mst (k + 1))
    (hTcp : ∀ {k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin d)),
      (closestPairAlg q).time ≤ T_cp k)
    {m : ℕ} (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : ℕ) :
    ∃ n₀ n₁ : ℕ, n₀ + n₁ = m + 1 ∧
      (euclideanMDCCVia minMSTAlg closestPairAlg pts c).time ≤
        T_mst (m + 1) + T_cp n₀ + T_cp n₁ +
          43 * (m + 1) * (Nat.log 2 (m + 1) + 1) ^ 3 + 13 * (m + 1) + 8 := by
  set t := (minMSTAlg pts).ret
  have hrep := hRep pts
  have hsz : t.size = m + 1 := by simpa using hrep.size_eq_card
  have hcol : (treeProperColoring t).time = 2 * (m + 1) := (treeProperColoring_spec hrep).1
  set χ := (treeProperColoring t).ret
  refine ⟨(classList χ false).length, (classList χ true).length, length_classList_add χ, ?_⟩
  have htime_eq : (euclideanMDCCVia minMSTAlg closestPairAlg pts c).time =
      (minMSTAlg pts).time + (treeProperColoring t).time + (m + 1) +
        (closestPairAlg (restrictPoints pts χ false)).time +
        (closestPairAlg (restrictPoints pts χ true)).time +
        (bottleneckTreeMaxMinSingleC t (euclidWeight pts) c).time + 1 := by
    simp only [euclideanMDCCVia, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      add_zero, t, χ]
    omega
  rw [htime_eq]
  have h1 := hTmst pts
  have h2 := hTcp (restrictPoints pts χ false)
  have h3 := hTcp (restrictPoints pts χ true)
  have h4 := bottleneckTreeMaxMinSingleC_time_le t (euclidWeight pts) c
  rw [hsz] at h4
  omega

end EuclideanReductionAlgorithms

/-! ### Corollary 3.1 (`cor:euclidean`): Planar (`d = 2`) and High-Dimensional (`d ≥ 3`) Bounds -/

section CorollaryEuclidean

/-- The Agarwal–Edelsbrunner–Schwarzkopf–Welzl / Agarwal–Matoušek–Suri exponent
`2 - 2 / (⌈d / 2⌉ + 1) + ε`. -/
@[expose] noncomputable def euclidExponent (d : ℕ) (ε : ℝ) : ℝ :=
  2 - 2 / (((d + 1) / 2 : ℕ) + 1 : ℝ) + ε

/-- For every `d ≥ 3` and `ε > 0`, `euclidExponent d ε > 4 / 3 > 1`. -/
theorem four_thirds_lt_euclidExponent {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    (4 : ℝ) / 3 < euclidExponent d ε := by
  unfold euclidExponent
  have hceil : (2 : ℕ) ≤ (d + 1) / 2 := by omega
  have hdenom : (3 : ℝ) ≤ (((d + 1) / 2 : ℕ) + 1 : ℝ) := by
    have : (2 : ℝ) ≤ ((d + 1) / 2 : ℕ) := by exact_mod_cast hceil
    linarith
  have hdiv : 2 / (((d + 1) / 2 : ℕ) + 1 : ℝ) ≤ (2 : ℝ) / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

private theorem nat_add_one_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := nat_add_one_le_two_pow m
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- Elementary polylog-vs-`n^(1/3)` domination: `(Nat.log 2 n + 1) ^ 3 ≤ 729 * n ^ (1 / 3)` for
every `n ≥ 1`. -/
theorem log_cube_le_rpow_one_third {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3 ≤ 729 * (n : ℝ) ^ ((1 : ℝ) / 3) := by
  set k := Nat.log 2 n
  have hstep : k + 1 ≤ 9 * 2 ^ (k / 9) := by
    have h1 : k / 9 + 1 ≤ 2 ^ (k / 9) := nat_add_one_le_two_pow (k / 9)
    omega
  have hpow9_nat : (k + 1) ^ 9 ≤ 9 ^ 9 * n := by
    have hpow2 : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    calc (k + 1) ^ 9
        ≤ (9 * 2 ^ (k / 9)) ^ 9 := Nat.pow_le_pow_left hstep 9
      _ = 9 ^ 9 * (2 ^ (k / 9)) ^ 9 := by rw [mul_pow]
      _ = 9 ^ 9 * 2 ^ (k / 9 * 9) := by rw [← pow_mul]
      _ ≤ 9 ^ 9 * 2 ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ 9 ^ 9 * n := Nat.mul_le_mul_left _ hpow2
  have hpow9_real : ((k + 1 : ℕ) : ℝ) ^ (9 : ℝ) ≤ (9 : ℝ) ^ (9 : ℝ) * (n : ℝ) := by
    have hcast : ((k + 1 : ℕ) : ℝ) ^ 9 ≤ (9 : ℝ) ^ 9 * (n : ℝ) := by exact_mod_cast hpow9_nat
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    exact hcast
  have hnonneg : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hpow9_real (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  rw [← Real.rpow_mul hnonneg, show (9 : ℝ) * (1 / 3 : ℝ) = 3 by norm_num,
    Real.mul_rpow (by positivity) hn_nonneg, ← Real.rpow_mul (by norm_num),
    show (9 : ℝ) * (1 / 3 : ℝ) = 3 by norm_num] at hrpow
  have h93 : (9 : ℝ) ^ (3 : ℝ) = 729 := by norm_num
  have h3 : ((k + 1 : ℕ) : ℝ) ^ (3 : ℝ) = ((k + 1 : ℕ) : ℝ) ^ 3 :=
    Real.rpow_natCast ((k + 1 : ℕ) : ℝ) 3
  rw [h3, h93] at hrpow
  exact hrpow

/-- Superadditivity of `x ↦ x ^ α` on nonnegative integers when `1 ≤ α`. -/
private theorem rpow_add_le_rpow_of_one_le {a b : ℕ} {α : ℝ} (hα : 1 ≤ α) :
    (a : ℝ) ^ α + (b : ℝ) ^ α ≤ ((a + b : ℕ) : ℝ) ^ α := by
  have hα0 : 0 < α := by linarith
  by_cases ha : a = 0
  · subst ha; simp [Real.zero_rpow (ne_of_gt hα0)]
  · by_cases hb : b = 0
    · subst hb; simp [Real.zero_rpow (ne_of_gt hα0)]
    · have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by positivity
      have ha_le : (a : ℝ) / ((a + b : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hab_pos]; exact_mod_cast Nat.le_add_right a b
      have hb_le : (b : ℝ) / ((a + b : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hab_pos]; exact_mod_cast Nat.le_add_left b a
      have ha_pow : ((a : ℝ) / ((a + b : ℕ) : ℝ)) ^ α ≤ (a : ℝ) / ((a + b : ℕ) : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity) ha_le hα
      have hb_pow : ((b : ℝ) / ((a + b : ℕ) : ℝ)) ^ α ≤ (b : ℝ) / ((a + b : ℕ) : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity) hb_le hα
      have hsum : ((a : ℝ) / ((a + b : ℕ) : ℝ)) ^ α + ((b : ℝ) / ((a + b : ℕ) : ℝ)) ^ α ≤ 1 := by
        calc ((a : ℝ) / ((a + b : ℕ) : ℝ)) ^ α + ((b : ℝ) / ((a + b : ℕ) : ℝ)) ^ α
            ≤ (a : ℝ) / ((a + b : ℕ) : ℝ) + (b : ℝ) / ((a + b : ℕ) : ℝ) :=
              add_le_add ha_pow hb_pow
          _ = ((a : ℝ) + (b : ℝ)) / ((a + b : ℕ) : ℝ) := (add_div _ _ _).symm
          _ = 1 := by
              have hne : (a : ℝ) + (b : ℝ) ≠ 0 := by positivity
              push_cast
              exact div_self hne
      rw [Real.div_rpow (by positivity) (le_of_lt hab_pos),
        Real.div_rpow (by positivity) (le_of_lt hab_pos), ← add_div,
        div_le_one (Real.rpow_pos_of_pos hab_pos α)] at hsum
      exact hsum

/-- **Corollary 3.1 (`cor:euclidean`, `d = 2` diameter partitioning)**: given `O(n log n)` planar
Euclidean MAX-MST and diameter subroutines, `euclideanDiamPartVia` solves single-cardinality
Euclidean diameter partitioning in `O(n log³ n) = O(n polylog n)` time. -/
theorem euclideanDiamPartVia_time_planar
    (maxMSTAlg : ∀ {k : ℕ}, (Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) →
      TimeM ℕ (RootedTree (Fin (k + 1))))
    (diamAlg : ∀ {k : ℕ}, (Fin k → EuclideanSpace ℝ (Fin 2)) → TimeM ℕ (WithBot ℝ))
    (hRep : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)),
      (maxMSTAlg q).ret.Represents (maxMSTAlg q).ret.toSimpleGraph)
    {C₁ C₂ : ℕ}
    (hTmst : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)),
      (maxMSTAlg q).time ≤ C₁ * (k + 1) * (Nat.log 2 (k + 1) + 1))
    (hTdiam : ∀ {k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin 2)),
      (diamAlg q).time ≤ C₂ * k * (Nat.log 2 k + 1))
    {m : ℕ} (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) (c : ℕ) :
    (euclideanDiamPartVia maxMSTAlg diamAlg pts c).time ≤
      (C₁ + C₂ + 63) * (m + 1) * (Nat.log 2 (m + 1) + 1) ^ 3 := by
  obtain ⟨n₀, n₁, hsum, htime⟩ :=
    euclideanDiamPartVia_time_le maxMSTAlg diamAlg hRep
      (T_mst := fun r => C₁ * r * (Nat.log 2 r + 1))
      (T_diam := fun r => C₂ * r * (Nat.log 2 r + 1)) hTmst hTdiam pts c
  set n := m + 1
  set L := Nat.log 2 n + 1
  have hn1 : 1 ≤ n := Nat.succ_pos m
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL_le_L3 : L ≤ L ^ 3 := by
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * (L * L) := Nat.mul_le_mul_left L (Nat.mul_pos hL1 hL1)
      _ = L ^ 3 := by ring
  have h1_le_nL3 : 1 ≤ n * L ^ 3 := Nat.mul_pos hn1 (Nat.one_le_pow 3 L hL1)
  have hn_le_nL3 : n ≤ n * L ^ 3 := Nat.le_mul_of_pos_right n (Nat.one_le_pow 3 L hL1)
  have hlog0 : Nat.log 2 n₀ + 1 ≤ L := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hlog1 : Nat.log 2 n₁ + 1 ≤ L := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hdiam_sum : C₂ * n₀ * (Nat.log 2 n₀ + 1) + C₂ * n₁ * (Nat.log 2 n₁ + 1) ≤
      C₂ * n * L ^ 3 := by
    calc C₂ * n₀ * (Nat.log 2 n₀ + 1) + C₂ * n₁ * (Nat.log 2 n₁ + 1)
        ≤ C₂ * n₀ * L + C₂ * n₁ * L :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hlog0) (Nat.mul_le_mul_left _ hlog1)
      _ = C₂ * (n₀ + n₁) * L := by ring
      _ = C₂ * n * L := by rw [hsum]
      _ ≤ C₂ * n * L ^ 3 := Nat.mul_le_mul_left _ hL_le_L3
  have hmst_le : C₁ * n * L ≤ C₁ * n * L ^ 3 := Nat.mul_le_mul_left _ hL_le_L3
  have hring : (C₁ + C₂ + 63) * n * L ^ 3 =
      C₁ * n * L ^ 3 + C₂ * n * L ^ 3 + 43 * n * L ^ 3 + 13 * (n * L ^ 3) + 7 * (n * L ^ 3) := by
    ring
  omega

/-- **Corollary 3.1 (`cor:euclidean`, `d = 2` 2-MDCC)**: given `O(n log n)` planar Euclidean MIN-MST
and closest-pair subroutines, `euclideanMDCCVia` solves single-cardinality Euclidean 2-MDCC in
`O(n log³ n) = O(n polylog n)` time. -/
theorem euclideanMDCCVia_time_planar
    (minMSTAlg : ∀ {k : ℕ}, (Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) →
      TimeM ℕ (RootedTree (Fin (k + 1))))
    (closestPairAlg : ∀ {k : ℕ}, (Fin k → EuclideanSpace ℝ (Fin 2)) → TimeM ℕ (WithTop ℝ))
    (hRep : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)),
      (minMSTAlg q).ret.Represents (minMSTAlg q).ret.toSimpleGraph)
    {C₁ C₂ : ℕ}
    (hTmst : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)),
      (minMSTAlg q).time ≤ C₁ * (k + 1) * (Nat.log 2 (k + 1) + 1))
    (hTcp : ∀ {k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin 2)),
      (closestPairAlg q).time ≤ C₂ * k * (Nat.log 2 k + 1))
    {m : ℕ} (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) (c : ℕ) :
    (euclideanMDCCVia minMSTAlg closestPairAlg pts c).time ≤
      (C₁ + C₂ + 64) * (m + 1) * (Nat.log 2 (m + 1) + 1) ^ 3 := by
  obtain ⟨n₀, n₁, hsum, htime⟩ :=
    euclideanMDCCVia_time_le minMSTAlg closestPairAlg hRep
      (T_mst := fun r => C₁ * r * (Nat.log 2 r + 1))
      (T_cp := fun r => C₂ * r * (Nat.log 2 r + 1)) hTmst hTcp pts c
  set n := m + 1
  set L := Nat.log 2 n + 1
  have hn1 : 1 ≤ n := Nat.succ_pos m
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL_le_L3 : L ≤ L ^ 3 := by
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * (L * L) := Nat.mul_le_mul_left L (Nat.mul_pos hL1 hL1)
      _ = L ^ 3 := by ring
  have h1_le_nL3 : 1 ≤ n * L ^ 3 := Nat.mul_pos hn1 (Nat.one_le_pow 3 L hL1)
  have hn_le_nL3 : n ≤ n * L ^ 3 := Nat.le_mul_of_pos_right n (Nat.one_le_pow 3 L hL1)
  have hlog0 : Nat.log 2 n₀ + 1 ≤ L := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hlog1 : Nat.log 2 n₁ + 1 ≤ L := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hcp_sum : C₂ * n₀ * (Nat.log 2 n₀ + 1) + C₂ * n₁ * (Nat.log 2 n₁ + 1) ≤
      C₂ * n * L ^ 3 := by
    calc C₂ * n₀ * (Nat.log 2 n₀ + 1) + C₂ * n₁ * (Nat.log 2 n₁ + 1)
        ≤ C₂ * n₀ * L + C₂ * n₁ * L :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hlog0) (Nat.mul_le_mul_left _ hlog1)
      _ = C₂ * (n₀ + n₁) * L := by ring
      _ = C₂ * n * L := by rw [hsum]
      _ ≤ C₂ * n * L ^ 3 := Nat.mul_le_mul_left _ hL_le_L3
  have hmst_le : C₁ * n * L ≤ C₁ * n * L ^ 3 := Nat.mul_le_mul_left _ hL_le_L3
  have hring : (C₁ + C₂ + 64) * n * L ^ 3 =
      C₁ * n * L ^ 3 + C₂ * n * L ^ 3 + 43 * n * L ^ 3 + 13 * (n * L ^ 3) + 8 * (n * L ^ 3) := by
    ring
  omega

/-- **Corollary 3.1 (`cor:euclidean`, `d ≥ 3` diameter partitioning)**: for fixed `d ≥ 3` and every
`ε > 0`, given `O(n ^ α)` Euclidean MAX-MST and diameter subroutines where
`α = 2 - 2 / (⌈d / 2⌉ + 1) + ε`, `euclideanDiamPartVia` solves single-cardinality Euclidean
diameter partitioning in `O(n ^ α)` time (the `O(n log³ n)` tree 2-coloring cost is strictly
dominated by `n ^ (4 / 3) < n ^ α`). -/
theorem euclideanDiamPartVia_time_highDim {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (maxMSTAlg : ∀ {k : ℕ}, (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →
      TimeM ℕ (RootedTree (Fin (k + 1))))
    (diamAlg : ∀ {k : ℕ}, (Fin k → EuclideanSpace ℝ (Fin d)) → TimeM ℕ (WithBot ℝ))
    (hRep : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      (maxMSTAlg q).ret.Represents (maxMSTAlg q).ret.toSimpleGraph)
    {C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hTmst : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      ((maxMSTAlg q).time : ℝ) ≤ C₁ * ((k + 1 : ℕ) : ℝ) ^ euclidExponent d ε)
    (hTdiam : ∀ {k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin d)),
      ((diamAlg q).time : ℝ) ≤ C₂ * (k : ℝ) ^ euclidExponent d ε)
    {m : ℕ} (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : ℕ) :
    ((euclideanDiamPartVia maxMSTAlg diamAlg pts c).time : ℝ) ≤
      (C₁ + C₂ + 31367) * ((m + 1 : ℕ) : ℝ) ^ euclidExponent d ε := by
  let n := m + 1
  set α := euclidExponent d ε
  have hα_gt : (4 : ℝ) / 3 < α := four_thirds_lt_euclidExponent hd hε
  have hα_ge1 : (1 : ℝ) ≤ α := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_rpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn_ge1 (by linarith)
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ α := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hn_ge1 hα_ge1
  have hnlog3 : (n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3 ≤ 729 * (n : ℝ) ^ α := by
    have h1 := log_cube_le_rpow_one_third (Nat.succ_pos m)
    have h43 : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((4 : ℝ) / 3) := by
      calc (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 3) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ ((4 : ℝ) / 3) := by norm_num
    have hmono : (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (le_of_lt hα_gt)
    calc (n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3
        ≤ (n : ℝ) * (729 * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 729 * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      _ = 729 * (n : ℝ) ^ ((4 : ℝ) / 3) := by rw [h43]
      _ ≤ 729 * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hmono (by norm_num)
  set t := (maxMSTAlg pts).ret
  have hrep := hRep pts
  have hsz : t.size = n := by simpa [n] using hrep.size_eq_card
  have hcol : (treeProperColoring t).time = 2 * n := (treeProperColoring_spec hrep).1
  set χ := (treeProperColoring t).ret
  have hbt := bottleneckTreeSingleC_time_le t (euclidWeight pts) c
  rw [hsz] at hbt
  have htime_eq : (euclideanDiamPartVia maxMSTAlg diamAlg pts c).time =
      (maxMSTAlg pts).time + (treeProperColoring t).time + n +
        (diamAlg (restrictPoints pts χ false)).time +
        (diamAlg (restrictPoints pts χ true)).time +
        (bottleneckTreeSingleC t (euclidWeight pts) c).time + 1 := by
    simp only [euclideanDiamPartVia, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      add_zero, t, χ, n]
    omega
  have htime_nat : (euclideanDiamPartVia maxMSTAlg diamAlg pts c).time ≤
      (maxMSTAlg pts).time + (diamAlg (restrictPoints pts χ false)).time +
      (diamAlg (restrictPoints pts χ true)).time +
      43 * n * (Nat.log 2 n + 1) ^ 3 + 13 * n + 7 := by
    rw [htime_eq]
    omega
  have htime_real : ((euclideanDiamPartVia maxMSTAlg diamAlg pts c).time : ℝ) ≤
      ((maxMSTAlg pts).time : ℝ) + ((diamAlg (restrictPoints pts χ false)).time : ℝ) +
      ((diamAlg (restrictPoints pts χ true)).time : ℝ) +
      43 * ((n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3) + 13 * (n : ℝ) + 7 := by
    exact_mod_cast (by simpa [mul_assoc] using htime_nat :
      (euclideanDiamPartVia maxMSTAlg diamAlg pts c).time ≤
        (maxMSTAlg pts).time + (diamAlg (restrictPoints pts χ false)).time +
        (diamAlg (restrictPoints pts χ true)).time +
        43 * (n * (Nat.log 2 n + 1) ^ 3) + 13 * n + 7)
  have hsup : ((classList χ false).length : ℝ) ^ α + ((classList χ true).length : ℝ) ^ α ≤
      (n : ℝ) ^ α := by
    have := rpow_add_le_rpow_of_one_le (a := (classList χ false).length)
      (b := (classList χ true).length) hα_ge1
    rwa [length_classList_add χ] at this
  have hd_sum : ((diamAlg (restrictPoints pts χ false)).time : ℝ) +
      ((diamAlg (restrictPoints pts χ true)).time : ℝ) ≤ C₂ * (n : ℝ) ^ α := by
    calc ((diamAlg (restrictPoints pts χ false)).time : ℝ) +
          ((diamAlg (restrictPoints pts χ true)).time : ℝ)
        ≤ C₂ * ((classList χ false).length : ℝ) ^ α +
          C₂ * ((classList χ true).length : ℝ) ^ α :=
          add_le_add (hTdiam _) (hTdiam _)
      _ = C₂ * (((classList χ false).length : ℝ) ^ α + ((classList χ true).length : ℝ) ^ α) := by
          ring
      _ ≤ C₂ * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hsup hC₂
  have hmst_r : ((maxMSTAlg pts).time : ℝ) ≤ C₁ * (n : ℝ) ^ α := hTmst pts
  linarith

/-- **Corollary 3.1 (`cor:euclidean`, `d ≥ 3` 2-MDCC)**: for fixed `d ≥ 3` and every `ε > 0`, given
an `O(n ^ α)` Euclidean MIN-MST subroutine (`α = 2 - 2 / (⌈d / 2⌉ + 1) + ε`) and an `O(n log n)`
closest-pair subroutine, `euclideanMDCCVia` solves single-cardinality Euclidean 2-MDCC in
`O(n ^ α)` time (both closest pair and bottleneck tree 2-coloring are dominated by the MST term).
-/
theorem euclideanMDCCVia_time_highDim {d : ℕ} (hd : 3 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (minMSTAlg : ∀ {k : ℕ}, (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) →
      TimeM ℕ (RootedTree (Fin (k + 1))))
    (closestPairAlg : ∀ {k : ℕ}, (Fin k → EuclideanSpace ℝ (Fin d)) → TimeM ℕ (WithTop ℝ))
    (hRep : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      (minMSTAlg q).ret.Represents (minMSTAlg q).ret.toSimpleGraph)
    {C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hTmst : ∀ {k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)),
      ((minMSTAlg q).time : ℝ) ≤ C₁ * ((k + 1 : ℕ) : ℝ) ^ euclidExponent d ε)
    (hTcp : ∀ {k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin d)),
      ((closestPairAlg q).time : ℝ) ≤ C₂ * (k : ℝ) * ((Nat.log 2 k + 1 : ℕ) : ℝ))
    {m : ℕ} (pts : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : ℕ) :
    ((euclideanMDCCVia minMSTAlg closestPairAlg pts c).time : ℝ) ≤
      (C₁ + 729 * C₂ + 31368) * ((m + 1 : ℕ) : ℝ) ^ euclidExponent d ε := by
  let n := m + 1
  set α := euclidExponent d ε
  have hα_gt : (4 : ℝ) / 3 < α := four_thirds_lt_euclidExponent hd hε
  have hα_ge1 : (1 : ℝ) ≤ α := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_rpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn_ge1 (by linarith)
  have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ α := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hn_ge1 hα_ge1
  have hnlog3 : (n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3 ≤ 729 * (n : ℝ) ^ α := by
    have h1 := log_cube_le_rpow_one_third (Nat.succ_pos m)
    have h43 : (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((4 : ℝ) / 3) := by
      calc (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 3) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ ((4 : ℝ) / 3) := by norm_num
    have hmono : (n : ℝ) ^ ((4 : ℝ) / 3) ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (le_of_lt hα_gt)
    calc (n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3
        ≤ (n : ℝ) * (729 * (n : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 729 * ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      _ = 729 * (n : ℝ) ^ ((4 : ℝ) / 3) := by rw [h43]
      _ ≤ 729 * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hmono (by norm_num)
  have hlog_le_cube : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hcube : ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3 =
        ((Nat.log 2 n + 1 : ℕ) : ℝ) *
          (((Nat.log 2 n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by ring
    nlinarith
  set t := (minMSTAlg pts).ret
  have hrep := hRep pts
  have hsz : t.size = n := by simpa [n] using hrep.size_eq_card
  have hcol : (treeProperColoring t).time = 2 * n := (treeProperColoring_spec hrep).1
  set χ := (treeProperColoring t).ret
  have hbt := bottleneckTreeMaxMinSingleC_time_le t (euclidWeight pts) c
  rw [hsz] at hbt
  have htime_eq : (euclideanMDCCVia minMSTAlg closestPairAlg pts c).time =
      (minMSTAlg pts).time + (treeProperColoring t).time + n +
        (closestPairAlg (restrictPoints pts χ false)).time +
        (closestPairAlg (restrictPoints pts χ true)).time +
        (bottleneckTreeMaxMinSingleC t (euclidWeight pts) c).time + 1 := by
    simp only [euclideanMDCCVia, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
      add_zero, t, χ, n]
    omega
  have htime_nat : (euclideanMDCCVia minMSTAlg closestPairAlg pts c).time ≤
      (minMSTAlg pts).time + (closestPairAlg (restrictPoints pts χ false)).time +
      (closestPairAlg (restrictPoints pts χ true)).time +
      43 * n * (Nat.log 2 n + 1) ^ 3 + 13 * n + 8 := by
    rw [htime_eq]
    omega
  have htime_real : ((euclideanMDCCVia minMSTAlg closestPairAlg pts c).time : ℝ) ≤
      ((minMSTAlg pts).time : ℝ) + ((closestPairAlg (restrictPoints pts χ false)).time : ℝ) +
      ((closestPairAlg (restrictPoints pts χ true)).time : ℝ) +
      43 * ((n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3) + 13 * (n : ℝ) + 8 := by
    exact_mod_cast (by simpa [mul_assoc] using htime_nat :
      (euclideanMDCCVia minMSTAlg closestPairAlg pts c).time ≤
        (minMSTAlg pts).time + (closestPairAlg (restrictPoints pts χ false)).time +
        (closestPairAlg (restrictPoints pts χ true)).time +
        43 * (n * (Nat.log 2 n + 1) ^ 3) + 13 * n + 8)
  have hlen_sum := length_classList_add χ
  have hlog0 : ((Nat.log 2 (classList χ false).length + 1 : ℕ) : ℝ) ≤
      ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right
      (Nat.log_mono_right (by omega : (classList χ false).length ≤ n)) 1
  have hlog1 : ((Nat.log 2 (classList χ true).length + 1 : ℕ) : ℝ) ≤
      ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right
      (Nat.log_mono_right (by omega : (classList χ true).length ≤ n)) 1
  have hcp_sum : ((closestPairAlg (restrictPoints pts χ false)).time : ℝ) +
      ((closestPairAlg (restrictPoints pts χ true)).time : ℝ) ≤ 729 * C₂ * (n : ℝ) ^ α := by
    have hsum_cast : ((classList χ false).length : ℝ) + ((classList χ true).length : ℝ) =
        (n : ℝ) := by exact_mod_cast hlen_sum
    calc ((closestPairAlg (restrictPoints pts χ false)).time : ℝ) +
          ((closestPairAlg (restrictPoints pts χ true)).time : ℝ)
        ≤ C₂ * ((classList χ false).length : ℝ) *
            ((Nat.log 2 (classList χ false).length + 1 : ℕ) : ℝ) +
          C₂ * ((classList χ true).length : ℝ) *
            ((Nat.log 2 (classList χ true).length + 1 : ℕ) : ℝ) :=
          add_le_add (hTcp _) (hTcp _)
      _ ≤ C₂ * ((classList χ false).length : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) +
          C₂ * ((classList χ true).length : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hlog0 (by positivity))
            (mul_le_mul_of_nonneg_left hlog1 (by positivity))
      _ = C₂ * (((classList χ false).length : ℝ) + ((classList χ true).length : ℝ)) *
            ((Nat.log 2 n + 1 : ℕ) : ℝ) := by ring
      _ = C₂ * ((n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ)) := by rw [hsum_cast]; ring
      _ ≤ C₂ * ((n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le_cube (by positivity)) hC₂
      _ ≤ C₂ * (729 * (n : ℝ) ^ α) := mul_le_mul_of_nonneg_left hnlog3 hC₂
      _ = 729 * C₂ * (n : ℝ) ^ α := by ring
  have hmst_r : ((minMSTAlg pts).time : ℝ) ≤ C₁ * (n : ℝ) ^ α := hTmst pts
  linarith

end CorollaryEuclidean

end Papers.arxiv_2605_03431
