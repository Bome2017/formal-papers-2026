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

public import Papers.arxiv_2605_03431.Euclidean
public import Papers.arxiv_2605_03431.LowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Instances

Constructs concrete non-degenerate witnesses demonstrating joint satisfiability of the hypotheses
of all headline theorems in `Papers.arxiv_2605_03431`:

1. A 4-vertex non-metric weighted graph with negative and positive edge weights instantiating
   Equation (1), Lemma 1.1, Theorem 2.1, Theorem 2.2, and Corollary 2.1 simultaneously.
2. Concrete unconditional `TimeM ℕ` Euclidean MAX-MST, MIN-MST, diameter, and closest-pair
   subroutines (via Prim's algorithm and brute-force scans) inhabiting the reduction contracts of
   Section 3 (`euclideanDiamPartVia`, `euclideanMDCCVia`) on non-degenerate point sets in `ℝ²`
   and `ℝ³`.
3. Concrete `{1, 2}`-metric instances and a query algorithm inhabiting the hypotheses of
   Theorem 4.1 (`diameterPartition_randomized_query_lower_bound`,
   `mdcc_randomized_query_lower_bound`) for `n = 4` (`m = 2`).
-/

public section

namespace Papers.arxiv_2605_03431

open Cslib.Algorithms.Lean (TimeM)
open Convexity Cslib

/-! ### 1. Non-metric 4-vertex graph witness for Lemma 1.1, Theorems 2.1–2.2, and Corollary 2.1 -/

/-- Concrete 4-vertex non-metric weight function containing both negative and positive weights. -/
private def sampleWeight4 : Sym2 (Fin 4) → ℝ :=
  Sym2.lift ⟨fun u v =>
    match u.val, v.val with
    | 0, 1 | 1, 0 => 10
    | 1, 2 | 2, 1 => 8
    | 2, 3 | 3, 2 => 7
    | 0, 2 | 2, 0 => -3
    | 1, 3 | 3, 1 => 4
    | 0, 3 | 3, 0 => 6
    | _, _ => 0,
    fun u v => by
      fin_cases u <;> fin_cases v <;> rfl⟩

/-- Joint non-vacuity witness on a 4-vertex non-metric graph with negative edge weights:
exhibits a rooted MAX-MST `t`, proper 2-coloring `χ` with both classes nonempty, and verifies
the reduction, single-cardinality algorithm, tree DP, and Corollary 2.1 reconstruction
simultaneously.
-/
theorem nonvacuity_general_graph_four :
    ∃ (w : Sym2 (Fin 4) → ℝ) (T : SimpleGraph (Fin 4)) (t : RootedTree (Fin 4))
      (χ : Fin 4 → Bool),
      (∃ u v : Fin 4, w s(u, v) < 0) ∧
      t.Represents T ∧
      IsMaxSpanningTree (⊤ : SimpleGraph (Fin 4)) w T ∧
      IsProperTwoColoring T χ ∧
      0 < (colorClass χ false).card ∧
      0 < (colorClass χ true).card ∧
      ((bottleneckTreeSingleC t w 2).ret : WithTop (WithBot ℝ)) = optTreeBottleneck T w 2 ∧
      treeDPOpt (treeDP w t).ret 2 = optTreeBottleneck T w 2 ∧
      optDiam w 2 = (partDiam w χ : WithTop (WithBot ℝ)) ⊔ optTreeBottleneck T w 2 := by
  have hprim := primMaxSpanningTree_spec sampleWeight4
  set t := (primMaxSpanningTree sampleWeight4).ret
  set T := t.toSimpleGraph
  have hcol := treeProperColoring_spec hprim.2.1
  set χ := (treeProperColoring t).ret
  have h01_adj : ∃ u v : Fin 4, T.Adj u v := by
    have htree := hprim.2.2.1.2
    obtain ⟨p⟩ := htree.connected (0 : Fin 4) (1 : Fin 4)
    cases p with
    | @cons _ b _ hab _ => exact ⟨0, b, hab⟩
  obtain ⟨u, v, huv⟩ := h01_adj
  have hne_col : χ u ≠ χ v := hcol.2 huv
  have hpos0 : 0 < (colorClass χ false).card := by
    cases hu : χ u
    · exact Finset.card_pos.mpr ⟨u, mem_colorClass.mpr hu⟩
    · have hv : χ v = false := by
        cases h : χ v
        · rfl
        · exact False.elim (hne_col (hu.trans h.symm))
      exact Finset.card_pos.mpr ⟨v, mem_colorClass.mpr hv⟩
  have hpos1 : 0 < (colorClass χ true).card := by
    cases hu : χ u
    · have hv : χ v = true := by
        cases h : χ v
        · exact False.elim (hne_col (hu.trans h.symm))
        · rfl
      exact Finset.card_pos.mpr ⟨v, mem_colorClass.mpr hv⟩
    · exact Finset.card_pos.mpr ⟨u, mem_colorClass.mpr hu⟩
  refine ⟨sampleWeight4, T, t, χ, ⟨0, 2, by norm_num [sampleWeight4]⟩,
    hprim.2.1, hprim.2.2, hcol.2, hpos0, hpos1,
    bottleneckTreeSingleC_ret hprim.2.1 sampleWeight4 (by decide),
    treeDPOpt_eq_optTreeBottleneck hprim.2.1 sampleWeight4 2,
    optDiam_eq_max_diam_chi_optTreeBottleneck hprim.2.2 hcol.2 2⟩

/-! ### 2. Concrete Euclidean subroutine witnesses in `ℝ²` and `ℝ³` -/

/-- Brute-force `O(n²)` Euclidean diameter subroutine witnessing the `diamAlg` contract of
Section 3. -/
noncomputable def bruteForceEuclidDiam {d k : ℕ}
    (q : Fin k → EuclideanSpace ℝ (Fin d)) : TimeM ℕ (WithBot ℝ) :=
  bruteForcePartDiam (euclidWeight q) (fun _ => false)

private theorem bruteForceEuclidDiam_ret {d k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin d)) :
    (bruteForceEuclidDiam q).ret = subsetDiam (euclidWeight q) Finset.univ := by
  have h := (bruteForcePartDiam_spec (euclidWeight q) (fun _ => false)).2
  rw [bruteForceEuclidDiam, h]
  have h0 : colorClass (fun _ : Fin k => false) false = Finset.univ := by
    ext v; simp [mem_colorClass]
  have h1 : colorClass (fun _ : Fin k => false) true = ∅ := by
    ext v; simp [mem_colorClass]
  simp [partDiam_eq_sup, h0, h1]

/-- Brute-force `O(n²)` Euclidean closest-pair subroutine witnessing the `closestPairAlg` contract
of Section 3. -/
noncomputable def bruteForceEuclidClosestPair {d k : ℕ}
    (q : Fin k → EuclideanSpace ℝ (Fin d)) : TimeM ℕ (WithTop ℝ) := do
  let res ← bruteForcePartDiam (fun e => -euclidWeight q e) (fun _ => false)
  return negWithBot res

private theorem bruteForceEuclidClosestPair_ret {d k : ℕ} (q : Fin k → EuclideanSpace ℝ (Fin d)) :
    (bruteForceEuclidClosestPair q).ret = subsetDisp (euclidWeight q) Finset.univ := by
  have h := (bruteForcePartDiam_spec (fun e => -euclidWeight q e) (fun _ => false)).2
  simp only [bruteForceEuclidClosestPair, TimeM.ret_bind, TimeM.ret_pure, h]
  have h0 : colorClass (fun _ : Fin k => false) false = Finset.univ := by
    ext v; simp [mem_colorClass]
  have h1 : colorClass (fun _ : Fin k => false) true = ∅ := by
    ext v; simp [mem_colorClass]
  rw [subsetDisp_eq_negWithBot_subsetDiam_neg]
  simp [partDiam_eq_sup, h0, h1]

/-- Joint non-vacuity witness for Section 3 (`euclideanDiamPartVia` and `euclideanMDCCVia`) on
four distinct points in `ℝ^d` (`d ≥ 1`), showing both subroutine contracts and the failure of
Euclidean negation are jointly inhabited. -/
theorem nonvacuity_euclidean_reduction.{u} (d : ℕ) (hd : 1 ≤ d) :
    ∃ pts : Fin 4 → EuclideanSpace ℝ (Fin d),
      pts 0 ≠ pts 1 ∧
      (¬ ∃ (X : Type u) (_ : PseudoMetricSpace X) (q : Fin 4 → X),
        ∀ a b : Fin 4, dist (q a) (q b) = -euclidWeight pts s(a, b)) ∧
      ((euclideanDiamPartVia
        (fun q => primMaxSpanningTree (euclidWeight q))
        bruteForceEuclidDiam pts 2).ret : WithTop (WithBot ℝ)) =
          optDiam (euclidWeight pts) 2 ∧
      ((euclideanMDCCVia
        (fun q => primMaxSpanningTree (fun e => -euclidWeight q e))
        bruteForceEuclidClosestPair pts 2).ret : WithBot (WithTop ℝ)) =
          optDisp (euclidWeight pts) 2 := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let pts : Fin 4 → EuclideanSpace ℝ (Fin d) := fun i => (i.val : ℝ) • e0
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v ⟨0, hd⟩) h
    simp [e0] at h0
  have hne01 : pts 0 ≠ pts 1 := by
    intro h
    have : (0 : EuclideanSpace ℝ (Fin d)) = e0 := by simpa [pts] using h
    exact he0_ne this.symm
  refine ⟨pts, hne01, neg_euclidWeight_not_pseudoMetric pts hne01, ?_, ?_⟩
  · exact euclideanDiamPartVia_ret
      (fun q => primMaxSpanningTree (euclidWeight q))
      bruteForceEuclidDiam
      (fun q => ⟨(primMaxSpanningTree_spec (euclidWeight q)).2.1,
        (primMaxSpanningTree_spec (euclidWeight q)).2.2⟩)
      (fun q => bruteForceEuclidDiam_ret q)
      pts (by decide)
  · exact euclideanMDCCVia_ret
      (fun q => primMaxSpanningTree (fun e => -euclidWeight q e))
      bruteForceEuclidClosestPair
      (fun q => ⟨(primMaxSpanningTree_spec (fun e => -euclidWeight q e)).2.1,
        (isMaxSpanningTree_iff_isMST_neg ⊤ (fun e => -euclidWeight q e) _).mp
          (primMaxSpanningTree_spec (fun e => -euclidWeight q e)).2.2 |>.elim fun h1 h2 =>
            ⟨h1, fun T' hT' => by
              have := h2 T' hT'
              simpa [edgeWeightSum_neg] using this⟩⟩)
      (fun q => bruteForceEuclidClosestPair_ret q)
      pts (by decide)

/-! ### 3. Joint non-vacuity witness for Section 4 (`thm:lower-bound`) at `n = 4` (`m = 2`) -/

/-- Query all ordered pairs `(u, v)` in `Fin n` and evaluate a function `f` of the queried weight
matrix, witnessing that `RandomizedEdgeQueryAlg` is inhabited by exact zero-error algorithms. -/
private noncomputable def queryAllPairs {n : ℕ} {α : Type}
    (pairs : List (Sym2 (Fin n))) (acc : Sym2 (Fin n) → ℝ)
    (finish : (Sym2 (Fin n) → ℝ) → α) : FreeM (EdgeWeightQuery n) α :=
  match pairs with
  | [] => pure (finish acc)
  | e :: rest =>
    FreeM.liftBind (EdgeWeightQuery.weight e) fun val =>
      queryAllPairs rest (Function.update acc e val) finish

private theorem queryAllPairs_eval {n : ℕ} {α : Type} (w : Sym2 (Fin n) → ℝ)
    (pairs : List (Sym2 (Fin n))) (acc : Sym2 (Fin n) → ℝ)
    (finish : (Sym2 (Fin n) → ℝ) → α)
    (hagree : ∀ e, e ∉ pairs → acc e = w e) :
    (queryAllPairs pairs acc finish).eval (weightOracle w) = finish w := by
  induction pairs generalizing acc with
  | nil =>
    have heq : acc = w := funext fun e => hagree e List.not_mem_nil
    simp [queryAllPairs, heq]
  | cons e rest ih =>
    have hstep : (queryAllPairs (e :: rest) acc finish).eval (weightOracle w) =
        (queryAllPairs rest (Function.update acc e (w e)) finish).eval (weightOracle w) := rfl
    rw [hstep]
    apply ih
    intro e' he'
    by_cases h : e' = e
    · subst h; simp
    · rw [Function.update_of_ne h]
      exact hagree e' (by simp [h, he'])

/-- Joint non-vacuity witness for Theorem 4.1 (`thm:lower-bound`) at `n = 4` (`m = 2`, `c = 2`):
exhibits an exact deterministic (hence error-0) edge-weight query algorithm satisfying every
hypothesis of both `diameterPartition_randomized_query_lower_bound` and
`mdcc_randomized_query_lower_bound`, together with distinguishing `{1, 2}`-metric instances. -/
theorem nonvacuity_lower_bound_four :
    ∃ (μ₁ : RandomizedEdgeQueryAlg 4 (WithTop (WithBot ℝ)))
      (μ₂ : RandomizedEdgeQueryAlg 4 (WithBot (WithTop ℝ))),
      (∀ w : Sym2 (Fin 4) → ℝ, IsOneTwoMetric w →
        μ₁.errorProb (fun p => p.eval (weightOracle w) = optDiam w 2) ≤ (1 : ℝ) / 3) ∧
      (∀ w : Sym2 (Fin 4) → ℝ, IsOneTwoMetric w →
        μ₂.errorProb (fun p => p.eval (weightOracle w) = optDisp w 2) ≤ (1 : ℝ) / 3) ∧
      optDiam (advDiamWeight 2 (fun _ => false)) 2 ≠
        optDiam (advDiamWeight 2 (fun _ => true)) 2 ∧
      optDisp (advDispWeight 2 (fun _ => false)) 2 ≠
        optDisp (advDispWeight 2 (fun _ => true)) 2 := by
  classical
  let allEdges : List (Sym2 (Fin 4)) := (Finset.univ : Finset (Sym2 (Fin 4))).toList
  let alg₁ : FreeM (EdgeWeightQuery 4) (WithTop (WithBot ℝ)) :=
    queryAllPairs allEdges (fun _ => 0) (fun w => optDiam w 2)
  let alg₂ : FreeM (EdgeWeightQuery 4) (WithBot (WithTop ℝ)) :=
    queryAllPairs allEdges (fun _ => 0) (fun w => optDisp w 2)
  refine ⟨StdSimplex.single alg₁, StdSimplex.single alg₂, ?_, ?_, ?_, ?_⟩
  · intro w _
    have heval : alg₁.eval (weightOracle w) = optDiam w 2 :=
      queryAllPairs_eval w allEdges (fun _ => 0) (fun w => optDiam w 2) fun e he =>
        False.elim (he (Finset.mem_toList.mpr (Finset.mem_univ e)))
    have h0 :
        (StdSimplex.single alg₁).errorProb
          (fun p => p.eval (weightOracle w) = optDiam w 2) = 0 :=
      StdSimplex.errorProb_single_of_pos heval
    rw [h0]
    norm_num
  · intro w _
    have heval : alg₂.eval (weightOracle w) = optDisp w 2 :=
      queryAllPairs_eval w allEdges (fun _ => 0) (fun w => optDisp w 2) fun e he =>
        False.elim (he (Finset.mem_toList.mpr (Finset.mem_univ e)))
    have h0 :
        (StdSimplex.single alg₂).errorProb
          (fun p => p.eval (weightOracle w) = optDisp w 2) = 0 :=
      StdSimplex.errorProb_single_of_pos heval
    rw [h0]
    norm_num
  · rw [optDiam_advDiamWeight (by decide), optDiam_advDiamWeight (by decide)]
    have h0 : threshold (Nat.choose 2 2) 1 (fun _ => false) = false := by
      rw [threshold_one_right]; simp
    have h1 : threshold (Nat.choose 2 2) 1 (fun _ => true) = true := by
      rw [threshold_one_right]
      simp only [exists_const_iff, Nat.choose_self, and_true, decide_eq_true_eq]
      exact ⟨0⟩
    rw [h0, h1]
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, WithTop.coe_eq_coe, WithBot.coe_eq_coe]
    norm_num
  · rw [optDisp_advDispWeight (by decide), optDisp_advDispWeight (by decide)]
    have h0 : threshold (Nat.choose 2 2) 1 (fun _ => false) = false := by
      rw [threshold_one_right]; simp
    have h1 : threshold (Nat.choose 2 2) 1 (fun _ => true) = true := by
      rw [threshold_one_right]
      simp only [exists_const_iff, Nat.choose_self, and_true, decide_eq_true_eq]
      exact ⟨0⟩
    rw [h0, h1]
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, WithBot.coe_eq_coe, WithTop.coe_eq_coe]
    norm_num

end Papers.arxiv_2605_03431
