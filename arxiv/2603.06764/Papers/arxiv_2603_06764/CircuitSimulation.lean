module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov, Aleks Kissinger, "Efficient
   Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus", arXiv:2603.06764,
   https://arxiv.org/abs/2603.06764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06764.CircuitCompilation
public import Papers.arxiv_2603_06764.Heuristics
public import Papers.arxiv_2603_06764.ZXReduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-Width–Based Quantum Circuit Simulation (Algorithm 1 & Corollaries)

Formalization of Algorithm 1 (`\label{sim-algorithm}`, `main.tex:211-222`), Corollary
`naive-sim-corollary` (`\label{naive-sim-corollary}`, `main.tex:329-336`), Corollary
`t-count-corollary` (`\label{t-count-corollary}`, `main.tex:338-347`), and joint non-degenerate
non-vacuity witnesses for Fedor Kuyanov and Aleks Kissinger, *Efficient Classical Simulation of
Low-Rank-Width Quantum Circuits Using ZX-Calculus* (`arXiv:2603.06764`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2603_06764.simulateCircuitWithDecomp`: Algorithm 1 (`sim-algorithm`) contracting
  the compiled and plugged ZX-diagram along any supplied rank-decomposition `T`.
* `Papers.arxiv_2603_06764.simulateCircuitNaive`: Algorithm 1 instantiated with the `rw-flow`
  linear rank-decomposition obtained from the compiled circuit's `ExtendedGFlow`.
* `Papers.arxiv_2603_06764.simulateCircuitByTCount`: Algorithm 1 instantiated with closed
  ZX-diagram gadget reduction (`exists_gadgetReduced`) and the phase-gadget unit rank-decomposition
  (`IsGadgetReduced.exists_phaseGadget_binTree`).

## Main results

* `Papers.arxiv_2603_06764.sim_algorithm_correct`: exactness and `O((|V| + 1)^3 · flops(T))`
  complexity of Algorithm 1 for any supplied rank-decomposition `T`.
* `Papers.arxiv_2603_06764.naive_sim_corollary`: exact amplitude
  simulation of any `n`-qubit circuit `C` in `≤ 105 * (n + 2 * C.length + 1)^4 * 2^n` operations.
* `Papers.arxiv_2603_06764.t_count_corollary`: exact amplitude
  simulation of any Clifford + `t`-non-Clifford circuit `C` in
  `≤ 105 * (2 * nonCliffordCount C + 1)^4 * 2^(nonCliffordCount C / 2)` operations.
* `Papers.arxiv_2603_06764.witness_clifford_t_circuit`,
  `Papers.arxiv_2603_06764.witness_nontrivial_gflow`,
  `Papers.arxiv_2603_06764.witness_nontrivial_contraction`: joint non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2603_06764

open Cslib.Circuits.Frontier.Carving Cslib.Quantum GraphLikeZX Matrix

/-! ### Un-Normalizing Closed Contraction Output -/

private lemma sqrt2_pow_mul_evalClosed {V : Type*} [Fintype V] (D : GraphLikeZX V)
    [Fintype D.graph.edgeSet] :
    ((Real.sqrt 2 : ℝ) : ℂ) ^ D.graph.edgeFinset.card * D.evalClosed = D.evalUnnorm := by
  rw [GraphLikeZX.evalClosed_eq, ← mul_assoc, ← mul_pow, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), Complex.ofReal_one, one_pow, one_mul]

/-! ### Algorithm 1 (`sim-algorithm`, `main.tex:211-222`) -/

/-- **Algorithm 1 (`sim-algorithm`, `main.tex:211-222`)** parametrized by a rank-decomposition `T`
of the closed plugged ZX-diagram `D_plug = pluggedDiagram (compileCircuit C).D x y`:
1. Compile `C` into an open graph-like ZX-diagram and plug `|x⟩`, `⟨y|`.
2. Contract `D_plug` along `T` using `contractDiagram` (Proposition `sim-proposition`).
3. Multiply by `pluggedScalar` and `(√2)^|E(D_plug)|` to recover the exact amplitude `⟨y | C | x⟩`.
-/
noncomputable def simulateCircuitWithDecomp {n : ℕ} {I : Type*} [Fintype I]
    (C : List (CircuitGate n)) (y x : Fin n → Bool)
    [Nonempty {v : Fin (compileCircuit C).D.numVerts // v ∈ interiorFinset (compileCircuit C).D}]
    (T : RankDecomposition
      (pluggedDiagram (compileCircuit C).D (boolVecToZMod2 x) (boolVecToZMod2 y)).graph I) :
    ContractionResult :=
  let S := compileCircuit C
  let x' := boolVecToZMod2 x
  let y' := boolVecToZMod2 y
  let _ := Classical.dec (boundaryConsistent S.D x' y')
  if boundaryConsistent S.D x' y' then
    let Dplug := pluggedDiagram S.D x' y'
    let _ := Classical.decRel Dplug.graph.Adj
    let res := contractDiagram Dplug T
    { value := pluggedScalar S.D x' y' *
        (((Real.sqrt 2 : ℝ) : ℂ) ^ Dplug.graph.edgeFinset.card * res.value)
      ops := res.ops + 1 }
  else
    { value := 0, ops := 1 }

/-- **Correctness and complexity of Algorithm 1 (`sim-algorithm`)**: for any rank-decomposition `T`
of the closed plugged ZX-diagram `D_plug`, `simulateCircuitWithDecomp C y x T` returns the exact
quantum amplitude `⟨y | C | x⟩` in `≤ 27 * (|V(D_plug)| + 1)^3 * T.flops` operations. -/
theorem sim_algorithm_correct {n : ℕ} {I : Type*} [Fintype I]
    (C : List (CircuitGate n)) (y x : Fin n → Bool)
    [hne : Nonempty
      {v : Fin (compileCircuit C).D.numVerts // v ∈ interiorFinset (compileCircuit C).D}]
    (T : RankDecomposition
      (pluggedDiagram (compileCircuit C).D (boolVecToZMod2 x) (boolVecToZMod2 y)).graph I) :
    (simulateCircuitWithDecomp C y x T).value = ((toCslibCircuit C).run x).ofLp y ∧
      (simulateCircuitWithDecomp C y x T).ops ≤
        27 * (Fintype.card
          {v : Fin (compileCircuit C).D.numVerts //
            v ∈ interiorFinset (compileCircuit C).D} + 1) ^ 3 *
          T.flops := by
  classical
  have hmat := compileCircuit_evalMatrix C y x
  unfold simulateCircuitWithDecomp
  dsimp only
  by_cases hc : boundaryConsistent (compileCircuit C).D (boolVecToZMod2 x) (boolVecToZMod2 y)
  · simp only [hc, ↓reduceIte]
    let Dplug := pluggedDiagram (compileCircuit C).D (boolVecToZMod2 x) (boolVecToZMod2 y)
    obtain ⟨hval, hops⟩ := sim_proposition Dplug T
    constructor
    · rw [← hmat, evalMatrix_eq_pluggedScalar_mul_evalUnnorm (compileCircuit C).D hc, hval,
        sqrt2_pow_mul_evalClosed]
    · have hfl_pos : 1 ≤ T.flops := by
        obtain ⟨t, ht⟩ := T.exists_rootedBinTree
        have hle : treeFlops Dplug.graph t ≤ 2 * T.flops := ht.2.2.2
        have ht_pos := treeFlops_pos Dplug.graph t
        omega
      have hcube : 1 ≤ (Fintype.card
          {v : Fin (compileCircuit C).D.numVerts // v ∈ interiorFinset (compileCircuit C).D} +
            1) ^ 3 :=
        Nat.one_le_pow 3 _ (Nat.succ_pos _)
      have h1 : 1 ≤ (Fintype.card
          {v : Fin (compileCircuit C).D.numVerts // v ∈ interiorFinset (compileCircuit C).D} +
            1) ^ 3 * T.flops :=
        Nat.mul_pos hcube hfl_pos
      calc (contractDiagram Dplug T).ops + 1
          ≤ 26 * (Fintype.card
              {v : Fin (compileCircuit C).D.numVerts // v ∈ interiorFinset (compileCircuit C).D} +
                1) ^ 3 * T.flops + 1 :=
            Nat.add_le_add_right hops 1
        _ ≤ 27 * (Fintype.card
              {v : Fin (compileCircuit C).D.numVerts // v ∈ interiorFinset (compileCircuit C).D} +
                1) ^ 3 * T.flops := by
            linarith
  · simp only [hc, ↓reduceIte]
    constructor
    · rw [← hmat, evalMatrix_eq_zero_of_not_boundaryConsistent (compileCircuit C).D hc]
    · have hfl_pos : 1 ≤ T.flops := by
        obtain ⟨t, ht⟩ := T.exists_rootedBinTree
        have hle := ht.2.2.2
        have ht_pos := treeFlops_pos
          (pluggedDiagram (compileCircuit C).D (boolVecToZMod2 x) (boolVecToZMod2 y)).graph t
        omega
      have hcube : 1 ≤ (Fintype.card
          {v : Fin (compileCircuit C).D.numVerts // v ∈ interiorFinset (compileCircuit C).D} +
            1) ^ 3 :=
        Nat.one_le_pow 3 _ (Nat.succ_pos _)
      nlinarith

/-! ### Corollary `naive-sim-corollary` (`\label{naive-sim-corollary}`, `main.tex:329-336`) -/

/-- Algorithm 1 instantiated with the `rw-flow` linear rank-decomposition:
1. Compile `C` into `S = compileCircuit C` (carrying an explicit `ExtendedGFlow`).
2. Compute the `rw-flow` topological order `p := rwFlowOrder S.gflow.lt` of linear width `≤ n`
   (Lemma `gflow-rw-lemma`), restrict it to the interior vertices of `pluggedDiagram`, and build
   the corresponding linear `RankDecomposition` `T` (`exists_linear_rankDecomposition_of_perm`).
3. Contract along `T` using `contractDiagram` (Proposition `sim-proposition` / Corollary
   `linear-decomp-corollary`). -/
noncomputable def simulateCircuitNaive {n : ℕ} (C : List (CircuitGate n))
    (y x : Fin n → Bool) : ContractionResult :=
  let S := compileCircuit C
  let x' := boolVecToZMod2 x
  let y' := boolVecToZMod2 y
  let _ := Classical.dec (boundaryConsistent S.D x' y')
  let U := {v : Fin S.D.numVerts // v ∈ interiorFinset S.D}
  let _ := Classical.dec (Nonempty U)
  if boundaryConsistent S.D x' y' then
    if _hne : Nonempty U then
      let _ : DecidableRel S.gflow.lt := Classical.decRel _
      let p : Fin S.D.numVerts ≃ Fin S.D.numVerts := rwFlowOrder S.gflow.lt
      let hperm := exists_perm_pluggedDiagram_linearWidth_le S.D x' y' p
      let pU := Classical.choose hperm
      let Dplug := pluggedDiagram S.D x' y'
      let hdecomp := exists_linear_rankDecomposition_of_perm Dplug.graph pU
      let I := Classical.choose hdecomp
      let hdecomp1 := Classical.choose_spec hdecomp
      let _ : Fintype I := Classical.choose hdecomp1
      let T := Classical.choose (Classical.choose_spec hdecomp1)
      let _ := Classical.decRel Dplug.graph.Adj
      let res := contractDiagram Dplug T
      { value := pluggedScalar S.D x' y' *
          (((Real.sqrt 2 : ℝ) : ℂ) ^ Dplug.graph.edgeFinset.card * res.value)
        ops := res.ops + 1 }
    else
      { value := pluggedScalar S.D x' y', ops := 1 }
  else
    { value := 0, ops := 1 }

/-- **Corollary `naive-sim-corollary`** (`\label{naive-sim-corollary}`, `main.tex:329-336`):
Algorithm 1 equipped with the `rw-flow` linear rank-decomposition simulates any `n`-qubit quantum
circuit `C` exactly in `O((n + 2 |C| + 1)^4 · 2^n) = \tilde O(2^n)` operations. -/
theorem naive_sim_corollary {n : ℕ} (C : List (CircuitGate n)) (y x : Fin n → Bool) :
    (simulateCircuitNaive C y x).value = ((toCslibCircuit C).run x).ofLp y ∧
      (simulateCircuitNaive C y x).ops ≤ 105 * (n + 2 * C.length + 1) ^ 4 * 2 ^ n := by
  classical
  have hmat := compileCircuit_evalMatrix C y x
  have hpoly : 1 ≤ (n + 2 * C.length + 1) ^ 4 * 2 ^ n :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.two_pow_pos _)
  unfold simulateCircuitNaive
  dsimp only
  by_cases hc : boundaryConsistent (compileCircuit C).D (boolVecToZMod2 x) (boolVecToZMod2 y)
  · simp only [hc, ↓reduceIte]
    by_cases hne :
        Nonempty {v : Fin (compileCircuit C).D.numVerts // v ∈ interiorFinset (compileCircuit C).D}
    · simp only [hne, ↓reduceDIte]
      let S := compileCircuit C
      let x' := boolVecToZMod2 x
      let y' := boolVecToZMod2 y
      let U := {v : Fin S.D.numVerts // v ∈ interiorFinset S.D}
      let _ : DecidableRel S.gflow.lt := Classical.decRel _
      let p : Fin S.D.numVerts ≃ Fin S.D.numVerts := rwFlowOrder S.gflow.lt
      have hp_ext : IsLinearExtension S.gflow.lt p :=
        isLinearExtension_rwFlowOrder S.gflow.lt_irrefl S.gflow.lt_trans
      have hp_lw : linearWidth S.D.diag.graph p ≤ n := by
        have h1 := gflow_rw_lemma S.gflow (hp_ext.finCongr (Fintype.card_fin S.D.numVerts))
        rw [OpenGraphLikeZX.toOpenGraph_graph, OpenGraphLikeZX.card_outputs] at h1
        rw [linearWidth_le_iff]
        intro i hi
        have hset : prefixSet p i =
            prefixSet ((finCongr (Fintype.card_fin S.D.numVerts)).trans p) i := by
          ext v
          simp only [mem_prefixSet_iff, Equiv.symm_trans_apply, finCongr_symm,
            finCongr_apply, Fin.val_cast]
        rw [prefixCutRank_eq, hset, ← prefixCutRank_eq]
        have hi' : i ≤ Fintype.card (Fin S.D.numVerts) := by simpa using hi
        exact (prefixCutRank_le_linearWidth S.D.diag.graph _ hi').trans h1
      let hperm := exists_perm_pluggedDiagram_linearWidth_le S.D x' y' p
      let pU := Classical.choose hperm
      have hpU_lw : linearWidth (pluggedDiagram S.D x' y').graph pU ≤ n :=
        (Classical.choose_spec hperm).trans hp_lw
      let Dplug := pluggedDiagram S.D x' y'
      let hdecomp := exists_linear_rankDecomposition_of_perm Dplug.graph pU
      let I := Classical.choose hdecomp
      let hdecomp1 := Classical.choose_spec hdecomp
      let instI : Fintype I := Classical.choose hdecomp1
      let hdecomp2 := Classical.choose_spec hdecomp1
      let T : RankDecomposition Dplug.graph I := Classical.choose hdecomp2
      have hT_spec := Classical.choose_spec hdecomp2
      obtain ⟨hval, hops⟩ := linear_decomp_corollary Dplug T hT_spec.1
      constructor
      · rw [← hmat, evalMatrix_eq_pluggedScalar_mul_evalUnnorm S.D hc, hval,
          sqrt2_pow_mul_evalClosed]
      · have hcardU : Fintype.card U ≤ n + 2 * C.length := by
          calc Fintype.card U = (interiorFinset S.D).card := Fintype.card_coe _
            _ ≤ Fintype.card (Fin S.D.numVerts) := Finset.card_le_univ _
            _ = S.D.numVerts := Fintype.card_fin _
            _ ≤ n + 2 * C.length := compileCircuit_numVerts_le C
        have hwidth : T.width ≤ n := hT_spec.2.1.symm ▸ hpU_lw
        have hpow4 : (Fintype.card U + 1) ^ 4 ≤ (n + 2 * C.length + 1) ^ 4 :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hcardU 1) 4
        have hpow2 : 2 ^ T.width ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hwidth
        have hbound : (contractDiagram Dplug T).ops ≤
            104 * (n + 2 * C.length + 1) ^ 4 * 2 ^ n := by
          calc (contractDiagram Dplug T).ops
              ≤ 104 * (Fintype.card U + 1) ^ 4 * 2 ^ T.width := hops
            _ ≤ 104 * (n + 2 * C.length + 1) ^ 4 * 2 ^ n :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 104 hpow4) hpow2
        change (contractDiagram Dplug T).ops + 1 ≤ _
        linarith
    · simp only [hne, ↓reduceDIte]
      let U := {v : Fin (compileCircuit C).D.numVerts // v ∈ interiorFinset (compileCircuit C).D}
      constructor
      · have hemp : Fintype.card U = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
        let e0 : U ≃ Fin 0 := (Fintype.equivFin U).trans (finCongr hemp)
        have h1 :
            (pluggedDiagram (compileCircuit C).D (boolVecToZMod2 x) (boolVecToZMod2 y)).evalUnnorm =
              1 := by
          rw [← evalUnnorm_reindex _ e0, evalUnnorm_empty rfl]
        rw [← hmat, evalMatrix_eq_pluggedScalar_mul_evalUnnorm (compileCircuit C).D hc, h1, mul_one]
      · linarith
  · simp only [hc, ↓reduceIte]
    constructor
    · rw [← hmat, evalMatrix_eq_zero_of_not_boundaryConsistent (compileCircuit C).D hc]
    · linarith

/-! ### Corollary `t-count-corollary` (`\label{t-count-corollary}`, `main.tex:338-347`) -/

/-- Algorithm 1 instantiated with closed ZX-diagram simplification (`exists_gadgetReduced`) and the
phase-gadget unit rank-decomposition (`IsGadgetReduced.exists_phaseGadget_binTree`):
1. Compile `C` into `S = compileCircuit C` (`nonCliffordCount ≤ nonCliffordCount C`) and plug
   `|x⟩`, `⟨y|`.
2. Reindex the closed diagram to `Fin m₀` and simplify it to a gadget-reduced diagram `D_red` on
   `Fin m'` (`m' ≤ 2 * t'`, `t' ≤ nonCliffordCount C`).
3. If `m' = 0` (including all pure Clifford circuits, `t' = 0`), return the exact scalar directly;
   otherwise build the phase-gadget decomposition tree `T` (`treeFlops ≤ 8 * t' * 2^(t' / 2)`) and
   contract via `contractTree`. -/
noncomputable def simulateCircuitByTCount {n : ℕ} (C : List (CircuitGate n))
    (y x : Fin n → Bool) : ContractionResult :=
  let S := compileCircuit C
  let x' := boolVecToZMod2 x
  let y' := boolVecToZMod2 y
  let _ := Classical.dec (boundaryConsistent S.D x' y')
  if boundaryConsistent S.D x' y' then
    let Dplug := pluggedDiagram S.D x' y'
    let e0 := Fintype.equivFin
      {v : Fin S.D.numVerts // v ∈ interiorFinset S.D}
    let D0 := Dplug.reindex e0
    let hred_ex := exists_gadgetReduced D0
    let m' := Classical.choose hred_ex
    let hred1 := Classical.choose_spec hred_ex
    let Dred := Classical.choose hred1
    let hred2 := Classical.choose_spec hred1
    let cred := Classical.choose hred2
    let hred_spec := Classical.choose_spec hred2
    if hm' : 0 < m' then
      let htree := hred_spec.2.2.exists_phaseGadget_binTree hm'
      let T := Classical.choose htree
      let _ := Classical.decRel Dred.graph.Adj
      let res := contractTree Dred T
      { value := pluggedScalar S.D x' y' *
          (cred * (((Real.sqrt 2 : ℝ) : ℂ) ^ Dred.graph.edgeFinset.card * res.value))
        ops := res.ops + 1 }
    else
      { value := pluggedScalar S.D x' y' * cred, ops := 1 }
  else
    { value := 0, ops := 1 }

/-- **Corollary `t-count-corollary`** (`\label{t-count-corollary}`, `main.tex:338-347`):
for every quantum circuit `C` consisting of Clifford gates and `t = nonCliffordCount C` non-Clifford
phase gates, Algorithm 1 equipped with ZX simplification and the phase-gadget rank-decomposition
simulates `C` exactly in `O((2 t + 1)^4 · 2^{t / 2}) = \tilde O(2^{t / 2})` operations. -/
theorem t_count_corollary {n : ℕ} (C : List (CircuitGate n)) (y x : Fin n → Bool) :
    (simulateCircuitByTCount C y x).value = ((toCslibCircuit C).run x).ofLp y ∧
      (simulateCircuitByTCount C y x).ops ≤
        105 * (2 * nonCliffordCount C + 1) ^ 4 * 2 ^ (nonCliffordCount C / 2) := by
  classical
  let t := nonCliffordCount C
  have hmat := compileCircuit_evalMatrix C y x
  have hpoly : 1 ≤ (2 * t + 1) ^ 4 * 2 ^ (t / 2) :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.two_pow_pos _)
  unfold simulateCircuitByTCount
  dsimp only
  by_cases hc : boundaryConsistent (compileCircuit C).D (boolVecToZMod2 x) (boolVecToZMod2 y)
  · simp only [hc, ↓reduceIte]
    let S := compileCircuit C
    let x' := boolVecToZMod2 x
    let y' := boolVecToZMod2 y
    let Dplug := pluggedDiagram S.D x' y'
    let e0 := Fintype.equivFin {v : Fin S.D.numVerts // v ∈ interiorFinset S.D}
    let D0 := Dplug.reindex e0
    let hred_ex := exists_gadgetReduced D0
    let m' := Classical.choose hred_ex
    let hred1 := Classical.choose_spec hred_ex
    let Dred := Classical.choose hred1
    let hred2 := Classical.choose_spec hred1
    let cred := Classical.choose hred2
    have hred_spec := Classical.choose_spec hred2
    have heval0 : Dplug.evalUnnorm = cred * Dred.evalUnnorm := by
      rw [← evalUnnorm_reindex Dplug e0]
      exact hred_spec.1
    have ht'_le : nonCliffordCard Dred ≤ t := by
      have hD0_nc : nonCliffordCard D0 ≤ S.D.nonCliffordCount := by
        rw [nonCliffordCard_reindex Dplug e0]
        exact pluggedDiagram_nonCliffordCount_le S.D x' y'
      exact hred_spec.2.1.trans (hD0_nc.trans (compileCircuit_nonCliffordCount_le C))
    by_cases hm' : 0 < Classical.choose (exists_gadgetReduced
        ((pluggedDiagram (compileCircuit C).D (boolVecToZMod2 x) (boolVecToZMod2 y)).reindex
          (Fintype.equivFin _)))
    · simp only [hm', ↓reduceDIte]
      have hm'_pos : 0 < m' := hm'
      let htree := hred_spec.2.2.exists_phaseGadget_binTree hm'_pos
      let T := Classical.choose htree
      have hT_spec := Classical.choose_spec htree
      let _ := Classical.decRel Dred.graph.Adj
      have hval_tree := contractTree_value_eq_evalClosed Dred hT_spec.1 hT_spec.2.1
      have hops_tree := contractTree_ops_le Dred hT_spec.1
      constructor
      · rw [← hmat, evalMatrix_eq_pluggedScalar_mul_evalUnnorm S.D hc, heval0, hval_tree,
          sqrt2_pow_mul_evalClosed]
      · have hm'_le : m' ≤ 2 * t :=
          hred_spec.2.2.card_le_two_mul_nonCliffordCard.trans (Nat.mul_le_mul_left 2 ht'_le)
        have hcube : (m' + 1) ^ 3 ≤ (2 * t + 1) ^ 3 :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hm'_le 1) 3
        have ht'_le_lin : nonCliffordCard Dred ≤ 2 * t + 1 := by omega
        have hpow2 : 2 ^ (nonCliffordCard Dred / 2) ≤ 2 ^ (t / 2) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right ht'_le)
        have hbound : (contractTree Dred T).ops ≤ 104 * (2 * t + 1) ^ 4 * 2 ^ (t / 2) := by
          calc (contractTree Dred T).ops
              ≤ 13 * (m' + 1) ^ 3 * treeFlops Dred.graph T := hops_tree
            _ ≤ 13 * (m' + 1) ^ 3 *
                (8 * nonCliffordCard Dred * 2 ^ (nonCliffordCard Dred / 2)) :=
                Nat.mul_le_mul_left _ hT_spec.2.2
            _ ≤ 13 * (2 * t + 1) ^ 3 * (8 * (2 * t + 1) * 2 ^ (t / 2)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 13 hcube)
                  (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ht'_le_lin) hpow2)
            _ = 104 * (2 * t + 1) ^ 4 * 2 ^ (t / 2) := by ring
        change (contractTree Dred T).ops + 1 ≤ _
        linarith
    · simp only [hm', ↓reduceDIte]
      have hm0 : m' = 0 := by change Classical.choose _ = 0; omega
      constructor
      · have h1 : Dred.evalUnnorm = 1 := evalUnnorm_empty hm0 Dred
        rw [← hmat, evalMatrix_eq_pluggedScalar_mul_evalUnnorm S.D hc, heval0]
        change pluggedScalar S.D x' y' * cred = pluggedScalar S.D x' y' * (cred * Dred.evalUnnorm)
        rw [h1, mul_one]
      · linarith
  · simp only [hc, ↓reduceIte]
    constructor
    · rw [← hmat, evalMatrix_eq_zero_of_not_boundaryConsistent (compileCircuit C).D hc]
    · linarith

/-- **Clifford special case (Gottesman–Knill)**: when `C` contains `0` non-Clifford gates
(`nonCliffordCount C = 0`), the gadget-reduced closed ZX-diagram is empty (`m' = 0`), so
`simulateCircuitByTCount` computes the exact amplitude `⟨y | C | x⟩` with `ops = 1` contraction
step (`≤ 105`). -/
theorem clifford_sim_exact {n : ℕ} (C : List (CircuitGate n)) (hC : nonCliffordCount C = 0)
    (y x : Fin n → Bool) :
    (simulateCircuitByTCount C y x).value = ((toCslibCircuit C).run x).ofLp y ∧
      (simulateCircuitByTCount C y x).ops ≤ 105 := by
  have h := t_count_corollary C y x
  rw [hC] at h
  simpa using h

/-! ### Joint Non-Degenerate Non-Vacuity Witnesses -/

/-- Concrete 2-qubit Clifford + T circuit `[H 0, CZ 0 1, T 0, CNOT 0 1, T 1]` with `2` non-Clifford
gates, witnessing `naive_sim_corollary` and `t_count_corollary` jointly on a non-degenerate circuit
mixing Clifford and non-Clifford gates. -/
def exampleCliffordTCircuit : List (CircuitGate 2) :=
  [ .hadamard 0
  , .cz 0 1 (by decide)
  , .phaseT 0
  , .cnot 0 1 (by decide)
  , .phaseT 1 ]

/-- Non-degenerate joint witness for `naive_sim_corollary` and `t_count_corollary`:
`exampleCliffordTCircuit` has `nonCliffordCount = 2` and both simulation algorithms compute its
exact amplitudes within their explicit complexity bounds. -/
theorem witness_clifford_t_circuit (y x : Fin 2 → Bool) :
    nonCliffordCount exampleCliffordTCircuit = 2 ∧
      (simulateCircuitNaive exampleCliffordTCircuit y x).value =
        ((toCslibCircuit exampleCliffordTCircuit).run x).ofLp y ∧
      (simulateCircuitNaive exampleCliffordTCircuit y x).ops ≤ 105 * 13 ^ 4 * 4 ∧
      (simulateCircuitByTCount exampleCliffordTCircuit y x).value =
        ((toCslibCircuit exampleCliffordTCircuit).run x).ofLp y ∧
      (simulateCircuitByTCount exampleCliffordTCircuit y x).ops ≤ 105 * 5 ^ 4 * 2 := by
  have ht : nonCliffordCount exampleCliffordTCircuit = 2 := by
    classical
    unfold exampleCliffordTCircuit
    simp only [nonCliffordCount_cons, nonCliffordCount_nil,
      CircuitGate.isClifford_hadamard, CircuitGate.isClifford_cz,
      CircuitGate.isClifford_cnot, CircuitGate.not_isClifford_phaseT,
      not_true_eq_false, not_false_eq_true, ↓reduceIte]
  have h1 := naive_sim_corollary exampleCliffordTCircuit y x
  have h2 := t_count_corollary exampleCliffordTCircuit y x
  rw [ht] at h2
  refine ⟨ht, h1.1, ?_, h2.1, ?_⟩
  · simpa [exampleCliffordTCircuit] using h1.2
  · simpa using h2.2

/-- Non-degenerate joint witness for `ExtendedGFlow` and Lemma `gflow_rw_lemma`:
the 3-vertex path graph `0 — 1 — 2` with `I = {0}` and `O = {2}` has nonempty `V \ O = {0, 1}`,
nonempty `O`, nontrivial edges, and an explicit `ExtendedGFlow` yielding `linearWidth ≤ 1`. -/
theorem witness_nontrivial_gflow :
    let OG : OpenGraph (Fin 3) :=
      { graph := SimpleGraph.pathGraph 3
        inputs := {0}
        outputs := {2} }
    ∃ (F : ExtendedGFlow OG) (p : Fin (Fintype.card (Fin 3)) ≃ Fin 3),
      OG.outputs.card = 1 ∧
      IsLinearExtension F.lt p ∧
      linearWidth OG.graph p ≤ 1 := by
  classical
  let OG : OpenGraph (Fin 3) :=
    { graph := SimpleGraph.pathGraph 3
      inputs := {0}
      outputs := {2} }
  have hodd1 : oddNeighborhood OG.graph {1} = {0, 2} := by
    ext w
    rw [mem_oddNeighborhood_iff]
    fin_cases w <;> decide
  have hodd2 : oddNeighborhood OG.graph {2} = {1} := by
    ext w
    rw [mem_oddNeighborhood_iff]
    fin_cases w <;> decide
  let F : ExtendedGFlow OG :=
    { corr := fun v => if v.1 = 0 then {1} else {2}
      corr_nonempty := fun v => by split_ifs <;> simp
      corr_subset_compl_inputs := fun v w hw hwin => by
        have h0 : w = 0 := Finset.mem_singleton.mp hwin
        subst h0
        split_ifs at hw <;> simp at hw
      lt := fun a b => a.val < b.val
      lt_irrefl := fun _ => Nat.lt_irrefl _
      lt_trans := fun {_ _ _} => Nat.lt_trans
      plane := fun _ => .XY
      corr_order := fun v {w} hw => by
        have hv2 : v.1 ≠ 2 := fun h => v.2 (Finset.mem_singleton.mpr h)
        by_cases hv0 : v.1 = 0
        · simp only [hv0, ↓reduceIte, Finset.mem_singleton] at hw
          subst hw; right; rw [hv0]; decide
        · simp only [hv0, ↓reduceIte, Finset.mem_singleton] at hw
          subst hw
          have hv1 : v.1 = 1 := by omega
          right; rw [hv1]; decide
      odd_order := fun v {w} hw => by
        have hv2 : v.1 ≠ 2 := fun h => v.2 (Finset.mem_singleton.mpr h)
        by_cases hv0 : v.1 = 0
        · simp only [hv0, ↓reduceIte, hodd1, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · left; exact hv0.symm
          · right; rw [hv0]; decide
        · simp only [hv0, ↓reduceIte, hodd2, Finset.mem_singleton] at hw
          have hv1 : v.1 = 1 := by omega
          left; exact hw.trans hv1.symm
      xy_cond := fun v _ => by
        have hv2 : v.1 ≠ 2 := fun h => v.2 (Finset.mem_singleton.mpr h)
        by_cases hv0 : v.1 = 0
        · simp [hv0, hodd1]
        · have hv1 : v.1 = 1 := by omega
          simp [hv1, hodd2]
      xz_cond := fun _ h => by cases h
      yz_cond := fun _ h => by cases h }
  let p : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
    (finCongr (Fintype.card_fin 3)).trans (rwFlowOrder F.lt)
  have hlin : IsLinearExtension F.lt p :=
    (isLinearExtension_rwFlowOrder F.lt_irrefl F.lt_trans).finCongr (Fintype.card_fin 3)
  refine ⟨F, p, by simp, hlin, ?_⟩
  have hle := gflow_rw_lemma F hlin
  simpa [OG] using hle

/-- Non-degenerate joint witness for Proposition `sim_proposition` and Corollaries
`general_decomp_corollary` and `linear_decomp_corollary`: the 4-vertex path ZX-diagram with
`T`-phases admits a linear `RankDecomposition` of positive width `T.width = 1`, whose contraction
recovers `D.evalClosed` within the exact `flops` and width bounds. -/
theorem witness_nontrivial_contraction :
    let D : GraphLikeZX (Fin 4) :=
      { graph := SimpleGraph.pathGraph 4
        phase := fun _ => Real.pi / 4 }
    ∃ (I : Type) (_ : Fintype I) (T : RankDecomposition D.graph I),
      T.IsLinear ∧
      T.width = 1 ∧
      (contractDiagram D T).value = D.evalClosed ∧
      (contractDiagram D T).ops ≤ 26 * 5 ^ 3 * T.flops ∧
      (contractDiagram D T).ops ≤ 104 * 5 ^ 4 * 2 := by
  classical
  let D : GraphLikeZX (Fin 4) :=
    { graph := SimpleGraph.pathGraph 4
      phase := fun _ => Real.pi / 4 }
  let p : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
  have hp_mem : ∀ (k : ℕ) (v : Fin 4), v ∈ prefixSet p k ↔ v.val < k := fun k v => by
    rw [mem_prefixSet_iff]
    simp [p]
  have hlw : linearWidth D.graph p = 1 := by
    apply le_antisymm
    · rw [linearWidth_le_iff]
      intro i hi
      rw [Fintype.card_fin] at hi
      interval_cases i
      · have hemp : prefixSet p 0 = ∅ := by ext v; simp [hp_mem]
        simp [prefixCutRank_eq, hemp]
      · have h1 : prefixSet p 1 = ({0} : Set (Fin 4)) := by
          ext v; rw [hp_mem]; simp only [Set.mem_singleton_iff, Fin.ext_iff]; omega
        rw [prefixCutRank_eq, h1]
        exact (D.graph.cutRank_le_ncard _).trans (by simp)
      · have h2 : prefixSet p 2 = ({0, 1} : Set (Fin 4)) := by
          ext v
          rw [hp_mem]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
          omega
        rw [prefixCutRank_eq, h2, SimpleGraph.cutRank_def, SimpleGraph.cutRankOver_eq_matrix_rank]
        let S : Set (Fin 4) := {0, 1}
        let M : Matrix ↑S ↑(Sᶜ) (ZMod 2) := D.graph.cutMatrix (ZMod 2) S
        let row1 : ↑(Sᶜ) → ZMod 2 := fun c => M ⟨1, by simp [S]⟩ c
        let L : ZMod 2 →ₗ[ZMod 2] (↑(Sᶜ) → ZMod 2) :=
          { toFun := fun a => a • row1
            map_add' := fun a b => add_smul a b row1
            map_smul' := fun r a => by simp [smul_smul] }
        have hrange : LinearMap.range Mᵀ.mulVecLin ≤ LinearMap.range L := by
          rintro y ⟨x, rfl⟩
          refine ⟨x ⟨1, by simp [S]⟩, ?_⟩
          ext c
          simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply, Matrix.mulVec,
            dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, row1]
          have h0 : M ⟨0, by simp [S]⟩ c = 0 := by
            have hc : c.1 ≠ 0 ∧ c.1 ≠ 1 := by
              have hc' := c.2; simp only [S, Set.mem_compl_iff, Set.mem_insert_iff,
                Set.mem_singleton_iff, not_or] at hc'; exact hc'
            have hnadj : ¬ D.graph.Adj 0 c.1 := by
              intro hadj
              rw [SimpleGraph.pathGraph_adj] at hadj
              fin_cases c <;> simp_all
            simp [M, SimpleGraph.cutMatrix_apply, hnadj]
          have huniv : (Finset.univ : Finset ↑S) =
              {⟨0, by simp [S]⟩, ⟨1, by simp [S]⟩} := by
            ext ⟨a, ha⟩
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
              true_iff]
            exact ha
          rw [huniv, Finset.sum_pair (by
            intro h; exact absurd (congrArg Subtype.val h) (by decide))]
          rw [h0, zero_mul, zero_add, mul_comm]
        rw [← Matrix.rank_transpose]
        change Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) ≤ 1
        calc Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin)
            ≤ Module.finrank (ZMod 2) (LinearMap.range L) := Submodule.finrank_mono hrange
          _ ≤ Module.finrank (ZMod 2) (ZMod 2) := LinearMap.finrank_range_le L
          _ = 1 := Module.finrank_self (ZMod 2)
      · have h3 : (prefixSet p 3)ᶜ = ({3} : Set (Fin 4)) := by
          ext v
          rw [Set.mem_compl_iff, hp_mem]
          simp only [Set.mem_singleton_iff, Fin.ext_iff]
          omega
        rw [prefixCutRank_eq, ← D.graph.cutRank_compl_set, h3]
        exact (D.graph.cutRank_le_ncard _).trans (by simp)
      · have h4 : prefixSet p 4 = Set.univ := by
          ext v; rw [hp_mem]; simp [v.isLt]
        simp [prefixCutRank_eq, h4]
    · have h1 : prefixCutRank D.graph p 1 ≤ linearWidth D.graph p :=
        prefixCutRank_le_linearWidth D.graph p (by decide)
      have hpos : 0 < prefixCutRank D.graph p 1 := by
        rw [prefixCutRank_eq]
        by_contra h0
        have hzero : D.graph.cutRank (prefixSet p 1) = 0 := by omega
        have hnadj := D.graph.cutRank_eq_zero_iff.mp hzero 0
          ((hp_mem 1 0).mpr (by decide)) 1 (by rw [hp_mem]; decide)
        exact hnadj (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl))
      omega
  obtain ⟨I, instI, T, hlin, hw, _⟩ := exists_linear_rankDecomposition_of_perm D.graph p
  have hTw : T.width = 1 := hw.trans hlw
  obtain ⟨hval, hops_sim⟩ := sim_proposition D T
  obtain ⟨_, hops_lin⟩ := linear_decomp_corollary D T hlin
  refine ⟨I, instI, T, hlin, hTw, hval, ?_, ?_⟩
  · simpa using hops_sim
  · rw [hTw] at hops_lin
    simpa using hops_lin

end Papers.arxiv_2603_06764
