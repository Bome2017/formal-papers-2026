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

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Decompositions
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2603_06764.RankDecomposition
public import TauCeti.LinearAlgebra.Matrix.Echelon.KernelBasis

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greedy Rank-Decomposition Heuristics (`rw-greedy-linear` and `rw-greedy-b2t`)

Formalization of Section 3.2, Appendix A.2
(`\label{rw-greedy-linear-appendix}`, Algorithm `naive-rw-greedy-linear-algorithm`,
`main.tex:494-516`), Appendix A.3 (`\label{rw-greedy-b2t-appendix}`, Algorithm
`naive-rw-greedy-b2t-algorithm`, `main.tex:518-549`), and the linear-width bound `≤ |V| / 2`
(Section 5.4, `main.tex:398`) of Fedor Kuyanov and Aleks Kissinger, *Efficient Classical Simulation
of Low-Rank-Width Quantum Circuits Using ZX-Calculus* (`arXiv:2603.06764`), under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2603_06764.cutRows`: `𝔽₂` rows of the cut biadjacency matrix `Mat_G(S, V \ S)`
  embedded in `Fin n → ZMod 2` (zero on `S`).
* `Papers.arxiv_2603_06764.compCutRank`: computable cut-rank via `TauCeti.rowReduce`.
* `Papers.arxiv_2603_06764.pivotCols`: computable pivot column indices
  `pivotCols(Mat_G(S, V \ S))` via `TauCeti.rowReduce`.
* `Papers.arxiv_2603_06764.rwGreedyLinearList`, `Papers.arxiv_2603_06764.rwGreedyLinear`,
  `Papers.arxiv_2603_06764.rwGreedyLinearOps`: Algorithm 2.
* `Papers.arxiv_2603_06764.rwGreedyB2t`, `Papers.arxiv_2603_06764.rwGreedyB2tOps`:
  Algorithm 3.

## Main results

* `Papers.arxiv_2603_06764.compCutRank_eq_cutRank`: `compCutRank G S = G.cutRank (S : Set _)`.
* `Papers.arxiv_2603_06764.notMem_of_mem_pivotCols`: every pivot column lies in `V \ S`.
* `Papers.arxiv_2603_06764.pivotCols_nonempty_iff`: `pivotCols G S ≠ [] ↔ G.cutRank S ≠ 0`.
* `Papers.arxiv_2603_06764.rwGreedyLinear_width_le_half`:
  `linearWidth G (rwGreedyLinear G) ≤ n / 2`.
* `Papers.arxiv_2603_06764.rwGreedyLinearOps_le`: `rwGreedyLinearOps G ≤ 2 * n ^ 5` (`O(|V|^5)`).
* `Papers.arxiv_2603_06764.rwGreedyB2t_isPartition`: Algorithm 3 produces a valid binary partition
  tree of `Set.univ`.
* `Papers.arxiv_2603_06764.b2t_iter_cost_le` and `Papers.arxiv_2603_06764.rwGreedyB2tOps_le`:
  each iteration costs `≤ 2 * n ^ 4` and total cost is `≤ 2 * n ^ 5` (`O(|V|^5)`).
-/

public section

namespace Papers.arxiv_2603_06764

open Cslib.Circuits.Frontier.Carving Matrix Submodule

/-! ### Computable cut-rank and `pivotCols` via `TauCeti.rowReduce` -/

/-- The rows of the cut biadjacency matrix `Mat_G(S, V \ S)` over `ZMod 2`, zero-padded on columns
in `S` so that every row lives in `Fin n → ZMod 2`. -/
def cutRows {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    List (Fin n → ZMod 2) :=
  ((List.finRange n).filter fun u => decide (u ∈ S)).map fun u j =>
    if j ∉ S ∧ G.Adj u j then (1 : ZMod 2) else 0

/-- Computable cut-rank `ρ_G(S)` computed via `TauCeti.rowReduce` over `ZMod 2`. -/
def compCutRank {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  (TauCeti.rowReduce (cutRows G S)).length

/-- Computable list of pivot column indices `pivotCols(Mat_G(S, V \ S))` (`main.tex:511, 539`),
extracted directly from `TauCeti.rowReduce`. -/
def pivotCols {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :
    List (Fin n) :=
  (TauCeti.rowReduce (cutRows G S)).map Prod.fst

/-- Every pivot column returned by `pivotCols G S` lies in `V \ S`. -/
theorem notMem_of_mem_pivotCols {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) {u : Fin n} (hu : u ∈ pivotCols G S) : u ∉ S := by
  intro huS
  unfold pivotCols at hu
  rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩
  let Z : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    { carrier := {v | ∀ c ∈ S, v c = 0}
      add_mem' := fun ha hb c hc => by simp [ha c hc, hb c hc]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun a _ hv c hc => by simp [hv c hc] }
  have hsub : Submodule.span (ZMod 2) {v | v ∈ cutRows G S} ≤ Z := by
    rw [Submodule.span_le]
    intro v hv
    rcases List.mem_map.mp hv with ⟨w, _, rfl⟩
    intro c hc
    simp [hc]
  have hq_mem : q.2 ∈ Submodule.span (ZMod 2) {v | v ∈ (TauCeti.rowReduce (cutRows G S)).map
      Prod.snd} :=
    Submodule.subset_span (List.mem_map_of_mem hq)
  rw [TauCeti.span_rowReduce] at hq_mem
  have hzero : q.2 q.1 = 0 := hsub hq_mem q.1 huS
  have hone : q.2 q.1 = 1 := TauCeti.rowReduce_self (cutRows G S) hq
  exact one_ne_zero (hone.symm.trans hzero)

/-- `pivotCols G S` has no duplicate vertices. -/
theorem pivotCols_nodup {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : (pivotCols G S).Nodup := by
  unfold pivotCols
  exact (TauCeti.pairwise_map_fst_rowReduce (L := cutRows G S)).imp fun h => ne_of_lt h

/-- Exact equality between computable `compCutRank G S` and `PaperLib`'s `SimpleGraph.cutRank`. -/
theorem compCutRank_eq_cutRank {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    compCutRank G S = G.cutRank (S : Set (Fin n)) := by
  classical
  let L := cutRows G S
  have hlen : compCutRank G S =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v | v ∈ L}) := by
    unfold compCutRank
    rw [← TauCeti.rank_rowReduceMatrix (L := L), Matrix.rank_eq_finrank_span_row,
      TauCeti.range_row_rowReduceMatrix, TauCeti.span_rowReduce]
  rw [hlen, SimpleGraph.cutRank_def, SimpleGraph.cutRankOver_eq_matrix_rank,
    Matrix.rank_eq_finrank_span_row]
  let π : (Fin n → ZMod 2) →ₗ[ZMod 2] (↑((S : Set (Fin n))ᶜ) → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) Subtype.val
  let W := Submodule.span (ZMod 2) {v | v ∈ L}
  have hzero_on_S : ∀ v ∈ W, ∀ c ∈ S, v c = 0 := by
    let Z : Submodule (ZMod 2) (Fin n → ZMod 2) :=
      { carrier := {v | ∀ c ∈ S, v c = 0}
        add_mem' := fun ha hb c hc => by simp [ha c hc, hb c hc]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun a _ hv c hc => by simp [hv c hc] }
    have hle : W ≤ Z := by
      rw [Submodule.span_le]
      intro v hv
      rcases List.mem_map.mp hv with ⟨w, _, rfl⟩
      intro c hc
      simp [hc]
    exact fun v hv => hle hv
  have hinj : Function.Injective (π.domRestrict W) := by
    intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ h
    apply Subtype.ext
    ext c
    dsimp only
    by_cases hc : c ∈ S
    · rw [hzero_on_S v₁ hv₁ c hc, hzero_on_S v₂ hv₂ c hc]
    · exact congrFun h ⟨c, hc⟩
  have hmap : Submodule.map π W =
      Submodule.span (ZMod 2) (Set.range (G.cutMatrix (ZMod 2) (S : Set (Fin n))).row) := by
    rw [Submodule.map_span]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      have huS : u ∈ (S : Set (Fin n)) := by
        simpa [List.mem_filter, List.mem_finRange] using hu
      refine ⟨⟨u, huS⟩, ?_⟩
      ext ⟨c, hc⟩
      have hc' : c ∉ S := hc
      simp [π, SimpleGraph.cutMatrix_apply, hc']
    · rintro ⟨⟨u, hu⟩, rfl⟩
      refine ⟨fun j => if j ∉ S ∧ G.Adj u j then 1 else 0, ?_, ?_⟩
      · exact List.mem_map.mpr ⟨u, by simpa [List.mem_filter, List.mem_finRange] using hu, rfl⟩
      · ext ⟨c, hc⟩
        have hc' : c ∉ S := hc
        simp [π, SimpleGraph.cutMatrix_apply, hc']
  rw [← hmap]
  have hrange : LinearMap.range (π.domRestrict W) = Submodule.map π W := by
    ext y; simp [Submodule.mem_map]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

/-- The number of pivot columns equals the cut-rank `G.cutRank S`. -/
theorem length_pivotCols {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (pivotCols G S).length = G.cutRank (S : Set (Fin n)) := by
  unfold pivotCols
  rw [List.length_map]
  exact compCutRank_eq_cutRank G S

/-- `pivotCols G S` has length at most `n`. -/
theorem length_pivotCols_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : (pivotCols G S).length ≤ n := by
  rw [length_pivotCols]
  exact (G.cutRank_le_ncard _).trans ((Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp))

/-- `pivotCols G S` is nonempty if and only if `Mat_G(S, V \ S) ≠ 0` (i.e., `ρ_G(S) ≠ 0`). -/
theorem pivotCols_nonempty_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    pivotCols G S ≠ [] ↔ G.cutRank (S : Set (Fin n)) ≠ 0 := by
  rw [ne_eq, ← List.length_eq_zero_iff, length_pivotCols]

/-! ### Generic `argminList` helper -/

/-- Minimum-scoring element of a nonempty list `l`. -/
def argminList {α : Type*} (score : α → ℕ) : (l : List α) → l ≠ [] → α
  | [], h => absurd rfl h
  | [a], _ => a
  | a :: b :: t, _ =>
    let m := argminList score (b :: t) (List.cons_ne_nil _ _)
    if score a ≤ score m then a else m

theorem argminList_mem {α : Type*} (score : α → ℕ) :
    ∀ (l : List α) (h : l ≠ []), argminList score l h ∈ l
  | [], h => absurd rfl h
  | [a], _ => List.mem_singleton_self a
  | a :: b :: t, _ => by
    dsimp only [argminList]
    split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (argminList_mem score (b :: t) (List.cons_ne_nil _ _))

theorem argminList_le {α : Type*} (score : α → ℕ) :
    ∀ (l : List α) (h : l ≠ []) {x : α}, x ∈ l → score (argminList score l h) ≤ score x
  | [], h, _, _ => absurd rfl h
  | [a], _, x, hx => by
    rw [List.mem_singleton.mp hx]; exact le_rfl
  | a :: b :: t, _, x, hx => by
    dsimp only [argminList]
    rcases List.mem_cons.mp hx with rfl | hx'
    · split_ifs with hle
      · exact le_rfl
      · omega
    · have hmx := argminList_le score (b :: t) (List.cons_ne_nil _ _) hx'
      split_ifs with hle
      · exact hle.trans hmx
      · exact hmx

/-! ### Algorithm 2: `rw-greedy-linear` (Appendix A.2, `main.tex:499-516`) -/

/-- One step of Algorithm 2 (`\label{naive-rw-greedy-linear-algorithm}`, `main.tex:506-512`):
given the prefix `acc` of already-placed vertices (with `|acc| < n`), if `pivotCols G S` is
nonempty, pick `argmin_{u ∈ pivotCols G S} ρ_G(S ∪ {u})`; otherwise pick `min (V \ S)`. -/
def rwGreedyLinearStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (acc : List (Fin n)) (hlen : acc.length < n) : Fin n :=
  let S := acc.toFinset
  let pivs := pivotCols G S
  if hp : pivs ≠ [] then
    argminList (fun u => compCutRank G (insert u S)) pivs hp
  else
    let rem := (List.finRange n).filter fun v => decide (v ∉ S)
    have hrem : rem ≠ [] := by
      intro hemp
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ S := fun v _ => by
        by_contra hv
        have hmem : v ∈ rem := List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
        rw [hemp] at hmem
        exact List.not_mem_nil hmem
      have hcard : n ≤ S.card := by
        simpa [Fintype.card_fin] using Finset.card_le_card hsub
      have hle : S.card ≤ acc.length := List.toFinset_card_le acc
      omega
    argminList (fun v => v.val) rem hrem

/-- The vertex chosen by `rwGreedyLinearStep` is not already in `acc`. -/
theorem rwGreedyLinearStep_notMem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (acc : List (Fin n)) (hlen : acc.length < n) :
    rwGreedyLinearStep G acc hlen ∉ acc := by
  unfold rwGreedyLinearStep
  dsimp only
  split_ifs with hp
  · have hmem := argminList_mem (fun u => compCutRank G (insert u acc.toFinset))
      (pivotCols G acc.toFinset) hp
    have hnotS := notMem_of_mem_pivotCols G acc.toFinset hmem
    simpa using hnotS
  · have hmem := argminList_mem (fun v : Fin n => v.val)
      ((List.finRange n).filter fun v => decide (v ∉ acc.toFinset))
      (by
        intro hemp
        have hsub : (Finset.univ : Finset (Fin n)) ⊆ acc.toFinset := fun v _ => by
          by_contra hv
          have hm : v ∈ (List.finRange n).filter fun v => decide (v ∉ acc.toFinset) :=
            List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
          rw [hemp] at hm
          exact List.not_mem_nil hm
        have hcard : n ≤ acc.toFinset.card := by
          simpa [Fintype.card_fin] using Finset.card_le_card hsub
        have hle : acc.toFinset.card ≤ acc.length := List.toFinset_card_le acc
        omega)
    have hnotS := (List.mem_filter.mp hmem).2
    simpa using hnotS

/-- Operation count of a single step of Algorithm 2 (`main.tex:497`): one `O(|V|^3)` Gaussian
elimination for `M = Mat_G(S, V \ S)` plus `|pivotCols M|` cut-rank evaluations costing `≤ |V|^3`
each. -/
def rwGreedyLinearStepOps {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (acc : List (Fin n)) : ℕ :=
  n ^ 3 + (pivotCols G acc.toFinset).length * n ^ 3

theorem rwGreedyLinearStepOps_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (acc : List (Fin n)) :
    rwGreedyLinearStepOps G acc ≤ 2 * n ^ 4 := by
  unfold rwGreedyLinearStepOps
  have hp : (pivotCols G acc.toFinset).length ≤ n := length_pivotCols_le G acc.toFinset
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : n ^ 3 ≤ n ^ 4 := by
      calc n ^ 3 = 1 * n ^ 3 := (one_mul _).symm
        _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hn
        _ = n ^ 4 := by ring
    have h2 : (pivotCols G acc.toFinset).length * n ^ 3 ≤ n ^ 4 := by
      calc (pivotCols G acc.toFinset).length * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hp
        _ = n ^ 4 := by ring
    omega

/-- Inductive prefix builder for Algorithm 2 (`\label{naive-rw-greedy-linear-algorithm}`,
`main.tex:504-513`), bundling `length = k`, `Nodup`, and `ops ≤ k * (2 n^4)`. -/
def rwGreedyLinearAux {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (k : ℕ) → k ≤ n →
      { res : List (Fin n) × ℕ // res.1.length = k ∧ res.1.Nodup ∧ res.2 ≤ k * (2 * n ^ 4) }
  | 0, _ => ⟨([], 0), rfl, List.nodup_nil, Nat.zero_le _⟩
  | k + 1, hk =>
    let prev := rwGreedyLinearAux G k (Nat.le_of_succ_le hk)
    let acc := prev.1.1
    let ops := prev.1.2
    let hlen : acc.length = k := prev.2.1
    let hnd : acc.Nodup := prev.2.2.1
    let hops : ops ≤ k * (2 * n ^ 4) := prev.2.2.2
    let u := rwGreedyLinearStep G acc (by omega)
    have hu : u ∉ acc := rwGreedyLinearStep_notMem G acc (by omega)
    ⟨(acc ++ [u], ops + rwGreedyLinearStepOps G acc),
      by simp [hlen],
      List.nodup_append.mpr ⟨hnd, List.nodup_singleton u, fun a ha b hb h => by
        rw [List.mem_singleton.mp hb] at h; exact hu (h ▸ ha)⟩,
      by
        have hs := rwGreedyLinearStepOps_le G acc
        calc ops + rwGreedyLinearStepOps G acc ≤ k * (2 * n ^ 4) + 2 * n ^ 4 :=
              Nat.add_le_add hops hs
          _ = (k + 1) * (2 * n ^ 4) := by ring⟩

/-- Computable vertex list output of Algorithm 2. -/
def rwGreedyLinearList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List (Fin n) :=
  (rwGreedyLinearAux G n le_rfl).1.1

/-- Total operation count of Algorithm 2 (`main.tex:497`). -/
def rwGreedyLinearOps {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  (rwGreedyLinearAux G n le_rfl).1.2

/-- **Complexity of Algorithm 2 (`rw-greedy-linear`, `main.tex:497`)**:
Algorithm 2 runs in `O(|V|^5)` arithmetic operations (`≤ 2 * n ^ 5`). -/
theorem rwGreedyLinearOps_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    rwGreedyLinearOps G ≤ 2 * n ^ 5 := by
  have h := (rwGreedyLinearAux G n le_rfl).2.2.2
  calc rwGreedyLinearOps G ≤ n * (2 * n ^ 4) := h
    _ = 2 * n ^ 5 := by ring

/-- The linear vertex permutation `Fin n ≃ Fin n` produced by Algorithm 2
(`\label{naive-rw-greedy-linear-algorithm}`, `main.tex:503`). -/
noncomputable def rwGreedyLinear {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin n ≃ Fin n :=
  let res := rwGreedyLinearAux G n le_rfl
  let l := res.1.1
  have hlen : l.length = n := res.2.1
  have hnd : l.Nodup := res.2.2.1
  let f : Fin n → Fin n := fun i => l.get ⟨i.1, by omega⟩
  have hinj : Function.Injective f := fun i j hij => by
    have hidx := (List.nodup_iff_injective_get.mp hnd) hij
    exact Fin.ext (Fin.mk.inj hidx)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

/-- Every vertex ordering produced by Algorithm 2 has linear width at most `n / 2`
(Section 5.4, `main.tex:398`). -/
theorem rwGreedyLinear_width_le_half {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    linearWidth G (rwGreedyLinear G) ≤ n / 2 :=
  linearWidth_le_half G (rwGreedyLinear G)

/-- For `n ≥ 1`, Algorithm 2 yields a genuine linear `RankDecomposition` of `G` with width
`linearWidth G (rwGreedyLinear G) ≤ n / 2` and `flops ≤ 4 * n * 2 ^ (n / 2)`. -/
theorem exists_linear_rankDecomposition_rwGreedyLinear {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ (I : Type) (_ : Fintype I) (D : RankDecomposition G I),
      D.IsLinear ∧ D.width = linearWidth G (rwGreedyLinear G) ∧
        D.width ≤ n / 2 ∧ D.flops ≤ 4 * n * 2 ^ (n / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    (finCongr (Fintype.card_fin n)).trans (rwGreedyLinear G)
  obtain ⟨I, instI, D, hlin, hw, hfl⟩ := exists_linear_rankDecomposition_of_perm G e
  have hweq : linearWidth G e = linearWidth G (rwGreedyLinear G) := by
    have hpref : ∀ i, prefixSet e i = prefixSet (rwGreedyLinear G) i := fun i => by
      ext v
      simp only [mem_prefixSet_iff, e, Equiv.symm_trans_apply, finCongr_symm,
        finCongr_apply, Fin.val_cast]
    apply le_antisymm
    · rw [linearWidth_le_iff]
      intro i hi
      rw [prefixCutRank_eq, hpref i, ← prefixCutRank_eq]
      exact prefixCutRank_le_linearWidth G _ (by simpa [Fintype.card_fin] using hi)
    · rw [linearWidth_le_iff]
      intro i hi
      rw [prefixCutRank_eq, ← hpref i, ← prefixCutRank_eq]
      exact prefixCutRank_le_linearWidth G _ (by simpa [Fintype.card_fin] using hi)
  have hhalf := rwGreedyLinear_width_le_half G
  refine ⟨I, instI, D, hlin, hw.trans hweq, (hw.trans hweq) ▸ hhalf, ?_⟩
  rw [hweq, Fintype.card_fin] at hfl
  exact hfl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hhalf))

/-! ### Algorithm 3: `rw-greedy-b2t` (Appendix A.3, `main.tex:518-549`) -/

/-- Partial-forest invariant for Algorithm 3 (`\label{naive-rw-greedy-b2t-algorithm}`,
`main.tex:532-546`): every root `(t, S)` in the forest has a nonempty leaf set `S` partitioned by
`t`, distinct roots have disjoint leaf sets, and together they cover `Fin n`. -/
structure ForestInv {n : ℕ} (forest : List (BinTree (Fin n) × Finset (Fin n))) : Prop where
  nonempty_sets : ∀ p ∈ forest, p.2.Nonempty
  isPartition : ∀ p ∈ forest, p.1.IsPartition (p.2 : Set (Fin n))
  pairwise_disjoint : forest.Pairwise fun p q => Disjoint p.2 q.2
  cover : ∀ v : Fin n, ∃ p ∈ forest, v ∈ p.2

private lemma list_disjoint_foldr_union {α : Type*} [DecidableEq α] {a : Finset α} :
    ∀ {l : List (Finset α)}, (∀ b ∈ l, Disjoint a b) →
      Disjoint a (l.foldr (fun s t : Finset α => s ∪ t) ∅)
  | [], _ => Finset.disjoint_empty_right a
  | b :: _, h =>
    Finset.disjoint_union_right.mpr ⟨h b List.mem_cons_self,
      list_disjoint_foldr_union fun c hc => h c (List.mem_cons_of_mem b hc)⟩

private lemma list_sum_card_eq_card_foldr_union {α : Type*} [DecidableEq α] :
    ∀ {l : List (Finset α)}, l.Pairwise Disjoint →
      (l.map Finset.card).sum = (l.foldr (fun s t : Finset α => s ∪ t) ∅).card
  | [], _ => rfl
  | a :: t, h => by
    rw [List.pairwise_cons] at h
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [Finset.card_union_of_disjoint (list_disjoint_foldr_union h.1),
      list_sum_card_eq_card_foldr_union h.2]

private lemma mem_foldr_union_iff {α : Type*} [DecidableEq α] {x : α} :
    ∀ {l : List (Finset α)},
      x ∈ l.foldr (fun s t : Finset α => s ∪ t) ∅ ↔ ∃ s ∈ l, x ∈ s
  | [] => by simp
  | a :: t => by
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp,
      mem_foldr_union_iff]

/-- Under `ForestInv`, the leaf-set sizes sum to `n`. -/
theorem ForestInv.sum_card_eq {n : ℕ} {forest : List (BinTree (Fin n) × Finset (Fin n))}
    (hinv : ForestInv forest) :
    (forest.map fun p => p.2.card).sum = n := by
  have hpw : (forest.map Prod.snd).Pairwise Disjoint :=
    List.pairwise_map.mpr hinv.pairwise_disjoint
  have hsum : (forest.map fun p => p.2.card).sum =
      ((forest.map Prod.snd).foldr (fun s t : Finset (Fin n) => s ∪ t) ∅).card := by
    rw [← list_sum_card_eq_card_foldr_union hpw, List.map_map]
    rfl
  have huniv : (forest.map Prod.snd).foldr (fun s t : Finset (Fin n) => s ∪ t) ∅ = Finset.univ := by
    ext v
    simp only [mem_foldr_union_iff, List.mem_map, Finset.mem_univ, iff_true]
    obtain ⟨p, hp, hv⟩ := hinv.cover v
    exact ⟨p.2, ⟨p, hp, rfl⟩, hv⟩
  rw [hsum, huniv, Finset.card_univ, Fintype.card_fin]

/-- Under `ForestInv`, the number of trees in the forest is at most `n`. -/
theorem ForestInv.length_le {n : ℕ} {forest : List (BinTree (Fin n) × Finset (Fin n))}
    (hinv : ForestInv forest) :
    forest.length ≤ n := by
  have haux : ∀ l : List (BinTree (Fin n) × Finset (Fin n)),
      (∀ p ∈ l, 1 ≤ p.2.card) → l.length ≤ (l.map fun p => p.2.card).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro h
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := h a List.mem_cons_self
      have h2 := ih fun p hp => h p (List.mem_cons_of_mem a hp)
      omega
  exact (haux forest fun p hp => Finset.card_pos.mpr (hinv.nonempty_sets p hp)).trans
    hinv.sum_card_eq.le

/-- Exact per-iteration operation cost of Algorithm 3 (`main.tex:521-524`):
`∑_{u, v} (|S_u| + |S_v|) · n^2`. -/
def b2tIterCost {n : ℕ} (forest : List (BinTree (Fin n) × Finset (Fin n))) : ℕ :=
  (forest.map fun p => (forest.map fun q => (p.2.card + q.2.card) * n ^ 2).sum).sum

private lemma list_map_sum_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private lemma list_map_sum_const {α : Type*} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private lemma list_map_sum_mul_right {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_map_sum_mul_left {α : Type*} (l : List α) (c : ℕ) (f : α → ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- **Appendix A.3 per-iteration cost bound** (`main.tex:521-524`):
`∑_{u, v} (|S_u| + |S_v|) · n^2 = 2 · |forest| · n^3 ≤ 2 · n^4`. -/
theorem b2t_iter_cost_le {n : ℕ} {forest : List (BinTree (Fin n) × Finset (Fin n))}
    (hinv : ForestInv forest) :
    b2tIterCost forest ≤ 2 * n ^ 4 := by
  unfold b2tIterCost
  have hinner : ∀ p : BinTree (Fin n) × Finset (Fin n),
      (forest.map fun q => (p.2.card + q.2.card) * n ^ 2).sum =
        (forest.length * p.2.card + n) * n ^ 2 := fun p => by
    rw [list_map_sum_mul_right, list_map_sum_add, list_map_sum_const, hinv.sum_card_eq]
  have heq : (forest.map fun p => (forest.map fun q => (p.2.card + q.2.card) * n ^ 2).sum).sum =
      2 * forest.length * n ^ 3 := by
    simp_rw [hinner]
    rw [list_map_sum_mul_right, list_map_sum_add, list_map_sum_mul_left, list_map_sum_const,
      hinv.sum_card_eq]
    ring
  rw [heq]
  have hlen := hinv.length_le
  calc 2 * forest.length * n ^ 3 ≤ 2 * n * n ^ 3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hlen)
    _ = 2 * n ^ 4 := by ring

/-- Merge entries at indices `i < j < forest.length` in the partial forest (`main.tex:540-545`). -/
def mergeForestAt {n : ℕ} (forest : List (BinTree (Fin n) × Finset (Fin n)))
    (i j : ℕ) (_hij : i < j) (hj : j < forest.length) :
    List (BinTree (Fin n) × Finset (Fin n)) :=
  let pi := forest[i]'(Nat.lt_trans _hij hj)
  let pj := forest[j]'hj
  (.node pi.1 pj.1, pi.2 ∪ pj.2) :: (forest.eraseIdx j).eraseIdx i

private lemma length_mergeForestAt {n : ℕ} (forest : List (BinTree (Fin n) × Finset (Fin n)))
    (i j : ℕ) (hij : i < j) (hj : j < forest.length) :
    (mergeForestAt forest i j hij hj).length = forest.length - 1 := by
  unfold mergeForestAt
  have hlen1 : (forest.eraseIdx j).length = forest.length - 1 := List.length_eraseIdx_of_lt hj
  have hi1 : i < (forest.eraseIdx j).length := by omega
  have hlen2 : ((forest.eraseIdx j).eraseIdx i).length = forest.length - 2 := by
    rw [List.length_eraseIdx_of_lt hi1, hlen1]; omega
  simp only [List.length_cons, hlen2]
  omega

private lemma mem_eraseIdx_iff_exists_getElem {α : Type*} {l : List α} {k : ℕ} {x : α} :
    x ∈ l.eraseIdx k → ∃ m : ℕ, ∃ hm : m < l.length, m ≠ k ∧ l[m]'hm = x := by
  intro hx
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
  by_cases hlt : m < k
  · refine ⟨m, ?_, by omega, ?_⟩
    · have := List.length_eraseIdx_le l k; omega
    · exact (List.getElem_eraseIdx_of_lt hm hlt).symm
  · have hkl : k < l.length := by
      by_contra hge
      rw [List.eraseIdx_of_length_le (Nat.le_of_not_lt hge)] at hm
      omega
    have hm1 : m + 1 < l.length := by
      rw [List.length_eraseIdx_of_lt hkl] at hm; omega
    refine ⟨m + 1, hm1, by omega, ?_⟩
    exact (List.getElem_eraseIdx_of_ge hm (Nat.le_of_not_lt hlt)).symm

private lemma getElem_mem_eraseIdx_of_ne {α : Type*} {l : List α} {k m : ℕ}
    (hm : m < l.length) (hne : m ≠ k) : l[m]'hm ∈ l.eraseIdx k := by
  by_cases hlt : m < k
  · have hm' : m < (l.eraseIdx k).length := by
      by_cases hkl : k < l.length
      · rw [List.length_eraseIdx_of_lt hkl]; omega
      · rw [List.eraseIdx_of_length_le (Nat.le_of_not_lt hkl)]; exact hm
    rw [← List.getElem_eraseIdx_of_lt hm' hlt]
    exact List.getElem_mem hm'
  · have hkl : k < l.length := by omega
    have hm1 : m - 1 < (l.eraseIdx k).length := by
      rw [List.length_eraseIdx_of_lt hkl]; omega
    have hget := List.getElem_eraseIdx_of_ge (l := l) (i := k) (j := m - 1) hm1 (by omega)
    rw [show l[m]'hm = (l.eraseIdx k)[m - 1]'hm1 by rw [hget]; congr 1; omega]
    exact List.getElem_mem hm1

private lemma ForestInv.merge_at {n : ℕ} {forest : List (BinTree (Fin n) × Finset (Fin n))}
    (hinv : ForestInv forest) {i j : ℕ} (hij : i < j) (hj : j < forest.length) :
    ForestInv (mergeForestAt forest i j hij hj) := by
  have hi : i < forest.length := Nat.lt_trans hij hj
  let pi := forest[i]'hi
  let pj := forest[j]'hj
  have hpi_mem : pi ∈ forest := List.getElem_mem hi
  have hpj_mem : pj ∈ forest := List.getElem_mem hj
  have hdisj_ij : Disjoint pi.2 pj.2 :=
    List.pairwise_iff_getElem.mp hinv.pairwise_disjoint i j hi hj hij
  have hrem_idx : ∀ q ∈ (forest.eraseIdx j).eraseIdx i,
      ∃ k : ℕ, ∃ hk : k < forest.length, k ≠ i ∧ k ≠ j ∧ forest[k]'hk = q := by
    intro q hq
    obtain ⟨m, hm, hmi, rfl⟩ := mem_eraseIdx_iff_exists_getElem hq
    by_cases hmj : m < j
    · refine ⟨m, by have := List.length_eraseIdx_le forest j; omega, hmi, by omega, ?_⟩
      exact (List.getElem_eraseIdx_of_lt hm hmj).symm
    · have hm1 : m + 1 < forest.length := by
        rw [List.length_eraseIdx_of_lt hj] at hm; omega
      refine ⟨m + 1, hm1, by omega, by omega, ?_⟩
      exact (List.getElem_eraseIdx_of_ge hm (Nat.le_of_not_lt hmj)).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact (hinv.nonempty_sets pi hpi_mem).mono Finset.subset_union_left
    · obtain ⟨k, hk, _, _, rfl⟩ := hrem_idx q hq'
      exact hinv.nonempty_sets _ (List.getElem_mem hk)
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · have hpart := BinTree.isPartition_node (hinv.isPartition pi hpi_mem)
        (hinv.isPartition pj hpj_mem) (Finset.disjoint_coe.mpr hdisj_ij)
      simpa only [Finset.coe_union] using hpart
    · obtain ⟨k, hk, _, _, rfl⟩ := hrem_idx q hq'
      exact hinv.isPartition _ (List.getElem_mem hk)
  · unfold mergeForestAt
    rw [List.pairwise_cons]
    refine ⟨fun q hq => ?_, (hinv.pairwise_disjoint.eraseIdx j).eraseIdx i⟩
    obtain ⟨k, hk, hki, hkj, rfl⟩ := hrem_idx q hq
    have hd1 : Disjoint pi.2 (forest[k]'hk).2 := by
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hinv.pairwise_disjoint k i hk hi hlt).symm
      · exact List.pairwise_iff_getElem.mp hinv.pairwise_disjoint i k hi hk hgt
    have hd2 : Disjoint pj.2 (forest[k]'hk).2 := by
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp hinv.pairwise_disjoint k j hk hj hlt).symm
      · exact List.pairwise_iff_getElem.mp hinv.pairwise_disjoint j k hj hk hgt
    exact Finset.disjoint_union_left.mpr ⟨hd1, hd2⟩
  · intro v
    obtain ⟨p, hp, hv⟩ := hinv.cover v
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    by_cases hki : k = i
    · subst hki
      exact ⟨(.node pi.1 pj.1, pi.2 ∪ pj.2), List.mem_cons_self, Finset.mem_union_left _ hv⟩
    · by_cases hkj : k = j
      · subst hkj
        exact ⟨(.node pi.1 pj.1, pi.2 ∪ pj.2), List.mem_cons_self, Finset.mem_union_right _ hv⟩
      · have hmem2 : forest[k]'hk ∈ (forest.eraseIdx j).eraseIdx i := by
          by_cases hlt : k < j
          · have hk1 : k < (forest.eraseIdx j).length := by
              rw [List.length_eraseIdx_of_lt hj]; omega
            have hget := List.getElem_eraseIdx_of_lt (l := forest) (i := j) (j := k) hk1 hlt
            rw [← hget]
            exact getElem_mem_eraseIdx_of_ne hk1 hki
          · have hk1 : k - 1 < (forest.eraseIdx j).length := by
              rw [List.length_eraseIdx_of_lt hj]; omega
            have hget := List.getElem_eraseIdx_of_ge (l := forest) (i := j) (j := k - 1)
              hk1 (by omega)
            have heq : (forest.eraseIdx j)[k - 1]'hk1 = forest[k]'hk := by
              rw [hget]; congr 1; omega
            rw [← heq]
            exact getElem_mem_eraseIdx_of_ne hk1 (by omega)
        exact ⟨forest[k]'hk, List.mem_cons_of_mem _ hmem2, hv⟩

/-- One merge step of Algorithm 3 (`\label{naive-rw-greedy-b2t-algorithm}`, `main.tex:538-546`):
selects `argmin_{u, v : S_u ∩ pivotCols(Mat_G(S_v, V \ S_v)) ≠ ∅} ρ_G(S_u ∪ S_v)` (falling back to
`argmin_{u ≠ v} ρ_G(S_u ∪ S_v)` if no cross-component pivot edge exists, e.g. disconnected graphs)
and merges the chosen pair of subtrees. -/
def rwGreedyB2tStep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (forest : List (BinTree (Fin n) × Finset (Fin n))) (h2 : 2 ≤ forest.length) :
    { res : List (BinTree (Fin n) × Finset (Fin n)) × ℕ //
      res.1.length = forest.length - 1 ∧ res.2 = b2tIterCost forest ∧
        (ForestInv forest → ForestInv res.1) } :=
  let m := forest.length
  let allPairs : List (Fin m × Fin m) :=
    ((List.finRange m).flatMap fun u => (List.finRange m).map fun v => (u, v)).filter
      fun p => decide (p.1 ≠ p.2)
  have hall : allPairs ≠ [] := by
    intro hemp
    have h01 : (⟨0, by omega⟩, ⟨1, by omega⟩) ∈ allPairs := by
      simp only [allPairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange,
        true_and, decide_eq_true_eq, ne_eq, Fin.ext_iff, zero_ne_one, not_false_eq_true, and_true]
      exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, rfl⟩
    rw [hemp] at h01
    exact List.not_mem_nil h01
  let pivotPairs : List (Fin m × Fin m) :=
    allPairs.filter fun p =>
      decide (∃ x ∈ (forest[p.1.1]'p.1.2).2, x ∈ pivotCols G (forest[p.2.1]'p.2.2).2)
  let score : Fin m × Fin m → ℕ :=
    fun p => compCutRank G ((forest[p.1.1]'p.1.2).2 ∪ (forest[p.2.1]'p.2.2).2)
  let chosen : Fin m × Fin m :=
    if hp : pivotPairs ≠ [] then argminList score pivotPairs hp
    else argminList score allPairs hall
  have hmem_all : chosen ∈ allPairs := by
    dsimp only [chosen]
    split_ifs with hp
    · exact (List.mem_filter.mp (argminList_mem score pivotPairs hp)).1
    · exact argminList_mem score allPairs hall
  have hne : chosen.1 ≠ chosen.2 := by
    simpa [allPairs, List.mem_filter] using hmem_all
  let i := min chosen.1.1 chosen.2.1
  let j := max chosen.1.1 chosen.2.1
  have hij : i < j := by
    have hval : chosen.1.1 ≠ chosen.2.1 := fun h => hne (Fin.ext h)
    dsimp only [i, j]; omega
  have hj : j < forest.length := by
    have h1 := chosen.1.2; have h2' := chosen.2.2
    dsimp only [j]; omega
  ⟨(mergeForestAt forest i j hij hj, b2tIterCost forest),
    length_mergeForestAt forest i j hij hj, rfl,
    fun hinv => hinv.merge_at hij hj⟩

/-- Recursive `t = 1 .. |V| - 1` merge loop of Algorithm 3 (`main.tex:538-546`). -/
def rwGreedyB2tAux {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (steps : ℕ) → (forest : List (BinTree (Fin n) × Finset (Fin n))) →
      ForestInv forest → forest.length = steps + 1 →
      { res : BinTree (Fin n) × ℕ // res.1.IsPartition Set.univ ∧ res.2 ≤ steps * (2 * n ^ 4) }
  | 0, forest, hinv, hlen =>
    match forest, hinv, hlen with
    | [p], hinv, _ =>
      have hp_univ : (p.2 : Set (Fin n)) = Set.univ := by
        ext v
        simp only [Finset.mem_coe, Set.mem_univ, iff_true]
        obtain ⟨q, hq, hv⟩ := hinv.cover v
        rw [List.mem_singleton.mp hq] at hv
        exact hv
      ⟨(p.1, 0), hp_univ ▸ hinv.isPartition p List.mem_cons_self, Nat.zero_le _⟩
  | steps + 1, forest, hinv, hlen =>
    let step := rwGreedyB2tStep G forest (by omega)
    let forest' := step.1.1
    let cost := step.1.2
    have hinv' : ForestInv forest' := step.2.2.2 hinv
    have hlen' : forest'.length = steps + 1 := by rw [step.2.1, hlen]; omega
    have hcost : cost ≤ 2 * n ^ 4 := by
      dsimp only [cost]; rw [step.2.2.1]; exact b2t_iter_cost_le hinv
    let recRes := rwGreedyB2tAux G steps forest' hinv' hlen'
    ⟨(recRes.1.1, cost + recRes.1.2), recRes.2.1, by
      calc cost + recRes.1.2 ≤ 2 * n ^ 4 + steps * (2 * n ^ 4) := Nat.add_le_add hcost recRes.2.2
        _ = (steps + 1) * (2 * n ^ 4) := by ring⟩

private def initForest (n : ℕ) : List (BinTree (Fin n) × Finset (Fin n)) :=
  (List.finRange n).map fun i => (.leaf i, {i})

private lemma forestInv_initForest (n : ℕ) : ForestInv (initForest n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact Finset.singleton_nonempty i
  · intro p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    simpa only [Finset.coe_singleton] using BinTree.isPartition_leaf i
  · unfold initForest
    rw [List.pairwise_map]
    exact (List.nodup_finRange n).imp fun h => Finset.disjoint_singleton.mpr h
  · intro v
    exact ⟨(.leaf v, {v}), List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩,
      Finset.mem_singleton_self v⟩

/-- Computable rooted binary partition tree output of Algorithm 3 (`rw-greedy-b2t`,
`main.tex:527-549`) on any nonempty graph on `Fin n`. -/
def rwGreedyB2t {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 1 ≤ n) :
    BinTree (Fin n) :=
  (rwGreedyB2tAux G (n - 1) (initForest n) (forestInv_initForest n)
    (by simp [initForest]; omega)).1.1

/-- Total operation count of Algorithm 3 (`main.tex:521-525`). -/
def rwGreedyB2tOps {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 1 ≤ n) : ℕ :=
  (rwGreedyB2tAux G (n - 1) (initForest n) (forestInv_initForest n)
    (by simp [initForest]; omega)).1.2

/-- Algorithm 3 (`rw-greedy-b2t`) always returns a valid binary partition tree of `Fin n`. -/
theorem rwGreedyB2t_isPartition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 1 ≤ n) :
    (rwGreedyB2t G hn).IsPartition Set.univ :=
  (rwGreedyB2tAux G (n - 1) (initForest n) (forestInv_initForest n)
    (by simp [initForest]; omega)).2.1

/-- **Complexity of Algorithm 3 (`rw-greedy-b2t`, `main.tex:521-525`)**:
Algorithm 3 runs in `O(|V|^5)` arithmetic operations (`≤ 2 * n ^ 5`). -/
theorem rwGreedyB2tOps_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 1 ≤ n) :
    rwGreedyB2tOps G hn ≤ 2 * n ^ 5 := by
  have h := (rwGreedyB2tAux G (n - 1) (initForest n) (forestInv_initForest n)
    (by simp [initForest]; omega)).2.2
  calc rwGreedyB2tOps G hn ≤ (n - 1) * (2 * n ^ 4) := h
    _ ≤ n * (2 * n ^ 4) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
    _ = 2 * n ^ 5 := by ring

/-- Algorithm 3 induces an unrooted subcubic leaf tree via `CslibFrontier`'s
`BinTree.exists_subcubicLeafTree_of_binTree`. -/
theorem exists_subcubicLeafTree_rwGreedyB2t {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 1 ≤ n) :
    ∃ (ι : Type) (_ : Fintype ι) (D : SubcubicLeafTree (Fin n) ι),
      ∀ u v, D.tree.Adj u v →
        (rwGreedyB2t G hn).IsSubtreeSet (D.cutSet u v) ∨
          (rwGreedyB2t G hn).IsSubtreeSet (D.cutSet u v)ᶜ :=
  BinTree.exists_subcubicLeafTree_of_binTree (rwGreedyB2t G hn) (rwGreedyB2t_isPartition G hn)

end Papers.arxiv_2603_06764
