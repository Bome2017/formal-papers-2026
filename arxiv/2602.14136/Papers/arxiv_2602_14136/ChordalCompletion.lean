module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ata Keskin, "Comparative Evaluation of SDP,
   SOCP, and QC Convex Relaxations for Large-Scale Market-Based AC Optimal Power Flow",
   arXiv:2602.14136, https://arxiv.org/abs/2602.14136v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.List.Sort
public import TauCeti.Analysis.Matrix.PosSemidef.Block

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chordal SDP Completion, Symbolic Cholesky Extension, and Clique Merging

This module formalizes the graph-theoretic and matrix-completion foundations of the chordal
semidefinite relaxation for AC optimal power flow under standard Lean axioms:

1. **Symbolic Cholesky chordal extension**: single-step elimination `symbolicCholeskyStep`,
   iterated elimination `symbolicCholesky`, minimum-degree initial ordering `minDegreeOrdering`,
   supergraph monotonicity `le_symbolicCholesky`, perfect elimination ordering
   `isPerfectElimination_symbolicCholesky`, and chordality `isChordal_symbolicCholesky`.
2. **Clique trees, overlap consistency, clique averaging, and clique merging**: intersection
   weights `cliqueIntersectionWeight`, tree-edge and all-pairs overlap consistency
   (`IsTreeOverlapConsistent`, `IsAllPairsOverlapConsistent`), running-intersection equivalence
   `isTreeOverlapConsistent_iff_isAllPairsOverlapConsistent`, clique-averaged assembly
   `cliqueAveragedMatrix` with exactness `cliqueAveragedMatrix_apply_eq`, and the Molzahn et al.
   (2013) clique-merging delta `cliqueMergeDelta` with its algebraic factorization and the `7 × 7`
   overlapping-block benchmark (`cliqueMergeDelta = -29`).
3. **Block positive-semidefinite amalgamation, reverse-PEO completion, and arithmetic complexity**:
   `3 × 3` Schur-complement amalgamation `posSemidef_blockAmalgamation`, iterative reverse-PEO
   completion `reversePEOCompletion`, the chordal positive-semidefinite completion equivalence
   `chordal_posSemidef_completion_iff`, `4`-cycle sharpness, complex conjugate-transpose necessity
   on the meshed chordal diamond graph, and the $O(n \omega^3)$ separator-clique complexity bound.

## Main declarations

- `Papers.arxiv_2602_14136.symbolicCholeskyStep`, `Papers.arxiv_2602_14136.symbolicCholesky`,
  `Papers.arxiv_2602_14136.minDegreeOrdering`
- `Papers.arxiv_2602_14136.le_symbolicCholesky`,
  `Papers.arxiv_2602_14136.isPerfectElimination_symbolicCholesky`,
  `Papers.arxiv_2602_14136.isChordal_symbolicCholesky`
- `Papers.arxiv_2602_14136.cliqueIntersectionWeight`,
  `Papers.arxiv_2602_14136.IsTreeOverlapConsistent`,
  `Papers.arxiv_2602_14136.IsAllPairsOverlapConsistent`,
  `Papers.arxiv_2602_14136.isTreeOverlapConsistent_iff_isAllPairsOverlapConsistent`
- `Papers.arxiv_2602_14136.cliquesContaining`,
  `Papers.arxiv_2602_14136.cliqueAveragedMatrix`,
  `Papers.arxiv_2602_14136.cliqueAveragedMatrix_apply_eq`
- `Papers.arxiv_2602_14136.cliqueVarCount`, `Papers.arxiv_2602_14136.cliqueMergeDelta`,
  `Papers.arxiv_2602_14136.cliqueMergeDelta_eq`,
  `Papers.arxiv_2602_14136.cliqueMergeDelta_shiftedBlocks_seven`
- `Papers.arxiv_2602_14136.blockAmalgamation`,
  `Papers.arxiv_2602_14136.posSemidef_blockAmalgamation`
- `Papers.arxiv_2602_14136.reversePEOCompletion`,
  `Papers.arxiv_2602_14136.posSemidef_reversePEOCompletion`,
  `Papers.arxiv_2602_14136.chordal_posSemidef_completion_iff`,
  `Papers.arxiv_2602_14136.not_exists_posSemidef_completion_cycleFourWitness`
- `Papers.arxiv_2602_14136.diamondPlainTransposeCompletion`,
  `Papers.arxiv_2602_14136.not_isHermitian_diamondPlainTransposeCompletion`,
  `Papers.arxiv_2602_14136.not_posSemidef_diamondPlainTransposeCompletion`
- `Papers.arxiv_2602_14136.peoSepCliqueSize`,
  `Papers.arxiv_2602_14136.chordalMaxCliqueWidth`,
  `Papers.arxiv_2602_14136.sum_peoSepCliqueSize_cube_le`

## Source correspondence

- Section 4.4:
  - Theorem 1: `chordal_posSemidef_completion_iff`,
    `not_exists_posSemidef_completion_cycleFourWitness`.
  - Clique graph and running-intersection overlap reduction:
    `cliqueIntersectionWeight`, `IsTreeOverlapConsistent`, `IsAllPairsOverlapConsistent`,
    `isTreeOverlapConsistent_iff_isAllPairsOverlapConsistent`.
  - Clique merging and Figure 1: `cliqueVarCount`, `cliqueMergeDelta`,
    `cliqueMergeDelta_eq`, `cliqueMergeDelta_shiftedBlocks`,
    `cliqueMergeDelta_shiftedBlocks_neg`, `cliqueMergeDelta_shiftedBlocks_seven`.
  - Clique-averaged reconstruction and reverse-PEO completion: `cliquesContaining`,
    `cliqueAveragedMatrix`, `cliqueAveragedMatrix_apply_eq`, `reversePEOCompletion`,
    `posSemidef_reversePEOCompletion`, `reversePEOCompletion_eq_on_maximalClique`.
- Appendix B (`\label{app:symbolic_cholesky}`, Algorithm 1 `\label{alg:symbolic_cholesky}`):
  `symbolicCholeskyStep`, `symbolicCholesky`, `minDegreeOrdering`, `le_symbolicCholesky`,
  `isPerfectElimination_symbolicCholesky`, `isChordal_symbolicCholesky`.
- Appendix C (`\label{app:psd_completion}`, Algorithm 2 `\label{alg:psd_completion}`):
  `blockAmalgamation`, `posSemidef_blockAmalgamation`, `reversePEOCompletion`,
  `peoSepCliqueSize`, `chordalMaxCliqueWidth`, `peoSepCliqueSize_le_chordalMaxCliqueWidth`,
  `sum_peoSepCliqueSize_cube_le`.

## Formalization Notes

- Section 4.4 (`main.tex`, lines 564–565) and Appendix C, Algorithm 2 `\label{alg:psd_completion}`
  (`main.tex`, lines 1181–1182) write the Schur-complement off-diagonal update over $\mathbb{C}$
  using the plain transpose $\mathbf{W}_{TU}^\top$ and $\mathbf{W}_{SU}^\top$ rather than the
  conjugate transpose $\mathbf{W}_{TU}^\mathrm{H} = \mathbf{W}_{UT}$ and
  $\mathbf{W}_{SU}^\mathrm{H} = \mathbf{W}_{US}$ (matching `\label{completion_ST}` and
  `\label{completion_TS}` in the Appendix C overview, `main.tex`, lines 1142–1143).
  On the 4-vertex meshed chordal diamond graph with unit-modulus complex voltages
  $V = (1, 1, 1, i)^\top$ satisfying $V_0 = 1$, the plain-transpose formula produces a matrix that
  is neither Hermitian nor positive semidefinite
  (`not_isHermitian_diamondPlainTransposeCompletion`,
  `not_posSemidef_diamondPlainTransposeCompletion`), whereas the conjugate-transpose formula in
  `reversePEOCompletion` recovers the exact rank-one positive-semidefinite outer product $V V^*$
  (`reversePEOCompletion_diamondComplexWitness`) and coincides with the plain transpose when all
  entries have zero imaginary part (`plainTransposeUpdate_eq_conjTransposeUpdate_of_im_eq_zero`).
-/

@[expose] public section

open Matrix SimpleGraph
open scoped ComplexOrder

namespace Papers.arxiv_2602_14136

/-! ### Part 1: Symbolic Cholesky Decomposition and Minimum-Degree Ordering -/

section SymbolicCholesky

variable {V : Type*}

/-- Single-step symbolic Cholesky elimination of vertex `π k` in `G`: adds fill-in edges `{u, v}`
between all distinct vertices `u = π i` and `v = π j` with `k < i` and `k < j` that are adjacent
to `π k` in `G`. -/
def symbolicCholeskyStep (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) (k : Fin n) :
    SimpleGraph V where
  Adj u v :=
    G.Adj u v ∨ (u ≠ v ∧ k < π.symm u ∧ k < π.symm v ∧ G.Adj (π k) u ∧ G.Adj (π k) v)
  symm := ⟨fun _ _ h ↦ h.elim (fun ha ↦ .inl ha.symm)
    fun ⟨hne, hu, hv, hku, hkv⟩ ↦ .inr ⟨hne.symm, hv, hu, hkv, hku⟩⟩
  loopless := ⟨fun v h ↦ h.elim (G.loopless.irrefl v) fun ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `symbolicCholeskyStep`. -/
@[simp, grind =]
theorem symbolicCholeskyStep_adj {G : SimpleGraph V} {n : ℕ} {π : Fin n ≃ V} {k : Fin n}
    {u v : V} :
    (symbolicCholeskyStep G π k).Adj u v ↔
      G.Adj u v ∨ (u ≠ v ∧ k < π.symm u ∧ k < π.symm v ∧ G.Adj (π k) u ∧ G.Adj (π k) v) :=
  Iff.rfl

/-- Single-step symbolic Cholesky elimination preserves all existing edges. -/
theorem le_symbolicCholeskyStep (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) (k : Fin n) :
    G ≤ symbolicCholeskyStep G π k :=
  fun _ _ hadj ↦ .inl hadj

/-- Iterated symbolic Cholesky decomposition of `G` along vertex ordering `π : Fin n ≃ V`,
eliminating `π 0, π 1, …, π (n - 1)` in order and adding fill-in cliques on uneliminated
neighbors. -/
def symbolicCholesky (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) : SimpleGraph V :=
  Fin.foldl n (fun H (k : Fin n) ↦ symbolicCholeskyStep H π k) G

/-- Unfolding identity for `symbolicCholesky` as an `n`-step left fold. -/
lemma symbolicCholesky_def (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    symbolicCholesky G π = Fin.foldl n (fun H (k : Fin n) ↦ symbolicCholeskyStep H π k) G := rfl

private def symbolicCholeskyAux (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    (m : ℕ) → m ≤ n → SimpleGraph V
  | 0, _ => G
  | m + 1, hm =>
    symbolicCholeskyStep (symbolicCholeskyAux G π m (Nat.le_of_succ_le hm)) π ⟨m, hm⟩

private lemma symbolicCholesky_foldl_eq_aux (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    ∀ (m : ℕ) (hm : m ≤ n),
      Fin.foldl m (fun H (k : Fin m) ↦ symbolicCholeskyStep H π ⟨k.val, k.isLt.trans_le hm⟩) G =
        symbolicCholeskyAux G π m hm
  | 0, _ => rfl
  | m + 1, hm => by
    rw [Fin.foldl_succ_last]
    have hlast : (⟨(Fin.last m).val, (Fin.last m).isLt.trans_le hm⟩ : Fin n) = ⟨m, hm⟩ :=
      Fin.ext (Fin.val_last m)
    have hprev :
        Fin.foldl m (fun H (k : Fin m) ↦
          symbolicCholeskyStep H π ⟨k.castSucc.val, k.castSucc.isLt.trans_le hm⟩) G =
          symbolicCholeskyAux G π m (Nat.le_of_succ_le hm) := by
      simpa only [Fin.val_castSucc] using
        symbolicCholesky_foldl_eq_aux G π m (Nat.le_of_succ_le hm)
    rw [hlast, hprev]
    rfl

private lemma symbolicCholesky_eq_aux (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    symbolicCholesky G π = symbolicCholeskyAux G π n le_rfl :=
  symbolicCholesky_foldl_eq_aux G π n le_rfl

private lemma le_symbolicCholeskyAux (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    ∀ (m : ℕ) (hm : m ≤ n), G ≤ symbolicCholeskyAux G π m hm
  | 0, _ => le_rfl
  | m + 1, hm =>
    (le_symbolicCholeskyAux G π m (Nat.le_of_succ_le hm)).trans
      (le_symbolicCholeskyStep _ π ⟨m, hm⟩)

private lemma symbolicCholeskyAux_mono_step (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    ∀ {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n), m₁ ≤ m₂ →
      symbolicCholeskyAux G π m₁ hm₁ ≤ symbolicCholeskyAux G π m₂ hm₂
  | _, 0, _, _, hle => by cases Nat.eq_zero_of_le_zero hle; exact le_rfl
  | m₁, m₂ + 1, hm₁, hm₂, hle => by
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (symbolicCholeskyAux_mono_step G π hm₁ (Nat.le_of_succ_le hm₂)
        (Nat.le_of_lt_succ hlt)).trans (le_symbolicCholeskyStep _ π ⟨m₂, hm₂⟩)

private lemma symbolicCholeskyStep_adj_of_le {H : SimpleGraph V} {n : ℕ} {π : Fin n ≃ V}
    {i k : Fin n} (hik : i ≤ k) {v : V} :
    (symbolicCholeskyStep H π k).Adj (π i) v ↔ H.Adj (π i) v := by
  rw [symbolicCholeskyStep_adj]
  refine ⟨fun h ↦ h.elim id fun ⟨_, hki, _⟩ ↦ ?_, Or.inl⟩
  rw [Equiv.symm_apply_apply] at hki
  exact absurd hki (not_lt_of_ge hik)

private lemma symbolicCholeskyAux_adj_preserve (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V)
    (i : Fin n) :
    ∀ (m : ℕ) (hm : m ≤ n), i.val + 1 ≤ m → ∀ (v : V),
      (symbolicCholeskyAux G π m hm).Adj (π i) v ↔
        (symbolicCholeskyAux G π (i.val + 1) i.isLt).Adj (π i) v
  | 0, _, him, _ => absurd him (Nat.not_succ_le_zero _)
  | m + 1, hm, him, v => by
    rcases eq_or_lt_of_le him with heq | hlt
    · cases heq; rfl
    · have him' : i.val + 1 ≤ m := Nat.le_of_lt_succ hlt
      have hik : i ≤ (⟨m, hm⟩ : Fin n) := Fin.le_def.mpr (Nat.le_of_succ_le him')
      change (symbolicCholeskyStep (symbolicCholeskyAux G π m _) π ⟨m, hm⟩).Adj (π i) v ↔ _
      rw [symbolicCholeskyStep_adj_of_le hik]
      exact symbolicCholeskyAux_adj_preserve G π i m (Nat.le_of_succ_le hm) him' v

/-- Symbolic Cholesky decomposition produces a supergraph of `G`, preserving all original edges. -/
theorem le_symbolicCholesky (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    G ≤ symbolicCholesky G π := by
  rw [symbolicCholesky_eq_aux]
  exact le_symbolicCholeskyAux G π n le_rfl

/-- The elimination ordering `π` is a perfect elimination ordering of `symbolicCholesky G π`. -/
theorem isPerfectElimination_symbolicCholesky (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    (symbolicCholesky G π).IsPerfectElimination π := by
  rw [symbolicCholesky_eq_aux]
  intro i j k hij hik hjk hadj_j hadj_k
  let H₀ := symbolicCholeskyAux G π i.val (Nat.le_of_lt i.isLt)
  let H₁ := symbolicCholeskyAux G π (i.val + 1) i.isLt
  have hadj_j₁ : H₁.Adj (π i) (π j) :=
    (symbolicCholeskyAux_adj_preserve G π i n le_rfl i.isLt (π j)).mp hadj_j
  have hadj_k₁ : H₁.Adj (π i) (π k) :=
    (symbolicCholeskyAux_adj_preserve G π i n le_rfl i.isLt (π k)).mp hadj_k
  have hadj_j₀ : H₀.Adj (π i) (π j) := (symbolicCholeskyStep_adj_of_le (le_refl i)).mp hadj_j₁
  have hadj_k₀ : H₀.Adj (π i) (π k) := (symbolicCholeskyStep_adj_of_le (le_refl i)).mp hadj_k₁
  have hjk₁ : H₁.Adj (π j) (π k) :=
    symbolicCholeskyStep_adj.mpr
      (.inr ⟨π.injective.ne hjk, by simpa using hij, by simpa using hik, hadj_j₀, hadj_k₀⟩)
  exact symbolicCholeskyAux_mono_step G π i.isLt le_rfl i.isLt hjk₁

/-- For any ordering `π : Fin n ≃ V`, the symbolic Cholesky extension `symbolicCholesky G π` is a
chordal graph. -/
theorem isChordal_symbolicCholesky (G : SimpleGraph V) {n : ℕ} (π : Fin n ≃ V) :
    (symbolicCholesky G π).IsChordal := by
  let _ : Fintype V := Fintype.ofEquiv (Fin n) π
  have hcard : Fintype.card V = n := (Fintype.card_congr π.symm).trans (Fintype.card_fin n)
  let e : Fin (Fintype.card V) ≃ Fin n := finCongr hcard
  refine isChordal_iff_exists_isPerfectElimination.mpr ⟨e.trans π, ?_⟩
  intro i j k hij hik hjk hadj_j hadj_k
  exact isPerfectElimination_symbolicCholesky G π
    (Fin.lt_def.mpr hij) (Fin.lt_def.mpr hik) (e.injective.ne hjk) hadj_j hadj_k

/-- Minimum-degree vertex ordering on `G`: sorts an initial indexing `π₀ : Fin n ≃ V` by
nondecreasing initial vertex degree `G.degree` via `List.mergeSort`. -/
noncomputable def minDegreeOrdering [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (π₀ : Fin n ≃ V) : Fin n ≃ V :=
  let cmp : Fin n → Fin n → Bool := fun a b ↦ decide (G.degree (π₀ a) ≤ G.degree (π₀ b))
  let l : List (Fin n) := (List.finRange n).mergeSort cmp
  have hperm : l.Perm (List.finRange n) := List.mergeSort_perm (List.finRange n) cmp
  have hlen : l.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hnodup : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange n)
  let f : Fin n → Fin n := fun i ↦ l.get (i.cast hlen.symm)
  have hfinj : Function.Injective f := fun _ _ hij ↦
    Fin.cast_injective hlen.symm (hnodup.get_inj_iff.mp hij)
  (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)).trans π₀

/-- The minimum-degree ordering `minDegreeOrdering G π₀` sorts vertices in nondecreasing order of
their initial degree in `G`. -/
theorem monotone_degree_minDegreeOrdering [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (π₀ : Fin n ≃ V) :
    Monotone (fun i : Fin n ↦ G.degree (minDegreeOrdering G π₀ i)) := by
  let r : Fin n → Fin n → Prop := fun a b ↦ G.degree (π₀ a) ≤ G.degree (π₀ b)
  let l : List (Fin n) := (List.finRange n).mergeSort (fun a b ↦ decide (r a b))
  have hperm : l.Perm (List.finRange n) := List.mergeSort_perm (List.finRange n) _
  have hlen : l.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hpair : l.Pairwise r := by
    have hp := List.pairwise_mergeSort (le := fun a b : Fin n ↦ decide (r a b))
      (fun _ _ _ hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc)))
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      (List.finRange n)
    exact hp.imp fun h ↦ of_decide_eq_true h
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_get.mp hpair (i.cast hlen.symm) (j.cast hlen.symm) (by simpa using hlt)

end SymbolicCholesky

/-! ### Part 2: Clique Graph, Overlap Consistency, Clique Averaging, and Clique Merging -/

section CliqueOverlapAndMerging

variable {V I : Type*}

/-- Edge weight $w(C_1, C_2) = |C_1 \cap C_2|$ in the clique graph. -/
def cliqueIntersectionWeight [DecidableEq V] (C₁ C₂ : Finset V) : ℕ :=
  (C₁ ∩ C₂).card

/-- Unfolding identity for `cliqueIntersectionWeight`. -/
@[simp, grind =]
theorem cliqueIntersectionWeight_apply [DecidableEq V] (C₁ C₂ : Finset V) :
    cliqueIntersectionWeight C₁ C₂ = (C₁ ∩ C₂).card := rfl

/-- Tree-edge overlap consistency (`W_{C_i, vw} = W_{C_j, vw}` along edges `T.Adj i j` of a
clique tree `T`). -/
def IsTreeOverlapConsistent (T : SimpleGraph I) (C : I → Finset V)
    (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) : Prop :=
  ∀ ⦃i j : I⦄, T.Adj i j → ∀ (v w : V) (hv_i : v ∈ C i) (hw_i : w ∈ C i)
    (hv_j : v ∈ C j) (hw_j : w ∈ C j),
    W_clique i ⟨v, hv_i⟩ ⟨w, hw_i⟩ = W_clique j ⟨v, hv_j⟩ ⟨w, hw_j⟩

/-- Definitional unfolding of `IsTreeOverlapConsistent`. -/
lemma isTreeOverlapConsistent_def (T : SimpleGraph I) (C : I → Finset V)
    (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) :
    IsTreeOverlapConsistent T C W_clique =
      ∀ ⦃i j : I⦄, T.Adj i j → ∀ (v w : V) (hv_i : v ∈ C i) (hw_i : w ∈ C i)
        (hv_j : v ∈ C j) (hw_j : w ∈ C j),
        W_clique i ⟨v, hv_i⟩ ⟨w, hw_i⟩ = W_clique j ⟨v, hv_j⟩ ⟨w, hw_j⟩ := rfl

/-- Logical characterization of `IsTreeOverlapConsistent`. -/
@[simp, grind =]
theorem isTreeOverlapConsistent_iff {T : SimpleGraph I} {C : I → Finset V}
    {W_clique : ∀ i : I, Matrix (C i) (C i) ℂ} :
    IsTreeOverlapConsistent T C W_clique ↔
      ∀ ⦃i j : I⦄, T.Adj i j → ∀ (v w : V) (hv_i : v ∈ C i) (hw_i : w ∈ C i)
        (hv_j : v ∈ C j) (hw_j : w ∈ C j),
        W_clique i ⟨v, hv_i⟩ ⟨w, hw_i⟩ = W_clique j ⟨v, hv_j⟩ ⟨w, hw_j⟩ := Iff.rfl

/-- All-pairs overlap consistency across every pair of cliques `C i`, `C j` containing `v` and
`w`. -/
def IsAllPairsOverlapConsistent (C : I → Finset V)
    (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) : Prop :=
  ∀ (i j : I) (v w : V) (hv_i : v ∈ C i) (hw_i : w ∈ C i)
    (hv_j : v ∈ C j) (hw_j : w ∈ C j),
    W_clique i ⟨v, hv_i⟩ ⟨w, hw_i⟩ = W_clique j ⟨v, hv_j⟩ ⟨w, hw_j⟩

/-- Definitional unfolding of `IsAllPairsOverlapConsistent`. -/
lemma isAllPairsOverlapConsistent_def (C : I → Finset V)
    (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) :
    IsAllPairsOverlapConsistent C W_clique =
      ∀ (i j : I) (v w : V) (hv_i : v ∈ C i) (hw_i : w ∈ C i)
        (hv_j : v ∈ C j) (hw_j : w ∈ C j),
        W_clique i ⟨v, hv_i⟩ ⟨w, hw_i⟩ = W_clique j ⟨v, hv_j⟩ ⟨w, hw_j⟩ := rfl

/-- Logical characterization of `IsAllPairsOverlapConsistent`. -/
@[simp, grind =]
theorem isAllPairsOverlapConsistent_iff {C : I → Finset V}
    {W_clique : ∀ i : I, Matrix (C i) (C i) ℂ} :
    IsAllPairsOverlapConsistent C W_clique ↔
      ∀ (i j : I) (v w : V) (hv_i : v ∈ C i) (hw_i : w ∈ C i)
        (hv_j : v ∈ C j) (hw_j : w ∈ C j),
        W_clique i ⟨v, hv_i⟩ ⟨w, hw_i⟩ = W_clique j ⟨v, hv_j⟩ ⟨w, hw_j⟩ := Iff.rfl

private lemma walk_overlap_eq {T : SimpleGraph I} {C : I → Finset V}
    {W_clique : ∀ i : I, Matrix (C i) (C i) ℂ}
    (htree : IsTreeOverlapConsistent T C W_clique) {v w : V} :
    ∀ {i j : I} (p : T.Walk i j),
      (∀ k ∈ p.support, v ∈ C k ∧ w ∈ C k) →
      ∀ (hv_i : v ∈ C i) (hw_i : w ∈ C i) (hv_j : v ∈ C j) (hw_j : w ∈ C j),
        W_clique i ⟨v, hv_i⟩ ⟨w, hw_i⟩ = W_clique j ⟨v, hv_j⟩ ⟨w, hw_j⟩
  | _, _, .nil, _, _, _, _, _ => rfl
  | _, _, .cons hadj q, hsupp, hv_i, hw_i, hv_j, hw_j => by
    obtain ⟨hv_u, hw_u⟩ := hsupp _ (List.mem_cons_of_mem _ q.start_mem_support)
    exact (htree hadj v w hv_i hw_i hv_u hw_u).trans
      (walk_overlap_eq htree q (fun k hk ↦ hsupp k (List.mem_cons_of_mem _ hk))
        hv_u hw_u hv_j hw_j)

/-- **Running-Intersection Overlap Equivalence**: when `(T, C)` satisfies the tree-decomposition
running intersection property for `G`, enforcing entry agreement only along edges of `T` is
equivalent to enforcing entry agreement across all pairs of cliques. -/
theorem isTreeOverlapConsistent_iff_isAllPairsOverlapConsistent {G : SimpleGraph V}
    {T : SimpleGraph I} {C : I → Finset V} (hTD : G.IsTreeDecomposition T (fun i ↦ (C i : Set V)))
    (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) :
    IsTreeOverlapConsistent T C W_clique ↔ IsAllPairsOverlapConsistent C W_clique := by
  refine ⟨fun htree i j v w hv_i hw_i hv_j hw_j ↦ ?_,
    fun hall i j _ v w hv_i hw_i hv_j hw_j ↦ hall i j v w hv_i hw_i hv_j hw_j⟩
  obtain ⟨p, hp, -⟩ := hTD.isTree.existsUnique_path i j
  refine walk_overlap_eq htree p (fun k hk ↦ ?_) hv_i hw_i hv_j hw_j
  have hsub := hTD.inter_subset_of_mem_path hp hk
  exact ⟨hsub ⟨hv_i, hv_j⟩, hsub ⟨hw_i, hw_j⟩⟩

/-- The finset $\chi(v, w) = \{i \in I \mid v \in C_i \wedge w \in C_i\}$ of clique indices whose
clique contains both `v` and `w`. -/
def cliquesContaining [Fintype I] [DecidableEq V] (C : I → Finset V) (v w : V) : Finset I :=
  Finset.univ.filter fun i ↦ v ∈ C i ∧ w ∈ C i

/-- Membership characterization for `cliquesContaining`. -/
@[simp, grind =]
theorem mem_cliquesContaining_iff [Fintype I] [DecidableEq V] {C : I → Finset V} {v w : V}
    {i : I} :
    i ∈ cliquesContaining C v w ↔ v ∈ C i ∧ w ∈ C i :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i))

/-- Global matrix assembled by averaging overlapping clique entries over `cliquesContaining C v w`:
$W_{vw} = \frac{1}{|\chi(v, w)|} \sum_{i \in \chi(v, w)} W_{C_i, vw}$ (and `0` outside clique
pairs). -/
noncomputable def cliqueAveragedMatrix [Fintype I] [DecidableEq V] (C : I → Finset V)
    (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) : Matrix V V ℂ :=
  Matrix.of fun v w ↦
    ((cliquesContaining C v w).card : ℂ)⁻¹ *
      ∑ i ∈ (cliquesContaining C v w).attach,
        W_clique i.1 ⟨v, (mem_cliquesContaining_iff.mp i.2).1⟩
          ⟨w, (mem_cliquesContaining_iff.mp i.2).2⟩

/-- Definitional entry formula for `cliqueAveragedMatrix`. -/
@[simp, grind =]
theorem cliqueAveragedMatrix_apply [Fintype I] [DecidableEq V] (C : I → Finset V)
    (W_clique : ∀ i : I, Matrix (C i) (C i) ℂ) (v w : V) :
    cliqueAveragedMatrix C W_clique v w =
      ((cliquesContaining C v w).card : ℂ)⁻¹ *
        ∑ i ∈ (cliquesContaining C v w).attach,
          W_clique i.1 ⟨v, (mem_cliquesContaining_iff.mp i.2).1⟩
            ⟨w, (mem_cliquesContaining_iff.mp i.2).2⟩ := rfl

/-- **Exactness of clique averaging under all-pairs overlap consistency**: for every clique `C i₀`
containing `v` and `w`, the averaged entry `cliqueAveragedMatrix C W_clique v w` equals
`W_clique i₀ ⟨v, hv⟩ ⟨w, hw⟩`. -/
theorem cliqueAveragedMatrix_apply_eq [Fintype I] [DecidableEq V] {C : I → Finset V}
    {W_clique : ∀ i : I, Matrix (C i) (C i) ℂ} (hcons : IsAllPairsOverlapConsistent C W_clique)
    (i₀ : I) {v w : V} (hv : v ∈ C i₀) (hw : w ∈ C i₀) :
    cliqueAveragedMatrix C W_clique v w = W_clique i₀ ⟨v, hv⟩ ⟨w, hw⟩ := by
  rw [cliqueAveragedMatrix_apply]
  have hi₀ : i₀ ∈ cliquesContaining C v w := mem_cliquesContaining_iff.mpr ⟨hv, hw⟩
  have hne : ((cliquesContaining C v w).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i₀, hi₀⟩).ne'
  have hsum :
      (∑ i ∈ (cliquesContaining C v w).attach,
        W_clique i.1 ⟨v, (mem_cliquesContaining_iff.mp i.2).1⟩
          ⟨w, (mem_cliquesContaining_iff.mp i.2).2⟩) =
        ((cliquesContaining C v w).card : ℂ) * W_clique i₀ ⟨v, hv⟩ ⟨w, hw⟩ := by
    rw [Finset.sum_congr rfl fun i _ ↦ hcons i.1 i₀ v w _ _ hv hw, Finset.sum_const,
      Finset.card_attach, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **Exactness of clique averaging under tree-edge overlap consistency and RIP**. -/
theorem cliqueAveragedMatrix_apply_eq_of_tree [Fintype I] [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph I} {C : I → Finset V} (hTD : G.IsTreeDecomposition T (fun i ↦ (C i : Set V)))
    {W_clique : ∀ i : I, Matrix (C i) (C i) ℂ} (htree : IsTreeOverlapConsistent T C W_clique)
    (i₀ : I) {v w : V} (hv : v ∈ C i₀) (hw : w ∈ C i₀) :
    cliqueAveragedMatrix C W_clique v w = W_clique i₀ ⟨v, hv⟩ ⟨w, hw⟩ :=
  cliqueAveragedMatrix_apply_eq
    ((isTreeOverlapConsistent_iff_isAllPairsOverlapConsistent hTD W_clique).mp htree) i₀ hv hw

/-- Number $\gamma(A) = |A|(|A| + 1) / 2$ of upper-triangular complex entries in a Hermitian matrix
on clique `A`. -/
def cliqueVarCount (A : Finset V) : ℕ :=
  A.card * (A.card + 1) / 2

/-- Unfolding identity for `cliqueVarCount`. -/
@[simp, grind =]
theorem cliqueVarCount_apply (A : Finset V) :
    cliqueVarCount A = A.card * (A.card + 1) / 2 := rfl

private lemma two_mul_cliqueVarCount_int (A : Finset V) :
    2 * (cliqueVarCount A : ℤ) = (A.card : ℤ) * ((A.card : ℤ) + 1) := by
  have heven : 2 ∣ A.card * (A.card + 1) := by
    rcases Nat.even_or_odd A.card with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; exact ⟨k * (2 * k + 1), by ring⟩
    · rw [hk]; exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact_mod_cast Nat.mul_div_cancel' heven

/-- Molzahn et al. (2013) clique-merging objective
$\Delta_{ij} = \gamma(C_1 \cup C_2) - (\gamma(C_1) + \gamma(C_2) + \gamma(C_1 \cap C_2))$
measuring the net change in variable plus linking-constraint count upon merging adjacent cliques
`C₁` and `C₂`. -/
def cliqueMergeDelta [DecidableEq V] (C₁ C₂ : Finset V) : ℤ :=
  (cliqueVarCount (C₁ ∪ C₂) : ℤ) -
    ((cliqueVarCount C₁ : ℤ) + (cliqueVarCount C₂ : ℤ) + (cliqueVarCount (C₁ ∩ C₂) : ℤ))

/-- Definitional unfolding of `cliqueMergeDelta`. -/
lemma cliqueMergeDelta_def [DecidableEq V] (C₁ C₂ : Finset V) :
    cliqueMergeDelta C₁ C₂ =
      (cliqueVarCount (C₁ ∪ C₂) : ℤ) -
        ((cliqueVarCount C₁ : ℤ) + (cliqueVarCount C₂ : ℤ) + (cliqueVarCount (C₁ ∩ C₂) : ℤ)) := rfl

/-- Exact algebraic factorization of the clique-merging objective:
$\Delta(C_1, C_2) = |C_1 \setminus C_2| \cdot |C_2 \setminus C_1|
  - |C_1 \cap C_2|(|C_1 \cap C_2| + 1)$. -/
theorem cliqueMergeDelta_eq [DecidableEq V] (C₁ C₂ : Finset V) :
    cliqueMergeDelta C₁ C₂ =
      ((C₁ \ C₂).card : ℤ) * ((C₂ \ C₁).card : ℤ) -
        ((C₁ ∩ C₂).card : ℤ) * (((C₁ ∩ C₂).card : ℤ) + 1) := by
  have h1 : C₁.card = (C₁ \ C₂).card + (C₁ ∩ C₂).card := by rw [Finset.card_sdiff_add_card_inter]
  have h2 : C₂.card = (C₂ \ C₁).card + (C₁ ∩ C₂).card := by
    rw [Finset.inter_comm, Finset.card_sdiff_add_card_inter]
  have hu : (C₁ ∪ C₂).card = (C₁ \ C₂).card + (C₂ \ C₁).card + (C₁ ∩ C₂).card := by
    have := Finset.card_union_add_card_inter C₁ C₂; omega
  suffices h2mul :
      2 * cliqueMergeDelta C₁ C₂ =
        2 * (((C₁ \ C₂).card : ℤ) * ((C₂ \ C₁).card : ℤ) -
          ((C₁ ∩ C₂).card : ℤ) * (((C₁ ∩ C₂).card : ℤ) + 1)) by omega
  rw [cliqueMergeDelta_def]
  have eU := two_mul_cliqueVarCount_int (C₁ ∪ C₂)
  have e1 := two_mul_cliqueVarCount_int C₁
  have e2 := two_mul_cliqueVarCount_int C₂
  have eI := two_mul_cliqueVarCount_int (C₁ ∩ C₂)
  have h1z : (C₁.card : ℤ) = ((C₁ \ C₂).card : ℤ) + ((C₁ ∩ C₂).card : ℤ) := by exact_mod_cast h1
  have h2z : (C₂.card : ℤ) = ((C₂ \ C₁).card : ℤ) + ((C₁ ∩ C₂).card : ℤ) := by exact_mod_cast h2
  have huz : ((C₁ ∪ C₂).card : ℤ) =
      ((C₁ \ C₂).card : ℤ) + ((C₂ \ C₁).card : ℤ) + ((C₁ ∩ C₂).card : ℤ) := by exact_mod_cast hu
  linarith [
    show ((C₁ ∪ C₂).card : ℤ) * (((C₁ ∪ C₂).card : ℤ) + 1) -
        ((C₁.card : ℤ) * ((C₁.card : ℤ) + 1) + (C₂.card : ℤ) * ((C₂.card : ℤ) + 1) +
          ((C₁ ∩ C₂).card : ℤ) * (((C₁ ∩ C₂).card : ℤ) + 1)) =
        2 * (((C₁ \ C₂).card : ℤ) * ((C₂ \ C₁).card : ℤ) -
          ((C₁ ∩ C₂).card : ℤ) * (((C₁ ∩ C₂).card : ℤ) + 1)) by
      rw [huz, h1z, h2z]; ring]

/-- Upper-left `(n - 1)`-clique block $\{0, \dots, n - 2\}$ in the overlapping-block decomposition
diagram. -/
def shiftedBlockLeft (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < n - 1

/-- Lower-right `(n - 1)`-clique block $\{1, \dots, n - 1\}$ in the overlapping-block decomposition
diagram. -/
def shiftedBlockRight (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ 0 < i.val

/-- Closed-form clique-merging delta for two `(n - 1)`-blocks on `Fin n` (`3 ≤ n`) overlapping in
`n - 2` vertices: $\Delta = 1 - (n - 2)(n - 1)$. -/
theorem cliqueMergeDelta_shiftedBlocks {n : ℕ} (hn : 3 ≤ n) :
    cliqueMergeDelta (shiftedBlockLeft n) (shiftedBlockRight n) =
      1 - ((n : ℤ) - 2) * ((n : ℤ) - 1) := by
  rw [cliqueMergeDelta_eq]
  have hs1 : shiftedBlockLeft n \ shiftedBlockRight n = {⟨0, by omega⟩} := by
    ext i; simp only [shiftedBlockLeft, shiftedBlockRight, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
  have hs2 : shiftedBlockRight n \ shiftedBlockLeft n = {⟨n - 1, by omega⟩} := by
    ext i; have := i.isLt
    simp only [shiftedBlockLeft, shiftedBlockRight, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
  have hI : (shiftedBlockLeft n ∩ shiftedBlockRight n).card = n - 2 := by
    let emb : Fin (n - 2) ↪ Fin n :=
      ⟨fun k ↦ ⟨k.val + 1, by omega⟩, fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
    have heq : shiftedBlockLeft n ∩ shiftedBlockRight n = Finset.univ.map emb := by
      ext i; have := i.isLt
      simp only [shiftedBlockLeft, shiftedBlockRight, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩, ?_⟩
      · change i.val - 1 + 1 = i.val; omega
      · rintro ⟨k, rfl⟩
        have := k.isLt
        change k.val + 1 < n - 1 ∧ 0 < k.val + 1
        omega
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hs1, hs2, hI, Finset.card_singleton, Finset.card_singleton,
    show ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 by omega]
  ring

/-- Strict negativity $\Delta < 0$ for the overlapping `(n - 1)`-blocks whenever `3 ≤ n`, confirming
that merging strictly reduces total SDP variables plus linking constraints. -/
theorem cliqueMergeDelta_shiftedBlocks_neg {n : ℕ} (hn : 3 ≤ n) :
    cliqueMergeDelta (shiftedBlockLeft n) (shiftedBlockRight n) < 0 := by
  rw [cliqueMergeDelta_shiftedBlocks hn]
  nlinarith [show (1 : ℤ) ≤ (n : ℤ) - 2 by omega, show (2 : ℤ) ≤ (n : ℤ) - 1 by omega]

/-- In the `7 × 7` overlapping-block diagram (`n = 7`), merging the two `6 × 6` blocks that share
`5` vertices changes problem size by `-29`. -/
theorem cliqueMergeDelta_shiftedBlocks_seven :
    cliqueMergeDelta (shiftedBlockLeft 7) (shiftedBlockRight 7) = -29 := by
  rw [cliqueMergeDelta_shiftedBlocks (by decide : 3 ≤ 7)]; norm_num

end CliqueOverlapAndMerging

/-! ### Part 3: 3×3 Block PSD Amalgamation via Moore–Penrose Pseudoinverse -/

section BlockAmalgamation

/-- `3 × 3` Schur-complement block amalgamation on `S ⊕ (U ⊕ T)` with off-diagonal corner
`M_ST = W_SU * W_UU.pinv * M_UT` and lower-left corner `M_STᴴ`. -/
noncomputable def blockAmalgamation {S U T : Type*} [Fintype U]
    (W_SS : Matrix S S ℂ) (W_SU : Matrix S U ℂ) (W_UU : Matrix U U ℂ)
    (M_UT : Matrix U T ℂ) (M_TT : Matrix T T ℂ) :
    Matrix (S ⊕ (U ⊕ T)) (S ⊕ (U ⊕ T)) ℂ :=
  let M_ST : Matrix S T ℂ := W_SU * W_UU.pinv * M_UT
  Matrix.fromBlocks W_SS (Matrix.fromCols W_SU M_ST) (Matrix.fromCols W_SU M_ST)ᴴ
    (Matrix.fromBlocks W_UU M_UT M_UTᴴ M_TT)

private lemma mul_pinv_mul_of_posSemidef_fromBlocks {S U : Type*} [Fintype U]
    {W_SS : Matrix S S ℂ} {W_SU : Matrix S U ℂ} {W_UU : Matrix U U ℂ}
    (hA : (Matrix.fromBlocks W_SS W_SU W_SUᴴ W_UU).PosSemidef) :
    W_SU * W_UU.pinv * W_UU = W_SU := by
  classical
  ext s u
  let x : U → ℂ := Pi.single u 1
  have hker_sub : W_UU *ᵥ ((W_UU.pinv * W_UU) *ᵥ x - x) = 0 := by
    rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, W_UU.mul_pinv_mul_self, sub_self]
  have h12 := hA.toBlocks₁₂_mulVec_eq_zero (x := (W_UU.pinv * W_UU) *ᵥ x - x)
    (by simpa using hker_sub)
  have hs := congrFun h12 s
  rw [toBlocks_fromBlocks₁₂, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc] at hs
  simp only [x, mulVec_single_one, Pi.sub_apply, Pi.zero_apply, col_apply] at hs
  exact sub_eq_zero.mp hs

private lemma posSemidef_schurComplement_pinv {S U : Type*} [Finite S] [Fintype U]
    {W_SS : Matrix S S ℂ} {W_SU : Matrix S U ℂ} {W_UU : Matrix U U ℂ}
    (hA : (Matrix.fromBlocks W_SS W_SU W_SUᴴ W_UU).PosSemidef) :
    (W_SS - W_SU * W_UU.pinv * W_SUᴴ).PosSemidef := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  have hU_herm : W_UU.IsHermitian := hA.toBlocks₂₂.isHermitian
  have hP_herm : W_UU.pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, hU_herm.eq]
  have hWPU : W_SU * W_UU.pinv * W_UU = W_SU := mul_pinv_mul_of_posSemidef_fromBlocks hA
  let K : Matrix S (S ⊕ U) ℂ := Matrix.fromCols 1 (-(W_SU * W_UU.pinv))
  have hK : K * Matrix.fromBlocks W_SS W_SU W_SUᴴ W_UU * Kᴴ = W_SS - W_SU * W_UU.pinv * W_SUᴴ := by
    have hKh : Kᴴ = Matrix.fromRows 1 (-(W_UU.pinv * W_SUᴴ)) := by
      dsimp only [K]
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_one,
        conjTranspose_neg, conjTranspose_mul, hP_herm.eq]
    rw [hKh, show K = Matrix.fromCols 1 (-(W_SU * W_UU.pinv)) from rfl,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, hWPU,
      add_neg_cancel, Matrix.zero_mul, neg_zero, add_zero]
    rw [Matrix.mul_assoc W_SU W_UU.pinv W_SUᴴ, sub_eq_add_neg]
  exact hK ▸ hA.mul_mul_conjTranspose_same K

/-- **3×3 Block Positive-Semidefinite Amalgamation Lemma**: if `[W_SS, W_SU; W_SUᴴ, W_UU]` and
`[W_UU, M_UT; M_UTᴴ, M_TT]` are positive semidefinite, then setting
`M_ST = W_SU * W_UU.pinv * M_UT` yields a positive-semidefinite `3 × 3` block matrix on
`S ⊕ (U ⊕ T)`. -/
theorem posSemidef_blockAmalgamation {S U T : Type*} [Finite S] [Fintype U] [Finite T]
    {W_SS : Matrix S S ℂ} {W_SU : Matrix S U ℂ} {W_UU : Matrix U U ℂ}
    {M_UT : Matrix U T ℂ} {M_TT : Matrix T T ℂ}
    (hSU : (Matrix.fromBlocks W_SS W_SU W_SUᴴ W_UU).PosSemidef)
    (hUT : (Matrix.fromBlocks W_UU M_UT M_UTᴴ M_TT).PosSemidef) :
    (blockAmalgamation W_SS W_SU W_UU M_UT M_TT).PosSemidef := by
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype T := Fintype.ofFinite T
  have hU_psd : W_UU.PosSemidef := hSU.toBlocks₂₂
  have hU_herm : W_UU.IsHermitian := hU_psd.isHermitian
  have hP_herm : W_UU.pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, hU_herm.eq]
  have hSA := posSemidef_schurComplement_pinv hSU
  have hBT : (Matrix.fromBlocks M_TT M_UTᴴ (M_UTᴴ)ᴴ W_UU).PosSemidef := by
    have heq : (Matrix.fromBlocks W_UU M_UT M_UTᴴ M_TT).submatrix
        (Equiv.sumComm T U) (Equiv.sumComm T U) =
        Matrix.fromBlocks M_TT M_UTᴴ (M_UTᴴ)ᴴ W_UU := by
      rw [conjTranspose_conjTranspose]
      ext i j; cases i <;> cases j <;> rfl
    exact heq ▸ hUT.submatrix (Equiv.sumComm T U)
  have hSB : (M_TT - M_UTᴴ * W_UU.pinv * M_UT).PosSemidef := by
    have hSB' := posSemidef_schurComplement_pinv hBT
    rwa [conjTranspose_conjTranspose] at hSB'
  have hWPU : W_SU * W_UU.pinv * W_UU = W_SU := mul_pinv_mul_of_posSemidef_fromBlocks hSU
  have hUPW : W_UU * W_UU.pinv * W_SUᴴ = W_SUᴴ := by
    have h := congrArg conjTranspose hWPU
    simpa only [conjTranspose_mul, hU_herm.eq, hP_herm.eq, ← Matrix.mul_assoc] using h
  have hMPU_h : M_UTᴴ * W_UU.pinv * W_UU = M_UTᴴ := mul_pinv_mul_of_posSemidef_fromBlocks hBT
  have hUPM : W_UU * W_UU.pinv * M_UT = M_UT := by
    have h := congrArg conjTranspose hMPU_h
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hU_herm.eq, hP_herm.eq,
      ← Matrix.mul_assoc] using h
  have hS_herm : W_SS.IsHermitian := hSU.toBlocks₁₁.isHermitian
  have hT_herm : M_TT.IsHermitian := hUT.toBlocks₂₂.isHermitian
  have hBherm : (blockAmalgamation W_SS W_SU W_UU M_UT M_TT).IsHermitian := by
    refine IsHermitian.ext fun i j ↦ ?_
    rcases i with s | (u | t) <;> rcases j with s' | (u' | t')
    · exact hS_herm.apply s s'
    · simp [blockAmalgamation, fromBlocks, fromCols]
    · simp [blockAmalgamation, fromBlocks, fromCols]
    · simp [blockAmalgamation, fromBlocks, fromCols]
    · exact hU_herm.apply u u'
    · simp [blockAmalgamation, fromBlocks, fromCols]
    · simp [blockAmalgamation, fromBlocks, fromCols]
    · simp [blockAmalgamation, fromBlocks, fromCols]
    · exact hT_herm.apply t t'
  refine PosSemidef.of_dotProduct_mulVec_nonneg hBherm fun x ↦ ?_
  let xS : S → ℂ := fun s ↦ x (.inl s)
  let xU : U → ℂ := fun u ↦ x (.inr (.inl u))
  let xT : T → ℂ := fun t ↦ x (.inr (.inr t))
  let yU : U → ℂ := xU + W_UU.pinv *ᵥ (W_SUᴴ *ᵥ xS + M_UT *ᵥ xT)
  have hq :
      star x ⬝ᵥ (blockAmalgamation W_SS W_SU W_UU M_UT M_TT *ᵥ x) =
        star xS ⬝ᵥ ((W_SS - W_SU * W_UU.pinv * W_SUᴴ) *ᵥ xS) +
          star yU ⬝ᵥ (W_UU *ᵥ yU) +
          star xT ⬝ᵥ ((M_TT - M_UTᴴ * W_UU.pinv * M_UT) *ᵥ xT) := by
    have hmul :
        blockAmalgamation W_SS W_SU W_UU M_UT M_TT *ᵥ x =
          Sum.elim (W_SS *ᵥ xS + W_SU *ᵥ xU + (W_SU * W_UU.pinv * M_UT) *ᵥ xT)
            (Sum.elim (W_SUᴴ *ᵥ xS + W_UU *ᵥ xU + M_UT *ᵥ xT)
              ((W_SU * W_UU.pinv * M_UT)ᴴ *ᵥ xS + M_UTᴴ *ᵥ xU + M_TT *ᵥ xT)) := by
      ext k
      rcases k with s | (u | t)
      · simp [blockAmalgamation, mulVec, dotProduct, Fintype.sum_sum_type, xS, xU, xT, add_assoc]
      · simp [blockAmalgamation, mulVec, dotProduct, Fintype.sum_sum_type, xS, xU, xT, add_assoc]
      · dsimp only [blockAmalgamation]
        rw [fromBlocks_mulVec]
        simp only [Sum.elim_inr, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mulVec,
          fromBlocks_mulVec]
        simp [mulVec, dotProduct, xS, xU, xT, add_assoc]
    have hdot :
        star x ⬝ᵥ (blockAmalgamation W_SS W_SU W_UU M_UT M_TT *ᵥ x) =
          star xS ⬝ᵥ (W_SS *ᵥ xS + W_SU *ᵥ xU + (W_SU * W_UU.pinv * M_UT) *ᵥ xT) +
            star xU ⬝ᵥ (W_SUᴴ *ᵥ xS + W_UU *ᵥ xU + M_UT *ᵥ xT) +
            star xT ⬝ᵥ ((W_SU * W_UU.pinv * M_UT)ᴴ *ᵥ xS + M_UTᴴ *ᵥ xU + M_TT *ᵥ xT) := by
      rw [hmul]
      simp [dotProduct, Fintype.sum_sum_type, xS, xU, xT, add_assoc]
    have hyU_mul :
        W_UU *ᵥ yU = W_UU *ᵥ xU + W_SUᴴ *ᵥ xS + M_UT *ᵥ xT := by
      dsimp only [yU]
      rw [mulVec_add, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        mulVec_mulVec, hUPW, hUPM, ← add_assoc]
    have hyU_star :
        star yU = star xU + (star xS ᵥ* (W_SU * W_UU.pinv) + star xT ᵥ* (M_UTᴴ * W_UU.pinv)) := by
      dsimp only [yU]
      rw [star_add, star_mulVec, star_add, star_mulVec, star_mulVec, hP_herm.eq,
        conjTranspose_conjTranspose, add_vecMul, vecMul_vecMul, vecMul_vecMul]
    have h1 :
        (star xS ᵥ* (W_SU * W_UU.pinv) + star xT ᵥ* (M_UTᴴ * W_UU.pinv)) ⬝ᵥ (W_UU *ᵥ xU) =
          star xS ⬝ᵥ (W_SU *ᵥ xU) + star xT ⬝ᵥ (M_UTᴴ *ᵥ xU) := by
      rw [add_dotProduct, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul, vecMul_vecMul,
        hWPU, hMPU_h, ← dotProduct_mulVec, ← dotProduct_mulVec]
    have h2 :
        (star xS ᵥ* (W_SU * W_UU.pinv) + star xT ᵥ* (M_UTᴴ * W_UU.pinv)) ⬝ᵥ (W_SUᴴ *ᵥ xS) =
          star xS ⬝ᵥ ((W_SU * W_UU.pinv * W_SUᴴ) *ᵥ xS) +
            star xT ⬝ᵥ ((W_SU * W_UU.pinv * M_UT)ᴴ *ᵥ xS) := by
      have hconj : M_UTᴴ * W_UU.pinv * W_SUᴴ = (W_SU * W_UU.pinv * M_UT)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, hP_herm.eq, Matrix.mul_assoc]
      rw [add_dotProduct, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul, vecMul_vecMul,
        hconj, ← dotProduct_mulVec, ← dotProduct_mulVec]
    have h3 :
        (star xS ᵥ* (W_SU * W_UU.pinv) + star xT ᵥ* (M_UTᴴ * W_UU.pinv)) ⬝ᵥ (M_UT *ᵥ xT) =
          star xS ⬝ᵥ ((W_SU * W_UU.pinv * M_UT) *ᵥ xT) +
            star xT ⬝ᵥ ((M_UTᴴ * W_UU.pinv * M_UT) *ᵥ xT) := by
      rw [add_dotProduct, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul, vecMul_vecMul,
        ← dotProduct_mulVec, ← dotProduct_mulVec]
    have hstar_yU :
        star yU ⬝ᵥ (W_UU *ᵥ yU) =
          star xU ⬝ᵥ (W_SUᴴ *ᵥ xS + W_UU *ᵥ xU + M_UT *ᵥ xT) +
            star xS ⬝ᵥ (W_SU *ᵥ xU) + star xT ⬝ᵥ (M_UTᴴ *ᵥ xU) +
            star xS ⬝ᵥ ((W_SU * W_UU.pinv * W_SUᴴ) *ᵥ xS) +
            star xT ⬝ᵥ ((W_SU * W_UU.pinv * M_UT)ᴴ *ᵥ xS) +
            star xS ⬝ᵥ ((W_SU * W_UU.pinv * M_UT) *ᵥ xT) +
            star xT ⬝ᵥ ((M_UTᴴ * W_UU.pinv * M_UT) *ᵥ xT) := by
      rw [hyU_star, hyU_mul, add_dotProduct]
      simp only [dotProduct_add, h1, h2, h3]
      ring
    rw [hdot, hstar_yU]
    simp only [sub_mulVec, dotProduct_add, dotProduct_sub]
    ring
  rw [hq]
  exact add_nonneg
    (add_nonneg (hSA.dotProduct_mulVec_nonneg _) (hU_psd.dotProduct_mulVec_nonneg _))
    (hSB.dotProduct_mulVec_nonneg _)

end BlockAmalgamation

/-! ### Part 4: Reverse-PEO Completion Algorithm and Theorem 1 (Chordal PSD Completion) -/

section ReversePEOAndTheorem1

variable {V : Type*}

/-- Single reverse-PEO completion step processing vertex `s = σ k` against already-processed
vertices `P = {σ j | k < j}`: partitions `P` into neighbors `U_k` of `s` and non-neighbors `T_k`,
updating `(s, t)` and `(t, s)` for `t ∈ T_k` via `W_{s, U_k} * W_{U_k, U_k}.pinv * W_{T_k, U_k}ᴴ`.
-/
noncomputable def reversePEOStep [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (k : Fin n) (W : Matrix V V ℂ) :
    Matrix V V ℂ :=
  let s : V := σ k
  let U_k : Finset V := Finset.univ.filter fun u ↦ k < σ.symm u ∧ G.Adj s u
  let T_k : Finset V := Finset.univ.filter fun t ↦ k < σ.symm t ∧ ¬ G.Adj s t
  let W_SU : Matrix Unit U_k ℂ := Matrix.of fun _ u ↦ W s u.1
  let W_UU : Matrix U_k U_k ℂ := W.submatrix Subtype.val Subtype.val
  let W_TU : Matrix T_k U_k ℂ := W.submatrix Subtype.val Subtype.val
  let M_ST : Matrix Unit T_k ℂ := W_SU * W_UU.pinv * W_TUᴴ
  let M_TS : Matrix T_k Unit ℂ := W_TU * W_UU.pinv * W_SUᴴ
  Matrix.of fun v w ↦
    if v = s then
      if hw : w ∈ T_k then M_ST () ⟨w, hw⟩ else W v w
    else if w = s then
      if hv : v ∈ T_k then M_TS ⟨v, hv⟩ () else W v w
    else W v w

/-- **Reverse-PEO Positive-Semidefinite Completion** (Algorithm 2): processes vertices in reverse
perfect elimination order `i = n - 1` down to `0`, imputing missing entries between `σ i` and
processed non-neighbors via the Moore–Penrose Schur complement update. -/
noncomputable def reversePEOCompletion [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (W : Matrix V V ℂ) : Matrix V V ℂ :=
  Fin.foldl n (fun M (r : Fin n) ↦ reversePEOStep G σ ⟨n - 1 - r.val, by omega⟩ M) W

/-- Definitional unfolding of `reversePEOCompletion` as a fold in reverse PEO order. -/
lemma reversePEOCompletion_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (W : Matrix V V ℂ) :
    reversePEOCompletion G σ W =
      Fin.foldl n (fun M (r : Fin n) ↦ reversePEOStep G σ ⟨n - 1 - r.val, by omega⟩ M) W := rfl

private noncomputable def reversePEOAux [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (W : Matrix V V ℂ) :
    (m : ℕ) → m ≤ n → Matrix V V ℂ
  | 0, _ => W
  | m + 1, hm =>
    reversePEOStep G σ ⟨n - 1 - m, by omega⟩
      (reversePEOAux G σ W m (Nat.le_of_succ_le hm))

private lemma reversePEO_foldl_eq_aux [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (W : Matrix V V ℂ) :
    ∀ (m : ℕ) (hm : m ≤ n),
      Fin.foldl m (fun M (r : Fin m) ↦ reversePEOStep G σ ⟨n - 1 - r.val, by omega⟩ M) W =
        reversePEOAux G σ W m hm
  | 0, _ => rfl
  | m + 1, hm => by
    rw [Fin.foldl_succ_last]
    have hlast : (⟨n - 1 - (Fin.last m).val, by omega⟩ : Fin n) = ⟨n - 1 - m, by omega⟩ :=
      Fin.ext (by simp)
    have hprev :
        Fin.foldl m (fun M (r : Fin m) ↦
          reversePEOStep G σ ⟨n - 1 - r.castSucc.val, by omega⟩ M) W =
          reversePEOAux G σ W m (Nat.le_of_succ_le hm) := by
      simpa only [Fin.val_castSucc] using reversePEO_foldl_eq_aux G σ W m (Nat.le_of_succ_le hm)
    rw [hlast, hprev]
    rfl

private lemma reversePEOCompletion_eq_aux [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (W : Matrix V V ℂ) :
    reversePEOCompletion G σ W = reversePEOAux G σ W n le_rfl :=
  reversePEO_foldl_eq_aux G σ W n le_rfl

private lemma reversePEOStep_eq_of_preserved [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (k : Fin n) (W : Matrix V V ℂ) {v w : V}
    (hvw : ¬ (v = σ k ∧ k < σ.symm w ∧ ¬ G.Adj (σ k) w) ∧
           ¬ (w = σ k ∧ k < σ.symm v ∧ ¬ G.Adj (σ k) v)) :
    reversePEOStep G σ k W v w = W v w := by
  dsimp only [reversePEOStep, Matrix.of_apply]
  by_cases hv : v = σ k
  · subst hv
    by_cases hw : w ∈ Finset.univ.filter fun t ↦ k < σ.symm t ∧ ¬ G.Adj (σ k) t
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact (hvw.1 ⟨rfl, hw.1, hw.2⟩).elim
    · simp [hw]
  · by_cases hw : w = σ k
    · subst hw
      by_cases hv' : v ∈ Finset.univ.filter fun t ↦ k < σ.symm t ∧ ¬ G.Adj (σ k) t
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv'
        exact (hvw.2 ⟨rfl, hv'.1, hv'.2⟩).elim
      · simp [hv, hv']
    · simp [hv, hw]

private lemma reversePEOStep_eq_on_clique [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (k : Fin n) (W : Matrix V V ℂ)
    {C : Set V} (hC : G.IsClique C) {v w : V} (hv : v ∈ C) (hw : w ∈ C) :
    reversePEOStep G σ k W v w = W v w := by
  refine reversePEOStep_eq_of_preserved G σ k W ⟨?_, ?_⟩
  · rintro ⟨rfl, hkw, hnadj⟩
    exact hnadj (hC hv hw fun h ↦ by subst h; simp at hkw)
  · rintro ⟨rfl, hkv, hnadj⟩
    exact hnadj (hC hw hv fun h ↦ by subst h; simp at hkv)

private lemma reversePEOAux_eq_on_isClique [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (W : Matrix V V ℂ)
    {C : Set V} (hC : G.IsClique C) {v w : V} (hv : v ∈ C) (hw : w ∈ C) :
    ∀ (m : ℕ) (hm : m ≤ n), W v w = reversePEOAux G σ W m hm v w
  | 0, _ => rfl
  | m + 1, hm => by
    change W v w = reversePEOStep G σ _ (reversePEOAux G σ W m _) v w
    rw [reversePEOStep_eq_on_clique G σ _ _ hC hv hw]
    exact reversePEOAux_eq_on_isClique G σ W hC hv hw m (Nat.le_of_succ_le hm)

/-- Every clique of `G` has all its entries preserved by `reversePEOCompletion`. -/
theorem reversePEOCompletion_eq_on_isClique [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (W : Matrix V V ℂ)
    {C : Set V} (hC : G.IsClique C) {v w : V} (hv : v ∈ C) (hw : w ∈ C) :
    W v w = reversePEOCompletion G σ W v w := by
  rw [reversePEOCompletion_eq_aux]
  exact reversePEOAux_eq_on_isClique G σ W hC hv hw n le_rfl

/-- Every maximal clique `C ∈ G.maximalCliquesFinset` has all its entries preserved by
`reversePEOCompletion`. -/
theorem reversePEOCompletion_eq_on_maximalClique [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (W : Matrix V V ℂ)
    {C : Finset V} (hC : C ∈ G.maximalCliquesFinset) {v w : V} (hv : v ∈ C) (hw : w ∈ C) :
    W v w = reversePEOCompletion G σ W v w :=
  reversePEOCompletion_eq_on_isClique G σ W (G.isClique_of_mem_maximalCliquesFinset hC) hv hw

/-- Diagonal entries and edges of `G` are preserved by `reversePEOCompletion`. -/
theorem reversePEOCompletion_eq_of_eq_or_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (W : Matrix V V ℂ) {v w : V}
    (h : v = w ∨ G.Adj v w) :
    W v w = reversePEOCompletion G σ W v w := by
  rcases h with rfl | hadj
  · exact reversePEOCompletion_eq_on_isClique G σ W (isClique_singleton v)
      (Set.mem_singleton v) (Set.mem_singleton v)
  · have hcl : G.IsClique ({v, w} : Set V) :=
      isClique_insert.mpr ⟨isClique_singleton w, fun _ hx _ ↦ (Set.mem_singleton_iff.mp hx) ▸ hadj⟩
    exact reversePEOCompletion_eq_on_isClique G σ W hcl (by simp) (by simp)

private lemma posSemidef_reversePEOStep [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V} (hσ : G.IsPerfectElimination σ)
    {W M : Matrix V V ℂ}
    (hW : ∀ C ∈ G.maximalCliquesFinset, (W.submatrix (Subtype.val : C → V) Subtype.val).PosSemidef)
    (hMW : ∀ {C : Set V}, G.IsClique C → ∀ v ∈ C, ∀ w ∈ C, M v w = W v w)
    (k : Fin n)
    (hM_psd : (M.submatrix (Subtype.val : {v : V // k < σ.symm v} → V) Subtype.val).PosSemidef) :
    ((reversePEOStep G σ k M).submatrix
      (Subtype.val : {v : V // k ≤ σ.symm v} → V) Subtype.val).PosSemidef := by
  let s : V := σ k
  let U_k : Finset V := Finset.univ.filter fun u ↦ k < σ.symm u ∧ G.Adj s u
  let T_k : Finset V := Finset.univ.filter fun t ↦ k < σ.symm t ∧ ¬ G.Adj s t
  have hK_cl : G.IsClique ((insert s U_k : Finset V) : Set V) := by
    rw [Finset.coe_insert, isClique_insert]
    refine ⟨fun u₁ hu₁ u₂ hu₂ hne ↦ ?_, fun u hu _ ↦ (Finset.mem_filter.mp hu).2.2⟩
    simp only [U_k, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    simpa using hσ hu₁.1 hu₂.1 (σ.symm.injective.ne hne)
      (by simpa using hu₁.2) (by simpa using hu₂.2)
  obtain ⟨C₀, hC₀_mem, hKC₀⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hK_cl
  have hC₀_cl : G.IsClique (C₀ : Set V) := G.isClique_of_mem_maximalCliquesFinset hC₀_mem
  let fSU : Unit ⊕ U_k → C₀ := fun
    | .inl () => ⟨s, hKC₀ (Finset.mem_insert_self s U_k)⟩
    | .inr u => ⟨u.1, hKC₀ (Finset.mem_insert_of_mem u.2)⟩
  let M_SS : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ M s s
  let M_SU : Matrix Unit U_k ℂ := Matrix.of fun _ u ↦ M s u.1
  let M_UU : Matrix U_k U_k ℂ := M.submatrix Subtype.val Subtype.val
  have hC₀_herm := (hW C₀ hC₀_mem).isHermitian
  have hSU_psd : (Matrix.fromBlocks M_SS M_SU M_SUᴴ M_UU).PosSemidef := by
    have hsub : (W.submatrix (Subtype.val : C₀ → V) Subtype.val).submatrix fSU fSU =
        Matrix.fromBlocks M_SS M_SU M_SUᴴ M_UU := by
      ext i j; cases i with
      | inl _ => cases j with
        | inl _ => exact (hMW hC₀_cl s (fSU (.inl ())).2 s (fSU (.inl ())).2).symm
        | inr u => exact (hMW hC₀_cl s (fSU (.inl ())).2 u.1 (fSU (.inr u)).2).symm
      | inr u => cases j with
        | inl _ =>
          have h1 : W u.1 s = star (W s u.1) :=
            (hC₀_herm.apply (fSU (.inr u)) (fSU (.inl ()))) ▸ rfl
          exact h1.trans (congrArg star (hMW hC₀_cl s (fSU (.inl ())).2 u.1 (fSU (.inr u)).2).symm)
        | inr u' => exact (hMW hC₀_cl u.1 (fSU (.inr u)).2 u'.1 (fSU (.inr u')).2).symm
    exact hsub ▸ (hW C₀ hC₀_mem).submatrix fSU
  let fUT : U_k ⊕ T_k → {v : V // k < σ.symm v} := fun
    | .inl u => ⟨u.1, (Finset.mem_filter.mp u.2).2.1⟩
    | .inr t => ⟨t.1, (Finset.mem_filter.mp t.2).2.1⟩
  let M_UT : Matrix U_k T_k ℂ := M.submatrix Subtype.val Subtype.val
  let M_TU : Matrix T_k U_k ℂ := M.submatrix Subtype.val Subtype.val
  let M_TT : Matrix T_k T_k ℂ := M.submatrix Subtype.val Subtype.val
  have hM_herm := hM_psd.isHermitian
  have hTU_eq : M_TU = M_UTᴴ := by
    ext t u
    exact (hM_herm.apply (fUT (.inr t)) (fUT (.inl u))).symm
  have hUT_psd : (Matrix.fromBlocks M_UU M_UT M_UTᴴ M_TT).PosSemidef := by
    have hsub :
        (M.submatrix (Subtype.val : {v : V // k < σ.symm v} → V) Subtype.val).submatrix fUT fUT =
          Matrix.fromBlocks M_UU M_UT M_UTᴴ M_TT := by
      ext i j; cases i <;> cases j <;> simp [M_UU, M_UT, ← hTU_eq, M_TU, M_TT, fUT]
    exact hsub ▸ hM_psd.submatrix fUT
  have h3_psd := posSemidef_blockAmalgamation hSU_psd hUT_psd
  let g : {v : V // k ≤ σ.symm v} → Unit ⊕ (U_k ⊕ T_k) := fun x ↦
    if hks : x.1 = s then .inl ()
    else if hadj : G.Adj s x.1 then
      .inr (.inl ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne x.2 (fun h ↦ hks (by simpa [s] using congrArg σ h.symm)), hadj⟩⟩)
    else
      .inr (.inr ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_le_of_ne x.2 (fun h ↦ hks (by simpa [s] using congrArg σ h.symm)), hadj⟩⟩)
  have hU_herm : M_UU.IsHermitian := hSU_psd.toBlocks₂₂.isHermitian
  have hP_herm : M_UU.pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose, hU_herm.eq]
  have hstep_eq :
      (reversePEOStep G σ k M).submatrix
        (Subtype.val : {v : V // k ≤ σ.symm v} → V) Subtype.val =
      (blockAmalgamation M_SS M_SU M_UU M_UT M_TT).submatrix g g := by
    ext x y
    simp only [submatrix_apply]
    by_cases hx : x.1 = s <;> by_cases hy : y.1 = s
    · have hpres : reversePEOStep G σ k M x.1 y.1 = M s s := by
        rw [hx, hy]
        exact reversePEOStep_eq_on_clique G σ k M (isClique_singleton s)
          (Set.mem_singleton s) (Set.mem_singleton s)
      rw [hpres]
      dsimp only [g, blockAmalgamation]
      rw [dite_eq_left hx, dite_eq_left hy]; rfl
    · have hky : k < σ.symm y.1 :=
        lt_of_le_of_ne y.2 (fun h ↦ hy (by simpa [s] using congrArg σ h.symm))
      by_cases hadjy : G.Adj s y.1
      · have hcl_sy : G.IsClique ({s, y.1} : Set V) :=
          isClique_insert.mpr ⟨isClique_singleton y.1,
            fun _ hz _ ↦ (Set.mem_singleton_iff.mp hz) ▸ hadjy⟩
        have hpres : reversePEOStep G σ k M x.1 y.1 = M s y.1 := by
          rw [hx]
          exact reversePEOStep_eq_on_clique G σ k M hcl_sy (by simp) (by simp)
        rw [hpres]
        dsimp only [g, blockAmalgamation]
        rw [dite_eq_left hx, dite_eq_right hy, dite_eq_left hadjy]; rfl
      · have hyT : y.1 ∈ T_k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hky, hadjy⟩
        dsimp only [g, reversePEOStep, blockAmalgamation, Matrix.of_apply]
        rw [ite_eq_left hx, dite_eq_left hyT, dite_eq_left hx, dite_eq_right hy,
          dite_eq_right hadjy]
        change (M_SU * M_UU.pinv * M_TUᴴ) () ⟨y.1, hyT⟩ =
          (M_SU * M_UU.pinv * M_UT) () ⟨y.1, hyT⟩
        rw [hTU_eq, conjTranspose_conjTranspose]
    · have hkx : k < σ.symm x.1 :=
        lt_of_le_of_ne x.2 (fun h ↦ hx (by simpa [s] using congrArg σ h.symm))
      by_cases hadjx : G.Adj s x.1
      · have hcl_sx : G.IsClique ({s, x.1} : Set V) :=
          isClique_insert.mpr ⟨isClique_singleton x.1,
            fun _ hz _ ↦ (Set.mem_singleton_iff.mp hz) ▸ hadjx⟩
        have hpres : reversePEOStep G σ k M x.1 y.1 = M x.1 s := by
          rw [hy]
          exact reversePEOStep_eq_on_clique G σ k M hcl_sx (by simp) (by simp)
        have hxU : x.1 ∈ C₀ :=
          hKC₀ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx, hadjx⟩))
        rw [hpres]
        dsimp only [g, blockAmalgamation]
        rw [dite_eq_right hx, dite_eq_left hadjx, dite_eq_left hy]
        have h1 : M x.1 s = W x.1 s := hMW hC₀_cl x.1 hxU s (fSU (.inl ())).2
        have h2 : M s x.1 = W s x.1 := hMW hC₀_cl s (fSU (.inl ())).2 x.1 hxU
        have h3 : W x.1 s = star (W s x.1) := (hC₀_herm.apply ⟨x.1, hxU⟩ (fSU (.inl ()))).symm
        exact h1.trans (h3.trans (congrArg star h2.symm))
      · have hxT : x.1 ∈ T_k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkx, hadjx⟩
        dsimp only [g, reversePEOStep, blockAmalgamation, Matrix.of_apply]
        rw [ite_eq_right hx, ite_eq_left hy, dite_eq_left hxT, dite_eq_right hx,
          dite_eq_right hadjx, dite_eq_left hy]
        have hconj : (M_SU * M_UU.pinv * M_UT)ᴴ = M_TU * M_UU.pinv * M_SUᴴ := by
          rw [hTU_eq, conjTranspose_mul, conjTranspose_mul, hP_herm.eq, Matrix.mul_assoc]
        change (M_TU * M_UU.pinv * M_SUᴴ) ⟨x.1, hxT⟩ () =
          (M_SU * M_UU.pinv * M_UT)ᴴ ⟨x.1, hxT⟩ ()
        rw [hconj]
    · have hpres : reversePEOStep G σ k M x.1 y.1 = M x.1 y.1 :=
        reversePEOStep_eq_of_preserved G σ k M
          ⟨fun ⟨h, _⟩ ↦ hx h, fun ⟨h, _⟩ ↦ hy h⟩
      rw [hpres]
      dsimp only [g, blockAmalgamation]
      rw [dite_eq_right hx, dite_eq_right hy]
      by_cases hadjx : G.Adj s x.1 <;> by_cases hadjy : G.Adj s y.1
      · rw [dite_eq_left hadjx, dite_eq_left hadjy]; rfl
      · rw [dite_eq_left hadjx, dite_eq_right hadjy]; rfl
      · rw [dite_eq_right hadjx, dite_eq_left hadjy]
        change M x.1 y.1 = (M_UTᴴ) ⟨x.1, _⟩ ⟨y.1, _⟩
        rw [← hTU_eq]; rfl
      · rw [dite_eq_right hadjx, dite_eq_right hadjy]; rfl
  exact hstep_eq ▸ h3_psd.submatrix g

private lemma posSemidef_reversePEOAux_step [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V} (hσ : G.IsPerfectElimination σ)
    {W : Matrix V V ℂ}
    (hW : ∀ C ∈ G.maximalCliquesFinset,
      (W.submatrix (Subtype.val : C → V) Subtype.val).PosSemidef) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (∀ {C : Set V}, G.IsClique C → ∀ v ∈ C, ∀ w ∈ C,
        reversePEOAux G σ W m hm v w = W v w) ∧
      ((reversePEOAux G σ W m hm).submatrix
        (Subtype.val : {v : V // n - m ≤ (σ.symm v).val} → V) Subtype.val).PosSemidef
  | 0, _ => by
    have hEmpty : IsEmpty {v : V // n - 0 ≤ (σ.symm v).val} :=
      ⟨fun ⟨v, hv⟩ ↦ absurd (σ.symm v).isLt (by omega)⟩
    exact ⟨fun _ _ _ _ _ ↦ rfl, PosSemidef.of_dotProduct_mulVec_nonneg
      (IsHermitian.ext fun i ↦ hEmpty.elim i)
      (fun _ ↦ by simp [dotProduct, Finset.univ_eq_empty])⟩
  | m + 1, hm => by
    obtain ⟨hcl_m, hpsd_m⟩ :=
      posSemidef_reversePEOAux_step hσ hW m (Nat.le_of_succ_le hm)
    let k : Fin n := ⟨n - 1 - m, by omega⟩
    have hcl_succ : ∀ {C : Set V}, G.IsClique C → ∀ v ∈ C, ∀ w ∈ C,
        reversePEOStep G σ k (reversePEOAux G σ W m (Nat.le_of_succ_le hm)) v w = W v w :=
      fun hC v hv w hw ↦ (reversePEOStep_eq_on_clique G σ k _ hC hv hw).trans (hcl_m hC v hv w hw)
    let emb : {v : V // k < σ.symm v} → {v : V // n - m ≤ (σ.symm v).val} :=
      fun x ↦ ⟨x.1, by have := Fin.lt_def.mp x.2; dsimp [k] at this; omega⟩
    have hstep := posSemidef_reversePEOStep G hσ hW hcl_m k (hpsd_m.submatrix emb)
    let emb' : {v : V // n - (m + 1) ≤ (σ.symm v).val} → {v : V // k ≤ σ.symm v} :=
      fun x ↦ ⟨x.1, Fin.le_def.mpr (by have := x.2; dsimp [k]; omega)⟩
    exact ⟨hcl_succ, hstep.submatrix emb'⟩

/-- **Correctness of Algorithm 2 (`reversePEOCompletion`)**: for any finite graph `G` with perfect
elimination ordering `σ : Fin n ≃ V` and any matrix `W : Matrix V V ℂ` whose maximal-clique
principal submatrices are positive semidefinite, `reversePEOCompletion G σ W` is globally positive
semidefinite. -/
theorem posSemidef_reversePEOCompletion [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V} (hσ : G.IsPerfectElimination σ)
    {W : Matrix V V ℂ}
    (hW : ∀ C ∈ G.maximalCliquesFinset,
      (W.submatrix (Subtype.val : C → V) Subtype.val).PosSemidef) :
    (reversePEOCompletion G σ W).PosSemidef := by
  rw [reversePEOCompletion_eq_aux]
  let f : V → {v : V // n - n ≤ (σ.symm v).val} := fun v ↦ ⟨v, by omega⟩
  have hsub := (posSemidef_reversePEOAux_step hσ hW n le_rfl).2.submatrix f
  have hid : ((reversePEOAux G σ W n le_rfl).submatrix Subtype.val Subtype.val).submatrix f f =
      reversePEOAux G σ W n le_rfl := rfl
  rwa [hid] at hsub

/-- **Chordal Positive-Semidefinite Matrix Completion Theorem** (Grone et al. 1984; Fukuda et al.
2001): on a finite chordal graph `G`, a complex matrix `W : Matrix V V ℂ` has positive-semidefinite
principal submatrices on all inclusion-maximal cliques of `G` if and only if there exists a global
positive-semidefinite matrix `W_hat : Matrix V V ℂ` agreeing with `W` on every maximal clique of
`G`. -/
theorem chordal_posSemidef_completion_iff [Fintype V] {G : SimpleGraph V} (hG : G.IsChordal)
    (W : Matrix V V ℂ) :
    (∀ C ∈ G.maximalCliquesFinset,
        (W.submatrix (Subtype.val : C → V) Subtype.val).PosSemidef) ↔
      ∃ W_hat : Matrix V V ℂ, W_hat.PosSemidef ∧
        ∀ C ∈ G.maximalCliquesFinset, ∀ v ∈ C, ∀ w ∈ C, W v w = W_hat v w := by
  classical
  refine ⟨fun hW ↦ ?_, fun ⟨W_hat, hpsd, heq⟩ C hC ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := isChordal_iff_exists_isPerfectElimination.mp hG
    exact ⟨reversePEOCompletion G σ W, posSemidef_reversePEOCompletion hσ hW,
      fun C hC v hv w hw ↦ reversePEOCompletion_eq_on_maximalClique G σ W hC hv hw⟩
  · have hsub : W.submatrix (Subtype.val : C → V) Subtype.val =
        W_hat.submatrix (Subtype.val : C → V) Subtype.val :=
      Matrix.ext fun v w ↦ heq C hC v.1 v.2 w.1 w.2
    exact hsub ▸ hpsd.submatrix Subtype.val

/-! #### Non-chordal sharpness on the 4-cycle `cycleGraph 4` -/

/-- Explicit Hermitian partial matrix on `Fin 4` with unit diagonal, `+1` on edges `{0,1}`, `{1,2}`,
`{2,3}`, and `-1` on edge `{0,3}` of `cycleGraph 4`. -/
def cycleFourPartialMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 1, 0, -1], ![1, 1, 1, 0], ![0, 1, 1, 1], ![-1, 0, 1, 1]]

private lemma maximalCliquesFinset_cycleGraph_four :
    (cycleGraph 4).maximalCliquesFinset = {{0, 1}, {1, 2}, {2, 3}, {0, 3}} := by
  have hdec : ∀ C : Finset (Fin 4),
      ((cycleGraph 4).IsClique (C : Set (Fin 4)) ∧
        ∀ x : Fin 4, x ∉ C → ∃ y ∈ C, ¬ (cycleGraph 4).Adj x y) ↔
      C ∈ ({{0, 1}, {1, 2}, {2, 3}, {0, 3}} : Finset (Finset (Fin 4))) := by decide
  ext C; rw [mem_maximalCliquesFinset_iff, maximal_isClique_iff_forall_notMem_exists_not_adj]
  exact hdec C

/-- Every maximal-clique (`2 × 2` edge) submatrix of `cycleFourPartialMatrix` on `cycleGraph 4` is
positive semidefinite. -/
theorem posSemidef_maximalCliques_cycleFourPartialMatrix :
    ∀ C ∈ (cycleGraph 4).maximalCliquesFinset,
      (cycleFourPartialMatrix.submatrix (Subtype.val : C → Fin 4) Subtype.val).PosSemidef := by
  rw [maximalCliquesFinset_cycleGraph_four]
  intro C hC
  have rankOne_psd (g : Fin 4 → ℂ) (D : Finset (Fin 4))
      (heq : ∀ i ∈ D, ∀ j ∈ D, cycleFourPartialMatrix i j = star (g i) * g j) :
      (cycleFourPartialMatrix.submatrix (Subtype.val : D → Fin 4) Subtype.val).PosSemidef := by
    have hM : cycleFourPartialMatrix.submatrix (Subtype.val : D → Fin 4) Subtype.val =
        (Matrix.of fun a b : Fin 4 ↦ star (g a) * g b).submatrix Subtype.val Subtype.val :=
      Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ heq i hi j hj
    exact hM ▸ (TauCeti.posSemidef_rankOne g).submatrix Subtype.val
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact rankOne_psd ![1, 1, 1, 1] {0, 1} fun i hi j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [cycleFourPartialMatrix]
  · exact rankOne_psd ![1, 1, 1, 1] {1, 2} fun i hi j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [cycleFourPartialMatrix]
  · exact rankOne_psd ![1, 1, 1, 1] {2, 3} fun i hi j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [cycleFourPartialMatrix]
  · exact rankOne_psd ![1, 1, 1, -1] {0, 3} fun i hi j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [cycleFourPartialMatrix]

/-- **Sharpness of chordality in the positive-semidefinite completion theorem**: on the non-chordal
`4`-cycle `cycleGraph 4`, every maximal-clique submatrix of `cycleFourPartialMatrix` is positive
semidefinite, yet no positive-semidefinite matrix `W_hat : Matrix (Fin 4) (Fin 4) ℂ` agrees with
`cycleFourPartialMatrix` on all maximal cliques. -/
theorem not_exists_posSemidef_completion_cycleFourWitness :
    ¬ (cycleGraph 4).IsChordal ∧
      (∀ C ∈ (cycleGraph 4).maximalCliquesFinset,
        (cycleFourPartialMatrix.submatrix (Subtype.val : C → Fin 4) Subtype.val).PosSemidef) ∧
      ¬ ∃ W_hat : Matrix (Fin 4) (Fin 4) ℂ, W_hat.PosSemidef ∧
          ∀ C ∈ (cycleGraph 4).maximalCliquesFinset, ∀ v ∈ C, ∀ w ∈ C,
            cycleFourPartialMatrix v w = W_hat v w := by
  refine ⟨not_isChordal_cycleGraph_four, posSemidef_maximalCliques_cycleFourPartialMatrix, ?_⟩
  rintro ⟨W_hat, hpsd, heq⟩
  have hmem (C : Finset (Fin 4))
      (hC : C ∈ ({{0, 1}, {1, 2}, {2, 3}, {0, 3}} : Finset (Finset (Fin 4)))) :
      C ∈ (cycleGraph 4).maximalCliquesFinset := by rwa [maximalCliquesFinset_cycleGraph_four]
  have h00 : W_hat 0 0 = 1 := (heq {0, 1} (hmem _ (by simp)) 0 (by simp) 0 (by simp)).symm
  have h01 : W_hat 0 1 = 1 := (heq {0, 1} (hmem _ (by simp)) 0 (by simp) 1 (by simp)).symm
  have h10 : W_hat 1 0 = 1 := (heq {0, 1} (hmem _ (by simp)) 1 (by simp) 0 (by simp)).symm
  have h11 : W_hat 1 1 = 1 := (heq {0, 1} (hmem _ (by simp)) 1 (by simp) 1 (by simp)).symm
  have h12 : W_hat 1 2 = 1 := (heq {1, 2} (hmem _ (by simp)) 1 (by simp) 2 (by simp)).symm
  have h21 : W_hat 2 1 = 1 := (heq {1, 2} (hmem _ (by simp)) 2 (by simp) 1 (by simp)).symm
  have h22 : W_hat 2 2 = 1 := (heq {1, 2} (hmem _ (by simp)) 2 (by simp) 2 (by simp)).symm
  have h23 : W_hat 2 3 = 1 := (heq {2, 3} (hmem _ (by simp)) 2 (by simp) 3 (by simp)).symm
  have h32 : W_hat 3 2 = 1 := (heq {2, 3} (hmem _ (by simp)) 3 (by simp) 2 (by simp)).symm
  have h33 : W_hat 3 3 = 1 := (heq {2, 3} (hmem _ (by simp)) 3 (by simp) 3 (by simp)).symm
  have h03 : W_hat 0 3 = -1 := (heq {0, 3} (hmem _ (by simp)) 0 (by simp) 3 (by simp)).symm
  have hker01 : W_hat *ᵥ ![1, -1, 0, 0] = 0 := hpsd.dotProduct_mulVec_zero_iff.mp
    (by simp [dotProduct, mulVec, Fin.sum_univ_four, h00, h01, h10, h11])
  have hker12 : W_hat *ᵥ ![0, 1, -1, 0] = 0 := hpsd.dotProduct_mulVec_zero_iff.mp
    (by simp [dotProduct, mulVec, Fin.sum_univ_four, h11, h12, h21, h22])
  have hker23 : W_hat *ᵥ ![0, 0, 1, -1] = 0 := hpsd.dotProduct_mulVec_zero_iff.mp
    (by simp [dotProduct, mulVec, Fin.sum_univ_four, h22, h23, h32, h33])
  have hsum_vec :
      (![1, -1, 0, 0] : Fin 4 → ℂ) + ![0, 1, -1, 0] + ![0, 0, 1, -1] = ![1, 0, 0, -1] := by
    ext i; fin_cases i <;> simp
  have hker03 : W_hat *ᵥ ![1, 0, 0, -1] = 0 := by
    rw [← hsum_vec, mulVec_add, mulVec_add, hker01, hker12, hker23, add_zero, add_zero]
  have hrow0 := congrFun hker03 0
  simp [mulVec, dotProduct, Fin.sum_univ_four, h00, h03] at hrow0

end ReversePEOAndTheorem1

/-! ### Part 5: Complex Conjugate-Transpose Necessity on the Meshed Chordal Diamond Graph -/

section ComplexConjugateTransposeErratum

/-- Unit-modulus complex bus voltage vector $V = (1, 1, 1, i)^\top$ on the 4-bus meshed chordal
diamond network (`diamondGraph`), satisfying the reference-bus normalization $V_0 = 1$ and
$|V_v| = 1$ for every bus $v$. -/
def diamondComplexVoltage : Fin 4 → ℂ :=
  ![1, 1, 1, Complex.I]

/-- Reference-bus normalization and unit voltage magnitudes for `diamondComplexVoltage`. -/
theorem diamondComplexVoltage_spec :
    diamondComplexVoltage 0 = 1 ∧ ∀ v : Fin 4, ‖diamondComplexVoltage v‖ = 1 :=
  ⟨rfl, fun v ↦ by fin_cases v <;> simp [diamondComplexVoltage]⟩

/-- Initial partial matrix on `diamondGraph` populated from the two maximal cliques `{0, 1, 2}` and
`{1, 2, 3}` of the rank-one voltage product $V V^*$, with missing `{0, 3}` entries initialized to
`0` (Algorithm 2 first pass). -/
def diamondInitialPartialMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 1, 1, 0], ![1, 1, 1, -Complex.I], ![1, 1, 1, -Complex.I],
    ![0, Complex.I, Complex.I, 1]]

/-- Every maximal-clique principal submatrix of `diamondInitialPartialMatrix` on `diamondGraph`
is positive semidefinite, and `diamondGraph` is both chordal and meshed (`¬ IsAcyclic`). -/
theorem diamondInitialPartialMatrix_maximalCliques_posSemidef :
    diamondGraph.IsChordal ∧ ¬ diamondGraph.IsAcyclic ∧
      ∀ C ∈ diamondGraph.maximalCliquesFinset,
        (diamondInitialPartialMatrix.submatrix
          (Subtype.val : C → Fin 4) Subtype.val).PosSemidef := by
  refine ⟨isChordal_diamondGraph, not_isAcyclic_diamondGraph, ?_⟩
  rw [maximalCliquesFinset_diamondGraph]
  intro C hC
  have hsub_psd (D : Finset (Fin 4))
      (heq : ∀ i ∈ D, ∀ j ∈ D, diamondInitialPartialMatrix i j =
        diamondComplexVoltage i * star (diamondComplexVoltage j)) :
      (diamondInitialPartialMatrix.submatrix (Subtype.val : D → Fin 4) Subtype.val).PosSemidef := by
    have hM : diamondInitialPartialMatrix.submatrix (Subtype.val : D → Fin 4) Subtype.val =
        (vecMulVec diamondComplexVoltage (star diamondComplexVoltage)).submatrix
          Subtype.val Subtype.val :=
      Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ ↦ (heq i hi j hj).trans (by simp [vecMulVec_apply])
    exact hM ▸ (posSemidef_vecMulVec_self_star diamondComplexVoltage).submatrix Subtype.val
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl
  · exact hsub_psd {0, 1, 2} fun i hi j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        simp [diamondInitialPartialMatrix, diamondComplexVoltage]
  · exact hsub_psd {1, 2, 3} fun i hi j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        simp [diamondInitialPartialMatrix, diamondComplexVoltage]

private lemma pinv_finTwoOnes :
    (Matrix.of ![![(1 : ℂ), 1], ![1, 1]]).pinv =
      Matrix.of ![![(4⁻¹ : ℂ), 4⁻¹], ![4⁻¹, 4⁻¹]] := by
  have prod_eq :
      Matrix.of ![![(1 : ℂ), 1], ![1, 1]] * Matrix.of ![![(4⁻¹ : ℂ), 4⁻¹], ![4⁻¹, 4⁻¹]] =
        Matrix.of ![![(2⁻¹ : ℂ), 2⁻¹], ![2⁻¹, 2⁻¹]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  have prod_eq' :
      Matrix.of ![![(4⁻¹ : ℂ), 4⁻¹], ![4⁻¹, 4⁻¹]] * Matrix.of ![![(1 : ℂ), 1], ![1, 1]] =
        Matrix.of ![![(2⁻¹ : ℂ), 2⁻¹], ![2⁻¹, 2⁻¹]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  have hherm : (Matrix.of ![![(2⁻¹ : ℂ), 2⁻¹], ![2⁻¹, 2⁻¹]]).IsHermitian :=
    IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, prod_eq ▸ hherm, prod_eq' ▸ hherm⟩
  · rw [prod_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  · rw [prod_eq']; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num)

/-- Global matrix produced on `diamondInitialPartialMatrix` when the plain transpose
$W_{SU} W_{UU}^\dagger W_{TU}^\top$ and $W_{TU} W_{UU}^\dagger W_{SU}^\top$ is used at the
nontrivial step ($S = \{0\}$, $U = \{1, 2\}$, $T = \{3\}$). -/
noncomputable def diamondPlainTransposeCompletion : Matrix (Fin 4) (Fin 4) ℂ :=
  let W_SU : Matrix Unit (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let W_UU : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![1, 1]]
  let W_TU : Matrix Unit (Fin 2) ℂ := Matrix.of fun _ _ ↦ Complex.I
  let plain_ST : Matrix Unit Unit ℂ := W_SU * W_UU.pinv * W_TUᵀ
  let plain_TS : Matrix Unit Unit ℂ := W_TU * W_UU.pinv * W_SUᵀ
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 3 then plain_ST () ()
    else if i = 3 ∧ j = 0 then plain_TS () ()
    else diamondInitialPartialMatrix i j

/-- Both `(0, 3)` and `(3, 0)` entries of `diamondPlainTransposeCompletion` evaluate to $+i$,
so `(diamondPlainTransposeCompletion 3 0)^* = -i ≠ +i = diamondPlainTransposeCompletion 0 3`. -/
theorem diamondPlainTransposeCompletion_entries :
    diamondPlainTransposeCompletion 0 3 = Complex.I ∧
      diamondPlainTransposeCompletion 3 0 = Complex.I := by
  dsimp [diamondPlainTransposeCompletion]
  rw [pinv_finTwoOnes]
  constructor <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- The plain-transpose Schur update on `diamondInitialPartialMatrix` fails to be Hermitian over
`ℂ`. -/
theorem not_isHermitian_diamondPlainTransposeCompletion :
    ¬ diamondPlainTransposeCompletion.IsHermitian := by
  intro hH
  have h03 := hH.apply 3 0
  obtain ⟨e03, e30⟩ := diamondPlainTransposeCompletion_entries
  rw [e30, e03] at h03
  have him := congrArg Complex.im h03
  simp only [RCLike.star_def, Complex.conj_I, Complex.neg_im, Complex.I_im] at him
  norm_num at him

/-- The plain-transpose Schur update on `diamondInitialPartialMatrix` fails to be positive
semidefinite over `ℂ`. -/
theorem not_posSemidef_diamondPlainTransposeCompletion :
    ¬ diamondPlainTransposeCompletion.PosSemidef :=
  fun hpsd ↦ not_isHermitian_diamondPlainTransposeCompletion hpsd.isHermitian

/-- With the conjugate-transpose update in `reversePEOCompletion`, completing
`diamondInitialPartialMatrix` along the identity PEO recovers the exact rank-one positive
semidefinite outer product $V V^*$. -/
theorem reversePEOCompletion_diamondComplexWitness :
    reversePEOCompletion diamondGraph (Equiv.refl (Fin 4)) diamondInitialPartialMatrix =
      vecMulVec diamondComplexVoltage (star diamondComplexVoltage) ∧
    (reversePEOCompletion diamondGraph (Equiv.refl (Fin 4))
      diamondInitialPartialMatrix).PosSemidef := by
  obtain ⟨_, _, hcl_psd⟩ := diamondInitialPartialMatrix_maximalCliques_posSemidef
  have hpsd := posSemidef_reversePEOCompletion isPerfectElimination_diamondGraph hcl_psd
  refine ⟨?_, hpsd⟩
  set W_hat := reversePEOCompletion diamondGraph (Equiv.refl (Fin 4)) diamondInitialPartialMatrix
  have hmem012 : ({0, 1, 2} : Finset (Fin 4)) ∈ diamondGraph.maximalCliquesFinset := by
    rw [maximalCliquesFinset_diamondGraph]; simp
  have hmem123 : ({1, 2, 3} : Finset (Fin 4)) ∈ diamondGraph.maximalCliquesFinset := by
    rw [maximalCliquesFinset_diamondGraph]; simp
  have h012 (v w : Fin 4) (hv : v ∈ ({0, 1, 2} : Finset (Fin 4)))
      (hw : w ∈ ({0, 1, 2} : Finset (Fin 4))) :
      W_hat v w = diamondInitialPartialMatrix v w :=
    (reversePEOCompletion_eq_on_maximalClique diamondGraph (Equiv.refl (Fin 4))
      diamondInitialPartialMatrix hmem012 hv hw).symm
  have h123 (v w : Fin 4) (hv : v ∈ ({1, 2, 3} : Finset (Fin 4)))
      (hw : w ∈ ({1, 2, 3} : Finset (Fin 4))) :
      W_hat v w = diamondInitialPartialMatrix v w :=
    (reversePEOCompletion_eq_on_maximalClique diamondGraph (Equiv.refl (Fin 4))
      diamondInitialPartialMatrix hmem123 hv hw).symm
  have h00 : W_hat 0 0 = 1 := h012 0 0 (by simp) (by simp)
  have h01 : W_hat 0 1 = 1 := h012 0 1 (by simp) (by simp)
  have h10 : W_hat 1 0 = 1 := h012 1 0 (by simp) (by simp)
  have h11 : W_hat 1 1 = 1 := h012 1 1 (by simp) (by simp)
  have hker : W_hat *ᵥ ![1, -1, 0, 0] = 0 := hpsd.dotProduct_mulVec_zero_iff.mp
    (by simp [dotProduct, mulVec, Fin.sum_univ_four, h00, h01, h10, h11])
  have h30_eq : W_hat 3 0 = Complex.I := by
    have h31 : W_hat 3 1 = Complex.I := h123 3 1 (by simp) (by simp)
    have hrow3 := congrFun hker 3
    have hsub : W_hat 3 0 + -Complex.I = 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_four, h31] using hrow3
    exact eq_neg_of_add_eq_zero_left hsub |>.trans (neg_neg _)
  have h03_eq : W_hat 0 3 = -Complex.I := by
    have hherm : star (W_hat 0 3) = W_hat 3 0 := hpsd.isHermitian.apply 3 0
    rw [h30_eq] at hherm
    have := congrArg star hherm
    simpa using this
  ext i j
  by_cases hi012 : i ∈ ({0, 1, 2} : Finset (Fin 4)) ∧ j ∈ ({0, 1, 2} : Finset (Fin 4))
  · rw [h012 i j hi012.1 hi012.2]
    rcases hi012 with ⟨hi, hj⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp [diamondInitialPartialMatrix, diamondComplexVoltage, vecMulVec_apply]
  · by_cases hi123 : i ∈ ({1, 2, 3} : Finset (Fin 4)) ∧ j ∈ ({1, 2, 3} : Finset (Fin 4))
    · rw [h123 i j hi123.1 hi123.2]
      rcases hi123 with ⟨hi, hj⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        simp [diamondInitialPartialMatrix, diamondComplexVoltage, vecMulVec_apply]
    · fin_cases i <;> fin_cases j <;>
        simp_all [diamondComplexVoltage, vecMulVec_apply]

/-- For purely real matrices embedded in `ℂ` (`Im = 0`), the plain transpose $W_{TU}^\top$
coincides with the conjugate transpose $W_{TU}^\mathrm{H}$, explaining why the plain-transpose
formula holds over $\mathbb{R}$ while requiring conjugate transposition over $\mathbb{C}$. -/
theorem plainTransposeUpdate_eq_conjTransposeUpdate_of_im_eq_zero {S U T : Type*}
    [Fintype U] (W_SU : Matrix S U ℂ) (W_UU : Matrix U U ℂ) (W_TU : Matrix T U ℂ)
    (hreal : ∀ t u, (W_TU t u).im = 0) :
    W_SU * W_UU.pinv * W_TUᵀ = W_SU * W_UU.pinv * W_TUᴴ := by
  congr 1; ext u t
  exact (Complex.conj_eq_iff_im.mpr (hreal t u)).symm

end ComplexConjugateTransposeErratum

/-! ### Part 6: Separator Clique Sizes and $O(n \omega^3)$ Arithmetic Complexity Bound -/

section ArithmeticComplexity

variable {V : Type*}

/-- Forward separating-clique size $k_v = |\{j > k \mid G.\mathrm{Adj}\;(\sigma k)\;(\sigma j)\}|$
at step `k` of a perfect elimination ordering `σ`. -/
def peoSepCliqueSize (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V)
    (k : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ k < j ∧ G.Adj (σ k) (σ j)).card

/-- Unfolding identity for `peoSepCliqueSize`. -/
@[simp, grind =]
theorem peoSepCliqueSize_apply (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : Fin n ≃ V) (k : Fin n) :
    peoSepCliqueSize G σ k =
      (Finset.univ.filter fun j : Fin n ↦ k < j ∧ G.Adj (σ k) (σ j)).card := rfl

/-- Maximum clique width $\omega = \max_{C \in \mathcal{C}(G)} (|C| - 1)$ of a finite graph `G`
(equal to the treewidth of `G` when `G` is chordal). -/
noncomputable def chordalMaxCliqueWidth [Fintype V] (G : SimpleGraph V) : ℕ :=
  G.maximalCliquesFinset.sup fun C ↦ C.card - 1

/-- Definitional unfolding of `chordalMaxCliqueWidth`. -/
lemma chordalMaxCliqueWidth_def [Fintype V] (G : SimpleGraph V) :
    chordalMaxCliqueWidth G = G.maximalCliquesFinset.sup fun C ↦ C.card - 1 := rfl

/-- On a finite chordal graph `G`, `chordalMaxCliqueWidth G` equals `G.treewidth`. -/
theorem chordalMaxCliqueWidth_eq_treewidth [Fintype V] {G : SimpleGraph V}
    (hG : G.IsChordal) :
    chordalMaxCliqueWidth G = G.treewidth := by
  rw [hG.treewidth_eq_cliqueNum_sub_one, chordalMaxCliqueWidth_def]
  apply le_antisymm
  · refine Finset.sup_le fun C hC ↦ ?_
    have := (G.isClique_of_mem_maximalCliquesFinset hC).card_le_cliqueNum; omega
  · obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨C, hC, hSC⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hS.isClique
    have : G.cliqueNum ≤ C.card := hS.card_eq ▸ Finset.card_le_card hSC
    exact le_trans (by omega : G.cliqueNum - 1 ≤ C.card - 1)
      (Finset.le_sup (f := fun D : Finset V ↦ D.card - 1) hC)

/-- Uniform separator-clique bound $k_v \le \omega$: for any perfect elimination ordering `σ` of
`G`, every forward neighbor set at index `k` has cardinality at most `chordalMaxCliqueWidth G`. -/
theorem peoSepCliqueSize_le_chordalMaxCliqueWidth [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V} (hσ : G.IsPerfectElimination σ) (k : Fin n) :
    peoSepCliqueSize G σ k ≤ chordalMaxCliqueWidth G := by
  classical
  let J : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ k < j ∧ G.Adj (σ k) (σ j)
  let U : Finset V := J.map σ.toEmbedding
  have hk_not_U : σ k ∉ U := by simp [U, J]
  let K : Finset V := insert (σ k) U
  have hK_cl : G.IsClique (K : Set V) := by
    rw [Finset.coe_insert, isClique_insert]
    refine ⟨fun u₁ hu₁ u₂ hu₂ hne ↦ ?_, fun u hu _ ↦ ?_⟩
    · simp only [U, J, Finset.mem_coe, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Equiv.toEmbedding_apply] at hu₁ hu₂
      rcases hu₁ with ⟨j₁, ⟨hk₁, hadj₁⟩, rfl⟩
      rcases hu₂ with ⟨j₂, ⟨hk₂, hadj₂⟩, rfl⟩
      exact hσ hk₁ hk₂ (fun h ↦ hne (congrArg σ h)) hadj₁ hadj₂
    · simp only [U, J, Finset.mem_coe, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Equiv.toEmbedding_apply] at hu
      rcases hu with ⟨_, ⟨_, hadj⟩, rfl⟩; exact hadj
  obtain ⟨C, hC, hKC⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hK_cl
  have hK_card : K.card = peoSepCliqueSize G σ k + 1 := by
    rw [Finset.card_insert_of_notMem hk_not_U]; simp [U, J, peoSepCliqueSize]
  have hle_C : peoSepCliqueSize G σ k + 1 ≤ C.card := hK_card ▸ Finset.card_le_card hKC
  exact (show peoSepCliqueSize G σ k ≤ C.card - 1 by omega).trans
    (Finset.le_sup (f := fun D : Finset V ↦ D.card - 1) hC)

/-- **Cubic Arithmetic Complexity Bound** ($\sum_{v \in \mathcal{V}} k_v^3 \le n \omega^3$): the
sum of cubed separating-clique sizes across all `n` elimination steps is bounded above by
`n * (chordalMaxCliqueWidth G) ^ 3`. -/
theorem sum_peoSepCliqueSize_cube_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} {σ : Fin n ≃ V} (hσ : G.IsPerfectElimination σ) :
    ∑ k : Fin n, (peoSepCliqueSize G σ k) ^ 3 ≤ n * (chordalMaxCliqueWidth G) ^ 3 := by
  calc
    ∑ k : Fin n, (peoSepCliqueSize G σ k) ^ 3
      ≤ ∑ _k : Fin n, (chordalMaxCliqueWidth G) ^ 3 :=
          Finset.sum_le_sum fun k _ ↦
            Nat.pow_le_pow_left (peoSepCliqueSize_le_chordalMaxCliqueWidth hσ k) 3
    _ = n * (chordalMaxCliqueWidth G) ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end ArithmeticComplexity

end Papers.arxiv_2602_14136
