module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Gutin, Yiming Hao, "Note on
   near-spanning balanced antidirected trees missing from regular tournaments",
   arXiv:2610.02390, https://arxiv.org/abs/2610.02390. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2610_02390.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Seven-Vertex Paley Obstruction, Host-Order Minimality, and Disjoint-Union Hosts

This module formalizes under standard Lean axioms the seven-vertex Paley tournament obstruction,
the six-vertex balanced antidirected double-star target, host-order minimality under the strict
pseudo-semidegree threshold, and the disjoint-union host family from Gutin and Hao
(`arXiv:2610.02390`):

1. **The seven-vertex Paley tournament (`paley7Residues`, `paley7`)**: the tournament on
   `ZMod 7` with quadratic-residue connection set `{1, 2, 4}`, proved to be a `3`-regular
   vertex-transitive tournament with $\delta^0(\mathrm{Pal}_7) = \bar\delta^0(\mathrm{Pal}_7) = 3$
   via its affine automorphisms $x \mapsto u^{-1}(x - a)$ (`u ∈ {1, 2, 4}`), together with the
   punctured neighborhood identities $N^+(0) \setminus \{1\} = \{2, 4\}$ and
   $N^-(1) \setminus \{0\} = \{4, 6\}$, and the Grünbaum comparison showing that every
   seven-vertex antidirected tree has $6$ arcs, is unbalanced, and attains only equality
   $\delta^0(\mathrm{Pal}_7) = 6 / 2$ (with source/sink sizes $\{4, 3\}$ on seven-vertex
   antidirected paths).
2. **The six-vertex balanced antidirected double-star (`doubleStarS`)**: explicit orientation of
   `SimpleGraph.doubleStar 2 2` on `Option (Fin 2) ⊕ Option (Fin 2)` with central arc
   `.inl none → .inr none`, two out-leaves at `.inl none`, and two in-leaves at `.inr none`,
   proved to be a balanced antidirected caterpillar with $3$ sources, $3$ sinks, $5$ arcs, and
   maximum underlying degree $\Delta(S) = 3$.
3. **Non-containment in `paley7` and strict semidegree threshold**: proof via affine normalization
   of the central arc to $0 \to 1$ that `doubleStarS` does not embed into `paley7` despite
   $|E(S)| / 2 = 5 / 2 < 3 = \delta^0(\mathrm{Pal}_7) = \bar\delta^0(\mathrm{Pal}_7)$.
4. **Minimality of host order seven**: every oriented graph $D$ on at most $6$ vertices with
   $\bar\delta^0(D) > 5 / 2$ contains a copy of `doubleStarS` (forcing $|V(D)| \ge 7$ for any
   `doubleStarS`-free counterexample), accompanied by the oriented complete bipartite witness
   $K_{3,3}^{\to}$ on `Fin 6`.
5. **Disjoint unions of `paley7` (`paley7Union`)**: the oriented host family $H_t$ of $t$ disjoint
   copies of `paley7` on `Fin t × ZMod 7`, omitting `doubleStarS` for every $t$, satisfying
   $\delta^0(H_t) = \bar\delta^0(H_t) = 3$ for $t \ge 1$, having degree ratio
   $\Delta(S) / |V(H_t)| = 3 / (7t) \to 0$ as $t \to \infty$, and failing to be a tournament for
   $t \ge 2$.

## Main declarations

- `Papers.arxiv_2610_02390.paley7Residues`, `Papers.arxiv_2610_02390.paley7`,
  `Papers.arxiv_2610_02390.isTournament_paley7`,
  `Papers.arxiv_2610_02390.isRegularOfDegree_paley7`,
  `Papers.arxiv_2610_02390.paley7AffineIso`,
  `Papers.arxiv_2610_02390.isVertexTransitive_paley7`,
  `Papers.arxiv_2610_02390.minSemidegree_paley7`,
  `Papers.arxiv_2610_02390.minPseudoSemidegree_paley7`,
  `Papers.arxiv_2610_02390.outNeighborSet_paley7_zero_diff_one`,
  `Papers.arxiv_2610_02390.inNeighborSet_paley7_one_diff_zero`,
  `Papers.arxiv_2610_02390.grunbaum_seven_vertex_antidirected_tree`,
  `Papers.arxiv_2610_02390.card_sourceFinset_sinkFinset_of_antidirected_path_seven`
- `Papers.arxiv_2610_02390.doubleStarS`,
  `Papers.arxiv_2610_02390.isOrientationOf_doubleStarS`,
  `Papers.arxiv_2610_02390.toSimpleGraphInclusive_doubleStarS`,
  `Papers.arxiv_2610_02390.card_sourceFinset_doubleStarS`,
  `Papers.arxiv_2610_02390.card_sinkFinset_doubleStarS`,
  `Papers.arxiv_2610_02390.isBalancedAntidirectedTree_doubleStarS`,
  `Papers.arxiv_2610_02390.isBalancedAntidirectedCaterpillar_doubleStarS`,
  `Papers.arxiv_2610_02390.arcCount_doubleStarS`,
  `Papers.arxiv_2610_02390.maxUnderlyingDegree_doubleStarS`
- `Papers.arxiv_2610_02390.not_containsCopy_doubleStarS_paley7`,
  `Papers.arxiv_2610_02390.paley7_semidegree_gt_half_arcCount_doubleStarS`
- `Papers.arxiv_2610_02390.containsCopy_doubleStarS_of_card_le_six`,
  `Papers.arxiv_2610_02390.seven_le_card_of_not_containsCopy_doubleStarS`,
  `Papers.arxiv_2610_02390.exists_fin_six_oriented_psemi_gt_five_halves`
- `Papers.arxiv_2610_02390.paley7Union`,
  `Papers.arxiv_2610_02390.isOriented_paley7Union`,
  `Papers.arxiv_2610_02390.not_containsCopy_doubleStarS_paley7Union`,
  `Papers.arxiv_2610_02390.minSemidegree_paley7Union`,
  `Papers.arxiv_2610_02390.minPseudoSemidegree_paley7Union`,
  `Papers.arxiv_2610_02390.degree_ratio_paley7Union`,
  `Papers.arxiv_2610_02390.tendsto_degree_ratio_paley7Union`,
  `Papers.arxiv_2610_02390.not_isTournament_paley7Union`

## Source correspondence

- `balanced_antidirected_REV3a.tex` (`\label{sec:seven}`,
  lines 210--289):
  - `\label{eq:paley}` (lines 212--224, 239--249): seven-vertex Paley tournament $\mathrm{Pal}_7$,
    affine automorphisms, punctured out/in-neighborhoods, and Grünbaum's unbalanced seven-vertex
    antidirected path comparison (`paley7`, `paley7AffineIso`, `isTournament_paley7`,
    `isRegularOfDegree_paley7`, `isVertexTransitive_paley7`,
    `outNeighborSet_paley7_zero_diff_one`, `inNeighborSet_paley7_one_diff_zero`,
    `grunbaum_seven_vertex_antidirected_tree`,
    `card_sourceFinset_sinkFinset_of_antidirected_path_seven`).
  - `\label{eq:double-star}` (lines 226--235): six-vertex balanced antidirected double-star $S$
    with $|E(S)| = 5$ and $\Delta(S) = 3$ (`doubleStarS`,
    `isBalancedAntidirectedCaterpillar_doubleStarS`, `arcCount_doubleStarS`,
    `maxUnderlyingDegree_doubleStarS`).
  - `\label{eq:paley-semi}` (lines 237--257): $S \not\subseteq \mathrm{Pal}_7$ and
    $\delta^0(\mathrm{Pal}_7) = \bar\delta^0(\mathrm{Pal}_7) = 3 > 5/2$
    (`not_containsCopy_doubleStarS_paley7`, `paley7_semidegree_gt_half_arcCount_doubleStarS`).
  - Lines 259--271: minimality of order $7$ among oriented hosts $D$ with $\bar\delta^0(D) > 5/2$
    and $S \not\subseteq D$ (`containsCopy_doubleStarS_of_card_le_six`,
    `seven_le_card_of_not_containsCopy_doubleStarS`,
    `exists_fin_six_oriented_psemi_gt_five_halves`).
  - `\label{eq:unions}` (lines 272--288): disjoint unions $H_t$ of $t$ copies of $\mathrm{Pal}_7$
    (`paley7Union`, `not_containsCopy_doubleStarS_paley7Union`, `minSemidegree_paley7Union`,
    `minPseudoSemidegree_paley7Union`, `degree_ratio_paley7Union`,
    `tendsto_degree_ratio_paley7Union`, `not_isTournament_paley7Union`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2610_02390

/-! ### 1. The Seven-Vertex Paley Tournament `paley7` -/

section Paley7

/-- The quadratic-residue connection set `{1, 2, 4}` in `ZMod 7` defining the seven-vertex Paley
tournament. -/
def paley7Residues : Finset (ZMod 7) := {1, 2, 4}

/-- Definitional unfolding of `paley7Residues`. -/
theorem paley7Residues_def : paley7Residues = ({1, 2, 4} : Finset (ZMod 7)) := rfl

/-- Membership characterization for `paley7Residues`. -/
@[simp, grind =] theorem mem_paley7Residues_iff {x : ZMod 7} :
    x ∈ paley7Residues ↔ x = 1 ∨ x = 2 ∨ x = 4 := by
  simp [paley7Residues_def]

private lemma zero_notMem_paley7Residues : (0 : ZMod 7) ∉ paley7Residues := by decide

private lemma mem_paley7Residues_iff_neg_notMem {d : ZMod 7} (hd : d ≠ 0) :
    d ∈ paley7Residues ↔ -d ∉ paley7Residues := by
  revert d hd
  decide

private lemma mul_mem_paley7Residues {u v : ZMod 7} (hu : u ∈ paley7Residues)
    (hv : v ∈ paley7Residues) : u * v ∈ paley7Residues := by
  rcases mem_paley7Residues_iff.mp hu with rfl | rfl | rfl <;>
    rcases mem_paley7Residues_iff.mp hv with rfl | rfl | rfl <;> decide

private lemma mul_inv_eq_one_of_mem_paley7Residues {u : ZMod 7} (hu : u ∈ paley7Residues) :
    u * u⁻¹ = 1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact mul_inv_cancel₀ (by rintro rfl; exact zero_notMem_paley7Residues hu)

private lemma inv_mul_eq_one_of_mem_paley7Residues {u : ZMod 7} (hu : u ∈ paley7Residues) :
    u⁻¹ * u = 1 := by
  rw [mul_comm, mul_inv_eq_one_of_mem_paley7Residues hu]

private lemma inv_mem_paley7Residues {u : ZMod 7} (hu : u ∈ paley7Residues) :
    u⁻¹ ∈ paley7Residues := by
  have h24 : (2 : ZMod 7) * 4 = 1 := by decide
  have h42 : (4 : ZMod 7) * 2 = 1 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rcases mem_paley7Residues_iff.mp hu with rfl | rfl | rfl
  · rw [inv_one]; exact mem_paley7Residues_iff.mpr (.inl rfl)
  · rw [inv_eq_of_mul_eq_one_right h24]; exact mem_paley7Residues_iff.mpr (.inr (.inr rfl))
  · rw [inv_eq_of_mul_eq_one_right h42]; exact mem_paley7Residues_iff.mpr (.inr (.inl rfl))

private lemma inv_mul_mem_paley7Residues_iff {u d : ZMod 7} (hu : u ∈ paley7Residues) :
    u⁻¹ * d ∈ paley7Residues ↔ d ∈ paley7Residues := by
  refine ⟨fun h ↦ ?_, fun hd ↦ mul_mem_paley7Residues (inv_mem_paley7Residues hu) hd⟩
  have hmul := mul_mem_paley7Residues hu h
  rwa [← mul_assoc, mul_inv_eq_one_of_mem_paley7Residues hu, one_mul] at hmul

/-- The seven-vertex Paley tournament on `ZMod 7`, having a directed arc `x → y` whenever
`y - x ∈ paley7Residues`. -/
def paley7 : Digraph (ZMod 7) where
  Adj x y := y - x ∈ paley7Residues

/-- Definitional unfolding of `paley7`. -/
theorem paley7_def : paley7 = ⟨fun x y ↦ y - x ∈ paley7Residues⟩ := rfl

/-- Adjacency characterization for `paley7`. -/
@[simp, grind =] theorem paley7_adj (x y : ZMod 7) :
    paley7.Adj x y ↔ y - x ∈ paley7Residues := .rfl

/-- Decidable adjacency instance for `paley7`. -/
instance instDecidableRelPaley7Adj : DecidableRel paley7.Adj :=
  fun x y ↦ inferInstanceAs (Decidable (y - x ∈ paley7Residues))

/-- The seven-vertex Paley digraph `paley7` is a tournament on `ZMod 7`. -/
theorem isTournament_paley7 : paley7.IsTournament := by
  rw [Digraph.isTournament_iff_isLoopless_and_forall_ne, Digraph.isLoopless_iff]
  refine ⟨fun v ↦ by rw [paley7_adj, sub_self]; exact zero_notMem_paley7Residues, fun u v hne ↦ ?_⟩
  rw [paley7_adj, paley7_adj, show u - v = -(v - u) by ring]
  exact mem_paley7Residues_iff_neg_notMem (sub_ne_zero.mpr hne.symm)

/-- The seven-vertex Paley tournament `paley7` is `3`-regular. -/
theorem isRegularOfDegree_paley7 : paley7.IsRegularOfDegree 3 := by
  rw [Digraph.isRegularOfDegree_iff]
  intro v
  rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  fin_cases v <;> decide

/-- Affine automorphism `x ↦ u⁻¹ * (x - a)` of `paley7` associated to any translation center
`a : ZMod 7` and quadratic residue `u ∈ paley7Residues`. -/
def paley7AffineIso (a : ZMod 7) {u : ZMod 7} (hu : u ∈ paley7Residues) :
    paley7.Iso paley7 where
  toFun x := u⁻¹ * (x - a)
  invFun y := a + u * y
  left_inv x := by
    calc
      a + u * (u⁻¹ * (x - a)) = a + u * u⁻¹ * (x - a) := by ring
      _ = a + 1 * (x - a) := by rw [mul_inv_eq_one_of_mem_paley7Residues hu]
      _ = x := by ring
  right_inv y := by
    calc
      u⁻¹ * (a + u * y - a) = (u⁻¹ * u) * y := by ring
      _ = 1 * y := by rw [inv_mul_eq_one_of_mem_paley7Residues hu]
      _ = y := one_mul y
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, paley7_adj]
    rw [show u⁻¹ * (y - a) - u⁻¹ * (x - a) = u⁻¹ * (y - x) by ring]
    exact inv_mul_mem_paley7Residues_iff hu

/-- Definitional unfolding of the underlying vertex map of `paley7AffineIso`. -/
theorem paley7AffineIso_def (a : ZMod 7) {u : ZMod 7} (hu : u ∈ paley7Residues) :
    ⇑(paley7AffineIso a hu) = fun x ↦ u⁻¹ * (x - a) := rfl

/-- Evaluation of `paley7AffineIso a hu` on `x : ZMod 7`. -/
@[simp, grind =] theorem paley7AffineIso_apply (a : ZMod 7) {u : ZMod 7}
    (hu : u ∈ paley7Residues) (x : ZMod 7) : paley7AffineIso a hu x = u⁻¹ * (x - a) := rfl

/-- Evaluation of `(paley7AffineIso a hu).symm` on `y : ZMod 7`. -/
@[simp, grind =] theorem paley7AffineIso_symm_apply (a : ZMod 7) {u : ZMod 7}
    (hu : u ∈ paley7Residues) (y : ZMod 7) : (paley7AffineIso a hu).symm y = a + u * y := rfl

/-- `paley7AffineIso a hu` sends `a` to `0`. -/
theorem paley7AffineIso_apply_self (a : ZMod 7) {u : ZMod 7} (hu : u ∈ paley7Residues) :
    paley7AffineIso a hu a = 0 := by
  simp

/-- `paley7AffineIso a hu` sends `a + u` to `1`. -/
theorem paley7AffineIso_apply_add (a : ZMod 7) {u : ZMod 7} (hu : u ∈ paley7Residues) :
    paley7AffineIso a hu (a + u) = 1 := by
  simp [inv_mul_eq_one_of_mem_paley7Residues hu]

/-- The seven-vertex Paley tournament `paley7` is vertex-transitive. -/
theorem isVertexTransitive_paley7 : paley7.IsVertexTransitive := by
  rw [Digraph.isVertexTransitive_iff]
  intro x y
  have h1 : (1 : ZMod 7) ∈ paley7Residues := by decide
  refine ⟨(paley7AffineIso x h1).trans (paley7AffineIso y h1).symm, ?_⟩
  simp

/-- `paley7` has minimum semidegree `3`. -/
@[simp, grind =] theorem minSemidegree_paley7 : paley7.minSemidegree = 3 :=
  minSemidegree_eq_of_isRegularOfDegree isRegularOfDegree_paley7

/-- `paley7` has minimum pseudo-semidegree `3`. -/
@[simp, grind =] theorem minPseudoSemidegree_paley7 : minPseudoSemidegree paley7 = 3 :=
  minPseudoSemidegree_eq_of_isRegularOfDegree (by decide) isRegularOfDegree_paley7

/-- Punctured out-neighborhood of `0` in `paley7`: `N⁺(0) \ {1} = {2, 4}`. -/
theorem outNeighborSet_paley7_zero_diff_one :
    paley7.outNeighborSet 0 \ {1} = ({2, 4} : Set (ZMod 7)) := by
  ext x
  simp only [Set.mem_sdiff, Digraph.mem_outNeighborSet_iff, paley7_adj, Set.mem_singleton_iff,
    Set.mem_insert_iff]
  revert x
  decide

/-- Punctured in-neighborhood of `1` in `paley7`: `N⁻(1) \ {0} = {4, 6}`. -/
theorem inNeighborSet_paley7_one_diff_zero :
    paley7.inNeighborSet 1 \ {0} = ({4, 6} : Set (ZMod 7)) := by
  ext x
  simp only [Set.mem_sdiff, Digraph.mem_inNeighborSet_iff, paley7_adj, Set.mem_singleton_iff,
    Set.mem_insert_iff]
  revert x
  decide

/-- Grünbaum comparison for seven-vertex antidirected trees: every antidirected tree `P` on a
seven-vertex type `W` has `6` arcs, is not balanced, and attains only equality
`(paley7.minSemidegree : ℝ) = (P.arcCount : ℝ) / 2` rather than the strict half-arc inequality. -/
theorem grunbaum_seven_vertex_antidirected_tree {W : Type*} [Fintype W] {P : Digraph W}
    (hcard : Fintype.card W = 7) (hP : IsAntidirectedTree P) :
    P.arcCount = 6 ∧ ¬ IsBalancedAntidirectedTree P ∧
      (paley7.minSemidegree : ℝ) = (P.arcCount : ℝ) / 2 := by
  have harc_add : P.arcCount + 1 = 7 :=
    (arcCount_add_one_eq_card_of_isOrientedTree hP.isOrientedTree).trans hcard
  have harc : P.arcCount = 6 := by omega
  have hnbal : ¬ IsBalancedAntidirectedTree P := fun hbal ↦ by
    rcases even_card_of_isBalancedAntidirectedTree hbal with ⟨k, hk⟩
    omega
  refine ⟨harc, hnbal, ?_⟩
  rw [minSemidegree_paley7, harc]
  norm_num

/-- Every antidirected orientation `P` of the seven-vertex path `SimpleGraph.pathGraph 7` has
source and sink classes of sizes `4` and `3` (or `3` and `4`). -/
theorem card_sourceFinset_sinkFinset_of_antidirected_path_seven {W : Type*} [Fintype W]
    {P : Digraph W} (hP : IsAntidirectedTree P)
    (e : P.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 7) :
    (#(sourceFinset P) = 4 ∧ #(sinkFinset P) = 3) ∨
      (#(sourceFinset P) = 3 ∧ #(sinkFinset P) = 4) := by
  classical
  have hcardW : Fintype.card W = 7 := by
    simpa using Fintype.card_congr e.toEquiv
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdisj := disjoint_sourceFinset_sinkFinset_of_isAntidirectedTree hP
  have hunion := sourceFinset_union_sinkFinset_of_isAntidirectedTree hP
  have hsum : #(sourceFinset P) + #(sinkFinset P) = 7 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcardW]
  have hor : P.IsOrientationOf P.toSimpleGraphInclusive :=
    Digraph.isOrientationOf_iff.mpr ⟨(Digraph.isOrientedTree_iff.mp hP.isOrientedTree).1, rfl⟩
  let S : Finset (Fin 7) := (sourceFinset P).map e.toEquiv.toEmbedding
  have hcardS : #S = #(sourceFinset P) := Finset.card_map _
  have hmemS : ∀ i : Fin 7, i ∈ S ↔ e.symm i ∈ sourceFinset P := fun i ↦ by
    refine ⟨fun hi ↦ ?_, fun hi ↦ Finset.mem_map.mpr ⟨e.symm i, hi, e.apply_symm_apply i⟩⟩
    obtain ⟨v, hv, hve⟩ := Finset.mem_map.mp hi
    exact e.toEquiv.eq_symm_apply.mpr hve ▸ hv
  have halt : ∀ i : Fin 6, (i.succ ∈ S) ↔ ¬ (i.castSucc ∈ S) := fun i ↦ by
    have hadj_path : (SimpleGraph.pathGraph 7).Adj i.castSucc i.succ := by
      rw [SimpleGraph.pathGraph_adj]
      left
      simp [Fin.val_castSucc]
    have hadjP : P.toSimpleGraphInclusive.Adj (e.symm i.castSucc) (e.symm i.succ) :=
      e.symm.map_adj_iff.mpr hadj_path
    rw [hmemS, hmemS]
    rcases hor.adj_or_adj_of_adj hadjP with h1 | h2
    · have hu : e.symm i.castSucc ∈ sourceFinset P :=
        mem_sourceFinset_iff.mpr (hP.isSource_left_of_adj h1)
      have hv : e.symm i.succ ∉ sourceFinset P :=
        Finset.disjoint_right.mp hdisj (mem_sinkFinset_iff.mpr (hP.isSink_right_of_adj h1))
      exact iff_of_false hv (not_not.mpr hu)
    · have hv : e.symm i.succ ∈ sourceFinset P :=
        mem_sourceFinset_iff.mpr (hP.isSource_left_of_adj h2)
      have hu : e.symm i.castSucc ∉ sourceFinset P :=
        Finset.disjoint_right.mp hdisj (mem_sinkFinset_iff.mpr (hP.isSink_right_of_adj h2))
      exact iff_of_true hv hu
  have h0 := halt 0
  have h1 := halt 1
  have h2 := halt 2
  have h3 := halt 3
  have h4 := halt 4
  have h5 := halt 5
  by_cases h0mem : (0 : Fin 7) ∈ S
  · have hS_eq : S = {0, 2, 4, 6} := by
      ext j
      fin_cases j <;> simp_all
    have hsrc4 : #(sourceFinset P) = 4 := by
      rw [← hcardS, hS_eq]
      decide
    exact .inl ⟨hsrc4, by omega⟩
  · have hS_eq : S = {1, 3, 5} := by
      ext j
      fin_cases j <;> simp_all
    have hsrc3 : #(sourceFinset P) = 3 := by
      rw [← hcardS, hS_eq]
      decide
    exact .inr ⟨hsrc3, by omega⟩

/-- Non-vacuity witness for `grunbaum_seven_vertex_antidirected_tree` and
`card_sourceFinset_sinkFinset_of_antidirected_path_seven`: orienting `SimpleGraph.pathGraph 7`
from even-indexed vertices `{0, 2, 4, 6}` to odd-indexed vertices `{1, 3, 5}` yields a seven-vertex
antidirected path with `4` sources and `3` sinks. -/
theorem exists_antidirected_path_seven :
    ∃ P : Digraph (Fin 7),
      IsAntidirectedTree P ∧
        P.toSimpleGraphInclusive = SimpleGraph.pathGraph 7 ∧
        #(sourceFinset P) = 4 ∧ #(sinkFinset P) = 3 := by
  let P : Digraph (Fin 7) := ⟨fun i j ↦ Even i.val ∧ (SimpleGraph.pathGraph 7).Adj i j⟩
  have hPor : P.IsOriented := by
    rw [Digraph.isOriented_iff]
    intro i j ⟨hei, hij⟩ ⟨hej, _⟩
    rw [SimpleGraph.pathGraph_adj] at hij
    rcases hei with ⟨a, ha⟩
    rcases hej with ⟨b, hb⟩
    omega
  have hPgraph : P.toSimpleGraphInclusive = SimpleGraph.pathGraph 7 := by
    ext i j
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, P]
    refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.2.symm), fun hij ↦ ⟨hij.ne, ?_⟩⟩
    rcases Nat.even_or_odd i.val with hei | hoi
    · exact .inl ⟨hei, hij⟩
    · have hej : Even j.val := by
        rw [SimpleGraph.pathGraph_adj] at hij
        rcases hoi with ⟨a, ha⟩
        rcases hij with h1 | h2
        · exact ⟨a + 1, by omega⟩
        · exact ⟨a, by omega⟩
      exact .inr ⟨hej, hij.symm⟩
  have hanti : IsAntidirectedTree P := by
    rw [isAntidirectedTree_iff_not_adj_and_adj, Digraph.isOrientedTree_iff, hPgraph]
    refine ⟨⟨hPor, SimpleGraph.isTree_pathGraph.mpr (by decide)⟩, fun u v w ⟨huv, hvw⟩ ↦ ?_⟩
    exact hPor.not_adj_symm huv ⟨hvw.1, huv.2.symm⟩
  have hsrc : sourceFinset P = {0, 2, 4, 6} := by
    ext i
    simp only [mem_sourceFinset_iff, Digraph.isSource_iff, Finset.mem_insert, Finset.mem_singleton,
      P, SimpleGraph.pathGraph_adj]
    fin_cases i <;> decide
  have hsink : sinkFinset P = {1, 3, 5} := by
    ext i
    simp only [mem_sinkFinset_iff, Digraph.isSink_iff, Finset.mem_insert, Finset.mem_singleton,
      P, SimpleGraph.pathGraph_adj]
    fin_cases i <;> decide
  exact ⟨P, hanti, hPgraph, by rw [hsrc]; decide, by rw [hsink]; decide⟩

end Paley7

/-! ### 2. The Six-Vertex Balanced Antidirected Double-Star `doubleStarS` -/

section DoubleStarS

/-- The six-vertex balanced antidirected double-star `S` on `Option (Fin 2) ⊕ Option (Fin 2)`, with
central arc `.inl none → .inr none`, two out-leaves `.inl none → .inl (some i)`, and two in-leaves
`.inr (some j) → .inr none`. -/
def doubleStarS : Digraph (Option (Fin 2) ⊕ Option (Fin 2)) where
  Adj x y :=
    (x = .inl none ∧ y = .inr none) ∨
      (∃ i : Fin 2, x = .inl none ∧ y = .inl (some i)) ∨
      (∃ j : Fin 2, x = .inr (some j) ∧ y = .inr none)

/-- Definitional unfolding of `doubleStarS`. -/
theorem doubleStarS_def :
    doubleStarS =
      ⟨fun x y ↦
        (x = .inl none ∧ y = .inr none) ∨
          (∃ i : Fin 2, x = .inl none ∧ y = .inl (some i)) ∨
          (∃ j : Fin 2, x = .inr (some j) ∧ y = .inr none)⟩ := rfl

/-- Adjacency characterization for `doubleStarS`. -/
@[simp, grind =] theorem doubleStarS_adj (x y : Option (Fin 2) ⊕ Option (Fin 2)) :
    doubleStarS.Adj x y ↔
      (x = .inl none ∧ y = .inr none) ∨
        (∃ i : Fin 2, x = .inl none ∧ y = .inl (some i)) ∨
        (∃ j : Fin 2, x = .inr (some j) ∧ y = .inr none) := .rfl

/-- Decidable adjacency instance for `doubleStarS`. -/
instance instDecidableRelDoubleStarSAdj : DecidableRel doubleStarS.Adj :=
  fun x y ↦
    inferInstanceAs
      (Decidable
        ((x = .inl none ∧ y = .inr none) ∨
          (∃ i : Fin 2, x = .inl none ∧ y = .inl (some i)) ∨
          (∃ j : Fin 2, x = .inr (some j) ∧ y = .inr none)))

/-- `doubleStarS` is an oriented digraph. -/
theorem isOriented_doubleStarS : doubleStarS.IsOriented := by
  rw [Digraph.isOriented_iff]
  intro u v
  rcases u with (_ | i) | (_ | j) <;> rcases v with (_ | i') | (_ | j') <;> simp

/-- The inclusive underlying simple graph of `doubleStarS` is `SimpleGraph.doubleStar 2 2`. -/
@[simp] theorem toSimpleGraphInclusive_doubleStarS :
    doubleStarS.toSimpleGraphInclusive = SimpleGraph.doubleStar 2 2 := by
  ext x y
  rcases x with (_ | i) | (_ | j) <;> rcases y with (_ | i') | (_ | j') <;>
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

/-- `doubleStarS` is an orientation of `SimpleGraph.doubleStar 2 2`. -/
theorem isOrientationOf_doubleStarS : doubleStarS.IsOrientationOf (SimpleGraph.doubleStar 2 2) :=
  Digraph.isOrientationOf_iff.mpr ⟨isOriented_doubleStarS, toSimpleGraphInclusive_doubleStarS⟩

/-- Explicit source vertex set of `doubleStarS`: `{.inl none, .inr (some 0), .inr (some 1)}`. -/
theorem sourceFinset_doubleStarS :
    sourceFinset doubleStarS = {.inl none, .inr (some 0), .inr (some 1)} := by
  ext x
  simp only [mem_sourceFinset_iff, Digraph.isSource_iff, doubleStarS_adj, Finset.mem_insert,
    Finset.mem_singleton]
  rcases x with (_ | i) | (_ | j)
  · simp
  · fin_cases i <;> decide
  · decide
  · fin_cases j <;> decide

/-- Explicit sink vertex set of `doubleStarS`: `{.inr none, .inl (some 0), .inl (some 1)}`. -/
theorem sinkFinset_doubleStarS :
    sinkFinset doubleStarS = {.inr none, .inl (some 0), .inl (some 1)} := by
  ext x
  simp only [mem_sinkFinset_iff, Digraph.isSink_iff, doubleStarS_adj, Finset.mem_insert,
    Finset.mem_singleton]
  rcases x with (_ | i) | (_ | j)
  · decide
  · fin_cases i <;> decide
  · simp
  · fin_cases j <;> decide

/-- `doubleStarS` has `3` source vertices. -/
@[simp, grind =] theorem card_sourceFinset_doubleStarS : #(sourceFinset doubleStarS) = 3 := by
  rw [sourceFinset_doubleStarS]
  decide

/-- `doubleStarS` has `3` sink vertices. -/
@[simp, grind =] theorem card_sinkFinset_doubleStarS : #(sinkFinset doubleStarS) = 3 := by
  rw [sinkFinset_doubleStarS]
  decide

/-- `doubleStarS` is an antidirected tree. -/
theorem isAntidirectedTree_doubleStarS : IsAntidirectedTree doubleStarS := by
  rw [isAntidirectedTree_iff, Digraph.isOrientedTree_iff, toSimpleGraphInclusive_doubleStarS]
  refine ⟨⟨isOriented_doubleStarS, SimpleGraph.isTree_doubleStar 2 2⟩, fun x ↦ ?_⟩
  rw [← mem_sourceFinset_iff, ← mem_sinkFinset_iff, sourceFinset_doubleStarS,
    sinkFinset_doubleStarS]
  rcases x with (_ | i) | (_ | j)
  · simp
  · fin_cases i <;> decide
  · simp
  · fin_cases j <;> decide

/-- `doubleStarS` is a balanced antidirected tree. -/
theorem isBalancedAntidirectedTree_doubleStarS : IsBalancedAntidirectedTree doubleStarS := by
  rw [isBalancedAntidirectedTree_iff]
  exact ⟨isAntidirectedTree_doubleStarS, ⟨.inl none, .inr none, by decide⟩,
    by rw [card_sourceFinset_doubleStarS, card_sinkFinset_doubleStarS]⟩

/-- `doubleStarS` is a balanced antidirected caterpillar. -/
theorem isBalancedAntidirectedCaterpillar_doubleStarS :
    IsBalancedAntidirectedCaterpillar doubleStarS := by
  rw [isBalancedAntidirectedCaterpillar_iff, toSimpleGraphInclusive_doubleStarS]
  exact ⟨isBalancedAntidirectedTree_doubleStarS, SimpleGraph.isCaterpillar_doubleStar 2 2⟩

/-- `doubleStarS` has `5` directed arcs. -/
@[simp, grind =] theorem arcCount_doubleStarS : doubleStarS.arcCount = 5 := by
  rw [Digraph.arcCount_eq_card_filter]
  decide

/-- `doubleStarS` has maximum underlying degree `3`. -/
@[simp, grind =] theorem maxUnderlyingDegree_doubleStarS : maxUnderlyingDegree doubleStarS = 3 := by
  have htot : ∀ v : Option (Fin 2) ⊕ Option (Fin 2),
      doubleStarS.totalDegree v = (SimpleGraph.doubleStar 2 2).degree v := fun v ↦ by
    classical
    have hdeg := degree_toSimpleGraphInclusive_eq_totalDegree isOriented_doubleStarS v
    have hEq : ∀ (G₁ G₂ : SimpleGraph (Option (Fin 2) ⊕ Option (Fin 2)))
        [Fintype (G₁.neighborSet v)] [Fintype (G₂.neighborSet v)],
        G₁ = G₂ → G₁.degree v = G₂.degree v := by
      rintro G₁ G₂ _ _ rfl
      exact congrArg (fun inst ↦ @SimpleGraph.degree _ G₁ v inst) (Subsingleton.elim _ _)
    exact hdeg.symm.trans (hEq _ _ toSimpleGraphInclusive_doubleStarS)
  apply le_antisymm
  · rw [maxUnderlyingDegree_le_iff_of_isOriented isOriented_doubleStarS]
    intro v
    rw [htot v]
    rcases v with (_ | i) | (_ | j)
    · rw [SimpleGraph.degree_doubleStar_inl_none]
    · rw [SimpleGraph.degree_doubleStar_inl_some]; decide
    · rw [SimpleGraph.degree_doubleStar_inr_none]
    · rw [SimpleGraph.degree_doubleStar_inr_some]; decide
  · have hle := le_maxUnderlyingDegree_of_isOriented isOriented_doubleStarS (.inl none)
    rwa [htot (.inl none), SimpleGraph.degree_doubleStar_inl_none] at hle

end DoubleStarS

/-! ### 3. Non-Containment `doubleStarS ⊈ paley7` and Strict Semidegree Threshold -/

section NonContainment

/-- The balanced antidirected double-star `doubleStarS` does not embed as a copy into `paley7`:
normalizing the image of the central arc to `0 → 1` via `paley7AffineIso` maps the two out-leaves
into `N⁺(0) \ {1} = {2, 4}` and the two in-leaves into `N⁻(1) \ {0} = {4, 6}`, forcing a collision
at `4`. -/
theorem not_containsCopy_doubleStarS_paley7 : ¬ doubleStarS.ContainsCopy paley7 := by
  intro hcopy
  obtain ⟨φ₀⟩ := Digraph.containsCopy_iff.mp hcopy
  let α : ZMod 7 := φ₀ (.inl none)
  let β : ZMod 7 := φ₀ (.inr none)
  have hab : paley7.Adj α β := φ₀.map_adj (.inl ⟨rfl, rfl⟩)
  have hu : β - α ∈ paley7Residues := (paley7_adj α β).mp hab
  let φ : doubleStarS.Copy paley7 := (Digraph.Copy.ofIso (paley7AffineIso α hu)).comp φ₀
  have hφa : φ (.inl none) = 0 := by
    simp [φ, α]
  have hφb : φ (.inr none) = 1 := by
    have hadd : α + (β - α) = β := add_sub_cancel α β
    simpa [φ, hadd] using paley7AffineIso_apply_add α hu
  have hout : ∀ i : Fin 2, φ (.inl (some i)) ∈ ({2, 4} : Set (ZMod 7)) := fun i ↦ by
    rw [← outNeighborSet_paley7_zero_diff_one]
    refine ⟨?_, ?_⟩
    · rw [Digraph.mem_outNeighborSet_iff, ← hφa]
      exact φ.map_adj (.inr (.inl ⟨i, rfl, rfl⟩))
    · rw [Set.mem_singleton_iff, ← hφb]
      exact φ.injective.ne Sum.inl_ne_inr
  have hin : ∀ j : Fin 2, φ (.inr (some j)) ∈ ({4, 6} : Set (ZMod 7)) := fun j ↦ by
    rw [← inNeighborSet_paley7_one_diff_zero]
    refine ⟨?_, ?_⟩
    · rw [Digraph.mem_inNeighborSet_iff, ← hφb]
      exact φ.map_adj (.inr (.inr ⟨j, rfl, rfl⟩))
    · rw [Set.mem_singleton_iff, ← hφa]
      exact φ.injective.ne Sum.inr_ne_inl
  have hu_four : ∃ i : Fin 2, φ (.inl (some i)) = 4 := by
    rcases hout 0 with h0 | h0
    · rcases hout 1 with h1 | h1
      · exact absurd (φ.injective (h0.trans h1.symm)) (by decide)
      · exact ⟨1, h1⟩
    · exact ⟨0, h0⟩
  have hv_four : ∃ j : Fin 2, φ (.inr (some j)) = 4 := by
    rcases hin 0 with h0 | h0
    · exact ⟨0, h0⟩
    · rcases hin 1 with h1 | h1
      · exact ⟨1, h1⟩
      · exact absurd (φ.injective (h0.trans h1.symm)) (by decide)
  obtain ⟨i, hi⟩ := hu_four
  obtain ⟨j, hj⟩ := hv_four
  exact Sum.inl_ne_inr (φ.injective (hi.trans hj.symm))

/-- Strict half-arc semidegree and pseudo-semidegree threshold on `paley7` relative to
`doubleStarS`: `δ⁰(paley7) = δ̄⁰(paley7) = 3 > 5 / 2 = |E(doubleStarS)| / 2`. -/
theorem paley7_semidegree_gt_half_arcCount_doubleStarS :
    (paley7.minSemidegree : ℝ) = 3 ∧
      (minPseudoSemidegree paley7 : ℝ) = 3 ∧
      (doubleStarS.arcCount : ℝ) / 2 = 5 / 2 ∧
      (doubleStarS.arcCount : ℝ) / 2 < (paley7.minSemidegree : ℝ) ∧
      (doubleStarS.arcCount : ℝ) / 2 < (minPseudoSemidegree paley7 : ℝ) := by
  rw [minSemidegree_paley7, minPseudoSemidegree_paley7, arcCount_doubleStarS]
  norm_num

end NonContainment

/-! ### 4. Minimality of Host Order Seven for `doubleStarS` -/

section OrderMinimality

/-- Every oriented graph `D` on at most `6` vertices satisfying
`(5 : ℝ) / 2 < (minPseudoSemidegree D : ℝ)` contains a copy of `doubleStarS`. -/
theorem containsCopy_doubleStarS_of_card_le_six {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hcard : Fintype.card V ≤ 6)
    (hpsemi : (5 : ℝ) / 2 < (minPseudoSemidegree D : ℝ)) :
    doubleStarS.ContainsCopy D := by
  classical
  have hgt2_real : (2 : ℝ) < (minPseudoSemidegree D : ℝ) := by linarith
  have hgt2 : 2 < minPseudoSemidegree D := by exact_mod_cast hgt2_real
  have h3 : 3 ≤ minPseudoSemidegree D := by omega
  obtain ⟨x, y, hxy⟩ := minPseudoSemidegree_pos_iff.mp (by omega : 0 < minPseudoSemidegree D)
  have hsum_le : ∀ v : V, D.outDegree v + D.inDegree v ≤ 5 := fun v ↦ by
    have hlt : D.toSimpleGraphInclusive.degree v < Fintype.card V :=
      D.toSimpleGraphInclusive.degree_lt_card_verts v
    rw [degree_toSimpleGraphInclusive_eq_totalDegree hD v, Digraph.totalDegree_def] at hlt
    omega
  have hnot_both : ∀ v : V, ¬ (0 < D.outDegree v ∧ 0 < D.inDegree v) := fun v ⟨hp, hm⟩ ↦ by
    have h1 := h3.trans (minPseudoSemidegree_le_outDegree_of_pos hp)
    have h2 := h3.trans (minPseudoSemidegree_le_inDegree_of_pos hm)
    have hsum := hsum_le v
    omega
  let outX : Finset V := Finset.univ.filter fun w ↦ D.Adj x w
  let inY : Finset V := Finset.univ.filter fun u ↦ D.Adj u y
  have hcard_outX : 3 ≤ #outX := by
    have hx_pos : 0 < D.outDegree x := Digraph.outDegree_pos_iff.mpr ⟨y, hxy⟩
    have hle := h3.trans (minPseudoSemidegree_le_outDegree_of_pos hx_pos)
    rwa [Digraph.outDegree_eq_card_filter] at hle
  have hcard_inY : 3 ≤ #inY := by
    have hy_pos : 0 < D.inDegree y := Digraph.inDegree_pos_iff.mpr ⟨x, hxy⟩
    have hle := h3.trans (minPseudoSemidegree_le_inDegree_of_pos hy_pos)
    rwa [Digraph.inDegree_eq_card_filter] at hle
  have hdisj : Disjoint inY outX := by
    refine Finset.disjoint_left.mpr fun z hzin hzout ↦ ?_
    have hz_zy : D.Adj z y := (Finset.mem_filter.mp hzin).2
    have hz_xz : D.Adj x z := (Finset.mem_filter.mp hzout).2
    exact hnot_both z ⟨Digraph.outDegree_pos_iff.mpr ⟨y, hz_zy⟩,
      Digraph.inDegree_pos_iff.mpr ⟨x, hz_xz⟩⟩
  have hy_mem : y ∈ outX := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩
  have hx_mem : x ∈ inY := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxy⟩
  have herase_y : 1 < #(outX.erase y) := by
    have hcard_er := Finset.card_erase_of_mem hy_mem
    omega
  have herase_x : 1 < #(inY.erase x) := by
    have hcard_er := Finset.card_erase_of_mem hx_mem
    omega
  obtain ⟨u₀, u₁, hu₀, hu₁, hu_ne⟩ := Finset.one_lt_card_iff.mp herase_y
  obtain ⟨v₀, v₁, hv₀, hv₁, hv_ne⟩ := Finset.one_lt_card_iff.mp herase_x
  obtain ⟨hu₀_ne_y, hu₀_mem⟩ := Finset.mem_erase.mp hu₀
  obtain ⟨hu₁_ne_y, hu₁_mem⟩ := Finset.mem_erase.mp hu₁
  obtain ⟨hv₀_ne_x, hv₀_mem⟩ := Finset.mem_erase.mp hv₀
  obtain ⟨hv₁_ne_x, hv₁_mem⟩ := Finset.mem_erase.mp hv₁
  let f : Option (Fin 2) ⊕ Option (Fin 2) → V
    | .inl none => x
    | .inr none => y
    | .inl (some i) => if i = 0 then u₀ else u₁
    | .inr (some j) => if j = 0 then v₀ else v₁
  have hside : ∀ p : Option (Fin 2) ⊕ Option (Fin 2),
      (p = .inl none ∨ ∃ j : Fin 2, p = .inr (some j)) ↔ f p ∈ inY := by
    intro p
    rcases p with (_ | i) | (_ | j)
    · exact iff_of_true (.inl rfl) hx_mem
    · refine iff_of_false (by simp) fun hmem ↦ Finset.disjoint_left.mp hdisj hmem ?_
      fin_cases i <;> simpa [f]
    · exact iff_of_false (by simp) fun hmem ↦ Finset.disjoint_left.mp hdisj hmem hy_mem
    · refine iff_of_true (.inr ⟨j, rfl⟩) ?_
      fin_cases j <;> simpa [f]
  have hinj : Injective f := by
    intro p q hpq
    by_cases hp : p = .inl none ∨ ∃ j : Fin 2, p = .inr (some j)
    · have hq : q = .inl none ∨ ∃ j : Fin 2, q = .inr (some j) :=
        (hside q).mpr (hpq ▸ (hside p).mp hp)
      rcases hp with rfl | ⟨j, rfl⟩ <;> rcases hq with rfl | ⟨j', rfl⟩
      · rfl
      · exfalso
        fin_cases j'
        · exact hv₀_ne_x hpq.symm
        · exact hv₁_ne_x hpq.symm
      · exfalso
        fin_cases j
        · exact hv₀_ne_x hpq
        · exact hv₁_ne_x hpq
      · congr 2
        fin_cases j <;> fin_cases j' <;> simp_all [f]
    · have hq : ¬ (q = .inl none ∨ ∃ j : Fin 2, q = .inr (some j)) := fun hq ↦
        hp ((hside p).mpr (hpq.symm ▸ (hside q).mp hq))
      have hp' : p = .inr none ∨ ∃ i : Fin 2, p = .inl (some i) := by
        rcases p with (_ | i) | (_ | j)
        · exact absurd (.inl rfl) hp
        · exact .inr ⟨i, rfl⟩
        · exact .inl rfl
        · exact absurd (.inr ⟨j, rfl⟩) hp
      have hq' : q = .inr none ∨ ∃ i : Fin 2, q = .inl (some i) := by
        rcases q with (_ | i) | (_ | j)
        · exact absurd (.inl rfl) hq
        · exact .inr ⟨i, rfl⟩
        · exact .inl rfl
        · exact absurd (.inr ⟨j, rfl⟩) hq
      rcases hp' with rfl | ⟨i, rfl⟩ <;> rcases hq' with rfl | ⟨i', rfl⟩
      · rfl
      · exfalso
        fin_cases i'
        · exact hu₀_ne_y hpq.symm
        · exact hu₁_ne_y hpq.symm
      · exfalso
        fin_cases i
        · exact hu₀_ne_y hpq
        · exact hu₁_ne_y hpq
      · congr 2
        fin_cases i <;> fin_cases i' <;> simp_all [f]
  refine Digraph.containsCopy_iff.mpr ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  intro a b hab
  rcases (doubleStarS_adj a b).mp hab with ⟨rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
  · exact hxy
  · fin_cases i
    · exact (Finset.mem_filter.mp hu₀_mem).2
    · exact (Finset.mem_filter.mp hu₁_mem).2
  · fin_cases j
    · exact (Finset.mem_filter.mp hv₀_mem).2
    · exact (Finset.mem_filter.mp hv₁_mem).2

/-- Seven is the smallest possible order of an oriented graph `D` satisfying
`(5 : ℝ) / 2 < (minPseudoSemidegree D : ℝ)` and `¬ doubleStarS.ContainsCopy D`. -/
theorem seven_le_card_of_not_containsCopy_doubleStarS {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hpsemi : (5 : ℝ) / 2 < (minPseudoSemidegree D : ℝ))
    (hnot : ¬ doubleStarS.ContainsCopy D) :
    7 ≤ Fintype.card V := by
  by_contra hlt
  exact hnot (containsCopy_doubleStarS_of_card_le_six hD (by omega) hpsemi)

/-- Non-vacuity witness for `containsCopy_doubleStarS_of_card_le_six`: the oriented complete
bipartite graph $K_{3,3}^{\to}$ on `Fin 6` (`i.val < 3 ∧ 3 ≤ j.val`) is oriented, has order `6`,
and satisfies `minPseudoSemidegree = 3 > 5 / 2`. -/
theorem exists_fin_six_oriented_psemi_gt_five_halves :
    ∃ D : Digraph (Fin 6),
      D.IsOriented ∧ Fintype.card (Fin 6) ≤ 6 ∧
        minPseudoSemidegree D = 3 ∧
        (5 : ℝ) / 2 < (minPseudoSemidegree D : ℝ) ∧
        doubleStarS.ContainsCopy D := by
  let D : Digraph (Fin 6) := ⟨fun i j ↦ i.val < 3 ∧ 3 ≤ j.val⟩
  let : DecidableRel D.Adj := fun i j ↦ inferInstanceAs (Decidable (i.val < 3 ∧ 3 ≤ j.val))
  have hD : D.IsOriented :=
    Digraph.isOriented_iff.mpr fun _ _ hij hji ↦ by omega
  have harc : 0 < D.arcCount :=
    Digraph.arcCount_pos_iff.mpr ⟨0, 3, by decide⟩
  have hout0 : D.outDegree 0 = 3 := by
    rw [Digraph.outDegree_eq_card_filter]; decide
  have hpsemi3 : minPseudoSemidegree D = 3 := by
    apply le_antisymm
    · exact (minPseudoSemidegree_le_outDegree_of_pos (v := 0) (by omega)).trans_eq hout0
    · rw [le_minPseudoSemidegree_iff harc]
      intro v
      rw [Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
      fin_cases v <;> decide
  have hgt : (5 : ℝ) / 2 < (minPseudoSemidegree D : ℝ) := by
    rw [hpsemi3]; norm_num
  exact ⟨D, hD, by simp, hpsemi3, hgt,
    containsCopy_doubleStarS_of_card_le_six hD (by simp) hgt⟩

end OrderMinimality

/-! ### 5. Disjoint Unions `paley7Union` of `paley7` -/

section DisjointUnions

/-- The disjoint union `H_t` of `t` copies of `paley7`, on vertex type `Fin t × ZMod 7`. -/
def paley7Union (t : ℕ) : Digraph (Fin t × ZMod 7) :=
  Digraph.disjointCopies (Fin t) paley7

/-- Definitional unfolding of `paley7Union`. -/
theorem paley7Union_def (t : ℕ) :
    paley7Union t = Digraph.disjointCopies (Fin t) paley7 := rfl

/-- Adjacency characterization for `paley7Union`. -/
@[simp, grind =] theorem paley7Union_adj (t : ℕ) (p q : Fin t × ZMod 7) :
    (paley7Union t).Adj p q ↔ p.1 = q.1 ∧ paley7.Adj p.2 q.2 := .rfl

/-- Decidable adjacency instance for `paley7Union`. -/
instance instDecidableRelPaley7UnionAdj (t : ℕ) : DecidableRel (paley7Union t).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 = q.1 ∧ paley7.Adj p.2 q.2))

/-- For every `t : ℕ`, `paley7Union t` is an oriented digraph. -/
theorem isOriented_paley7Union (t : ℕ) : (paley7Union t).IsOriented :=
  Digraph.isOriented_iff.mpr fun _ _ hpq hqp ↦
    isTournament_paley7.isOriented.not_adj_symm hpq.2 hqp.2

/-- Every copy of `paley7` in `paley7Union t` is `3`-regular, so `paley7Union t` is `3`-regular for
every `t : ℕ`. -/
theorem isRegularOfDegree_paley7Union (t : ℕ) : (paley7Union t).IsRegularOfDegree 3 := by
  rw [Digraph.isRegularOfDegree_iff]
  rintro ⟨i, x⟩
  refine ⟨?_, ?_⟩
  · rw [Digraph.outDegree_eq_ncard, ← isRegularOfDegree_paley7.outDegree_eq x,
      Digraph.outDegree_eq_ncard,
      ← Set.ncard_image_of_injective (paley7.outNeighborSet x) (Prod.mk_right_injective i)]
    congr 1
    ext ⟨j, y⟩
    simp [eq_comm, and_comm]
  · rw [Digraph.inDegree_eq_ncard, ← isRegularOfDegree_paley7.inDegree_eq x,
      Digraph.inDegree_eq_ncard,
      ← Set.ncard_image_of_injective (paley7.inNeighborSet x) (Prod.mk_right_injective i)]
    congr 1
    ext ⟨j, y⟩
    simp [eq_comm, and_comm]

/-- Because `doubleStarS` is connected and omits `paley7`, `paley7Union t` contains no copy of
`doubleStarS` for every `t : ℕ`. -/
theorem not_containsCopy_doubleStarS_paley7Union (t : ℕ) :
    ¬ doubleStarS.ContainsCopy (paley7Union t) := by
  intro hcopy
  obtain ⟨f⟩ := Digraph.containsCopy_iff.mp hcopy
  let i₀ : Fin t := (f (.inl none)).1
  have hrib : (f (.inr none)).1 = i₀ :=
    ((paley7Union_adj t _ _).mp (f.map_adj (.inl ⟨rfl, rfl⟩))).1.symm
  have hfst : ∀ x : Option (Fin 2) ⊕ Option (Fin 2), (f x).1 = i₀ := by
    intro x
    rcases x with (_ | i) | (_ | j)
    · rfl
    · exact ((paley7Union_adj t _ _).mp (f.map_adj (.inr (.inl ⟨i, rfl, rfl⟩)))).1.symm
    · exact hrib
    · exact ((paley7Union_adj t _ _).mp (f.map_adj (.inr (.inr ⟨j, rfl, rfl⟩)))).1.trans hrib
  let g : doubleStarS.Copy paley7 :=
    { toHom := ⟨fun x ↦ (f x).2, fun huv ↦ ((paley7Union_adj t _ _).mp (f.map_adj huv)).2⟩
      injective' := fun x y hxy ↦ f.injective (Prod.ext ((hfst x).trans (hfst y).symm) hxy) }
  exact not_containsCopy_doubleStarS_paley7 (Digraph.containsCopy_iff.mpr ⟨g⟩)

/-- For `1 ≤ t`, `paley7Union t` has minimum semidegree `3`. -/
theorem minSemidegree_paley7Union {t : ℕ} (ht : 1 ≤ t) : (paley7Union t).minSemidegree = 3 := by
  have : Nonempty (Fin t × ZMod 7) := ⟨(⟨0, ht⟩, 0)⟩
  exact minSemidegree_eq_of_isRegularOfDegree (isRegularOfDegree_paley7Union t)

/-- For `1 ≤ t`, `paley7Union t` has minimum pseudo-semidegree `3`. -/
theorem minPseudoSemidegree_paley7Union {t : ℕ} (ht : 1 ≤ t) :
    minPseudoSemidegree (paley7Union t) = 3 := by
  have : Nonempty (Fin t × ZMod 7) := ⟨(⟨0, ht⟩, 0)⟩
  exact minPseudoSemidegree_eq_of_isRegularOfDegree (by decide) (isRegularOfDegree_paley7Union t)

/-- For `1 ≤ t`, the ratio `Δ(doubleStarS) / |V(paley7Union t)|` equals `3 / (7 * t)`. -/
theorem degree_ratio_paley7Union {t : ℕ} (ht : 1 ≤ t) :
    (maxUnderlyingDegree doubleStarS : ℝ) / (Fintype.card (Fin t × ZMod 7) : ℝ) =
      3 / (7 * (t : ℝ)) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ht)
  have hcard : (Fintype.card (Fin t × ZMod 7) : ℝ) = 7 * (t : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    push_cast
    ring
  rw [maxUnderlyingDegree_doubleStarS, Nat.cast_ofNat,
    div_eq_div_iff (hcard ▸ mul_ne_zero (by norm_num) ht0) (mul_ne_zero (by norm_num) ht0),
    hcard]

/-- Combined degree and ratio summary for `paley7Union t` (`1 ≤ t`):
`δ⁰(paley7Union t) = δ̄⁰(paley7Union t) = 3 > 5 / 2 = |E(doubleStarS)| / 2` and
`Δ(doubleStarS) / |V(paley7Union t)| = 3 / (7 * t)`. -/
theorem paley7Union_semidegree_gt_half_arcCount_doubleStarS {t : ℕ} (ht : 1 ≤ t) :
    ((paley7Union t).minSemidegree : ℝ) = 3 ∧
      (minPseudoSemidegree (paley7Union t) : ℝ) = 3 ∧
      (doubleStarS.arcCount : ℝ) / 2 < ((paley7Union t).minSemidegree : ℝ) ∧
      (doubleStarS.arcCount : ℝ) / 2 < (minPseudoSemidegree (paley7Union t) : ℝ) ∧
      (maxUnderlyingDegree doubleStarS : ℝ) / (Fintype.card (Fin t × ZMod 7) : ℝ) =
        3 / (7 * (t : ℝ)) := by
  rw [minSemidegree_paley7Union ht, minPseudoSemidegree_paley7Union ht, arcCount_doubleStarS,
    degree_ratio_paley7Union ht]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

/-- As `t → ∞`, the relative maximum degree `Δ(doubleStarS) / |V(paley7Union t)|` tends to `0`. -/
theorem tendsto_degree_ratio_paley7Union :
    Filter.Tendsto
      (fun t : ℕ ↦
        (maxUnderlyingDegree doubleStarS : ℝ) / (Fintype.card (Fin t × ZMod 7) : ℝ))
      Filter.atTop (nhds 0) := by
  refine (tendsto_const_div_atTop_nhds_zero_nat (3 / 7 : ℝ)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  rw [degree_ratio_paley7Union ht]
  ring

/-- Whenever `2 ≤ t`, `paley7Union t` has disconnected components and is not a tournament. -/
theorem not_isTournament_paley7Union {t : ℕ} (ht : 2 ≤ t) :
    ¬ (paley7Union t).IsTournament := by
  intro hT
  let p₀ : Fin t × ZMod 7 := (⟨0, by omega⟩, 0)
  let p₁ : Fin t × ZMod 7 := (⟨1, by omega⟩, 0)
  have hfst_ne : p₀.1 ≠ p₁.1 := fun h ↦ by
    have h01 : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hne : p₀ ≠ p₁ := fun h ↦ hfst_ne (congrArg Prod.fst h)
  rcases hT.adj_or_adj hne with hp | hp
  · exact hfst_ne ((paley7Union_adj t p₀ p₁).mp hp).1
  · exact hfst_ne.symm ((paley7Union_adj t p₁ p₀).mp hp).1

end DisjointUnions

end Papers.arxiv_2610_02390
