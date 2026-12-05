module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ketan M. Patel, "Graph-theoretic
   determination of massless modes in latticized theory-space models", arXiv:2604.20138 (v2),
   https://arxiv.org/abs/2604.20138, DOI: https://doi.org/10.1007/JHEP10(2026)201. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20138.DulmageMendelsohnProfile
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Data.Matrix.Basis

/-!
# Radiative Neutrino Mass Model and Appendix A Analysis

This module formalizes Section 6 Fig. 3 (`\label{fig:neutrino}`) and Appendix A
(`\label{app:nu_model}`, Eqs. `(21)`–`(29)`) of Ketan M. Patel, *Graph-theoretic determination of
massless modes in latticized theory-space models* (`arXiv:2604.20138v2`), under standard Lean
axioms:

1. **Neutrino theory-space graph (`neutrinoGraph`)**: balanced bipartite graph on `Fin 8 ⊕ Fin 8`,
   `ν(G) = 5` (refuting the Section 6 prose typo `ν(G) = 3`), generic `masslessModeCount = 3`,
   and DM sets `ℰ_L = {0..5}`, `𝒪_L = {6, 7}`, `𝒰_L = ∅`, `ℰ_R = {0, 1, 2, 6, 7}`,
   `𝒪_R = {3, 4, 5}`, `𝒰_R = ∅`.
2. **Tree-level mass matrix (`neutrinoTreeMassMatrix`)**: Eqs. `(21)`–`(25)` support on
   `neutrinoGraph`, `rank = 5`, `3` massless modes, and explicit zero-mode bases.
3. **Universal 1-loop massless neutrino (`m_{ν1} = 0`)**: for any `μ_ν` and `M_N`, `rank M ≤ 7`
   and `1 ≤ masslessModeCount M`.
4. **Exact 2-zero-mode degeneracy of Eqs. `(22)`–`(27)`**: for `M_N^{(0)}` with `W_N ≠ 0, t_N ≠ 0`,
   any unitary SVD `(U_{NL}, U_{NR}, m_N)` (unconditionally inhabited via real SVD) and any loop
   function `B_0(M_X^2, m_{Nk}^2)`, column `3` of `δM_N^{(0)}` vanishes off row `3`, forcing
   `rank M ≤ 6` and `2 ≤ masslessModeCount M` (generally and at Eq. `(28)`).
5. **Sharpness and minimal repair**: `rank M = 7` and `masslessModeCount M = 1` iff the
   `(0..2) × (3..4)` subblock of `M_N` has a nonzero `2 × 2` minor.

## Main declarations

- `neutrinoGraph`, `isBalancedBipartite_neutrinoGraph`, `neutrinoGraph_matchingNumber`,
  `neutrinoGraph_matchingNumber_ne_three`, `neutrinoGraph_dm_sets`,
  `neutrinoGraph_masslessModeCount_of_matching_ne_zero`
- `neutrinoYukawa`, `neutrinoYukawaPrime`, `neutrinoBareHeavyMass`, `blockNeutrinoMassMatrix`,
  `neutrinoTreeMassMatrix`, `neutrinoOneLoopDelta`, `neutrinoOneLoopMassMatrix`
- `blockNeutrinoMassMatrix_tree_rank_and_masslessModeCount`,
  `neutrinoTreeMassMatrix_rank_and_masslessModeCount`, `blockNeutrinoMassMatrix_tree_zeroMode_basis`
- `blockNeutrinoMassMatrix_rank_le_seven_and_one_le_masslessModeCount`
- `exists_unitary_diag_neutrinoBareHeavyMass`, `neutrinoOneLoopDelta_col_three_eq_zero`,
  `blockNeutrinoMassMatrix_oneLoop_rank_le_six_and_two_le_masslessModeCount`,
  `neutrinoBenchmark_rank_le_six_and_two_le_masslessModeCount`
- `blockNeutrinoMassMatrix_rank_eq_seven_of_subblock_minor_ne_zero`,
  `blockNeutrinoMassMatrix_rank_le_six_of_subblock_minors_eq_zero`,
  `neutrinoBenchmark_repaired_rank_seven_and_one_masslessMode`

## Source correspondence

Corresponds to `matching_v2.tex`, Section 6 (`\label{fig:neutrino}`, Fig. 3)
and Appendix A (`\label{app:nu_model}`, Eqs. `(21)`–`(29)`), under standard Lean axioms.
Formalization notes on the Section 6 `ν(G) = 3` vs. `5` prose typo and the Appendix A
Eqs. `(22)`–`(29)` two-zero-mode degeneracy are recorded in `README.md`.
-/

public section

namespace Papers.arxiv_2604_20138

open Finset Matrix Module SimpleGraph

section NeutrinoGraph

private def neutrinoEdgeBool (i j : Fin 8) : Bool :=
  (i == 0 && j == 4) || (i == 1 && j == 3) || (i == 2 && j == 5) ||
  (i == 3 && j == 3) || (i == 3 && j == 4) || (i == 4 && j == 4) ||
  (i == 5 && j == 5) || (i == 6 && j == 0) || (i == 6 && j == 2) ||
  (i == 6 && j == 6) || (i == 7 && j == 1) || (i == 7 && j == 3) ||
  (i == 7 && j == 7)

/-- The `16`-vertex balanced bipartite theory-space graph `neutrinoGraph` of Section 6, Fig. 3
(`\label{fig:neutrino}`), connecting left fields `l_{1..8}` to right fields `r_{1..8}`. -/
def neutrinoGraph : SimpleGraph (Fin 8 ⊕ Fin 8) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => neutrinoEdgeBool i j = true
    | Sum.inr j, Sum.inl i => neutrinoEdgeBool i j = true
    | Sum.inl _, Sum.inl _ | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

private def neutrinoAdjBool (u v : Fin 8 ⊕ Fin 8) : Bool := match u, v with
  | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i => neutrinoEdgeBool i j
  | _, _ => false

private lemma neutrinoGraph_adj_iff_bool (u v : Fin 8 ⊕ Fin 8) :
    neutrinoGraph.Adj u v ↔ neutrinoAdjBool u v = true := by
  cases u <;> cases v <;> simp [neutrinoGraph, neutrinoAdjBool]

private instance instDecidableRelNeutrinoGraphAdj : DecidableRel neutrinoGraph.Adj :=
  fun u v ↦ decidable_of_iff (neutrinoAdjBool u v = true) (neutrinoGraph_adj_iff_bool u v).symm

@[simp, grind =]
lemma neutrinoGraph_adj_inl_inr (i j : Fin 8) :
    neutrinoGraph.Adj (Sum.inl i) (Sum.inr j) ↔
      (i = 0 ∧ j = 4) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 5) ∨
      (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 4) ∨
      (i = 5 ∧ j = 5) ∨ (i = 6 ∧ j = 0) ∨ (i = 6 ∧ j = 2) ∨
      (i = 6 ∧ j = 6) ∨ (i = 7 ∧ j = 1) ∨ (i = 7 ∧ j = 3) ∨
      (i = 7 ∧ j = 7) := by
  change neutrinoEdgeBool i j = true ↔ _
  simp only [neutrinoEdgeBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

@[simp, grind =]
lemma neutrinoGraph_adj_inr_inl (j i : Fin 8) :
    neutrinoGraph.Adj (Sum.inr j) (Sum.inl i) ↔ neutrinoGraph.Adj (Sum.inl i) (Sum.inr j) :=
  SimpleGraph.adj_comm neutrinoGraph (Sum.inr j) (Sum.inl i)

@[simp]
lemma neutrinoGraph_not_adj_inl_inl (i₁ i₂ : Fin 8) :
    ¬ neutrinoGraph.Adj (Sum.inl i₁) (Sum.inl i₂) := id

@[simp]
lemma neutrinoGraph_not_adj_inr_inr (j₁ j₂ : Fin 8) :
    ¬ neutrinoGraph.Adj (Sum.inr j₁) (Sum.inr j₂) := id

/-- `neutrinoGraph` is a balanced bipartite graph on `Fin 8 ⊕ Fin 8`. -/
theorem isBalancedBipartite_neutrinoGraph : IsBalancedBipartite neutrinoGraph :=
  isBalancedBipartite_iff.mpr ⟨neutrinoGraph_not_adj_inl_inl, neutrinoGraph_not_adj_inr_inr⟩

/-- The explicit `5`-edge maximum matching `{(0,4), (3,3), (5,5), (6,6), (7,1)}` in Fig. 3. -/
def neutrinoMatching : Fin 8 ⊕ Fin 8 → Option (Fin 8 ⊕ Fin 8)
  | Sum.inl 0 => some (Sum.inr 4) | Sum.inl 3 => some (Sum.inr 3)
  | Sum.inl 5 => some (Sum.inr 5) | Sum.inl 6 => some (Sum.inr 6)
  | Sum.inl 7 => some (Sum.inr 1) | Sum.inr 1 => some (Sum.inl 7)
  | Sum.inr 3 => some (Sum.inl 3) | Sum.inr 4 => some (Sum.inl 0)
  | Sum.inr 5 => some (Sum.inl 5) | Sum.inr 6 => some (Sum.inl 6)
  | _ => none

lemma neutrinoMatching_def :
    neutrinoMatching = fun v ↦ match v with
      | Sum.inl 0 => some (Sum.inr 4) | Sum.inl 3 => some (Sum.inr 3)
      | Sum.inl 5 => some (Sum.inr 5) | Sum.inl 6 => some (Sum.inr 6)
      | Sum.inl 7 => some (Sum.inr 1) | Sum.inr 1 => some (Sum.inl 7)
      | Sum.inr 3 => some (Sum.inl 3) | Sum.inr 4 => some (Sum.inl 0)
      | Sum.inr 5 => some (Sum.inl 5) | Sum.inr 6 => some (Sum.inl 6)
      | _ => none := by
  funext v; cases v with | inl i => fin_cases i <;> rfl | inr j => fin_cases j <;> rfl

/-- `neutrinoMatching` is a valid partial-involution matching of `neutrinoGraph`. -/
theorem neutrinoMatching_isMatchOn :
    neutrinoGraph.IsMatchOn Finset.univ neutrinoMatching := by
  rw [isMatchOn_def]
  refine ⟨fun u v huv ↦ ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩, fun u v huv ↦ ?_⟩
  · rcases u with i | j <;> rcases v with i' | j'
    · fin_cases i <;> simp [neutrinoMatching] at huv
    · fin_cases i <;> fin_cases j' <;> simp [neutrinoMatching] at huv <;> decide
    · fin_cases j <;> fin_cases i' <;> simp [neutrinoMatching] at huv <;> decide
    · fin_cases j <;> simp [neutrinoMatching] at huv
  · rcases u with i | j <;> rcases v with i' | j'
    · fin_cases i <;> simp [neutrinoMatching] at huv
    · fin_cases i <;> fin_cases j' <;> simp_all [neutrinoMatching]
    · fin_cases j <;> fin_cases i' <;> simp_all [neutrinoMatching]
    · fin_cases j <;> simp [neutrinoMatching] at huv

/-- `neutrinoMatching` matches `10` vertices (`5` edges). -/
theorem matchedOn_neutrinoMatching : matchedOn Finset.univ neutrinoMatching = 10 := by
  rw [matchedOn_def]; decide

private lemma neutrinoVertexCover_isVertexCover :
    neutrinoGraph.IsVertexCover
      (({Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inl 6, Sum.inl 7} :
        Finset (Fin 8 ⊕ Fin 8)) : Set (Fin 8 ⊕ Fin 8)) := by
  intro u v huv; rcases u with i | j <;> rcases v with i' | j'
  · exact absurd huv (neutrinoGraph_not_adj_inl_inl i i')
  · fin_cases i <;> fin_cases j' <;> simp at huv ⊢
  · fin_cases j <;> fin_cases i' <;> simp at huv ⊢
  · exact absurd huv (neutrinoGraph_not_adj_inr_inr j j')

/-- The matching number of `neutrinoGraph` is `5` (Fig. 3 caption). -/
theorem neutrinoGraph_matchingNumber : neutrinoGraph.matchingNumber = 5 := by
  have hle_max : 10 ≤ neutrinoGraph.maxMatchedOn Finset.univ := by
    rw [← matchedOn_neutrinoMatching]
    exact matchedOn_le_maxMatchedOn neutrinoMatching_isMatchOn
  rw [maxMatchedOn_univ_eq_two_mul_matchingNumber] at hle_max
  have hle_cov : (neutrinoGraph.matchingNumber : ℕ∞) ≤ 5 := by
    refine (matchingNumber_le_vertexCoverNum neutrinoGraph).trans ?_
    refine neutrinoVertexCover_isVertexCover.vertexCoverNum_le.trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    have hcard : ({Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inl 6, Sum.inl 7} :
        Finset (Fin 8 ⊕ Fin 8)).card = 5 := by decide
    rw [hcard]; rfl
  have hle5 : neutrinoGraph.matchingNumber ≤ 5 := by exact_mod_cast hle_cov
  omega

/-- `neutrinoMatching` attains the maximum matched-vertex count on `neutrinoGraph`. -/
theorem neutrinoMatching_isMax :
    matchedOn Finset.univ neutrinoMatching = neutrinoGraph.maxMatchedOn Finset.univ := by
  rw [matchedOn_neutrinoMatching, maxMatchedOn_univ_eq_two_mul_matchingNumber,
    neutrinoGraph_matchingNumber]

/-- **Source discrepancy witness (`matching_v2.tex`, Section 6)**: `neutrinoGraph.matchingNumber
≠ 3`,
while `8 - ν(G) = 3`. -/
theorem neutrinoGraph_matchingNumber_ne_three :
    neutrinoGraph.matchingNumber ≠ 3 ∧ 8 - neutrinoGraph.matchingNumber = 3 := by
  rw [neutrinoGraph_matchingNumber]; decide

private lemma det_eq_prod_diag_of_lowerTriangular {n : ℕ} {K : Type*} [CommRing K]
    (B : Matrix (Fin n) (Fin n) K) (hB : ∀ i j : Fin n, i < j → B i j = 0) :
    B.det = ∏ i : Fin n, B i i := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ
    have hlt : ∃ i : Fin n, σ i < i := by
      by_contra hall; push Not at hall
      have hsum : ∑ i : Fin n, (σ i).val = ∑ i : Fin n, i.val :=
        Equiv.sum_comp σ (fun i : Fin n ↦ i.val)
      have heq : ∀ i ∈ (Finset.univ : Finset (Fin n)), i.val = (σ i).val :=
        (Finset.sum_eq_sum_iff_of_le fun i _ ↦ show i.val ≤ (σ i).val from hall i).mp hsum.symm
      apply hσ; ext i; exact (heq i (Finset.mem_univ i)).symm
    obtain ⟨i, hi⟩ := hlt
    have hprod : (∏ j : Fin n, B (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hB (σ i) i hi)
    rw [hprod, smul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ 1))

/-- **Zariski-generic massless mode count for `neutrinoGraph`**: over any field `K`, there is a
nonzero polynomial in the edge couplings off whose vanishing locus `rank = 5` and
`masslessModeCount = 3`. -/
theorem neutrinoGraph_exists_generic_couplings_masslessModeCount_eq (K : Type*) [Field K] :
    ∃ P : MvPolynomial (Fin 8 × Fin 8) K, P ≠ 0 ∧
      (∀ μ : Fin 8 → Fin 8 → K, MvPolynomial.eval (fun p : Fin 8 × Fin 8 ↦ μ p.1 p.2) P ≠ 0 →
        (weightedBiadjMatrix neutrinoGraph μ).rank = 5 ∧
          masslessModeCount (weightedBiadjMatrix neutrinoGraph μ) = 3) ∧
      (Infinite K → ∃ μ : Fin 8 → Fin 8 → K,
        MvPolynomial.eval (fun p : Fin 8 × Fin 8 ↦ μ p.1 p.2) P ≠ 0) := by
  obtain ⟨P, hP, hgen, hinf⟩ :=
    exists_generic_couplings_masslessModeCount_eq K isBalancedBipartite_neutrinoGraph
  refine ⟨P, hP, fun μ hμ ↦ ?_, hinf⟩
  have h := hgen μ hμ; rwa [neutrinoGraph_matchingNumber, Fintype.card_fin] at h

private lemma isOddReachable_one {V : Type*} {G : SimpleGraph V} {m : V → Option V}
    (u : V) {v : V} (hmu : m u = none) (hadj : G.Adj u v) (hmuv : m u ≠ some v) :
    IsOddReachable (G := G) m v := by
  rw [isOddReachable_iff]
  exact ⟨u, .cons hadj .nil, hmu, Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj]),
    ⟨hmuv, trivial⟩, ⟨0, rfl⟩⟩

private lemma isEvenReachable_two {V : Type*} {G : SimpleGraph V} {m : V → Option V}
    (u w : V) {v : V} (hmu : m u = none) (h1 : G.Adj u w) (h2 : G.Adj w v)
    (huv : u ≠ v) (hmuw : m u ≠ some w) (hmwv : m w = some v) :
    IsEvenReachable (G := G) m v := by
  rw [isEvenReachable_iff]
  exact ⟨u, .cons h1 (.cons h2 .nil), hmu,
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj h2]))
      (by simp [G.ne_of_adj h1, huv]), ⟨hmuw, hmwv, trivial⟩, ⟨1, rfl⟩⟩

/-- **Exact Dulmage–Mendelsohn partition of `neutrinoGraph`**: for any maximum matching `m`,
`ℰ_L = {0..5}`, `𝒪_L = {6, 7}`, `𝒰_L = ∅`, `ℰ_R = {0, 1, 2, 6, 7}`, `𝒪_R = {3, 4, 5}`, `𝒰_R = ∅`. -/
theorem neutrinoGraph_dm_sets {m : Fin 8 ⊕ Fin 8 → Option (Fin 8 ⊕ Fin 8)}
    (hm : neutrinoGraph.IsMatchOn Finset.univ m)
    (hmax : matchedOn Finset.univ m = neutrinoGraph.maxMatchedOn Finset.univ) :
    dmEvenL (G := neutrinoGraph) m = {0, 1, 2, 3, 4, 5} ∧
      dmOddL (G := neutrinoGraph) m = {6, 7} ∧ dmUnreachableL (G := neutrinoGraph) m = ∅ ∧
      dmEvenR (G := neutrinoGraph) m = {0, 1, 2, 6, 7} ∧
      dmOddR (G := neutrinoGraph) m = {3, 4, 5} ∧ dmUnreachableR (G := neutrinoGraph) m = ∅ := by
  obtain ⟨hEO, hOU, hUE, _, hindep⟩ := dm_partition_disjoint_and_indep
    isBalancedBipartite_neutrinoGraph.isBipartite neutrinoMatching_isMatchOn neutrinoMatching_isMax
  obtain ⟨hEm, hOm, hUm⟩ := hindep hm hmax
  let Eset : Finset (Fin 8 ⊕ Fin 8) :=
    {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5,
     Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 6, Sum.inr 7}
  let Oset : Finset (Fin 8 ⊕ Fin 8) :=
    {Sum.inl 6, Sum.inl 7, Sum.inr 3, Sum.inr 4, Sum.inr 5}
  have hE_mem : ∀ v ∈ Eset, v ∈ dmEven (G := neutrinoGraph) neutrinoMatching := by
    intro v hv; rw [mem_dmEven]
    simp only [Eset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isEvenReachable_two (Sum.inl 4) (Sum.inr 4) rfl (by decide) (by decide)
        (by decide) (by decide) rfl
    · exact isEvenReachable_of_none rfl
    · exact isEvenReachable_of_none rfl
    · exact isEvenReachable_two (Sum.inl 1) (Sum.inr 3) rfl (by decide) (by decide)
        (by decide) (by decide) rfl
    · exact isEvenReachable_of_none rfl
    · exact isEvenReachable_two (Sum.inl 2) (Sum.inr 5) rfl (by decide) (by decide)
        (by decide) (by decide) rfl
    · exact isEvenReachable_of_none rfl
    · exact isEvenReachable_two (Sum.inr 7) (Sum.inl 7) rfl (by decide) (by decide)
        (by decide) (by decide) rfl
    · exact isEvenReachable_of_none rfl
    · exact isEvenReachable_two (Sum.inr 0) (Sum.inl 6) rfl (by decide) (by decide)
        (by decide) (by decide) rfl
    · exact isEvenReachable_of_none rfl
  have hO_mem : ∀ v ∈ Oset, v ∈ dmOdd (G := neutrinoGraph) neutrinoMatching := by
    intro v hv; rw [mem_dmOdd]
    simp only [Oset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact isOddReachable_one (Sum.inr 0) rfl (by decide) (by decide)
    · exact isOddReachable_one (Sum.inr 7) rfl (by decide) (by decide)
    · exact isOddReachable_one (Sum.inl 1) rfl (by decide) (by decide)
    · exact isOddReachable_one (Sum.inl 4) rfl (by decide) (by decide)
    · exact isOddReachable_one (Sum.inl 2) rfl (by decide) (by decide)
  have hEO_cov : ∀ v : Fin 8 ⊕ Fin 8, v ∈ Eset ∨ v ∈ Oset := by
    intro v; cases v with | inl i => fin_cases i <;> decide | inr j => fin_cases j <;> decide
  have hE_of_m : ∀ v : Fin 8 ⊕ Fin 8, v ∈ dmEven (G := neutrinoGraph) m ↔ v ∈ Eset := fun v ↦ by
    rw [hEm]
    exact ⟨fun hvE ↦ (hEO_cov v).resolve_right fun hvO ↦
      Finset.disjoint_left.mp hEO hvE (hO_mem v hvO), fun hvE ↦ hE_mem v hvE⟩
  have hO_of_m : ∀ v : Fin 8 ⊕ Fin 8, v ∈ dmOdd (G := neutrinoGraph) m ↔ v ∈ Oset := fun v ↦ by
    rw [hOm]
    exact ⟨fun hvO ↦ (hEO_cov v).symm.resolve_right fun hvE ↦
      Finset.disjoint_left.mp hEO (hE_mem v hvE) hvO, fun hvO ↦ hO_mem v hvO⟩
  have hU_of_m : ∀ v : Fin 8 ⊕ Fin 8, v ∉ dmUnreachable (G := neutrinoGraph) m := fun v hvU ↦ by
    rw [hUm] at hvU
    rcases hEO_cov v with hvE | hvO
    · exact Finset.disjoint_left.mp hUE hvU (hE_mem v hvE)
    · exact Finset.disjoint_left.mp hOU (hO_mem v hvO) hvU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; rw [mem_dmEvenL, ← mem_dmEven, hE_of_m]; fin_cases i <;> decide
  · ext i; rw [mem_dmOddL, ← mem_dmOdd, hO_of_m]; fin_cases i <;> decide
  · ext i; simp only [mem_dmUnreachableL, Finset.notMem_empty, iff_false]
    rw [← mem_dmUnreachable]; exact hU_of_m (Sum.inl i)
  · ext j; rw [mem_dmEvenR, ← mem_dmEven, hE_of_m]; fin_cases j <;> decide
  · ext j; rw [mem_dmOddR, ← mem_dmOdd, hO_of_m]; fin_cases j <;> decide
  · ext j; simp only [mem_dmUnreachableR, Finset.notMem_empty, iff_false]
    rw [← mem_dmUnreachable]; exact hU_of_m (Sum.inr j)

private lemma neutrinoGraph_rank_and_localization_of_supported {K : Type*} [Field K]
    {A : Matrix (Fin 8) (Fin 8) K} (hsupp : IsSupportedOnBipartite neutrinoGraph A)
    (h04 : A 0 4 ≠ 0) (h33 : A 3 3 ≠ 0) (h55 : A 5 5 ≠ 0)
    (h66 : A 6 6 ≠ 0) (h71 : A 7 1 ≠ 0) :
    A.rank = 5 ∧ masslessModeCount A = 3 ∧
      (∀ r ∈ masslessModeSpace A, ∀ j : Fin 8, r j ≠ 0 →
        j ∈ ({0, 1, 2, 6, 7} : Finset (Fin 8))) ∧
      (∀ l ∈ leftMasslessModeSpace A, ∀ i : Fin 8, l i ≠ 0 →
        i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 8))) := by
  have hle : A.rank ≤ 5 := by
    rw [← neutrinoGraph_matchingNumber]
    exact rank_le_matchingNumber isBalancedBipartite_neutrinoGraph hsupp
  let f : Fin 5 → Fin 8 := ![0, 3, 5, 6, 7]
  let g : Fin 5 → Fin 8 := ![4, 3, 5, 6, 1]
  have hsupp0 : ∀ i j : Fin 8, ¬ neutrinoGraph.Adj (Sum.inl i) (Sum.inr j) → A i j = 0 :=
    fun i j hn ↦ by by_contra hne; exact hn ((isSupportedOnBipartite_iff.mp hsupp) i j hne)
  have hB_low : ∀ a b : Fin 5, a < b → (A.submatrix f g) a b = 0 := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | exact hsupp0 _ _ (by decide)
  have hdet5 : (A.submatrix f g).det ≠ 0 := by
    rw [det_eq_prod_diag_of_lowerTriangular _ hB_low, Fin.prod_univ_five]
    simp only [Matrix.submatrix_apply, f, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h04 h33) h55) h66) h71
  have hsub_rank : (A.submatrix f g).rank = 5 := by simpa using Matrix.rank_of_det_ne_zero hdet5
  have hrank : A.rank = 5 := le_antisymm hle (hsub_rank ▸ Matrix.rank_submatrix_le A f g)
  have hcount : masslessModeCount A = 3 := by
    rw [masslessModeCount_eq_card_sub_rank, Fintype.card_fin, hrank]
  obtain ⟨hEL, hOL, hUL, hER, hOR, hUR⟩ :=
    neutrinoGraph_dm_sets neutrinoMatching_isMatchOn neutrinoMatching_isMax
  let fEO : Fin 3 → Fin 8 := ![0, 3, 5]
  let gOR : Fin 3 → Fin 8 := ![4, 3, 5]
  have hfEO : ∀ t : Fin 3, fEO t ∈ dmEvenL (G := neutrinoGraph) neutrinoMatching := by
    rw [hEL]; intro t; fin_cases t <;> decide
  have hgOR : Set.range gOR = (dmOddR (G := neutrinoGraph) neutrinoMatching : Set (Fin 8)) := by
    rw [hOR]; ext j
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; fin_cases t <;> decide, fun hj ↦ ?_⟩
    rcases hj with rfl | rfl | rfl
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  have hdetEO : (A.submatrix fEO gOR).det ≠ 0 := by
    have hlow : ∀ a b : Fin 3, a < b → (A.submatrix fEO gOR) a b = 0 := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact hsupp0 _ _ (by decide)
    rw [det_eq_prod_diag_of_lowerTriangular _ hlow, Fin.prod_univ_three]
    simp only [Matrix.submatrix_apply, fEO, gOR, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    exact mul_ne_zero (mul_ne_zero h04 h33) h55
  let fOL : Fin 2 → Fin 8 := ![6, 7]
  let gER : Fin 2 → Fin 8 := ![6, 1]
  have hgER : ∀ t : Fin 2, gER t ∈ dmEvenR (G := neutrinoGraph) neutrinoMatching := by
    rw [hER]; intro t; fin_cases t <;> decide
  have hfOL : Set.range fOL = (dmOddL (G := neutrinoGraph) neutrinoMatching : Set (Fin 8)) := by
    rw [hOL]; ext i
    simp only [Set.mem_range, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨t, ht⟩ ↦ by subst ht; fin_cases t <;> decide, fun hi ↦ ?_⟩
    rcases hi with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  have hdetOE : (A.submatrix fOL gER).det ≠ 0 := by
    have hlow : ∀ a b : Fin 2, a < b → (A.submatrix fOL gER) a b = 0 := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first | exact absurd hab (by decide) | exact hsupp0 _ _ (by decide)
    rw [det_eq_prod_diag_of_lowerTriangular _ hlow, Fin.prod_univ_two]
    simp only [Matrix.submatrix_apply, fOL, gER, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_ne_zero h66 h71
  have hdetU : (A.submatrix (Fin.elim0 : Fin 0 → Fin 8) (Fin.elim0 : Fin 0 → Fin 8)).det ≠ 0 := by
    simp
  have hgUR : Set.range (Fin.elim0 : Fin 0 → Fin 8) =
      (dmUnreachableR (G := neutrinoGraph) neutrinoMatching : Set (Fin 8)) := by rw [hUR]; ext; simp
  have hfUL : Set.range (Fin.elim0 : Fin 0 → Fin 8) =
      (dmUnreachableL (G := neutrinoGraph) neutrinoMatching : Set (Fin 8)) := by rw [hUL]; ext; simp
  refine ⟨hrank, hcount, fun r hr j hrj ↦ ?_, fun l hl i hli ↦ ?_⟩
  · rw [← hER]
    exact masslessMode_support_subset_evenR isBalancedBipartite_neutrinoGraph
      neutrinoMatching_isMatchOn neutrinoMatching_isMax hsupp hfEO hgOR hdetEO
      (fun t ↦ Fin.elim0 t) hgUR hdetU hr j hrj
  · rw [← hEL]
    exact leftMasslessMode_support_subset_evenL isBalancedBipartite_neutrinoGraph
      neutrinoMatching_isMatchOn neutrinoMatching_isMax hsupp hgER hfOL hdetOE
      (fun t ↦ Fin.elim0 t) hfUL hdetU hl i hli

/-- **Explicit generic-coupling sufficiency for `neutrinoGraph`**: whenever the five matching-edge
entries `μ 0 4, μ 3 3, μ 5 5, μ 6 6, μ 7 1` are nonzero, `rank = 5`, `masslessModeCount = 3`,
right zero-modes lie in `{0, 1, 2, 6, 7}`, and left zero-modes lie in `{0, 1, 2, 3, 4, 5}`. -/
theorem neutrinoGraph_masslessModeCount_of_matching_ne_zero {K : Type*} [Field K]
    {μ : Fin 8 → Fin 8 → K}
    (h04 : μ 0 4 ≠ 0) (h33 : μ 3 3 ≠ 0) (h55 : μ 5 5 ≠ 0) (h66 : μ 6 6 ≠ 0) (h71 : μ 7 1 ≠ 0) :
    let A := weightedBiadjMatrix neutrinoGraph μ
    A.rank = 5 ∧ masslessModeCount A = 3 ∧
      (∀ r ∈ masslessModeSpace A, ∀ j : Fin 8, r j ≠ 0 →
        j ∈ ({0, 1, 2, 6, 7} : Finset (Fin 8))) ∧
      (∀ l ∈ leftMasslessModeSpace A, ∀ i : Fin 8, l i ≠ 0 →
        i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 8))) :=
  neutrinoGraph_rank_and_localization_of_supported
    (weightedBiadjMatrix_isSupportedOnBipartite neutrinoGraph μ)
    (by simpa [weightedBiadjMatrix_apply] using h04)
    (by simpa [weightedBiadjMatrix_apply] using h33)
    (by simpa [weightedBiadjMatrix_apply] using h55)
    (by simpa [weightedBiadjMatrix_apply] using h66)
    (by simpa [weightedBiadjMatrix_apply] using h71)

end NeutrinoGraph

section AppendixAMatrices

variable {K : Type*}

/-- The `3 × 5` neutrino Yukawa matrix `y_ν` in Eq. `(22)`. -/
def neutrinoYukawa [Zero K] (y1 y2 y3 : K) : Matrix (Fin 3) (Fin 5) K :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then y1 else if i = 1 ∧ j = 0 then y2
    else if i = 2 ∧ j = 2 then y3 else 0

lemma neutrinoYukawa_def [Zero K] (y1 y2 y3 : K) :
    neutrinoYukawa y1 y2 y3 = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then y1 else if i = 1 ∧ j = 0 then y2
      else if i = 2 ∧ j = 2 then y3 else 0 := by rfl

@[simp, grind =]
lemma neutrinoYukawa_apply [Zero K] (y1 y2 y3 : K) (i : Fin 3) (j : Fin 5) :
    neutrinoYukawa y1 y2 y3 i j =
      if i = 0 ∧ j = 1 then y1 else if i = 1 ∧ j = 0 then y2
      else if i = 2 ∧ j = 2 then y3 else 0 := by rfl

/-- The `5 × 3` singlet-neutrino Yukawa matrix `y_ν'` in Eq. `(22)`. -/
def neutrinoYukawaPrime [Zero K] (yp1 yp2 yp3 : K) : Matrix (Fin 5) (Fin 3) K :=
  Matrix.of fun i j ↦
    if i = 3 ∧ j = 0 then yp1 else if i = 3 ∧ j = 2 then yp2
    else if i = 4 ∧ j = 1 then yp3 else 0

lemma neutrinoYukawaPrime_def [Zero K] (yp1 yp2 yp3 : K) :
    neutrinoYukawaPrime yp1 yp2 yp3 = Matrix.of fun i j ↦
      if i = 3 ∧ j = 0 then yp1 else if i = 3 ∧ j = 2 then yp2
      else if i = 4 ∧ j = 1 then yp3 else 0 := by rfl

@[simp, grind =]
lemma neutrinoYukawaPrime_apply [Zero K] (yp1 yp2 yp3 : K) (i : Fin 5) (j : Fin 3) :
    neutrinoYukawaPrime yp1 yp2 yp3 i j =
      if i = 3 ∧ j = 0 then yp1 else if i = 3 ∧ j = 2 then yp2
      else if i = 4 ∧ j = 1 then yp3 else 0 := by rfl

/-- The `5 × 5` tree-level vectorlike fermion mass matrix `M_N^{(0)}` in Eq. `(22)`. -/
def neutrinoBareHeavyMass [Zero K] [Mul K] (WN tN : K) : Matrix (Fin 5) (Fin 5) K :=
  Matrix.of fun i j ↦
    if i = j then WN else if (i = 0 ∧ j = 1) ∨ (i = 4 ∧ j = 0) then WN * tN else 0

lemma neutrinoBareHeavyMass_def [Zero K] [Mul K] (WN tN : K) :
    neutrinoBareHeavyMass WN tN = Matrix.of fun i j ↦
      if i = j then WN else if (i = 0 ∧ j = 1) ∨ (i = 4 ∧ j = 0) then WN * tN else 0 := by rfl

@[simp, grind =]
lemma neutrinoBareHeavyMass_apply [Zero K] [Mul K] (WN tN : K) (i j : Fin 5) :
    neutrinoBareHeavyMass WN tN i j =
      if i = j then WN else if (i = 0 ∧ j = 1) ∨ (i = 4 ∧ j = 0) then WN * tN else 0 := by rfl

/-- Explicit basis decomposition `M_N^{(0)} = W_N • (1 + t_N • (E_{0,1} + E_{4,0}))`. -/
lemma neutrinoBareHeavyMass_eq_smul_add [Semiring K] (WN tN : K) :
    neutrinoBareHeavyMass WN tN =
      WN • (1 + tN • (Matrix.single (0 : Fin 5) (1 : Fin 5) (1 : K) +
        Matrix.single (4 : Fin 5) (0 : Fin 5) (1 : K))) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The `8 × 8` block neutrino mass matrix `ℳ_ν = [[0_{3×3}, μ_ν], [μ_ν', M_N]]` in Eq. `(23)`. -/
def blockNeutrinoMassMatrix [Zero K]
    (μν : Matrix (Fin 3) (Fin 5) K) (μν' : Matrix (Fin 5) (Fin 3) K)
    (MN : Matrix (Fin 5) (Fin 5) K) : Matrix (Fin 8) (Fin 8) K :=
  Matrix.of fun i j ↦
    if hi : i.val < 3 then
      if hj : j.val < 3 then 0 else μν ⟨i.val, hi⟩ ⟨j.val - 3, by omega⟩
    else
      if hj : j.val < 3 then μν' ⟨i.val - 3, by omega⟩ ⟨j.val, hj⟩
      else MN ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩

lemma blockNeutrinoMassMatrix_def [Zero K]
    (μν : Matrix (Fin 3) (Fin 5) K) (μν' : Matrix (Fin 5) (Fin 3) K)
    (MN : Matrix (Fin 5) (Fin 5) K) :
    blockNeutrinoMassMatrix μν μν' MN = Matrix.of fun i j ↦
      if hi : i.val < 3 then
        if hj : j.val < 3 then 0 else μν ⟨i.val, hi⟩ ⟨j.val - 3, by omega⟩
      else
        if hj : j.val < 3 then μν' ⟨i.val - 3, by omega⟩ ⟨j.val, hj⟩
        else MN ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩ := by rfl

@[simp]
lemma blockNeutrinoMassMatrix_apply [Zero K]
    (μν : Matrix (Fin 3) (Fin 5) K) (μν' : Matrix (Fin 5) (Fin 3) K)
    (MN : Matrix (Fin 5) (Fin 5) K) (i j : Fin 8) :
    blockNeutrinoMassMatrix μν μν' MN i j =
      if hi : i.val < 3 then
        if hj : j.val < 3 then 0 else μν ⟨i.val, hi⟩ ⟨j.val - 3, by omega⟩
      else
        if hj : j.val < 3 then μν' ⟨i.val - 3, by omega⟩ ⟨j.val, hj⟩
        else MN ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩ := by rfl

lemma blockNeutrinoMassMatrix_castAdd_castAdd [Zero K]
    (μν : Matrix (Fin 3) (Fin 5) K) (μν' : Matrix (Fin 5) (Fin 3) K)
    (MN : Matrix (Fin 5) (Fin 5) K) (a b : Fin 3) :
    blockNeutrinoMassMatrix μν μν' MN (Fin.castAdd 5 a) (Fin.castAdd 5 b) = 0 := by
  simp [Fin.castAdd, a.isLt, b.isLt]

lemma blockNeutrinoMassMatrix_castAdd_natAdd [Zero K]
    (μν : Matrix (Fin 3) (Fin 5) K) (μν' : Matrix (Fin 5) (Fin 3) K)
    (MN : Matrix (Fin 5) (Fin 5) K) (a : Fin 3) (b : Fin 5) :
    blockNeutrinoMassMatrix μν μν' MN (Fin.castAdd 5 a) (Fin.natAdd 3 b) = μν a b := by
  have hb : ¬ (3 + b.val < 3) := by omega
  simp [Fin.castAdd, Fin.natAdd, a.isLt, hb]

lemma blockNeutrinoMassMatrix_natAdd_castAdd [Zero K]
    (μν : Matrix (Fin 3) (Fin 5) K) (μν' : Matrix (Fin 5) (Fin 3) K)
    (MN : Matrix (Fin 5) (Fin 5) K) (a : Fin 5) (b : Fin 3) :
    blockNeutrinoMassMatrix μν μν' MN (Fin.natAdd 3 a) (Fin.castAdd 5 b) = μν' a b := by
  have ha : ¬ (3 + a.val < 3) := by omega
  simp [Fin.castAdd, Fin.natAdd, ha, b.isLt]

lemma blockNeutrinoMassMatrix_natAdd_natAdd [Zero K]
    (μν : Matrix (Fin 3) (Fin 5) K) (μν' : Matrix (Fin 5) (Fin 3) K)
    (MN : Matrix (Fin 5) (Fin 5) K) (a b : Fin 5) :
    blockNeutrinoMassMatrix μν μν' MN (Fin.natAdd 3 a) (Fin.natAdd 3 b) = MN a b := by
  have ha : ¬ (3 + a.val < 3) := by omega
  have hb : ¬ (3 + b.val < 3) := by omega
  simp [Fin.natAdd, ha, hb]

/-- The tree-level `8 × 8` neutrino mass matrix `ℳ_ν^{(0)}` of Eqs. `(21)`–`(25)`. -/
noncomputable def neutrinoTreeMassMatrix (v vS : ℝ)
    (y1 y2 y3 yp1 yp2 yp3 WN tN : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  blockNeutrinoMassMatrix
    (((v / Real.sqrt 2 : ℝ) : ℂ) • neutrinoYukawa y1 y2 y3)
    (((vS / Real.sqrt 2 : ℝ) : ℂ) • neutrinoYukawaPrime yp1 yp2 yp3)
    (neutrinoBareHeavyMass WN tN)

lemma neutrinoTreeMassMatrix_def (v vS : ℝ) (y1 y2 y3 yp1 yp2 yp3 WN tN : ℂ) :
    neutrinoTreeMassMatrix v vS y1 y2 y3 yp1 yp2 yp3 WN tN =
      blockNeutrinoMassMatrix
        (((v / Real.sqrt 2 : ℝ) : ℂ) • neutrinoYukawa y1 y2 y3)
        (((vS / Real.sqrt 2 : ℝ) : ℂ) • neutrinoYukawaPrime yp1 yp2 yp3)
        (neutrinoBareHeavyMass WN tN) := by rfl

@[simp]
lemma neutrinoTreeMassMatrix_apply (v vS : ℝ)
    (y1 y2 y3 yp1 yp2 yp3 WN tN : ℂ) (i j : Fin 8) :
    neutrinoTreeMassMatrix v vS y1 y2 y3 yp1 yp2 yp3 WN tN i j =
      blockNeutrinoMassMatrix
        (((v / Real.sqrt 2 : ℝ) : ℂ) • neutrinoYukawa y1 y2 y3)
        (((vS / Real.sqrt 2 : ℝ) : ℂ) • neutrinoYukawaPrime yp1 yp2 yp3)
        (neutrinoBareHeavyMass WN tN) i j := by rfl

/-- The 1-loop radiative correction `δM_N^{(0)}` to `M_N^{(0)}` from Eq. `(26)`. -/
noncomputable def neutrinoOneLoopDelta (gX q : ℝ)
    (UNL UNR : Matrix (Fin 5) (Fin 5) ℂ) (mN : Fin 5 → ℝ)
    (B0Val : Fin 5 → ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j ↦
    ((gX ^ 2 * q ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
      ∑ k : Fin 5, UNL i k * star (UNR j k) * (mN k : ℂ) * B0Val k

lemma neutrinoOneLoopDelta_def (gX q : ℝ)
    (UNL UNR : Matrix (Fin 5) (Fin 5) ℂ) (mN : Fin 5 → ℝ) (B0Val : Fin 5 → ℂ) :
    neutrinoOneLoopDelta gX q UNL UNR mN B0Val = Matrix.of fun i j ↦
      ((gX ^ 2 * q ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
        ∑ k : Fin 5, UNL i k * star (UNR j k) * (mN k : ℂ) * B0Val k := by rfl

@[simp, grind =]
lemma neutrinoOneLoopDelta_apply (gX q : ℝ)
    (UNL UNR : Matrix (Fin 5) (Fin 5) ℂ) (mN : Fin 5 → ℝ)
    (B0Val : Fin 5 → ℂ) (i j : Fin 5) :
    neutrinoOneLoopDelta gX q UNL UNR mN B0Val i j =
      ((gX ^ 2 * q ^ 2 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
        ∑ k : Fin 5, UNL i k * star (UNR j k) * (mN k : ℂ) * B0Val k := by rfl

/-- The full 1-loop `8 × 8` neutrino mass matrix `ℳ_ν` of Eqs. `(23)`–`(26)`. -/
noncomputable def neutrinoOneLoopMassMatrix
    (μν : Matrix (Fin 3) (Fin 5) ℂ) (μν' : Matrix (Fin 5) (Fin 3) ℂ)
    (WN tN gX q : ℝ) (UNL UNR : Matrix (Fin 5) (Fin 5) ℂ)
    (mN : Fin 5 → ℝ) (B0Val : Fin 5 → ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  blockNeutrinoMassMatrix μν μν'
    (neutrinoBareHeavyMass (WN : ℂ) (tN : ℂ) + neutrinoOneLoopDelta gX q UNL UNR mN B0Val)

lemma neutrinoOneLoopMassMatrix_def
    (μν : Matrix (Fin 3) (Fin 5) ℂ) (μν' : Matrix (Fin 5) (Fin 3) ℂ)
    (WN tN gX q : ℝ) (UNL UNR : Matrix (Fin 5) (Fin 5) ℂ)
    (mN : Fin 5 → ℝ) (B0Val : Fin 5 → ℂ) :
    neutrinoOneLoopMassMatrix μν μν' WN tN gX q UNL UNR mN B0Val =
      blockNeutrinoMassMatrix μν μν'
        (neutrinoBareHeavyMass (WN : ℂ) (tN : ℂ) +
          neutrinoOneLoopDelta gX q UNL UNR mN B0Val) := by rfl

@[simp]
lemma neutrinoOneLoopMassMatrix_apply
    (μν : Matrix (Fin 3) (Fin 5) ℂ) (μν' : Matrix (Fin 5) (Fin 3) ℂ)
    (WN tN gX q : ℝ) (UNL UNR : Matrix (Fin 5) (Fin 5) ℂ)
    (mN : Fin 5 → ℝ) (B0Val : Fin 5 → ℂ) (i j : Fin 8) :
    neutrinoOneLoopMassMatrix μν μν' WN tN gX q UNL UNR mN B0Val i j =
      blockNeutrinoMassMatrix μν μν'
        (neutrinoBareHeavyMass (WN : ℂ) (tN : ℂ) +
          neutrinoOneLoopDelta gX q UNL UNR mN B0Val) i j := by rfl

end AppendixAMatrices

section TreeLevelAnalysis

variable {K : Type*}

/-- Any tree-level matrix `blockNeutrinoMassMatrix (neutrinoYukawa ...) (neutrinoYukawaPrime ...)
(neutrinoBareHeavyMass ...)` is supported on `neutrinoGraph`. -/
theorem blockNeutrinoMassMatrix_tree_isSupportedOnBipartite [Semiring K]
    (μ1 μ2 μ3 μp1 μp2 μp3 WN tN : K) :
    IsSupportedOnBipartite neutrinoGraph
      (blockNeutrinoMassMatrix (neutrinoYukawa μ1 μ2 μ3)
        (neutrinoYukawaPrime μp1 μp2 μp3) (neutrinoBareHeavyMass WN tN)) := by
  rw [isSupportedOnBipartite_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- `neutrinoTreeMassMatrix` is supported on `neutrinoGraph`. -/
theorem neutrinoTreeMassMatrix_isSupportedOnBipartite (v vS : ℝ)
    (y1 y2 y3 yp1 yp2 yp3 WN tN : ℂ) :
    IsSupportedOnBipartite neutrinoGraph
      (neutrinoTreeMassMatrix v vS y1 y2 y3 yp1 yp2 yp3 WN tN) := by
  rw [neutrinoTreeMassMatrix_def, isSupportedOnBipartite_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- **Tree-level rank and massless mode count (`matching_v2.tex`, Appendix A)**: whenever `μ1,
WN, μp3`
are nonzero, the tree-level mass matrix has `rank = 5` and `masslessModeCount = 3`, with right
zero-modes in `{0, 1, 2, 6, 7}` and left zero-modes in `{0, 1, 2, 3, 4, 5}`. -/
theorem blockNeutrinoMassMatrix_tree_rank_and_masslessModeCount [Field K]
    {μ1 μ2 μ3 μp1 μp2 μp3 WN tN : K} (hμ1 : μ1 ≠ 0) (hWN : WN ≠ 0) (hμp3 : μp3 ≠ 0) :
    let M := blockNeutrinoMassMatrix (neutrinoYukawa μ1 μ2 μ3)
      (neutrinoYukawaPrime μp1 μp2 μp3) (neutrinoBareHeavyMass WN tN)
    M.rank = 5 ∧ masslessModeCount M = 3 ∧
      (∀ r ∈ masslessModeSpace M, ∀ j : Fin 8, r j ≠ 0 →
        j ∈ ({0, 1, 2, 6, 7} : Finset (Fin 8))) ∧
      (∀ l ∈ leftMasslessModeSpace M, ∀ i : Fin 8, l i ≠ 0 →
        i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 8))) := by
  intro M
  exact neutrinoGraph_rank_and_localization_of_supported
    (blockNeutrinoMassMatrix_tree_isSupportedOnBipartite μ1 μ2 μ3 μp1 μp2 μp3 WN tN)
    (by simpa [M] using hμ1) (by simpa [M] using hWN) (by simpa [M] using hWN)
    (by simpa [M] using hWN) (by simpa [M] using hμp3)

/-- Specialization of `blockNeutrinoMassMatrix_tree_rank_and_masslessModeCount` to
`neutrinoTreeMassMatrix` over `ℂ`. -/
theorem neutrinoTreeMassMatrix_rank_and_masslessModeCount {v vS : ℝ}
    {y1 y2 y3 yp1 yp2 yp3 WN tN : ℂ}
    (hv : v ≠ 0) (hvS : vS ≠ 0) (hy1 : y1 ≠ 0) (hyp3 : yp3 ≠ 0) (hWN : WN ≠ 0) :
    let M := neutrinoTreeMassMatrix v vS y1 y2 y3 yp1 yp2 yp3 WN tN
    M.rank = 5 ∧ masslessModeCount M = 3 ∧
      (∀ r ∈ masslessModeSpace M, ∀ j : Fin 8, r j ≠ 0 →
        j ∈ ({0, 1, 2, 6, 7} : Finset (Fin 8))) ∧
      (∀ l ∈ leftMasslessModeSpace M, ∀ i : Fin 8, l i ≠ 0 →
        i ∈ ({0, 1, 2, 3, 4, 5} : Finset (Fin 8))) := by
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hμ1 : ((v / Real.sqrt 2 : ℝ) : ℂ) * y1 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hv hsqrt2)) hy1
  have hμp3 : ((vS / Real.sqrt 2 : ℝ) : ℂ) * yp3 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hvS hsqrt2)) hyp3
  have hsmul1 : (((v / Real.sqrt 2 : ℝ) : ℂ) • neutrinoYukawa y1 y2 y3) =
      neutrinoYukawa (((v / Real.sqrt 2 : ℝ) : ℂ) * y1)
        (((v / Real.sqrt 2 : ℝ) : ℂ) * y2) (((v / Real.sqrt 2 : ℝ) : ℂ) * y3) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsmul2 : (((vS / Real.sqrt 2 : ℝ) : ℂ) • neutrinoYukawaPrime yp1 yp2 yp3) =
      neutrinoYukawaPrime (((vS / Real.sqrt 2 : ℝ) : ℂ) * yp1)
        (((vS / Real.sqrt 2 : ℝ) : ℂ) * yp2) (((vS / Real.sqrt 2 : ℝ) : ℂ) * yp3) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [neutrinoTreeMassMatrix_def, hsmul1, hsmul2]
  exact blockNeutrinoMassMatrix_tree_rank_and_masslessModeCount hμ1 hWN hμp3

/-- Explicit right and left zero-mode basis vectors of the tree-level mass matrix. -/
theorem blockNeutrinoMassMatrix_tree_zeroMode_basis [CommRing K]
    (μ1 μ2 μ3 μp1 μp2 μp3 WN tN : K) :
    let M := blockNeutrinoMassMatrix (neutrinoYukawa μ1 μ2 μ3)
      (neutrinoYukawaPrime μp1 μp2 μp3) (neutrinoBareHeavyMass WN tN)
    (![WN, 0, 0, 0, 0, 0, -μp1, 0] ∈ masslessModeSpace M ∧
      ![0, WN, 0, 0, 0, 0, 0, -μp3] ∈ masslessModeSpace M ∧
      ![0, 0, WN, 0, 0, 0, -μp2, 0] ∈ masslessModeSpace M) ∧
    (![WN, 0, 0, 0, -μ1, 0, 0, 0] ∈ leftMasslessModeSpace M ∧
      ![0, WN, 0, -μ2, μ2 * tN, 0, 0, 0] ∈ leftMasslessModeSpace M ∧
      ![0, 0, WN, 0, 0, -μ3, 0, 0] ∈ leftMasslessModeSpace M) := by
  intro M
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [mem_masslessModeSpace_iff]; ext i; fin_cases i <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  · rw [mem_masslessModeSpace_iff]; ext i; fin_cases i <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  · rw [mem_masslessModeSpace_iff]; ext i; fin_cases i <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  · rw [mem_leftMasslessModeSpace_iff]; ext j; fin_cases j <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
  · rw [mem_leftMasslessModeSpace_iff]; ext j; fin_cases j <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; all_goals ring
  · rw [mem_leftMasslessModeSpace_iff]; ext j; fin_cases j <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring

end TreeLevelAnalysis

section UniversalOneLoopMassless

variable {K : Type*}

/-- **Universal 1-loop at-least-one-massless-neutrino theorem (`m_{ν1} = 0`, Eq. `(29)`)**: for any
`μν` and any `5 × 5` matrix `MN` over a field `K`, `M.rank ≤ 7` and `1 ≤ masslessModeCount M`. -/
theorem blockNeutrinoMassMatrix_rank_le_seven_and_one_le_masslessModeCount [Field K]
    (μν : Matrix (Fin 3) (Fin 5) K) (yp1 yp2 yp3 : K) (MN : Matrix (Fin 5) (Fin 5) K) :
    let M := blockNeutrinoMassMatrix μν (neutrinoYukawaPrime yp1 yp2 yp3) MN
    M.rank ≤ 7 ∧ 1 ≤ masslessModeCount M ∧
      (∃ r ∈ masslessModeSpace M, r ≠ 0 ∧ ∀ j : Fin 8, r j ≠ 0 → j = 0 ∨ j = 2) := by
  intro M
  have hker : ∃ r ∈ masslessModeSpace M, r ≠ 0 ∧ ∀ j : Fin 8, r j ≠ 0 → j = 0 ∨ j = 2 := by
    by_cases hzero : yp1 = 0 ∧ yp2 = 0
    · refine ⟨![1, 0, 0, 0, 0, 0, 0, 0], ?_, ?_, ?_⟩
      · rw [mem_masslessModeSpace_iff]; ext i; fin_cases i <;>
          simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_eight, hzero.1, hzero.2]
      · intro h; have h0 := congrFun h 0; simp at h0
      · intro j hj; fin_cases j <;> simp at hj ⊢
    · refine ⟨![yp2, 0, -yp1, 0, 0, 0, 0, 0], ?_, ?_, ?_⟩
      · rw [mem_masslessModeSpace_iff]; ext i; fin_cases i <;>
          simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]; ring
      · intro h; apply hzero
        have h0 := congrFun h 0; have h2 := congrFun h 2
        dsimp at h0 h2; rw [neg_eq_zero] at h2; exact ⟨h2, h0⟩
      · intro j hj; fin_cases j <;> simp at hj ⊢
  obtain ⟨r, hr_mem, hr_ne, hr_supp⟩ := hker
  have hpos : 0 < masslessModeCount M := by
    rw [masslessModeCount_def]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨r, hr_mem⟩,
      fun h ↦ hr_ne (congrArg Subtype.val h)⟩
  have hnull := masslessModeCount_add_rank M
  rw [Fintype.card_fin] at hnull
  exact ⟨by omega, by omega, r, hr_mem, hr_ne, hr_supp⟩

/-- Specialization of `blockNeutrinoMassMatrix_rank_le_seven_and_one_le_masslessModeCount` to
`neutrinoOneLoopMassMatrix`. -/
theorem neutrinoOneLoopMassMatrix_one_le_masslessModeCount
    (μν : Matrix (Fin 3) (Fin 5) ℂ) (yp1 yp2 yp3 : ℂ)
    (WN tN gX q : ℝ) (UNL UNR : Matrix (Fin 5) (Fin 5) ℂ)
    (mN : Fin 5 → ℝ) (B0Val : Fin 5 → ℂ) :
    let M := neutrinoOneLoopMassMatrix μν (neutrinoYukawaPrime yp1 yp2 yp3)
      WN tN gX q UNL UNR mN B0Val
    M.rank ≤ 7 ∧ 1 ≤ masslessModeCount M := by
  have h := blockNeutrinoMassMatrix_rank_le_seven_and_one_le_masslessModeCount μν yp1 yp2 yp3
    (neutrinoBareHeavyMass (WN : ℂ) (tN : ℂ) + neutrinoOneLoopDelta gX q UNL UNR mN B0Val)
  exact ⟨h.1, h.2.1⟩

end UniversalOneLoopMassless

section OneLoopDegeneracy

/-- **Non-vacuity of Eq. `(27)`**: for all real `W_N, t_N`, there exist unitary `5 × 5` matrices
`U_{NL}, U_{NR}` and nonnegative real singular values `m_N` with
`U_{NL}ᴴ M_N^{(0)} U_{NR} = diag(m_N)`. -/
theorem exists_unitary_diag_neutrinoBareHeavyMass (WN tN : ℝ) :
    ∃ (UNL UNR : Matrix (Fin 5) (Fin 5) ℂ) (mN : Fin 5 → ℝ),
      UNLᴴ * UNL = 1 ∧ UNRᴴ * UNR = 1 ∧ (∀ k, 0 ≤ mN k) ∧
      UNLᴴ * neutrinoBareHeavyMass (WN : ℂ) (tN : ℂ) * UNR =
        Matrix.diagonal (fun k ↦ (mN k : ℂ)) := by
  let M0R : Matrix (Fin 5) (Fin 5) ℝ := neutrinoBareHeavyMass WN tN
  obtain ⟨D, hD⟩ := Matrix.exists_fullSVD M0R
  rw [Matrix.FullSVD.isFullSVD_iff] at hD
  obtain ⟨hU, hV, hs_nonneg, _, hM0R⟩ := hD
  rw [Matrix.mem_orthogonalGroup_iff'] at hU hV
  let UNL : Matrix (Fin 5) (Fin 5) ℂ := D.U.map Complex.ofRealHom
  let UNR : Matrix (Fin 5) (Fin 5) ℂ := D.V.map Complex.ofRealHom
  let mN : Fin 5 → ℝ := fun k ↦ D.s ⟨k.val, by omega⟩
  have hUNL_conj : UNLᴴ = D.Uᵀ.map Complex.ofRealHom := by ext i j; simp [UNL]
  have hUNR_conj : UNRᴴ = D.Vᵀ.map Complex.ofRealHom := by ext i j; simp [UNR]
  have hmap_mul : ∀ A B : Matrix (Fin 5) (Fin 5) ℝ,
      (A.map Complex.ofRealHom) * (B.map Complex.ofRealHom) = (A * B).map Complex.ofRealHom :=
    fun A B ↦ by ext i j; simp [Matrix.mul_apply]
  have hmap_one : (1 : Matrix (Fin 5) (Fin 5) ℝ).map Complex.ofRealHom = 1 := by
    ext i j; simp [Matrix.one_apply]
  have hM0_map : neutrinoBareHeavyMass (WN : ℂ) (tN : ℂ) = M0R.map Complex.ofRealHom := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M0R]
  refine ⟨UNL, UNR, mN, ?_, ?_, fun k ↦ hs_nonneg ⟨k.val, by omega⟩, ?_⟩
  · rw [hUNL_conj]; change (D.Uᵀ.map Complex.ofRealHom) * (D.U.map Complex.ofRealHom) = 1
    rw [hmap_mul, hU, hmap_one]
  · rw [hUNR_conj]; change (D.Vᵀ.map Complex.ofRealHom) * (D.V.map Complex.ofRealHom) = 1
    rw [hmap_mul, hV, hmap_one]
  · rw [hUNL_conj, hM0_map]
    change (D.Uᵀ.map Complex.ofRealHom) * (M0R.map Complex.ofRealHom) *
        (D.V.map Complex.ofRealHom) = Matrix.diagonal (fun k ↦ (mN k : ℂ))
    rw [hmap_mul, hmap_mul, hM0R, Matrix.FullSVD.eval_def]
    have hprod : D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V = D.sigmaMatrix := by
      calc D.Uᵀ * (D.U * D.sigmaMatrix * D.Vᵀ) * D.V
          = (D.Uᵀ * D.U) * D.sigmaMatrix * (D.Vᵀ * D.V) := by simp only [Matrix.mul_assoc]
        _ = D.sigmaMatrix := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    rw [hprod]; ext i j
    rw [Matrix.map_apply, Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2 h2
    · subst h2; rfl
    · exact absurd (Fin.ext h1) h2
    · exact absurd (congrArg Fin.val h2) h1
    · simp

/-- **Key decoupling lemma (`(δM_N^{(0)})_{i, 3} = 0` for `i ≠ 3`)**: for `M_N^{(0)}` in Eq. `(22)`
with real `W_N ≠ 0, t_N ≠ 0`, any unitary `U_{NL}, U_{NR}` satisfying Eq. `(27)`, and any
`B0Val` constant on `{k | (m_N k)^2 = W_N^2}`, column `3` of `δM_N^{(0)}` vanishes off row `3`. -/
theorem neutrinoOneLoopDelta_col_three_eq_zero
    {WN tN gX q : ℝ} (hWN : WN ≠ 0) (htN : tN ≠ 0)
    {UNL UNR : Matrix (Fin 5) (Fin 5) ℂ} (hUNL : UNLᴴ * UNL = 1) (hUNR : UNRᴴ * UNR = 1)
    {mN : Fin 5 → ℝ}
    (hdiag : UNLᴴ * neutrinoBareHeavyMass (WN : ℂ) (tN : ℂ) * UNR =
      Matrix.diagonal (fun k ↦ (mN k : ℂ)))
    {B0Val : Fin 5 → ℂ} {B0W : ℂ} (hB0 : ∀ k : Fin 5, mN k ^ 2 = WN ^ 2 → B0Val k = B0W) :
    ∀ i : Fin 5, i ≠ 3 → neutrinoOneLoopDelta gX q UNL UNR mN B0Val i 3 = 0 := by
  let M0 : Matrix (Fin 5) (Fin 5) ℂ := neutrinoBareHeavyMass (WN : ℂ) (tN : ℂ)
  let D : Matrix (Fin 5) (Fin 5) ℂ := Matrix.diagonal (fun k ↦ (mN k : ℂ))
  have hUNL_r : UNL * UNLᴴ = 1 := Iff.mp mul_eq_one_comm hUNL
  have hUNR_r : UNR * UNRᴴ = 1 := Iff.mp mul_eq_one_comm hUNR
  have hD_conj : Dᴴ = D := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D, Complex.conj_ofReal]
    · simp [D, hij, Ne.symm hij]
  have hDD : D * D = Matrix.diagonal (fun k ↦ (mN k : ℂ) ^ 2) := by
    dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]; simp [sq]
  have hM0R : M0 * UNR = UNL * D := by
    calc M0 * UNR = (UNL * UNLᴴ) * M0 * UNR := by rw [hUNL_r, Matrix.one_mul]
      _ = UNL * (UNLᴴ * M0 * UNR) := by simp only [Matrix.mul_assoc]
      _ = UNL * D := by rw [hdiag]
  have hM0L : UNLᴴ * M0 = D * UNRᴴ := by
    calc UNLᴴ * M0 = (UNLᴴ * M0 * UNR) * UNRᴴ := by
          simp only [Matrix.mul_assoc, hUNR_r, Matrix.mul_one]
      _ = D * UNRᴴ := by rw [hdiag]
  have hM0hL : M0ᴴ * UNL = UNR * D := by
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_conj] using
      congrArg Matrix.conjTranspose hM0L
  have hM0hM0 : (M0ᴴ * M0) * UNR = UNR * (D * D) := by
    rw [Matrix.mul_assoc, hM0R, ← Matrix.mul_assoc, hM0hL, Matrix.mul_assoc]
  have hM0M0h : (M0 * M0ᴴ) * UNL = UNL * (D * D) := by
    rw [Matrix.mul_assoc, hM0hL, ← Matrix.mul_assoc, hM0R, Matrix.mul_assoc]
  have hUNR_3 : ∀ k : Fin 5, mN k ^ 2 ≠ WN ^ 2 → UNR 3 k = 0 := by
    intro k hk
    have hEntry := congrArg (fun A : Matrix (Fin 5) (Fin 5) ℂ ↦ A 3 k) hM0hM0
    have hLHS : ((M0ᴴ * M0) * UNR) 3 k = (WN : ℂ) ^ 2 * UNR 3 k := by
      conv_lhs =>
        simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.conjTranspose_apply, M0,
          Complex.conj_ofReal]
      ring
    have hRHS : (UNR * (D * D)) 3 k = UNR 3 k * (mN k : ℂ) ^ 2 := by
      rw [hDD, Matrix.mul_diagonal]
    rw [hLHS, hRHS] at hEntry
    have hdiff : ((WN : ℂ) ^ 2 - (mN k : ℂ) ^ 2) * UNR 3 k = 0 := by linear_combination hEntry
    have hne : (WN : ℂ) ^ 2 - (mN k : ℂ) ^ 2 ≠ 0 := fun hz ↦ hk <| by
      have hsub : ((WN ^ 2 - mN k ^ 2 : ℝ) : ℂ) = 0 := by simpa using hz
      have hreal : WN ^ 2 - mN k ^ 2 = 0 := Complex.ofReal_eq_zero.mp hsub
      linarith
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have hWNc : (WN : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWN
  have htNc : (tN : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htN
  have hUNL_014 : ∀ k : Fin 5, mN k ^ 2 = WN ^ 2 →
      UNL 0 k = 0 ∧ UNL 1 k = 0 ∧ UNL 4 k = 0 := by
    intro k hk
    have hkC : (mN k : ℂ) ^ 2 = (WN : ℂ) ^ 2 := by exact_mod_cast hk
    have hrow : ∀ r : Fin 5, ((M0 * M0ᴴ) * UNL) r k = (WN : ℂ) ^ 2 * UNL r k := fun r ↦ by
      have hEntry := congrArg (fun A : Matrix (Fin 5) (Fin 5) ℂ ↦ A r k) hM0M0h
      have hRHS : (UNL * (D * D)) r k = (WN : ℂ) ^ 2 * UNL r k := by
        rw [hDD, Matrix.mul_diagonal, hkC, mul_comm]
      exact hEntry.trans hRHS
    have h1 := hrow 1
    have h1_lhs : ((M0 * M0ᴴ) * UNL) 1 k =
        (WN : ℂ) ^ 2 * (tN : ℂ) * UNL 0 k + (WN : ℂ) ^ 2 * UNL 1 k := by
      conv_lhs =>
        simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.conjTranspose_apply, M0,
          Complex.conj_ofReal]
      ring
    rw [h1_lhs] at h1
    have h0k : UNL 0 k = 0 :=
      (mul_eq_zero.mp (show (WN : ℂ) ^ 2 * (tN : ℂ) * UNL 0 k = 0 by
        linear_combination h1)).resolve_left (mul_ne_zero (pow_ne_zero 2 hWNc) htNc)
    have h4 := hrow 4
    have h4_lhs : ((M0 * M0ᴴ) * UNL) 4 k =
        (WN : ℂ) ^ 2 * (tN : ℂ) * UNL 0 k +
          ((WN : ℂ) ^ 2 * (tN : ℂ) ^ 2 + (WN : ℂ) ^ 2) * UNL 4 k := by
      conv_lhs =>
        simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.conjTranspose_apply, M0,
          Complex.conj_ofReal]
      ring
    rw [h4_lhs, h0k] at h4
    have h4k : UNL 4 k = 0 :=
      (mul_eq_zero.mp (show (WN : ℂ) ^ 2 * (tN : ℂ) ^ 2 * UNL 4 k = 0 by
        linear_combination h4)).resolve_left
        (mul_ne_zero (pow_ne_zero 2 hWNc) (pow_ne_zero 2 htNc))
    have h0 := hrow 0
    have h0_lhs : ((M0 * M0ᴴ) * UNL) 0 k =
        ((WN : ℂ) ^ 2 + (WN : ℂ) ^ 2 * (tN : ℂ) ^ 2) * UNL 0 k +
          (WN : ℂ) ^ 2 * (tN : ℂ) * UNL 1 k + (WN : ℂ) ^ 2 * (tN : ℂ) * UNL 4 k := by
      conv_lhs =>
        simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.conjTranspose_apply, M0,
          Complex.conj_ofReal]
      ring
    rw [h0_lhs, h0k, h4k] at h0
    have h1k : UNL 1 k = 0 :=
      (mul_eq_zero.mp (show (WN : ℂ) ^ 2 * (tN : ℂ) * UNL 1 k = 0 by
        linear_combination h0)).resolve_left (mul_ne_zero (pow_ne_zero 2 hWNc) htNc)
    exact ⟨h0k, h1k, h4k⟩
  have hUNL_2_rel : ∀ k : Fin 5, UNL 2 k * (mN k : ℂ) = (WN : ℂ) * UNR 2 k := fun k ↦ by
    have hEntry := congrArg (fun A : Matrix (Fin 5) (Fin 5) ℂ ↦ A 2 k) hM0R
    have hLHS : (M0 * UNR) 2 k = (WN : ℂ) * UNR 2 k := by
      conv_lhs => simp [Matrix.mul_apply, Fin.sum_univ_five, M0]
    have hRHS : (UNL * D) 2 k = UNL 2 k * (mN k : ℂ) := by
      dsimp only [D]; rw [Matrix.mul_diagonal]
    exact hRHS.symm.trans (hEntry.symm.trans hLHS)
  have hzero_row : ∀ i : Fin 5, (i = 0 ∨ i = 1 ∨ i = 4) →
      ∑ k : Fin 5, UNL i k * star (UNR 3 k) * (mN k : ℂ) * B0Val k = 0 := by
    intro i hi014; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : mN k ^ 2 = WN ^ 2
    · have hL := hUNL_014 k hk
      rcases hi014 with rfl | rfl | rfl <;> simp [hL.1, hL.2.1, hL.2.2]
    · simp [hUNR_3 k hk]
  have hrow2 : ∑ k : Fin 5, UNL 2 k * star (UNR 3 k) * (mN k : ℂ) * B0Val k = 0 := by
    have hsum : ∑ k : Fin 5, UNL 2 k * star (UNR 3 k) * (mN k : ℂ) * B0Val k =
        (WN : ℂ) * B0W * ∑ k : Fin 5, UNR 2 k * star (UNR 3 k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : mN k ^ 2 = WN ^ 2
      · rw [hB0 k hk]
        calc UNL 2 k * star (UNR 3 k) * (mN k : ℂ) * B0W
            = (UNL 2 k * (mN k : ℂ)) * star (UNR 3 k) * B0W := by ring
          _ = ((WN : ℂ) * UNR 2 k) * star (UNR 3 k) * B0W := by rw [hUNL_2_rel k]
          _ = (WN : ℂ) * B0W * (UNR 2 k * star (UNR 3 k)) := by ring
      · simp [hUNR_3 k hk]
    have hunit : ∑ k : Fin 5, UNR 2 k * star (UNR 3 k) = 0 := by
      have h23 := congrArg (fun A : Matrix (Fin 5) (Fin 5) ℂ ↦ A 2 3) hUNR_r
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h23
    rw [hsum, hunit, mul_zero]
  intro i hi; rw [neutrinoOneLoopDelta_apply]
  rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 by fin_cases i <;> simp_all with
    rfl | rfl | rfl | rfl
  · rw [hzero_row 0 (by simp), mul_zero]
  · rw [hzero_row 1 (by simp), mul_zero]
  · rw [hrow2, mul_zero]
  · rw [hzero_row 4 (by simp), mul_zero]

private lemma rank_le_six_of_vanishing_block {K : Type*} [Field K]
    (A : Matrix (Fin 8) (Fin 8) K) (cDrop : Fin 8) (hcDrop : cDrop = 6 ∨ cDrop = 7)
    (hzero : ∀ i : Fin 8, i ≠ 6 → i ≠ 7 →
      ∀ j : Fin 8, (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = cDrop) → A i j = 0) :
    A.rank ≤ 6 ∧ 2 ≤ masslessModeCount A := by
  let cKeep : Fin 8 := if cDrop = 6 then 7 else 6
  let Gcov : SimpleGraph (Fin 8 ⊕ Fin 8) :=
    { Adj := fun u v ↦ match u, v with
        | Sum.inl i, Sum.inr j | Sum.inr j, Sum.inl i =>
            (i = 6 ∨ i = 7) ∨ (j = 3 ∨ j = 4 ∨ j = 5 ∨ j = cKeep)
        | _, _ => False
      symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
      loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ }
  let CL : Finset (Fin 8) := {6, 7}
  let CR : Finset (Fin 8) := {3, 4, 5, cKeep}
  have hcov : Gcov.IsVertexCover
      (((CL.image Sum.inl ∪ CR.image Sum.inr : Finset (Fin 8 ⊕ Fin 8)) :
        Set (Fin 8 ⊕ Fin 8))) := by
    intro u v huv; rcases u with i | j <;> rcases v with i' | j'
    · exact False.elim huv
    · rcases huv with hi | hj
      · simp [CL, hi]
      · simp [CR, hj]
    · rcases huv with hi | hj
      · simp [CL, hi]
      · simp [CR, hj]
    · exact False.elim huv
  have hsupp : IsSupportedOnBipartite Gcov A := by
    rw [isSupportedOnBipartite_iff]; intro i j hij
    change (i = 6 ∨ i = 7) ∨ (j = 3 ∨ j = 4 ∨ j = 5 ∨ j = cKeep)
    by_contra hnot; simp only [not_or] at hnot
    rcases hnot with ⟨⟨hi6, hi7⟩, ⟨hj3, hj4, hj5, hjKeep⟩⟩
    apply hij; refine hzero i hi6 hi7 j ?_
    rcases hcDrop with rfl | rfl
    · have hc : cKeep = 7 := by simp [cKeep]
      rw [hc] at hjKeep; fin_cases j <;> simp_all
    · have hc : cKeep = 6 := by simp [cKeep]
      rw [hc] at hjKeep; fin_cases j <;> simp_all
  have hr := (rank_le_vertexCover_parts hcov hsupp).2
  have hCL : CL.card = 2 := by decide
  have hCR : CR.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hnull := masslessModeCount_eq_card_sub_rank A
  rw [Fintype.card_fin] at hnull
  exact ⟨by omega, by omega⟩

/-- **Exact 2-zero-mode degeneracy of Eqs. `(22)`–`(27)` as written**: for any couplings,
real `W_N ≠ 0, t_N ≠ 0`, unitary `U_{NL}, U_{NR}` satisfying Eq. `(27)`, and `B0Val` constant on
`{k | (m_N k)^2 = W_N^2}`, `M.rank ≤ 6` and `2 ≤ masslessModeCount M` (`≠ 1`). -/
theorem blockNeutrinoMassMatrix_oneLoop_rank_le_six_and_two_le_masslessModeCount
    (μ1 μ2 μ3 yp1 yp2 yp3 : ℂ) {WN tN : ℝ} (hWN : WN ≠ 0) (htN : tN ≠ 0) (gX q : ℝ)
    {UNL UNR : Matrix (Fin 5) (Fin 5) ℂ} (hUNL : UNLᴴ * UNL = 1) (hUNR : UNRᴴ * UNR = 1)
    {mN : Fin 5 → ℝ}
    (hdiag : UNLᴴ * neutrinoBareHeavyMass (WN : ℂ) (tN : ℂ) * UNR =
      Matrix.diagonal (fun k ↦ (mN k : ℂ)))
    {B0Val : Fin 5 → ℂ} {B0W : ℂ} (hB0 : ∀ k : Fin 5, mN k ^ 2 = WN ^ 2 → B0Val k = B0W) :
    let M := neutrinoOneLoopMassMatrix (neutrinoYukawa μ1 μ2 μ3)
      (neutrinoYukawaPrime yp1 yp2 yp3) WN tN gX q UNL UNR mN B0Val
    M.rank ≤ 6 ∧ 2 ≤ masslessModeCount M ∧ masslessModeCount M ≠ 1 := by
  intro M
  have hcol3 := neutrinoOneLoopDelta_col_three_eq_zero (gX := gX) (q := q)
    hWN htN hUNL hUNR hdiag hB0
  have hres := rank_le_six_of_vanishing_block M 6 (Or.inl rfl) (fun i hi6 hi7 j hj ↦ by
    rcases hj with rfl | rfl | rfl | rfl
    · fin_cases i <;> simp_all [M]
    · fin_cases i <;> simp_all [M]
    · fin_cases i <;> simp_all [M]
    · have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
        fin_cases i <;> simp_all
      rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [M]
      · simp [M]
      · simp [M]
      · have h36 : M 3 6 = neutrinoOneLoopDelta gX q UNL UNR mN B0Val 0 3 := by simp [M]
        rw [h36]; exact hcol3 0 (by decide)
      · have h46 : M 4 6 = neutrinoOneLoopDelta gX q UNL UNR mN B0Val 1 3 := by simp [M]
        rw [h46]; exact hcol3 1 (by decide)
      · have h56 : M 5 6 = neutrinoOneLoopDelta gX q UNL UNR mN B0Val 2 3 := by simp [M]
        rw [h56]; exact hcol3 2 (by decide))
  exact ⟨hres.1, hres.2, by omega⟩

/-- Corollary for any loop function `B0 : ℝ → ℝ → ℝ` evaluated at `(MX ^ 2, (mN k) ^ 2)`. -/
theorem neutrinoOneLoopMassMatrix_B0_rank_le_six_and_two_le_masslessModeCount
    (μ1 μ2 μ3 yp1 yp2 yp3 : ℂ) {WN tN : ℝ} (hWN : WN ≠ 0) (htN : tN ≠ 0) (MX gX q : ℝ)
    (B0 : ℝ → ℝ → ℝ)
    {UNL UNR : Matrix (Fin 5) (Fin 5) ℂ} (hUNL : UNLᴴ * UNL = 1) (hUNR : UNRᴴ * UNR = 1)
    {mN : Fin 5 → ℝ}
    (hdiag : UNLᴴ * neutrinoBareHeavyMass (WN : ℂ) (tN : ℂ) * UNR =
      Matrix.diagonal (fun k ↦ (mN k : ℂ))) :
    let M := neutrinoOneLoopMassMatrix (neutrinoYukawa μ1 μ2 μ3)
      (neutrinoYukawaPrime yp1 yp2 yp3) WN tN gX q UNL UNR mN
      (fun k ↦ (B0 (MX ^ 2) ((mN k) ^ 2) : ℂ))
    M.rank ≤ 6 ∧ 2 ≤ masslessModeCount M ∧ masslessModeCount M ≠ 1 :=
  blockNeutrinoMassMatrix_oneLoop_rank_le_six_and_two_le_masslessModeCount
    μ1 μ2 μ3 yp1 yp2 yp3 hWN htN gX q hUNL hUNR hdiag
    (B0W := (B0 (MX ^ 2) (WN ^ 2) : ℂ)) (fun k hk ↦ by rw [hk])

/-- The Eq. `(28)` benchmark Yukawa block `μ_ν` (in GeV). -/
noncomputable def neutrinoBenchmarkMu : Matrix (Fin 3) (Fin 5) ℂ :=
  neutrinoYukawa (37.58 : ℂ) 5.86 (-55.09)

/-- The Eq. `(28)` benchmark Yukawa block `μ_ν'` (in GeV). -/
noncomputable def neutrinoBenchmarkMuPrime : Matrix (Fin 5) (Fin 3) ℂ :=
  neutrinoYukawaPrime (20.55 : ℂ) (-33.46) (-37.24)

lemma neutrinoBenchmarkMu_def :
    neutrinoBenchmarkMu = neutrinoYukawa (37.58 : ℂ) 5.86 (-55.09) := by rfl

lemma neutrinoBenchmarkMuPrime_def :
    neutrinoBenchmarkMuPrime = neutrinoYukawaPrime (20.55 : ℂ) (-33.46) (-37.24) := by rfl

/-- **Eq. `(28)` benchmark theorem**: at `W_N = 7400` GeV, `t_N = 0.98`, `M_X = 5000` GeV,
`g_X q = 10^{-4}`, tree-level has `rank = 5` and `masslessModeCount = 3`, while at 1-loop under
Eqs. `(22)`–`(27)`, `rank ≤ 6` and `2 ≤ masslessModeCount` for every unitary SVD and `B_0`. -/
theorem neutrinoBenchmark_rank_le_six_and_two_le_masslessModeCount :
    let M0 := blockNeutrinoMassMatrix neutrinoBenchmarkMu neutrinoBenchmarkMuPrime
      (neutrinoBareHeavyMass (7400 : ℂ) (98 / 100 : ℂ))
    M0.rank = 5 ∧ masslessModeCount M0 = 3 ∧
      (∀ (UNL UNR : Matrix (Fin 5) (Fin 5) ℂ) (mN : Fin 5 → ℝ) (B0 : ℝ → ℝ → ℝ),
        UNLᴴ * UNL = 1 → UNRᴴ * UNR = 1 →
        UNLᴴ * neutrinoBareHeavyMass ((7400 : ℝ) : ℂ) ((98 / 100 : ℝ) : ℂ) * UNR =
          Matrix.diagonal (fun k ↦ (mN k : ℂ)) →
        let M1 := neutrinoOneLoopMassMatrix neutrinoBenchmarkMu neutrinoBenchmarkMuPrime
          7400 (98 / 100) 1 (1 / 10000) UNL UNR mN
          (fun k ↦ (B0 (5000 ^ 2) ((mN k) ^ 2) : ℂ))
        M1.rank ≤ 6 ∧ 2 ≤ masslessModeCount M1 ∧ masslessModeCount M1 ≠ 1) := by
  have htree := blockNeutrinoMassMatrix_tree_rank_and_masslessModeCount
    (K := ℂ) (μ1 := 37.58) (μ2 := 5.86) (μ3 := -55.09)
    (μp1 := 20.55) (μp2 := -33.46) (μp3 := -37.24)
    (WN := 7400) (tN := 98 / 100) (by norm_num) (by norm_num) (by norm_num)
  rw [← neutrinoBenchmarkMu_def, ← neutrinoBenchmarkMuPrime_def] at htree
  refine ⟨htree.1, htree.2.1, fun UNL UNR mN B0 hUNL hUNR hdiag ↦ ?_⟩
  rw [neutrinoBenchmarkMu_def, neutrinoBenchmarkMuPrime_def]
  exact neutrinoOneLoopMassMatrix_B0_rank_le_six_and_two_le_masslessModeCount
    37.58 5.86 (-55.09) 20.55 (-33.46) (-37.24) (by norm_num) (by norm_num) 5000 1 (1 / 10000)
    B0 hUNL hUNR hdiag

end OneLoopDegeneracy

section SharpnessAndRepair

variable {K : Type*}

private lemma fin7_eq_3_or_4 {x : Fin 7}
    (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) (h5 : x ≠ 5) (h6 : x ≠ 6) : x = 3 ∨ x = 4 := by
  fin_cases x <;> simp_all

private lemma fin7_eq_5_or_6 {x : Fin 7}
    (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3) (h4 : x ≠ 4) : x = 5 ∨ x = 6 := by
  fin_cases x <;> simp_all

private lemma perm7_ne_pair {σ : Equiv.Perm (Fin 7)} {i j : Fin 7}
    (hi : σ i = 3 ∨ σ i = 4) (hj : σ j = 3 ∨ σ j = 4) (hij : i ≠ j) {k : Fin 7}
    (hk : k ≠ i) (hkl : k ≠ j) : σ k ≠ 3 ∧ σ k ≠ 4 := by
  rcases hi with hi3 | hi4 <;> rcases hj with hj3 | hj4
  · exact absurd (σ.injective (hi3.trans hj3.symm)) hij
  · exact ⟨fun h ↦ hk (σ.injective (h.trans hi3.symm)),
      fun h ↦ hkl (σ.injective (h.trans hj4.symm))⟩
  · exact ⟨fun h ↦ hkl (σ.injective (h.trans hj3.symm)),
      fun h ↦ hk (σ.injective (h.trans hi4.symm))⟩
  · exact absurd (σ.injective (hi4.trans hj4.symm)) hij

private lemma det_block_3_2_2 [CommRing K] (B : Matrix (Fin 7) (Fin 7) K)
    (h0 : ∀ j : Fin 7, j ≠ 0 → B 0 j = 0)
    (h1 : ∀ j : Fin 7, j ≠ 1 → B 1 j = 0)
    (h2 : ∀ j : Fin 7, j ≠ 2 → B 2 j = 0)
    (h3 : B 3 5 = 0 ∧ B 3 6 = 0) (h4 : B 4 5 = 0 ∧ B 4 6 = 0)
    (h56 : B 5 6 = 0) (h65 : B 6 5 = 0) :
    B.det = B 0 0 * B 1 1 * B 2 2 * (B 3 3 * B 4 4 - B 3 4 * B 4 3) * B 5 5 * B 6 6 := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  have htrans : ∀ σ : Equiv.Perm (Fin 7),
      (∏ i : Fin 7, Bᵀ (σ i) i) = ∏ i : Fin 7, B i (σ i) :=
    fun σ ↦ Finset.prod_congr rfl fun i _ ↦ Matrix.transpose_apply B (σ i) i
  simp_rw [htrans]
  have hsw0 : Equiv.swap (3 : Fin 7) 4 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hsw1 : Equiv.swap (3 : Fin 7) 4 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hsw2 : Equiv.swap (3 : Fin 7) 4 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hsw5 : Equiv.swap (3 : Fin 7) 4 5 = 5 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hsw6 : Equiv.swap (3 : Fin 7) 4 6 = 6 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  let S : Finset (Equiv.Perm (Fin 7)) := {1, Equiv.swap (3 : Fin 7) 4}
  have hsum : ∑ σ : Equiv.Perm (Fin 7),
      Equiv.Perm.sign σ • ∏ i : Fin 7, B i (σ i) =
      ∑ σ ∈ S, Equiv.Perm.sign σ • ∏ i : Fin 7, B i (σ i) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun σ _ hσ ↦ ?_).symm
    suffices hprod : ∏ i : Fin 7, B i (σ i) = 0 by simp [hprod]
    by_cases h0s : σ 0 ≠ 0; · exact Finset.prod_eq_zero (Finset.mem_univ 0) (h0 (σ 0) h0s)
    by_cases h1s : σ 1 ≠ 1; · exact Finset.prod_eq_zero (Finset.mem_univ 1) (h1 (σ 1) h1s)
    by_cases h2s : σ 2 ≠ 2; · exact Finset.prod_eq_zero (Finset.mem_univ 2) (h2 (σ 2) h2s)
    push Not at h0s h1s h2s
    by_cases h35 : σ 3 = 5; · exact Finset.prod_eq_zero (Finset.mem_univ 3) (h35 ▸ h3.1)
    by_cases h36 : σ 3 = 6; · exact Finset.prod_eq_zero (Finset.mem_univ 3) (h36 ▸ h3.2)
    by_cases h45 : σ 4 = 5; · exact Finset.prod_eq_zero (Finset.mem_univ 4) (h45 ▸ h4.1)
    by_cases h46 : σ 4 = 6; · exact Finset.prod_eq_zero (Finset.mem_univ 4) (h46 ▸ h4.2)
    have hneq : ∀ {a b : Fin 7}, a ≠ b → σ a = a → σ b ≠ a :=
      fun hab ha hb ↦ hab (σ.injective (ha.trans hb.symm))
    have h3_34 := fin7_eq_3_or_4 (hneq (by decide) h0s) (hneq (by decide) h1s)
      (hneq (by decide) h2s) h35 h36
    have h4_34 := fin7_eq_3_or_4 (hneq (by decide) h0s) (hneq (by decide) h1s)
      (hneq (by decide) h2s) h45 h46
    have h5p := perm7_ne_pair h3_34 h4_34 (by decide) (k := 5) (by decide) (by decide)
    have h6p := perm7_ne_pair h3_34 h4_34 (by decide) (k := 6) (by decide) (by decide)
    have h5_56 := fin7_eq_5_or_6 (hneq (by decide) h0s) (hneq (by decide) h1s)
      (hneq (by decide) h2s) h5p.1 h5p.2
    have h6_56 := fin7_eq_5_or_6 (hneq (by decide) h0s) (hneq (by decide) h1s)
      (hneq (by decide) h2s) h6p.1 h6p.2
    by_cases h56s : σ 5 = 6; · exact Finset.prod_eq_zero (Finset.mem_univ 5) (h56s ▸ h56)
    by_cases h65s : σ 6 = 5; · exact Finset.prod_eq_zero (Finset.mem_univ 6) (h65s ▸ h65)
    have h55s : σ 5 = 5 := h5_56.resolve_right h56s
    have h66s : σ 6 = 6 := h6_56.resolve_left h65s
    exfalso; apply hσ; simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rcases h3_34 with h33 | h34 <;> rcases h4_34 with h43 | h44
    · exact absurd (σ.injective (h33.trans h43.symm)) (by decide)
    · left; ext i; fin_cases i <;> simp [h0s, h1s, h2s, h33, h44, h55s, h66s]
    · right; ext i; fin_cases i <;>
        simp [h0s, h1s, h2s, h34, h43, h55s, h66s, hsw0, hsw1, hsw2, hsw5, hsw6]
    · exact absurd (σ.injective (h34.trans h44.symm)) (by decide)
  rw [hsum, Finset.sum_pair (by intro h; have h3 := Equiv.Perm.congr_fun h 3; simp at h3)]
  have hsign : Equiv.Perm.sign (Equiv.swap (3 : Fin 7) 4) = -1 := Equiv.Perm.sign_swap (by decide)
  rw [Equiv.Perm.sign_one, hsign]
  simp only [Equiv.Perm.coe_one, id_eq, one_smul, Fin.prod_univ_seven, Equiv.swap_apply_left,
    Equiv.swap_apply_right, hsw0, hsw1, hsw2, hsw5, hsw6, Units.smul_def, Units.val_neg,
    Units.val_one, neg_smul, one_smul]
  ring

/-- **Sharpness (`rank = 7`, `masslessModeCount = 1`)**: over any field `K`, whenever
`μ1, μ2, μ3, yp3 ≠ 0`, `(yp1 ≠ 0 ∨ yp2 ≠ 0)`, and the `(0..2) × (3..4)` subblock of `MN` has a
nonzero `2 × 2` minor, `M.rank = 7` and `masslessModeCount M = 1`. -/
theorem blockNeutrinoMassMatrix_rank_eq_seven_of_subblock_minor_ne_zero [Field K]
    {μ1 μ2 μ3 yp1 yp2 yp3 : K}
    (hμ1 : μ1 ≠ 0) (hμ2 : μ2 ≠ 0) (hμ3 : μ3 ≠ 0) (hyp12 : yp1 ≠ 0 ∨ yp2 ≠ 0) (hyp3 : yp3 ≠ 0)
    {MN : Matrix (Fin 5) (Fin 5) K}
    (hminor : ∃ i₁ i₂ : Fin 3,
      MN (Fin.castAdd 2 i₁) 3 * MN (Fin.castAdd 2 i₂) 4 -
        MN (Fin.castAdd 2 i₁) 4 * MN (Fin.castAdd 2 i₂) 3 ≠ 0) :
    let M := blockNeutrinoMassMatrix (neutrinoYukawa μ1 μ2 μ3)
      (neutrinoYukawaPrime yp1 yp2 yp3) MN
    M.rank = 7 ∧ masslessModeCount M = 1 := by
  intro M
  have hle : M.rank ≤ 7 :=
    (blockNeutrinoMassMatrix_rank_le_seven_and_one_le_masslessModeCount
      (neutrinoYukawa μ1 μ2 μ3) yp1 yp2 yp3 MN).1
  obtain ⟨i₁, i₂, hi⟩ := hminor
  let r : Fin 7 → Fin 8 := ![Fin.castAdd 5 0, Fin.castAdd 5 1, Fin.castAdd 5 2,
    Fin.natAdd 3 (Fin.castAdd 2 i₁), Fin.natAdd 3 (Fin.castAdd 2 i₂),
    Fin.natAdd 3 (3 : Fin 5), Fin.natAdd 3 (4 : Fin 5)]
  have h7_of_col : ∀ {c5 : Fin 3} {yp : K},
      (c5 = 0 ∧ yp = yp1 ∨ c5 = 2 ∧ yp = yp2) → yp ≠ 0 →
      let c : Fin 7 → Fin 8 := ![Fin.natAdd 3 (1 : Fin 5), Fin.natAdd 3 (0 : Fin 5),
        Fin.natAdd 3 (2 : Fin 5), Fin.natAdd 3 (3 : Fin 5), Fin.natAdd 3 (4 : Fin 5),
        Fin.castAdd 5 c5, Fin.castAdd 5 (1 : Fin 3)]
      (M.submatrix r c).det ≠ 0 := by
    intro c5 yp hc5 hyp c
    let B := M.submatrix r c
    have hB : B.det =
        B 0 0 * B 1 1 * B 2 2 * (B 3 3 * B 4 4 - B 3 4 * B 4 3) * B 5 5 * B 6 6 := by
      apply det_block_3_2_2
      · intro j hj; fin_cases j <;> simp at hj <;> simp [B, M, r, c]
      · intro j hj; fin_cases j <;> simp at hj <;> simp [B, M, r, c]
      · intro j hj; fin_cases j <;> simp at hj <;> simp [B, M, r, c]
      · constructor
        · rcases hc5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [B, M, r, c, show (⟨i₁.val, by omega⟩ : Fin 5) ≠ 3 from
              Fin.ext_iff.ne.mpr (by have := i₁.isLt; change i₁.val ≠ 3; omega)]
        · rcases hc5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [B, M, r, c, show (⟨i₁.val, by omega⟩ : Fin 5) ≠ 4 from
              Fin.ext_iff.ne.mpr (by have := i₁.isLt; change i₁.val ≠ 4; omega)]
      · constructor
        · rcases hc5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [B, M, r, c, show (⟨i₂.val, by omega⟩ : Fin 5) ≠ 3 from
              Fin.ext_iff.ne.mpr (by have := i₂.isLt; change i₂.val ≠ 3; omega)]
        · rcases hc5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [B, M, r, c, show (⟨i₂.val, by omega⟩ : Fin 5) ≠ 4 from
              Fin.ext_iff.ne.mpr (by have := i₂.isLt; change i₂.val ≠ 4; omega)]
      · rcases hc5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [B, M, r, c]
      · rcases hc5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [B, M, r, c]
    have hdet : B.det = μ1 * μ2 * μ3 *
        (MN (Fin.castAdd 2 i₁) 3 * MN (Fin.castAdd 2 i₂) 4 -
          MN (Fin.castAdd 2 i₁) 4 * MN (Fin.castAdd 2 i₂) 3) * yp * yp3 := by
      rw [hB]
      rcases hc5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · conv_lhs => simp [B, M, r, c]
          rfl
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hμ1 hμ2) hμ3) hi) hyp)
      hyp3
  have hge : 7 ≤ M.rank := by
    rcases hyp12 with hyp1 | hyp2
    · have hdet := h7_of_col (c5 := 0) (yp := yp1) (Or.inl ⟨rfl, rfl⟩) hyp1
      have hsub : (M.submatrix r ![Fin.natAdd 3 (1 : Fin 5), Fin.natAdd 3 (0 : Fin 5),
          Fin.natAdd 3 (2 : Fin 5), Fin.natAdd 3 (3 : Fin 5), Fin.natAdd 3 (4 : Fin 5),
          Fin.castAdd 5 (0 : Fin 3), Fin.castAdd 5 (1 : Fin 3)]).rank = 7 := by
        simpa using Matrix.rank_of_det_ne_zero hdet
      rw [← hsub]; exact Matrix.rank_submatrix_le M r _
    · have hdet := h7_of_col (c5 := 2) (yp := yp2) (Or.inr ⟨rfl, rfl⟩) hyp2
      have hsub : (M.submatrix r ![Fin.natAdd 3 (1 : Fin 5), Fin.natAdd 3 (0 : Fin 5),
          Fin.natAdd 3 (2 : Fin 5), Fin.natAdd 3 (3 : Fin 5), Fin.natAdd 3 (4 : Fin 5),
          Fin.castAdd 5 (2 : Fin 3), Fin.castAdd 5 (1 : Fin 3)]).rank = 7 := by
        simpa using Matrix.rank_of_det_ne_zero hdet
      rw [← hsub]; exact Matrix.rank_submatrix_le M r _
  have hrank : M.rank = 7 := le_antisymm hle hge
  refine ⟨hrank, ?_⟩
  rw [masslessModeCount_eq_card_sub_rank, Fintype.card_fin, hrank]

/-- **Sharpness converse (`rank ≤ 6`)**: over any field `K`, if every `2 × 2` minor of the
`(0..2) × (3..4)` subblock of `MN` vanishes, then `M.rank ≤ 6` and `2 ≤ masslessModeCount M`. -/
theorem blockNeutrinoMassMatrix_rank_le_six_of_subblock_minors_eq_zero [Field K]
    (μ1 μ2 μ3 yp1 yp2 yp3 : K) {MN : Matrix (Fin 5) (Fin 5) K}
    (hminors : ∀ i₁ i₂ : Fin 3,
      MN (Fin.castAdd 2 i₁) 3 * MN (Fin.castAdd 2 i₂) 4 -
        MN (Fin.castAdd 2 i₁) 4 * MN (Fin.castAdd 2 i₂) 3 = 0) :
    let M := blockNeutrinoMassMatrix (neutrinoYukawa μ1 μ2 μ3)
      (neutrinoYukawaPrime yp1 yp2 yp3) MN
    M.rank ≤ 6 ∧ 2 ≤ masslessModeCount M := by
  intro M
  by_cases hcol3 : ∀ i : Fin 3, MN (Fin.castAdd 2 i) 3 = 0
  · have hc0 : MN 0 3 = 0 := hcol3 0
    have hc1 : MN 1 3 = 0 := hcol3 1
    have hc2 : MN 2 3 = 0 := hcol3 2
    exact rank_le_six_of_vanishing_block M 6 (Or.inl rfl) (fun i hi6 hi7 j hj ↦ by
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
        fin_cases i <;> simp_all
      rcases hj with rfl | rfl | rfl | rfl <;>
        rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [M, hc0, hc1, hc2])
  · push Not at hcol3
    obtain ⟨i₀, hi₀⟩ := hcol3
    let α : K := MN (Fin.castAdd 2 i₀) 4 / MN (Fin.castAdd 2 i₀) 3
    let U : Matrix (Fin 8) (Fin 8) K := 1 - α • Matrix.single (6 : Fin 8) (7 : Fin 8) 1
    let V : Matrix (Fin 8) (Fin 8) K := 1 + α • Matrix.single (6 : Fin 8) (7 : Fin 8) 1
    have hUV : U * V = 1 := by
      have hsingle : Matrix.single (6 : Fin 8) (7 : Fin 8) (1 : K) *
          Matrix.single (6 : Fin 8) (7 : Fin 8) (1 : K) = 0 :=
        Matrix.single_mul_single_of_ne (c := (1 : K)) 6 7 6 (by decide) 1
      calc U * V = 1 - α • Matrix.single 6 7 1 + α • Matrix.single 6 7 1 -
            (α * α) • (Matrix.single (6 : Fin 8) (7 : Fin 8) (1 : K) *
              Matrix.single (6 : Fin 8) (7 : Fin 8) (1 : K)) := by
            simp only [U, V, sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul,
              Matrix.mul_smul, smul_smul]; abel
        _ = 1 := by rw [hsingle, smul_zero, sub_zero, sub_add_cancel]
    have hM_eq : M = (M * U) * V := by rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
    have hle_mul : M.rank ≤ (M * U).rank := by
      conv_lhs => rw [hM_eq]
      exact Matrix.rank_mul_le_left (M * U) V
    have hcol4 : ∀ i' : Fin 3, MN (Fin.castAdd 2 i') 4 - α * MN (Fin.castAdd 2 i') 3 = 0 := by
      intro i'
      have hmul : MN (Fin.castAdd 2 i₀) 3 *
          (MN (Fin.castAdd 2 i') 4 - α * MN (Fin.castAdd 2 i') 3) = 0 := by
        dsimp only [α]
        rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hi₀]
        exact hminors i₀ i'
      exact (mul_eq_zero.mp hmul).resolve_left hi₀
    have hc0 : MN 0 4 - α * MN 0 3 = 0 := hcol4 0
    have hc1 : MN 1 4 - α * MN 1 3 = 0 := hcol4 1
    have hc2 : MN 2 4 - α * MN 2 3 = 0 := hcol4 2
    have hres := rank_le_six_of_vanishing_block (M * U) 7 (Or.inr rfl) (fun i hi6 hi7 j hj ↦ by
      fin_cases i <;> fin_cases j <;> simp at hi6 hi7 hj <;>
        simp [U, M, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply, Matrix.single_apply]
      · linear_combination hc0
      · linear_combination hc1
      · linear_combination hc2)
    have hnull := masslessModeCount_eq_card_sub_rank M
    rw [Fintype.card_fin] at hnull
    exact ⟨hle_mul.trans hres.1, by omega⟩

/-- **Minimal repair of the Eq. `(28)` benchmark (`masslessModeCount = 1`)**: perturbing
`M_N^{(0)}` so `N_4` couples to `{N_1, N_2}` (`M_N = M_N^{(0)} + ε₃ E_{1,3} + ε₄ E_{0,4}` with
`ε₃, ε₄ ≠ 0`) yields `rank = 7` and `masslessModeCount = 1`. -/
theorem neutrinoBenchmark_repaired_rank_seven_and_one_masslessMode
    {ε₃ ε₄ : ℂ} (hε3 : ε₃ ≠ 0) (hε4 : ε₄ ≠ 0) :
    let MN := neutrinoBareHeavyMass (7400 : ℂ) (98 / 100 : ℂ) +
      ε₃ • Matrix.single 1 3 1 + ε₄ • Matrix.single 0 4 1
    let M := blockNeutrinoMassMatrix neutrinoBenchmarkMu neutrinoBenchmarkMuPrime MN
    M.rank = 7 ∧ masslessModeCount M = 1 := by
  intro MN M
  dsimp only [M]
  rw [neutrinoBenchmarkMu_def, neutrinoBenchmarkMuPrime_def]
  refine blockNeutrinoMassMatrix_rank_eq_seven_of_subblock_minor_ne_zero
    (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by norm_num) ⟨0, 1, ?_⟩
  simp [MN, Fin.castAdd, mul_ne_zero hε4 hε3]

end SharpnessAndRepair

end Papers.arxiv_2604_20138
