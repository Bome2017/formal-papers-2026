module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elfarouk Harb, "Improved Integrality Gap
   for Multicommodity Flow on Trees", arXiv:2609.07949 (v1), https://arxiv.org/abs/2609.07949.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2609_07949.CopyReduction
public import Papers.arxiv_2609_07949.Defs
public import Papers.arxiv_2609_07949.ElevenColors
public import Papers.arxiv_2609_07949.EnlargedTree
public import Papers.arxiv_2609_07949.StarContractionPaths
public import Papers.arxiv_2609_07949.TenColorSteps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_07949.LeafBinPacking
import Papers.arxiv_2609_07949.TenColors

/-!
# Integrality Gap Bounds for Unit-Demand Multicommodity Flow on Trees

This module proves the main integrality-gap theorems for weighted unit-demand multicommodity flow
on trees from `arXiv:2609.07949v1`, completely under standard Lean axioms:

1. **4/11 rounding theorem (`thm:eleven-gap`)**: `thm_eleven_gap`, rational specialization
   `thm_eleven_gap_rat`, and step-bounded versions `thm_eleven_gap_steps` and
   `thm_eleven_gap_rat_steps`, combining four-copy KPP rounding (`CopyReduction`) with the
   11-coloring theorem (`ElevenColors`) and star-contraction termination bound.
2. **2/5 rounding theorem (`thm:main`)**: `thm_main`, rational specialization `thm_main_rat`, and
   quantitative step-bounded versions `thm_main_steps` and `thm_main_rat_steps`, combining
   four-copy KPP rounding with the 10-coloring theorem (`TenColors`) and its `m(p + 1)` reduction
   step bound (`TenColorSteps`).
3. **Integrality gap bounds (`2/5 ≤ treeMCFIntegralityGap ≤ 2/3`)**:
   - `two_fifth_le_treeMCFIntegralityGap`: every finite tree instance with positive LP optimum
     has integral-to-LP ratio at least `2 / 5`.
   - `two_thirds_mem_achievableGapRatios`, `treeMCFIntegralityGap_le_two_thirds`: the three-leaf
     star witness (`SimpleGraph.starGraph (0 : Fin 4)`, unit capacities, weight-one requests
     between each pair of leaves) has `optLPValue = 3 / 2` and `optIntegralValue = 1`, giving the
     `2 / 3` upper bound.
4. **Non-vacuity witnesses**: joint inhabitation of the LP and ten-coloring bin hypotheses on
   `quartetTree` (two internal nodes, non-unit internal edge capacity, and a one-bin-move bin with
   five crossing paths and one local path).

## Main declarations

- `Papers.arxiv_2609_07949.thm_eleven_gap`, `Papers.arxiv_2609_07949.thm_eleven_gap_rat`,
  `Papers.arxiv_2609_07949.thm_eleven_gap_steps`,
  `Papers.arxiv_2609_07949.thm_eleven_gap_rat_steps`: intermediate `4 / 11` LP-rounding theorems.
- `Papers.arxiv_2609_07949.thm_main`, `Papers.arxiv_2609_07949.thm_main_rat`,
  `Papers.arxiv_2609_07949.thm_main_steps`, `Papers.arxiv_2609_07949.thm_main_rat_steps`:
  main `2 / 5` LP-rounding theorems.
- `Papers.arxiv_2609_07949.two_fifth_le_treeMCFIntegralityGap`,
  `Papers.arxiv_2609_07949.treeMCFIntegralityGap_le_two_thirds`,
  `Papers.arxiv_2609_07949.treeMCFIntegralityGap_bounds`: global integrality gap lower and
  upper bounds `2 / 5 ≤ treeMCFIntegralityGap ≤ 2 / 3`.
- `Papers.arxiv_2609_07949.witness_quartetTree_nonvacuous`,
  `Papers.arxiv_2609_07949.witness_quartetTree_tenColor_caseTwo`: concrete multi-internal-node
  non-vacuity witnesses.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.07949v1`),
`sec:introduction` (`thm:eleven-gap`, lines 74--80; `thm:main`, lines 84--90; three-leaf star `2/3`
upper bound, lines 96--97), `sec:rounding` (lines 179--185), and `sec:algorithm` (lines 273--279).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07949

open SimpleGraph

/-! ### 1. Intermediate 4/11 Rounding Theorems (`thm:eleven-gap`) -/

section ElevenGap

private theorem card_internalNodes_enlargedTree_le {V ι : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (F : Finset ι) (s t : ι → V) :
    (enlargedTree T F s t).internalNodes.card ≤ Fintype.card V := by
  classical
  have hsub : (enlargedTree T F s t).internalNodes ⊆
      Finset.univ.image (Sum.inl : V → V ⊕ (F × Bool)) := by
    intro z hz
    rcases z with v | p
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
    · exfalso
      exact (mem_internalNodes_iff.mp hz)
        (mem_leaves_iff.mp (inr_mem_leaves_enlargedTree T F s t p))
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_univ)

private theorem eleven_coloring_fourCopy {V ι : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u : Sym2 V → ℕ}
    (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e) (F : Finset ι) (s t : ι → V)
    (J : Finset (F × Fin 4))
    (hleaf : IsLeafPathSystem (enlargedTree T F s t) J (copySrc F) (copyDst F))
    (hload : ∀ e ∈ (enlargedTree T F s t).edgeSet,
      edgeLoad (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) J e ≤
        4 * enlargedCap u e + 2) :
    ∃ col : F × Fin 4 → Fin 11,
      IsValidPathColoring (enlargedTree T F s t) (isTree_enlargedTree hT F s t)
        (enlargedCap u) J (copySrc F) (copyDst F) col :=
  thm_eleven (isTree_enlargedTree hT F s t) (fun _ he ↦ one_le_enlargedCap hu he)
    J (copySrc F) (copyDst F) hleaf hload

/-- **4/11 LP-rounding theorem (`thm:eleven-gap`)**: for every feasible solution `x` to the tree
multicommodity flow LP relaxation with positive integer capacities `u` and nonnegative weights `w`,
there exists a capacity-feasible subset `S ⊆ F` of weight at least `(4 / 11) * ∑ f ∈ F, w f * x f`.
-/
theorem thm_eleven_gap {V ι : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V) (w : ι → ℝ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℝ) (hx : IsLPFeasible T hT u F s t x) :
    ∃ S ⊆ F, IsFeasibleSubset T hT u s t S ∧
      (4 / 11 : ℝ) * lpObjective F w x ≤ requestWeight w S := by
  classical
  cases nonempty_fintype V
  simpa using exists_feasibleSubset_of_leafPathColoring T hT u hu F s t w hw x hx
    (k := 11) (by decide) (fun J hleaf hload ↦ eleven_coloring_fourCopy hT hu F s t J hleaf hload)

/-- Rational-input specialization of `thm_eleven_gap` for `w, x : ι → ℚ`. -/
theorem thm_eleven_gap_rat {V ι : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V) (w : ι → ℚ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℚ)
    (hx_load : ∀ e ∈ T.edgeSet,
      (∑ f ∈ F, @ite ℚ (usesEdge hT s t f e) (Classical.propDecidable _) (x f) 0) ≤ u e)
    (hx_box : ∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1) :
    ∃ S ⊆ F, IsFeasibleSubset T hT u s t S ∧
      (4 / 11 : ℚ) * (∑ f ∈ F, w f * x f) ≤ ∑ f ∈ S, w f := by
  classical
  cases nonempty_fintype V
  simpa using exists_feasibleSubset_of_leafPathColoring_rat T hT u hu F s t w hw x hx_load
    hx_box (k := 11) (by decide)
    (fun J hleaf hload ↦ eleven_coloring_fourCopy hT hu F s t J hleaf hload)

/-- Quantitative algorithmic `4 / 11` rounding theorem exhibiting both the KPP iterated-relaxation
step chain (`m_kpp ≤ 6 * F.card + T.edgeFinset.card`) and the star-contraction reduction chain
(`k_star ≤ Fintype.card V - 1`) on `enlargedTree T F s t`. -/
theorem thm_eleven_gap_steps {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V) (w : ι → ℝ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℝ) (hx : IsLPFeasible T hT u F s t x) :
    ∃ (m_kpp k_star : ℕ)
      (FSeq : ℕ → Finset (F × Fin 4))
      (ESeq : ℕ → Finset (Sym2 (V ⊕ (F × Bool))))
      (J : Finset (F × Fin 4))
      (USeq : Fin (k_star + 1) → Finset (V ⊕ (F × Bool)))
      (col : F × Fin 4 → Fin 11)
      (S : Finset ι),
      m_kpp ≤ 6 * F.card + T.edgeFinset.card ∧
      k_star ≤ Fintype.card V - 1 ∧
      FSeq 0 = Finset.univ ∧ ESeq 0 = (enlargedTree T F s t).edgeFinset ∧ FSeq m_kpp = ∅ ∧
      (∀ i < m_kpp, FSeq (i + 1) ⊆ FSeq i ∧ ESeq (i + 1) ⊆ ESeq i ∧
        (FSeq (i + 1)).card + (ESeq (i + 1)).card < (FSeq i).card + (ESeq i).card) ∧
      USeq 0 = Finset.univ ∧
      (∀ i : Fin k_star,
        IsStarContractionStep (enlargedTree T F s t) (USeq i.castSucc) (USeq i.succ)) ∧
      ((enlargedTree T F s t).induce
        (USeq (Fin.last k_star) : Set (V ⊕ (F × Bool)))).internalNodes.card ≤ 1 ∧
      IsValidPathColoring (enlargedTree T F s t) (isTree_enlargedTree hT F s t)
        (enlargedCap u) J (copySrc F) (copyDst F) col ∧
      S ⊆ F ∧ IsFeasibleSubset T hT u s t S ∧
      (4 / 11 : ℝ) * lpObjective F w x ≤ requestWeight w S := by
  classical
  obtain ⟨m_kpp, FSeq, ESeq, J, hm_kpp, hF0, hE0, hFm, hstep, hleaf, hobj4, hload⟩ :=
    exists_kpp_fourCopy_selection_steps T hT u hu F s t w hw x hx
  obtain ⟨k_star, USeq, hk_star, -, hU0, hUsteps, -, -, hUlast⟩ :=
    exists_starContraction_chain (isTree_enlargedTree hT F s t)
  have hk_le : k_star ≤ Fintype.card V - 1 :=
    hk_star.trans (Nat.sub_le_sub_right (card_internalNodes_enlargedTree_le F s t) 1)
  obtain ⟨col, hvalid⟩ := eleven_coloring_fourCopy hT hu F s t J hleaf hload
  obtain ⟨S, hSF, hS_feas, hwS⟩ :=
    exists_feasibleSubset_of_validPathColoring_fourCopy T hT u F s t w J (by decide) col hvalid
  have hw_gap : (4 / 11 : ℝ) * lpObjective F w x ≤ requestWeight w S := by
    have hk_nonneg : (0 : ℝ) ≤ 1 / (11 : ℝ) := by positivity
    calc
      (4 / 11 : ℝ) * lpObjective F w x = (1 / (11 : ℝ)) * (4 * lpObjective F w x) := by ring
      _ ≤ (1 / (11 : ℝ)) * requestWeight (copyWeight w) J :=
        mul_le_mul_of_nonneg_left hobj4 hk_nonneg
      _ ≤ requestWeight w S := by simpa using hwS
  exact ⟨m_kpp, k_star, FSeq, ESeq, J, USeq, col, S, hm_kpp, hk_le, hF0, hE0, hFm, hstep,
    hU0, hUsteps, hUlast, hvalid, hSF, hS_feas, hw_gap⟩

/-- Rational-input algorithmic `4 / 11` rounding theorem with explicit KPP and star-contraction
step bounds (`m_kpp ≤ 6 * F.card + T.edgeFinset.card` and `k_star ≤ Fintype.card V - 1`). -/
theorem thm_eleven_gap_rat_steps {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V) (w : ι → ℚ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℚ)
    (hx_load : ∀ e ∈ T.edgeSet,
      (∑ f ∈ F, @ite ℚ (usesEdge hT s t f e) (Classical.propDecidable _) (x f) 0) ≤ u e)
    (hx_box : ∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1) :
    ∃ (m_kpp k_star : ℕ)
      (FSeq : ℕ → Finset (F × Fin 4))
      (ESeq : ℕ → Finset (Sym2 (V ⊕ (F × Bool))))
      (J : Finset (F × Fin 4))
      (USeq : Fin (k_star + 1) → Finset (V ⊕ (F × Bool)))
      (col : F × Fin 4 → Fin 11)
      (S : Finset ι),
      m_kpp ≤ 6 * F.card + T.edgeFinset.card ∧
      k_star ≤ Fintype.card V - 1 ∧
      FSeq 0 = Finset.univ ∧ ESeq 0 = (enlargedTree T F s t).edgeFinset ∧ FSeq m_kpp = ∅ ∧
      (∀ i < m_kpp, FSeq (i + 1) ⊆ FSeq i ∧ ESeq (i + 1) ⊆ ESeq i ∧
        (FSeq (i + 1)).card + (ESeq (i + 1)).card < (FSeq i).card + (ESeq i).card) ∧
      USeq 0 = Finset.univ ∧
      (∀ i : Fin k_star,
        IsStarContractionStep (enlargedTree T F s t) (USeq i.castSucc) (USeq i.succ)) ∧
      ((enlargedTree T F s t).induce
        (USeq (Fin.last k_star) : Set (V ⊕ (F × Bool)))).internalNodes.card ≤ 1 ∧
      IsValidPathColoring (enlargedTree T F s t) (isTree_enlargedTree hT F s t)
        (enlargedCap u) J (copySrc F) (copyDst F) col ∧
      S ⊆ F ∧ IsFeasibleSubset T hT u s t S ∧
      (4 / 11 : ℚ) * (∑ f ∈ F, w f * x f) ≤ ∑ f ∈ S, w f := by
  have hxR : IsLPFeasible T hT u F s t (fun f ↦ (x f : ℝ)) := by
    rw [isLPFeasible_iff]
    refine ⟨fun e he ↦ ?_, fun f hf ↦ ?_⟩
    · rw [fractionalEdgeLoad_def]
      have hcast : (∑ f ∈ F, @ite ℝ (usesEdge hT s t f e) (Classical.propDecidable _)
          (x f : ℝ) 0) =
          ((∑ f ∈ F, @ite ℚ (usesEdge hT s t f e) (Classical.propDecidable _)
            (x f) 0 : ℚ) : ℝ) := by
        rw [Rat.cast_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        split_ifs <;> simp
      rw [hcast]
      exact_mod_cast hx_load e he
    · exact ⟨by exact_mod_cast (hx_box f hf).1, by exact_mod_cast (hx_box f hf).2⟩
  obtain ⟨m_kpp, k_star, FSeq, ESeq, J, USeq, col, S, hm_kpp, hk_le, hF0, hE0, hFm, hstep,
      hU0, hUsteps, hUlast, hvalid, hSF, hS_feas, hw_gap⟩ :=
    thm_eleven_gap_steps T hT u hu F s t (fun f ↦ (w f : ℝ))
      (fun f hf ↦ by exact_mod_cast hw f hf) (fun f ↦ (x f : ℝ)) hxR
  rw [lpObjective_apply, requestWeight_apply] at hw_gap
  have hq : ((4 / 11 * ∑ f ∈ F, w f * x f : ℚ) : ℝ) ≤ ((∑ f ∈ S, w f : ℚ) : ℝ) := by
    push_cast
    exact hw_gap
  exact ⟨m_kpp, k_star, FSeq, ESeq, J, USeq, col, S, hm_kpp, hk_le, hF0, hE0, hFm, hstep,
    hU0, hUsteps, hUlast, hvalid, hSF, hS_feas, Rat.cast_le.mp hq⟩

end ElevenGap

/-! ### 2. Main 2/5 Rounding Theorems (`thm:main`) -/

section MainTwoFifthGap

private theorem ten_coloring_fourCopy {V ι : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u : Sym2 V → ℕ}
    (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e) (F : Finset ι) (s t : ι → V)
    (J : Finset (F × Fin 4))
    (hleaf : IsLeafPathSystem (enlargedTree T F s t) J (copySrc F) (copyDst F))
    (hload : ∀ e ∈ (enlargedTree T F s t).edgeSet,
      edgeLoad (isTree_enlargedTree hT F s t) (copySrc F) (copyDst F) J e ≤
        4 * enlargedCap u e + 2) :
    ∃ col : F × Fin 4 → Fin 10,
      IsValidPathColoring (enlargedTree T F s t) (isTree_enlargedTree hT F s t)
        (enlargedCap u) J (copySrc F) (copyDst F) col :=
  thm_ten (isTree_enlargedTree hT F s t) (fun _ he ↦ one_le_enlargedCap hu he)
    J (copySrc F) (copyDst F) hleaf hload

/-- **Main 2/5 LP-rounding theorem (`thm:main`)**: for every feasible solution `x` to the tree
multicommodity flow LP relaxation with positive integer capacities `u` and nonnegative weights `w`,
there exists a capacity-feasible subset `S ⊆ F` of weight at least `(2 / 5) * ∑ f ∈ F, w f * x f`.
-/
theorem thm_main {V ι : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V) (w : ι → ℝ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℝ) (hx : IsLPFeasible T hT u F s t x) :
    ∃ S ⊆ F, IsFeasibleSubset T hT u s t S ∧
      (2 / 5 : ℝ) * lpObjective F w x ≤ requestWeight w S := by
  classical
  cases nonempty_fintype V
  obtain ⟨S, hSF, hS_feas, hwS⟩ :=
    exists_feasibleSubset_of_leafPathColoring T hT u hu F s t w hw x hx
      (k := 10) (by decide) (fun J hleaf hload ↦ ten_coloring_fourCopy hT hu F s t J hleaf hload)
  refine ⟨S, hSF, hS_feas, ?_⟩
  calc
    (2 / 5 : ℝ) * lpObjective F w x = (4 / ((10 : ℕ) : ℝ)) * lpObjective F w x := by norm_num
    _ ≤ requestWeight w S := hwS

/-- Rational-input specialization of `thm_main` for `w, x : ι → ℚ`. -/
theorem thm_main_rat {V ι : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V) (w : ι → ℚ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℚ)
    (hx_load : ∀ e ∈ T.edgeSet,
      (∑ f ∈ F, @ite ℚ (usesEdge hT s t f e) (Classical.propDecidable _) (x f) 0) ≤ u e)
    (hx_box : ∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1) :
    ∃ S ⊆ F, IsFeasibleSubset T hT u s t S ∧
      (2 / 5 : ℚ) * (∑ f ∈ F, w f * x f) ≤ ∑ f ∈ S, w f := by
  classical
  cases nonempty_fintype V
  obtain ⟨S, hSF, hS_feas, hwS⟩ :=
    exists_feasibleSubset_of_leafPathColoring_rat T hT u hu F s t w hw x hx_load
      hx_box (k := 10) (by decide)
      (fun J hleaf hload ↦ ten_coloring_fourCopy hT hu F s t J hleaf hload)
  refine ⟨S, hSF, hS_feas, ?_⟩
  calc
    (2 / 5 : ℚ) * ∑ f ∈ F, w f * x f =
        (4 / ((10 : ℕ) : ℚ)) * ∑ f ∈ F, w f * x f := by norm_num
    _ ≤ ∑ f ∈ S, w f := hwS

/-- Quantitative algorithmic `2 / 5` rounding theorem combining the KPP step chain
(`m_kpp ≤ 6 * F.card + T.edgeFinset.card`) and the 10-coloring reduction step chain
(`k_ten ≤ (T.edgeFinset.card + 2 * F.card) * (4 * F.card + 1)`) on `enlargedTree T F s t`. -/
theorem thm_main_steps {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V) (w : ι → ℝ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℝ) (hx : IsLPFeasible T hT u F s t x) :
    ∃ (m_kpp k_ten : ℕ)
      (FSeq : ℕ → Finset (F × Fin 4))
      (ESeq : ℕ → Finset (Sym2 (V ⊕ (F × Bool))))
      (J : Finset (F × Fin 4))
      (bins : ∀ a : V ⊕ (F × Bool),
        Finpartition (pathsEndingAt J (copySrc F) (copyDst F) a))
      (col : F × Fin 4 → Fin 10)
      (S : Finset ι),
      m_kpp ≤ 6 * F.card + T.edgeFinset.card ∧
      k_ten ≤ (T.edgeFinset.card + 2 * F.card) * (4 * F.card + 1) ∧
      FSeq 0 = Finset.univ ∧ ESeq 0 = (enlargedTree T F s t).edgeFinset ∧ FSeq m_kpp = ∅ ∧
      (∀ i < m_kpp, FSeq (i + 1) ⊆ FSeq i ∧ ESeq (i + 1) ⊆ ESeq i ∧
        (FSeq (i + 1)).card + (ESeq (i + 1)).card < (FSeq i).card + (ESeq i).card) ∧
      TenColorReductionTerminatesIn k_ten (enlargedTree T F s t)
        (isTree_enlargedTree hT F s t) (enlargedCap u) J (copySrc F) (copyDst F) bins ∧
      RespectsLeafBins (enlargedTree T F s t) bins col ∧
      IsValidPathColoring (enlargedTree T F s t) (isTree_enlargedTree hT F s t)
        (enlargedCap u) J (copySrc F) (copyDst F) col ∧
      S ⊆ F ∧ IsFeasibleSubset T hT u s t S ∧
      (2 / 5 : ℝ) * lpObjective F w x ≤ requestWeight w S := by
  classical
  obtain ⟨m_kpp, FSeq, ESeq, J, hm_kpp, hF0, hE0, hFm, hstep, hleaf, hobj4, hload⟩ :=
    exists_kpp_fourCopy_selection_steps T hT u hu F s t w hw x hx
  set hTe := isTree_enlargedTree hT F s t
  have hu_en : ∀ e ∈ (enlargedTree T F s t).edgeSet, 1 ≤ enlargedCap u e :=
    fun _ he ↦ one_le_enlargedCap hu he
  obtain ⟨bins, hbins, -⟩ :=
    exists_initial_validLeafBinning hTe hu_en J (copySrc F) (copyDst F) hleaf hload
  obtain ⟨k_ten, col, hk_ten, hchain, hresp, hvalid⟩ :=
    exists_tenColor_step_bound hTe hu_en J (copySrc F) (copyDst F) hleaf bins hbins
  have hJ_card : J.card ≤ 4 * F.card :=
    (Finset.card_le_univ J).trans_eq (card_fourCopy F)
  have hk_bound : k_ten ≤ (T.edgeFinset.card + 2 * F.card) * (4 * F.card + 1) := by
    rw [card_edges_enlargedTree hT F s t] at hk_ten
    exact hk_ten.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hJ_card))
  obtain ⟨S, hSF, hS_feas, hwS⟩ :=
    exists_feasibleSubset_of_validPathColoring_fourCopy T hT u F s t w J (by decide) col hvalid
  have hw_gap : (2 / 5 : ℝ) * lpObjective F w x ≤ requestWeight w S := by
    have hk_nonneg : (0 : ℝ) ≤ 1 / (10 : ℝ) := by positivity
    calc
      (2 / 5 : ℝ) * lpObjective F w x = (1 / (10 : ℝ)) * (4 * lpObjective F w x) := by ring
      _ ≤ (1 / (10 : ℝ)) * requestWeight (copyWeight w) J :=
        mul_le_mul_of_nonneg_left hobj4 hk_nonneg
      _ ≤ requestWeight w S := by simpa using hwS
  exact ⟨m_kpp, k_ten, FSeq, ESeq, J, bins, col, S, hm_kpp, hk_bound, hF0, hE0, hFm, hstep,
    hchain, hresp, hvalid, hSF, hS_feas, hw_gap⟩

/-- Rational-input algorithmic `2 / 5` rounding theorem with explicit KPP and 10-coloring
reduction step bounds. -/
theorem thm_main_rat_steps {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V) (w : ι → ℚ) (hw : ∀ f ∈ F, 0 ≤ w f)
    (x : ι → ℚ)
    (hx_load : ∀ e ∈ T.edgeSet,
      (∑ f ∈ F, @ite ℚ (usesEdge hT s t f e) (Classical.propDecidable _) (x f) 0) ≤ u e)
    (hx_box : ∀ f ∈ F, 0 ≤ x f ∧ x f ≤ 1) :
    ∃ (m_kpp k_ten : ℕ)
      (FSeq : ℕ → Finset (F × Fin 4))
      (ESeq : ℕ → Finset (Sym2 (V ⊕ (F × Bool))))
      (J : Finset (F × Fin 4))
      (bins : ∀ a : V ⊕ (F × Bool),
        Finpartition (pathsEndingAt J (copySrc F) (copyDst F) a))
      (col : F × Fin 4 → Fin 10)
      (S : Finset ι),
      m_kpp ≤ 6 * F.card + T.edgeFinset.card ∧
      k_ten ≤ (T.edgeFinset.card + 2 * F.card) * (4 * F.card + 1) ∧
      FSeq 0 = Finset.univ ∧ ESeq 0 = (enlargedTree T F s t).edgeFinset ∧ FSeq m_kpp = ∅ ∧
      (∀ i < m_kpp, FSeq (i + 1) ⊆ FSeq i ∧ ESeq (i + 1) ⊆ ESeq i ∧
        (FSeq (i + 1)).card + (ESeq (i + 1)).card < (FSeq i).card + (ESeq i).card) ∧
      TenColorReductionTerminatesIn k_ten (enlargedTree T F s t)
        (isTree_enlargedTree hT F s t) (enlargedCap u) J (copySrc F) (copyDst F) bins ∧
      RespectsLeafBins (enlargedTree T F s t) bins col ∧
      IsValidPathColoring (enlargedTree T F s t) (isTree_enlargedTree hT F s t)
        (enlargedCap u) J (copySrc F) (copyDst F) col ∧
      S ⊆ F ∧ IsFeasibleSubset T hT u s t S ∧
      (2 / 5 : ℚ) * (∑ f ∈ F, w f * x f) ≤ ∑ f ∈ S, w f := by
  have hxR : IsLPFeasible T hT u F s t (fun f ↦ (x f : ℝ)) := by
    rw [isLPFeasible_iff]
    refine ⟨fun e he ↦ ?_, fun f hf ↦ ?_⟩
    · rw [fractionalEdgeLoad_def]
      have hcast : (∑ f ∈ F, @ite ℝ (usesEdge hT s t f e) (Classical.propDecidable _)
          (x f : ℝ) 0) =
          ((∑ f ∈ F, @ite ℚ (usesEdge hT s t f e) (Classical.propDecidable _)
            (x f) 0 : ℚ) : ℝ) := by
        rw [Rat.cast_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        split_ifs <;> simp
      rw [hcast]
      exact_mod_cast hx_load e he
    · exact ⟨by exact_mod_cast (hx_box f hf).1, by exact_mod_cast (hx_box f hf).2⟩
  obtain ⟨m_kpp, k_ten, FSeq, ESeq, J, bins, col, S, hm_kpp, hk_bound, hF0, hE0, hFm, hstep,
      hchain, hresp, hvalid, hSF, hS_feas, hw_gap⟩ :=
    thm_main_steps T hT u hu F s t (fun f ↦ (w f : ℝ))
      (fun f hf ↦ by exact_mod_cast hw f hf) (fun f ↦ (x f : ℝ)) hxR
  rw [lpObjective_apply, requestWeight_apply] at hw_gap
  have hq : ((2 / 5 * ∑ f ∈ F, w f * x f : ℚ) : ℝ) ≤ ((∑ f ∈ S, w f : ℚ) : ℝ) := by
    push_cast
    exact hw_gap
  exact ⟨m_kpp, k_ten, FSeq, ESeq, J, bins, col, S, hm_kpp, hk_bound, hF0, hE0, hFm, hstep,
    hchain, hresp, hvalid, hSF, hS_feas, Rat.cast_le.mp hq⟩

end MainTwoFifthGap

/-! ### 3. Three-Leaf Star 2/3 Witness and Global Integrality Gap Bounds -/

section IntegralityGapBounds

/-- On any finite tree with positive edge capacities and nonnegative request weights,
`(2 / 5) * optLPValue ≤ optIntegralValue`. -/
theorem two_fifth_mul_optLPValue_le_optIntegralValue {V ι : Type*} [Finite V]
    (T : SimpleGraph V) (hT : T.IsTree) (u : Sym2 V → ℕ) (hu : ∀ e ∈ T.edgeSet, 1 ≤ u e)
    (F : Finset ι) (s t : ι → V) (w : ι → ℝ) (hw : ∀ f ∈ F, 0 ≤ w f) :
    (2 / 5 : ℝ) * optLPValue T hT u F s t w ≤ optIntegralValue T hT u F s t w := by
  have hne : (lpObjective F w '' {x : ι → ℝ | IsLPFeasible T hT u F s t x}).Nonempty :=
    ⟨0, 0, isLPFeasible_zero T hT u F s t, lpObjective_zero F w⟩
  have hsup : optLPValue T hT u F s t w ≤ (5 / 2 : ℝ) * optIntegralValue T hT u F s t w := by
    rw [optLPValue_def]
    refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨S, hSF, hS_feas, hwS⟩ := thm_main T hT u hu F s t w hw x hx
    have hle := requestWeight_le_optIntegralValue w hSF hS_feas
    linarith
  linarith

/-- Every ratio in `achievableGapRatios` is at least `2 / 5`. -/
theorem two_fifth_le_mem_achievableGapRatios {r : ℝ} (hr : r ∈ achievableGapRatios) :
    (2 / 5 : ℝ) ≤ r := by
  rw [achievableGapRatios_def] at hr
  obtain ⟨n, m, T, hT, u, s, t, w, hu, hw, hpos, rfl⟩ := hr
  rw [le_div_iff₀ hpos]
  exact two_fifth_mul_optLPValue_le_optIntegralValue T hT u hu Finset.univ s t w
    (fun f _ ↦ hw f)

/-- Source endpoints of the three unit-weight requests between pairs of leaves on the three-leaf
star `starGraph (0 : Fin 4)`. -/
def threeLeafSrc : Fin 3 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 1

@[simp] theorem threeLeafSrc_zero : threeLeafSrc 0 = 1 := by rfl
@[simp] theorem threeLeafSrc_one : threeLeafSrc 1 = 2 := by rfl
@[simp] theorem threeLeafSrc_two : threeLeafSrc 2 = 1 := by rfl

/-- Target endpoints of the three unit-weight requests between pairs of leaves on the three-leaf
star `starGraph (0 : Fin 4)`. -/
def threeLeafDst : Fin 3 → Fin 4
  | 0 => 2
  | 1 => 3
  | 2 => 3

@[simp] theorem threeLeafDst_zero : threeLeafDst 0 = 2 := by rfl
@[simp] theorem threeLeafDst_one : threeLeafDst 1 = 3 := by rfl
@[simp] theorem threeLeafDst_two : threeLeafDst 2 = 3 := by rfl

private theorem threeLeaf_uniquePath_edges {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ((isTree_starGraph (0 : Fin 4)).uniquePath a b).edges = [s(a, 0), s(0, b)] := by
  let p : (starGraph (0 : Fin 4)).Walk a b :=
    Walk.cons (starGraph_center_adj' ha.symm)
      (Walk.cons (starGraph_center_adj hb.symm) Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, ha, hb.symm, hab]
  rw [← (isTree_starGraph (0 : Fin 4)).uniquePath_eq_of_isPath hp]
  simp [p]

private theorem threeLeaf_usesEdge_iff (f : Fin 3) (e : Sym2 (Fin 4)) :
    usesEdge (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst f e ↔
      match f with
      | 0 => e = s(1, 0) ∨ e = s(0, 2)
      | 1 => e = s(2, 0) ∨ e = s(0, 3)
      | 2 => e = s(1, 0) ∨ e = s(0, 3) := by
  fin_cases f <;> simp only [usesEdge_iff, threeLeafSrc, threeLeafDst]
  · rw [threeLeaf_uniquePath_edges (by decide) (by decide) (by decide)]; simp
  · rw [threeLeaf_uniquePath_edges (by decide) (by decide) (by decide)]; simp
  · rw [threeLeaf_uniquePath_edges (by decide) (by decide) (by decide)]; simp

private theorem threeLeaf_fractionalLoad_01 (y : Fin 3 → ℝ) :
    fractionalEdgeLoad (isTree_starGraph (0 : Fin 4)) Finset.univ threeLeafSrc threeLeafDst
      y s(0, 1) = y 0 + y 2 := by
  rw [fractionalEdgeLoad_def, Fin.sum_univ_three]
  have h0 : usesEdge (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst 0 s(0, 1) :=
    (threeLeaf_usesEdge_iff 0 s(0, 1)).mpr (Or.inl Sym2.eq_swap)
  have h1 : ¬usesEdge (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst 1 s(0, 1) := by
    rw [threeLeaf_usesEdge_iff]
    rintro (h | h) <;> exact absurd h (by decide)
  have h2 : usesEdge (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst 2 s(0, 1) :=
    (threeLeaf_usesEdge_iff 2 s(0, 1)).mpr (Or.inl Sym2.eq_swap)
  simp only [h0, h1, h2, ↓reduceIte, add_zero]

private theorem threeLeaf_fractionalLoad_02 (y : Fin 3 → ℝ) :
    fractionalEdgeLoad (isTree_starGraph (0 : Fin 4)) Finset.univ threeLeafSrc threeLeafDst
      y s(0, 2) = y 0 + y 1 := by
  rw [fractionalEdgeLoad_def, Fin.sum_univ_three]
  have h0 : usesEdge (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst 0 s(0, 2) :=
    (threeLeaf_usesEdge_iff 0 s(0, 2)).mpr (Or.inr rfl)
  have h1 : usesEdge (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst 1 s(0, 2) :=
    (threeLeaf_usesEdge_iff 1 s(0, 2)).mpr (Or.inl Sym2.eq_swap)
  have h2 : ¬usesEdge (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst 2 s(0, 2) := by
    rw [threeLeaf_usesEdge_iff]
    rintro (h | h) <;> exact absurd h (by decide)
  simp only [h0, h1, h2, ↓reduceIte, add_zero]

private theorem threeLeaf_fractionalLoad_03 (y : Fin 3 → ℝ) :
    fractionalEdgeLoad (isTree_starGraph (0 : Fin 4)) Finset.univ threeLeafSrc threeLeafDst
      y s(0, 3) = y 1 + y 2 := by
  rw [fractionalEdgeLoad_def, Fin.sum_univ_three]
  have h0 : ¬usesEdge (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst 0 s(0, 3) := by
    rw [threeLeaf_usesEdge_iff]
    rintro (h | h) <;> exact absurd h (by decide)
  have h1 : usesEdge (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst 1 s(0, 3) :=
    (threeLeaf_usesEdge_iff 1 s(0, 3)).mpr (Or.inr rfl)
  have h2 : usesEdge (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst 2 s(0, 3) :=
    (threeLeaf_usesEdge_iff 2 s(0, 3)).mpr (Or.inr rfl)
  simp only [h0, h1, h2, ↓reduceIte, zero_add]

private theorem starGraph_fin4_edge_cases {e : Sym2 (Fin 4)}
    (he : e ∈ (starGraph (0 : Fin 4)).edgeSet) :
    e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(0, 3) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet, starGraph_adj] at he
    fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]

/-- On the three-leaf star `starGraph (0 : Fin 4)` with unit capacities and weight-one requests
between each pair of leaves, assigning `x_f = 1 / 2` gives a feasible LP solution of objective
`3 / 2`. -/
theorem threeLeafStar_half_isLPFeasible :
    IsLPFeasible (starGraph (0 : Fin 4)) (isTree_starGraph 0) (fun _ ↦ 1) Finset.univ
      threeLeafSrc threeLeafDst (fun _ ↦ (1 / 2 : ℝ)) ∧
      lpObjective (Finset.univ : Finset (Fin 3)) (fun _ ↦ 1) (fun _ ↦ (1 / 2 : ℝ)) = 3 / 2 := by
  rw [isLPFeasible_iff]
  refine ⟨⟨fun e he ↦ ?_, fun _ _ ↦ by norm_num⟩, ?_⟩
  · rcases starGraph_fin4_edge_cases he with rfl | rfl | rfl
    · rw [threeLeaf_fractionalLoad_01]; norm_num
    · rw [threeLeaf_fractionalLoad_02]; norm_num
    · rw [threeLeaf_fractionalLoad_03]; norm_num
  · rw [lpObjective_apply, Fin.sum_univ_three]
    norm_num

/-- The LP optimum of the three-leaf star instance `starGraph (0 : Fin 4)` is `3 / 2`. -/
theorem threeLeafStar_optLPValue :
    optLPValue (starGraph (0 : Fin 4)) (isTree_starGraph 0) (fun _ ↦ 1) Finset.univ
      threeLeafSrc threeLeafDst (fun _ ↦ 1) = 3 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [optLPValue_def]
    refine csSup_le ⟨3 / 2, fun _ ↦ (1 / 2 : ℝ), threeLeafStar_half_isLPFeasible.1,
      threeLeafStar_half_isLPFeasible.2⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    change IsLPFeasible (starGraph (0 : Fin 4)) (isTree_starGraph 0) (fun _ ↦ 1) Finset.univ
      threeLeafSrc threeLeafDst y at hy
    rw [isLPFeasible_iff] at hy
    have h01 : y 0 + y 2 ≤ 1 := by
      rw [← threeLeaf_fractionalLoad_01 y]
      simpa using hy.1 s(0, 1) ((starGraph (0 : Fin 4)).mem_edgeSet.mpr (by simp))
    have h02 : y 0 + y 1 ≤ 1 := by
      rw [← threeLeaf_fractionalLoad_02 y]
      simpa using hy.1 s(0, 2) ((starGraph (0 : Fin 4)).mem_edgeSet.mpr (by simp))
    have h03 : y 1 + y 2 ≤ 1 := by
      rw [← threeLeaf_fractionalLoad_03 y]
      simpa using hy.1 s(0, 3) ((starGraph (0 : Fin 4)).mem_edgeSet.mpr (by simp))
    rw [lpObjective_apply, Fin.sum_univ_three]
    linarith
  · rw [← threeLeafStar_half_isLPFeasible.2]
    exact lpObjective_le_optLPValue (fun _ _ ↦ zero_le_one) threeLeafStar_half_isLPFeasible.1

private theorem threeLeafStar_card_le_one_of_feasible {S : Finset (Fin 3)}
    (hS : IsFeasibleSubset (starGraph (0 : Fin 4)) (isTree_starGraph 0) (fun _ ↦ 1)
      threeLeafSrc threeLeafDst S) : S.card ≤ 1 := by
  rw [isFeasibleSubset_iff] at hS
  by_contra hgt
  have h1lt : 1 < S.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
  have check_edge : ∀ e ∈ (starGraph (0 : Fin 4)).edgeSet,
      usesEdge (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst a e →
      usesEdge (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst b e → False := by
    intro e he hae hbe
    have hload := hS e he
    rw [edgeLoad_eq_card_filter] at hload
    have hpair : ({a, b} : Finset (Fin 3)) ⊆
        S.filter fun f ↦ e ∈ ((isTree_starGraph (0 : Fin 4)).uniquePath
          (threeLeafSrc f) (threeLeafDst f)).edges := by
      intro x hx
      rw [Finset.mem_filter]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨ha, usesEdge_iff.mp hae⟩
      · rw [Finset.mem_singleton.mp hx]
        exact ⟨hb, usesEdge_iff.mp hbe⟩
    have h2 : 2 ≤ (S.filter fun f ↦ e ∈ ((isTree_starGraph (0 : Fin 4)).uniquePath
        (threeLeafSrc f) (threeLeafDst f)).edges).card := by
      calc
        2 = ({a, b} : Finset (Fin 3)).card := (Finset.card_pair hab).symm
        _ ≤ _ := Finset.card_le_card hpair
    omega
  fin_cases a <;> fin_cases b
  · exact hab rfl
  · exact check_edge s(0, 2) ((starGraph (0 : Fin 4)).mem_edgeSet.mpr (by simp))
      ((threeLeaf_usesEdge_iff 0 s(0, 2)).mpr (Or.inr rfl))
      ((threeLeaf_usesEdge_iff 1 s(0, 2)).mpr (Or.inl Sym2.eq_swap))
  · exact check_edge s(0, 1) ((starGraph (0 : Fin 4)).mem_edgeSet.mpr (by simp))
      ((threeLeaf_usesEdge_iff 0 s(0, 1)).mpr (Or.inl Sym2.eq_swap))
      ((threeLeaf_usesEdge_iff 2 s(0, 1)).mpr (Or.inl Sym2.eq_swap))
  · exact check_edge s(0, 2) ((starGraph (0 : Fin 4)).mem_edgeSet.mpr (by simp))
      ((threeLeaf_usesEdge_iff 1 s(0, 2)).mpr (Or.inl Sym2.eq_swap))
      ((threeLeaf_usesEdge_iff 0 s(0, 2)).mpr (Or.inr rfl))
  · exact hab rfl
  · exact check_edge s(0, 3) ((starGraph (0 : Fin 4)).mem_edgeSet.mpr (by simp))
      ((threeLeaf_usesEdge_iff 1 s(0, 3)).mpr (Or.inr rfl))
      ((threeLeaf_usesEdge_iff 2 s(0, 3)).mpr (Or.inr rfl))
  · exact check_edge s(0, 1) ((starGraph (0 : Fin 4)).mem_edgeSet.mpr (by simp))
      ((threeLeaf_usesEdge_iff 2 s(0, 1)).mpr (Or.inl Sym2.eq_swap))
      ((threeLeaf_usesEdge_iff 0 s(0, 1)).mpr (Or.inl Sym2.eq_swap))
  · exact check_edge s(0, 3) ((starGraph (0 : Fin 4)).mem_edgeSet.mpr (by simp))
      ((threeLeaf_usesEdge_iff 2 s(0, 3)).mpr (Or.inr rfl))
      ((threeLeaf_usesEdge_iff 1 s(0, 3)).mpr (Or.inr rfl))
  · exact hab rfl

/-- The integral optimum of the three-leaf star instance `starGraph (0 : Fin 4)` is `1`. -/
theorem threeLeafStar_optIntegralValue :
    optIntegralValue (starGraph (0 : Fin 4)) (isTree_starGraph 0) (fun _ ↦ 1) Finset.univ
      threeLeafSrc threeLeafDst (fun _ ↦ 1) = 1 := by
  have hsingle : IsFeasibleSubset (starGraph (0 : Fin 4)) (isTree_starGraph 0) (fun _ ↦ 1)
      threeLeafSrc threeLeafDst ({0} : Finset (Fin 3)) := by
    rw [isFeasibleSubset_iff]
    intro e _
    exact (edgeLoad_le_card (isTree_starGraph (0 : Fin 4)) threeLeafSrc threeLeafDst
      ({0} : Finset (Fin 3)) e).trans_eq (Finset.card_singleton 0)
  refine le_antisymm ?_ ?_
  · rw [optIntegralValue_def]
    refine csSup_le ⟨1, {0}, ⟨Finset.subset_univ _, hsingle⟩, by simp [requestWeight_apply]⟩ ?_
    rintro _ ⟨S, ⟨_, hS⟩, rfl⟩
    rw [requestWeight_apply, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast threeLeafStar_card_le_one_of_feasible hS
  · simpa [requestWeight_apply] using
      requestWeight_le_optIntegralValue (hT := isTree_starGraph (0 : Fin 4))
        (F := (Finset.univ : Finset (Fin 3))) (S := ({0} : Finset (Fin 3)))
        (fun _ ↦ (1 : ℝ)) (Finset.subset_univ _) hsingle

/-- The ratio `2 / 3` belongs to `achievableGapRatios`, witnessed by the unit-capacity three-leaf
star `starGraph (0 : Fin 4)`. -/
theorem two_thirds_mem_achievableGapRatios : (2 / 3 : ℝ) ∈ achievableGapRatios := by
  rw [achievableGapRatios_def]
  refine ⟨4, 3, starGraph 0, isTree_starGraph 0, fun _ ↦ 1, threeLeafSrc, threeLeafDst,
    fun _ ↦ 1, fun _ _ ↦ le_rfl, fun _ ↦ zero_le_one, ?_, ?_⟩
  · rw [threeLeafStar_optLPValue]
    norm_num
  · rw [threeLeafStar_optIntegralValue, threeLeafStar_optLPValue]
    norm_num

/-- **Integrality gap lower bound (`thm:main`)**: `2 / 5 ≤ treeMCFIntegralityGap`. -/
theorem two_fifth_le_treeMCFIntegralityGap : (2 / 5 : ℝ) ≤ treeMCFIntegralityGap := by
  rw [treeMCFIntegralityGap_def]
  exact le_csInf ⟨2 / 3, two_thirds_mem_achievableGapRatios⟩
    (fun _ hr ↦ two_fifth_le_mem_achievableGapRatios hr)

/-- **Integrality gap upper bound (`sec:introduction`)**: `treeMCFIntegralityGap ≤ 2 / 3`, witnessed
by the unit-capacity three-leaf star. -/
theorem treeMCFIntegralityGap_le_two_thirds : treeMCFIntegralityGap ≤ (2 / 3 : ℝ) := by
  rw [treeMCFIntegralityGap_def]
  exact csInf_le bddBelow_achievableGapRatios two_thirds_mem_achievableGapRatios

/-- Combined lower and upper bounds on the tree unit-demand multicommodity flow integrality gap:
`2 / 5 ≤ treeMCFIntegralityGap ≤ 2 / 3`. -/
theorem treeMCFIntegralityGap_bounds :
    (2 / 5 : ℝ) ≤ treeMCFIntegralityGap ∧ treeMCFIntegralityGap ≤ (2 / 3 : ℝ) :=
  ⟨two_fifth_le_treeMCFIntegralityGap, treeMCFIntegralityGap_le_two_thirds⟩

end IntegralityGapBounds

/-! ### 4. Concrete Multi-Internal-Node Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Capacity assignment on `quartetTree` giving capacity `2` to the internal edge `s(0, 1)` and
capacity `1` to all leaf edges. -/
def quartetCap : Sym2 (Fin 6) → ℕ :=
  fun e ↦ if e = s(0, 1) then 2 else 1

theorem quartetCap_def (e : Sym2 (Fin 6)) :
    quartetCap e = if e = s(0, 1) then 2 else 1 := by rfl

@[simp] theorem quartetCap_zero_one : quartetCap s(0, 1) = 2 := by rfl

theorem quartetCap_of_ne {e : Sym2 (Fin 6)} (he : e ≠ s(0, 1)) : quartetCap e = 1 := by
  simp [quartetCap_def, he]

/-- Source leaves of four crossing requests across the internal edge of `quartetTree`. -/
def quartetLPReqSrc : Fin 4 → Fin 6
  | 0 => 2
  | 1 => 2
  | 2 => 3
  | 3 => 3

@[simp] theorem quartetLPReqSrc_zero : quartetLPReqSrc 0 = 2 := by rfl
@[simp] theorem quartetLPReqSrc_one : quartetLPReqSrc 1 = 2 := by rfl
@[simp] theorem quartetLPReqSrc_two : quartetLPReqSrc 2 = 3 := by rfl
@[simp] theorem quartetLPReqSrc_three : quartetLPReqSrc 3 = 3 := by rfl

/-- Target leaves of four crossing requests across the internal edge of `quartetTree`. -/
def quartetLPReqDst : Fin 4 → Fin 6
  | 0 => 4
  | 1 => 5
  | 2 => 4
  | 3 => 5

@[simp] theorem quartetLPReqDst_zero : quartetLPReqDst 0 = 4 := by rfl
@[simp] theorem quartetLPReqDst_one : quartetLPReqDst 1 = 5 := by rfl
@[simp] theorem quartetLPReqDst_two : quartetLPReqDst 2 = 4 := by rfl
@[simp] theorem quartetLPReqDst_three : quartetLPReqDst 3 = 5 := by rfl

/-- Nonnegative request weights on `quartetTree`. -/
def quartetLPReqWeight : Fin 4 → ℝ
  | 0 => 3
  | 1 => 2
  | 2 => 2
  | 3 => 4

@[simp] theorem quartetLPReqWeight_zero : quartetLPReqWeight 0 = 3 := by rfl
@[simp] theorem quartetLPReqWeight_one : quartetLPReqWeight 1 = 2 := by rfl
@[simp] theorem quartetLPReqWeight_two : quartetLPReqWeight 2 = 2 := by rfl
@[simp] theorem quartetLPReqWeight_three : quartetLPReqWeight 3 = 4 := by rfl

private theorem quartetTree_uniquePath_leaf_pair (a : Fin 6) (ha : a = 2 ∨ a = 3)
    (b : Fin 6) (hb : b = 4 ∨ b = 5) :
    (isTree_quartetTree.uniquePath a b).edges = [s(a, 0), s(0, 1), s(1, b)] := by
  have ha0 : quartetTree.Adj a 0 := by
    rw [quartetTree_def]
    rcases ha with rfl | rfl <;> simp
  have h01 : quartetTree.Adj 0 1 := by
    rw [quartetTree_def]
    simp
  have h1b : quartetTree.Adj 1 b := by
    rw [quartetTree_def]
    rcases hb with rfl | rfl <;> simp
  let p : quartetTree.Walk a b := Walk.cons ha0 (Walk.cons h01 (Walk.cons h1b Walk.nil))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [p]
  rw [← isTree_quartetTree.uniquePath_eq_of_isPath hp]
  simp [p]

private theorem quartetLP_usesEdge_iff (f : Fin 4) (e : Sym2 (Fin 6)) :
    usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst f e ↔
      match f with
      | 0 => e = s(2, 0) ∨ e = s(0, 1) ∨ e = s(1, 4)
      | 1 => e = s(2, 0) ∨ e = s(0, 1) ∨ e = s(1, 5)
      | 2 => e = s(3, 0) ∨ e = s(0, 1) ∨ e = s(1, 4)
      | 3 => e = s(3, 0) ∨ e = s(0, 1) ∨ e = s(1, 5) := by
  fin_cases f <;> simp only [usesEdge_iff, quartetLPReqSrc, quartetLPReqDst]
  · rw [quartetTree_uniquePath_leaf_pair 2 (Or.inl rfl) 4 (Or.inl rfl)]; simp
  · rw [quartetTree_uniquePath_leaf_pair 2 (Or.inl rfl) 5 (Or.inr rfl)]; simp
  · rw [quartetTree_uniquePath_leaf_pair 3 (Or.inr rfl) 4 (Or.inl rfl)]; simp
  · rw [quartetTree_uniquePath_leaf_pair 3 (Or.inr rfl) 5 (Or.inr rfl)]; simp

private theorem quartetTree_edge_cases {e : Sym2 (Fin 6)} (he : e ∈ quartetTree.edgeSet) :
    e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(0, 3) ∨ e = s(1, 4) ∨ e = s(1, 5) := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet, quartetTree_def] at he
    fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]

private theorem quartetLP_fractionalLoad_01 (y : Fin 4 → ℝ) :
    fractionalEdgeLoad isTree_quartetTree Finset.univ quartetLPReqSrc quartetLPReqDst
      y s(0, 1) = y 0 + y 1 + y 2 + y 3 := by
  rw [fractionalEdgeLoad_def, Fin.sum_univ_four]
  have h0 : usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 0 s(0, 1) :=
    (quartetLP_usesEdge_iff 0 s(0, 1)).mpr (Or.inr (Or.inl rfl))
  have h1 : usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 1 s(0, 1) :=
    (quartetLP_usesEdge_iff 1 s(0, 1)).mpr (Or.inr (Or.inl rfl))
  have h2 : usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 2 s(0, 1) :=
    (quartetLP_usesEdge_iff 2 s(0, 1)).mpr (Or.inr (Or.inl rfl))
  have h3 : usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 3 s(0, 1) :=
    (quartetLP_usesEdge_iff 3 s(0, 1)).mpr (Or.inr (Or.inl rfl))
  simp only [h0, h1, h2, h3, ↓reduceIte]

private theorem quartetLP_fractionalLoad_02 (y : Fin 4 → ℝ) :
    fractionalEdgeLoad isTree_quartetTree Finset.univ quartetLPReqSrc quartetLPReqDst
      y s(0, 2) = y 0 + y 1 := by
  rw [fractionalEdgeLoad_def, Fin.sum_univ_four]
  have h0 : usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 0 s(0, 2) :=
    (quartetLP_usesEdge_iff 0 s(0, 2)).mpr (Or.inl Sym2.eq_swap)
  have h1 : usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 1 s(0, 2) :=
    (quartetLP_usesEdge_iff 1 s(0, 2)).mpr (Or.inl Sym2.eq_swap)
  have h2 : ¬usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 2 s(0, 2) := by
    rw [quartetLP_usesEdge_iff]; rintro (h | h | h) <;> exact absurd h (by decide)
  have h3 : ¬usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 3 s(0, 2) := by
    rw [quartetLP_usesEdge_iff]; rintro (h | h | h) <;> exact absurd h (by decide)
  simp only [h0, h1, h2, h3, ↓reduceIte, add_zero]

private theorem quartetLP_fractionalLoad_03 (y : Fin 4 → ℝ) :
    fractionalEdgeLoad isTree_quartetTree Finset.univ quartetLPReqSrc quartetLPReqDst
      y s(0, 3) = y 2 + y 3 := by
  rw [fractionalEdgeLoad_def, Fin.sum_univ_four]
  have h0 : ¬usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 0 s(0, 3) := by
    rw [quartetLP_usesEdge_iff]; rintro (h | h | h) <;> exact absurd h (by decide)
  have h1 : ¬usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 1 s(0, 3) := by
    rw [quartetLP_usesEdge_iff]; rintro (h | h | h) <;> exact absurd h (by decide)
  have h2 : usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 2 s(0, 3) :=
    (quartetLP_usesEdge_iff 2 s(0, 3)).mpr (Or.inl Sym2.eq_swap)
  have h3 : usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 3 s(0, 3) :=
    (quartetLP_usesEdge_iff 3 s(0, 3)).mpr (Or.inl Sym2.eq_swap)
  simp only [h0, h1, h2, h3, ↓reduceIte, zero_add]

private theorem quartetLP_fractionalLoad_14 (y : Fin 4 → ℝ) :
    fractionalEdgeLoad isTree_quartetTree Finset.univ quartetLPReqSrc quartetLPReqDst
      y s(1, 4) = y 0 + y 2 := by
  rw [fractionalEdgeLoad_def, Fin.sum_univ_four]
  have h0 : usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 0 s(1, 4) :=
    (quartetLP_usesEdge_iff 0 s(1, 4)).mpr (Or.inr (Or.inr rfl))
  have h1 : ¬usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 1 s(1, 4) := by
    rw [quartetLP_usesEdge_iff]; rintro (h | h | h) <;> exact absurd h (by decide)
  have h2 : usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 2 s(1, 4) :=
    (quartetLP_usesEdge_iff 2 s(1, 4)).mpr (Or.inr (Or.inr rfl))
  have h3 : ¬usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 3 s(1, 4) := by
    rw [quartetLP_usesEdge_iff]; rintro (h | h | h) <;> exact absurd h (by decide)
  simp only [h0, h1, h2, h3, ↓reduceIte, add_zero]

private theorem quartetLP_fractionalLoad_15 (y : Fin 4 → ℝ) :
    fractionalEdgeLoad isTree_quartetTree Finset.univ quartetLPReqSrc quartetLPReqDst
      y s(1, 5) = y 1 + y 3 := by
  rw [fractionalEdgeLoad_def, Fin.sum_univ_four]
  have h0 : ¬usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 0 s(1, 5) := by
    rw [quartetLP_usesEdge_iff]; rintro (h | h | h) <;> exact absurd h (by decide)
  have h1 : usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 1 s(1, 5) :=
    (quartetLP_usesEdge_iff 1 s(1, 5)).mpr (Or.inr (Or.inr rfl))
  have h2 : ¬usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 2 s(1, 5) := by
    rw [quartetLP_usesEdge_iff]; rintro (h | h | h) <;> exact absurd h (by decide)
  have h3 : usesEdge isTree_quartetTree quartetLPReqSrc quartetLPReqDst 3 s(1, 5) :=
    (quartetLP_usesEdge_iff 3 s(1, 5)).mpr (Or.inr (Or.inr rfl))
  simp only [h0, h1, h2, h3, ↓reduceIte, zero_add, add_zero]

/-- Non-vacuity witness on the two-internal-node tree `quartetTree` with non-unit internal edge
capacity `quartetCap s(0, 1) = 2`, strictly positive LP objective `11 / 2`, and explicit
`thm_main` conclusion. -/
theorem witness_quartetTree_nonvacuous :
    quartetTree.IsTree ∧
      quartetTree.internalNodes.card = 2 ∧
      (∀ e ∈ quartetTree.edgeSet, 1 ≤ quartetCap e) ∧
      quartetCap s(0, 1) = 2 ∧
      IsLPFeasible quartetTree isTree_quartetTree quartetCap Finset.univ
        quartetLPReqSrc quartetLPReqDst (fun _ ↦ (1 / 2 : ℝ)) ∧
      lpObjective (Finset.univ : Finset (Fin 4)) quartetLPReqWeight (fun _ ↦ (1 / 2 : ℝ)) =
        11 / 2 ∧
      (∃ S ⊆ (Finset.univ : Finset (Fin 4)),
        IsFeasibleSubset quartetTree isTree_quartetTree quartetCap
          quartetLPReqSrc quartetLPReqDst S ∧
        (2 / 5 : ℝ) *
            lpObjective (Finset.univ : Finset (Fin 4)) quartetLPReqWeight (fun _ ↦ (1 / 2 : ℝ)) ≤
          requestWeight quartetLPReqWeight S) := by
  have hu : ∀ e ∈ quartetTree.edgeSet, 1 ≤ quartetCap e := fun e _ ↦ by
    dsimp [quartetCap]; split_ifs <;> omega
  have hfeas : IsLPFeasible quartetTree isTree_quartetTree quartetCap Finset.univ
      quartetLPReqSrc quartetLPReqDst (fun _ ↦ (1 / 2 : ℝ)) := by
    rw [isLPFeasible_iff]
    refine ⟨fun e he ↦ ?_, fun _ _ ↦ by norm_num⟩
    rcases quartetTree_edge_cases he with rfl | rfl | rfl | rfl | rfl
    · rw [quartetLP_fractionalLoad_01]; simp [quartetCap]; norm_num
    · rw [quartetLP_fractionalLoad_02]; simp [quartetCap]; norm_num
    · rw [quartetLP_fractionalLoad_03]; simp [quartetCap]; norm_num
    · rw [quartetLP_fractionalLoad_14]; simp [quartetCap]; norm_num
    · rw [quartetLP_fractionalLoad_15]; simp [quartetCap]; norm_num
  have hobj : lpObjective (Finset.univ : Finset (Fin 4)) quartetLPReqWeight
      (fun _ ↦ (1 / 2 : ℝ)) = 11 / 2 := by
    rw [lpObjective_apply, Fin.sum_univ_four]
    simp only [quartetLPReqWeight]
    norm_num
  have hw : ∀ f ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ quartetLPReqWeight f := fun f _ ↦ by
    fin_cases f <;> simp [quartetLPReqWeight]
  obtain ⟨S, hSF, hS_feas, hwS⟩ :=
    thm_main quartetTree isTree_quartetTree quartetCap hu Finset.univ
      quartetLPReqSrc quartetLPReqDst quartetLPReqWeight hw (fun _ ↦ (1 / 2 : ℝ)) hfeas
  exact ⟨isTree_quartetTree, by decide, hu, by simp [quartetCap], hfeas, hobj,
    ⟨S, hSF, hS_feas, hwS⟩⟩

/-- Source vertices of six paths on `quartetTree` (five crossing paths `2 → 4/5` and one local
path `2 → 3`). -/
def quartetCaseTwoSrc : Fin 6 → Fin 6 :=
  fun _ ↦ 2

@[simp] theorem quartetCaseTwoSrc_apply (p : Fin 6) : quartetCaseTwoSrc p = 2 := by rfl

/-- Target vertices of six paths on `quartetTree` (five crossing paths `2 → 4/5` and one local
path `2 → 3`). -/
def quartetCaseTwoDst : Fin 6 → Fin 6
  | 0 => 4
  | 1 => 4
  | 2 => 4
  | 3 => 5
  | 4 => 5
  | 5 => 3

@[simp] theorem quartetCaseTwoDst_zero : quartetCaseTwoDst 0 = 4 := by rfl
@[simp] theorem quartetCaseTwoDst_one : quartetCaseTwoDst 1 = 4 := by rfl
@[simp] theorem quartetCaseTwoDst_two : quartetCaseTwoDst 2 = 4 := by rfl
@[simp] theorem quartetCaseTwoDst_three : quartetCaseTwoDst 3 = 5 := by rfl
@[simp] theorem quartetCaseTwoDst_four : quartetCaseTwoDst 4 = 5 := by rfl
@[simp] theorem quartetCaseTwoDst_five : quartetCaseTwoDst 5 = 3 := by rfl

/-- Indiscrete single-bin leaf partition on `quartetTree` for `quartetCaseTwoSrc`/`Dst`. -/
noncomputable def quartetCaseTwoBins :
    ∀ a : Fin 6, Finpartition (pathsEndingAt Finset.univ quartetCaseTwoSrc quartetCaseTwoDst a) :=
  fun a ↦
    let _ : Decidable (pathsEndingAt Finset.univ quartetCaseTwoSrc quartetCaseTwoDst a = ∅) :=
      Classical.propDecidable _
    if h : pathsEndingAt Finset.univ quartetCaseTwoSrc quartetCaseTwoDst a = ∅ then
      (Finpartition.empty (Finset (Fin 6))).copy h.symm
    else
      Finpartition.indiscrete h

private theorem quartetCaseTwoBins_parts_of_eq (a : Fin 6)
    (h : pathsEndingAt Finset.univ quartetCaseTwoSrc quartetCaseTwoDst a = ∅) :
    (quartetCaseTwoBins a).parts = ∅ := by
  dsimp only [quartetCaseTwoBins]
  split_ifs
  rw [Finpartition.copy_parts, Finpartition.empty_parts]

private theorem quartetCaseTwoBins_parts_of_ne (a : Fin 6)
    (h : pathsEndingAt Finset.univ quartetCaseTwoSrc quartetCaseTwoDst a ≠ ∅) :
    (quartetCaseTwoBins a).parts =
      {pathsEndingAt Finset.univ quartetCaseTwoSrc quartetCaseTwoDst a} := by
  dsimp only [quartetCaseTwoBins]
  split_ifs with hc
  · exact absurd hc h
  · rw [Finpartition.indiscrete_parts]

/-- Non-vacuity witness exercising the non-trivial Case 2 (`u ≥ 2` and a leaf bin at `a = 2` with
`5` crossing paths and `1` local path on `quartetTree`) of `thm_ten_bins` and
`exists_tenColor_step_bound`. -/
theorem witness_quartetTree_tenColor_caseTwo :
    IsLeafPathSystem quartetTree (Finset.univ : Finset (Fin 6))
        quartetCaseTwoSrc quartetCaseTwoDst ∧
      IsValidLeafBinning quartetTree isTree_quartetTree quartetCap Finset.univ
        quartetCaseTwoSrc quartetCaseTwoDst quartetCaseTwoBins ∧
      2 ≤ quartetCap s(0, 1) ∧
      ((2 : Fin 6) ∈ quartetTree.starLeaves 0 1 ∧
        ∃ B ∈ (quartetCaseTwoBins 2).parts,
          5 ≤ (B ∩ crossingPaths quartetTree 0 1 Finset.univ
            quartetCaseTwoSrc quartetCaseTwoDst).card) ∧
      (∃ (k : ℕ) (col : Fin 6 → Fin 10),
        k ≤ quartetTree.edgeFinset.card * ((Finset.univ : Finset (Fin 6)).card + 1) ∧
        TenColorReductionTerminatesIn k quartetTree isTree_quartetTree quartetCap Finset.univ
          quartetCaseTwoSrc quartetCaseTwoDst quartetCaseTwoBins ∧
        RespectsLeafBins quartetTree quartetCaseTwoBins col ∧
        IsValidPathColoring quartetTree isTree_quartetTree quartetCap Finset.univ
          quartetCaseTwoSrc quartetCaseTwoDst col) := by
  classical
  have hP : IsLeafPathSystem quartetTree (Finset.univ : Finset (Fin 6))
      quartetCaseTwoSrc quartetCaseTwoDst := by
    rw [isLeafPathSystem_iff]
    intro p _
    fin_cases p <;> simp only [quartetCaseTwoSrc, quartetCaseTwoDst] <;> decide
  have hcard_end : ∀ a : Fin 6,
      (pathsEndingAt Finset.univ quartetCaseTwoSrc quartetCaseTwoDst a).card ≤ 6 := fun a ↦ by
    rw [pathsEndingAt_def]
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 6)
  have hu : ∀ e ∈ quartetTree.edgeSet, 1 ≤ quartetCap e := fun e _ ↦ by
    dsimp [quartetCap]; split_ifs <;> omega
  have hbins : IsValidLeafBinning quartetTree isTree_quartetTree quartetCap Finset.univ
      quartetCaseTwoSrc quartetCaseTwoDst quartetCaseTwoBins := by
    rw [isValidLeafBinning_iff]
    refine ⟨fun a _ B hB ↦ ?_, fun a _ v hav ↦ ?_, fun x y hxy ↦ ?_⟩
    · by_cases h : pathsEndingAt Finset.univ quartetCaseTwoSrc quartetCaseTwoDst a = ∅
      · rw [quartetCaseTwoBins_parts_of_eq a h] at hB
        exact (Finset.notMem_empty B hB).elim
      · rw [quartetCaseTwoBins_parts_of_ne a h, Finset.mem_singleton] at hB
        exact hB ▸ hcard_end a
    · have hu_av : 1 ≤ quartetCap s(a, v) := hu s(a, v) (quartetTree.mem_edgeSet.mpr hav)
      by_cases h : pathsEndingAt Finset.univ quartetCaseTwoSrc quartetCaseTwoDst a = ∅
      · rw [quartetCaseTwoBins_parts_of_eq a h, Finset.card_empty]
        omega
      · rw [quartetCaseTwoBins_parts_of_ne a h, Finset.card_singleton]
        exact hu_av
    · have hxy_adj : quartetTree.Adj x y := ((quartetTree.isInternalEdge_def x y).mp hxy).1
      have hxy_eq : s(x, y) = s(0, 1) := by
        rw [quartetTree_def] at hxy_adj
        have hx_int : x ∈ quartetTree.internalNodes :=
          (isTree_quartetTree.isInternalEdge_iff_mem_internalNodes.mp hxy).2.1
        have hy_int : y ∈ quartetTree.internalNodes :=
          (isTree_quartetTree.isInternalEdge_iff_mem_internalNodes.mp hxy).2.2
        fin_cases x <;> fin_cases y
        all_goals
          try exact absurd hx_int (by decide)
          try exact absurd hy_int (by decide)
          try exact absurd hxy_adj (by decide)
        · rfl
        · exact Sym2.eq_swap
      rw [hxy_eq, show quartetCap s(0, 1) = 2 by simp [quartetCap]]
      exact (edgeLoad_le_card isTree_quartetTree quartetCaseTwoSrc quartetCaseTwoDst
        Finset.univ _).trans (by norm_num)
  have ha2 : (2 : Fin 6) ∈ quartetTree.starLeaves 0 1 := by rw [mem_starLeaves_iff]; decide
  have h2_ne : pathsEndingAt Finset.univ quartetCaseTwoSrc quartetCaseTwoDst 2 ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp
      ⟨0, mem_pathsEndingAt_iff.mpr ⟨Finset.mem_univ 0, Or.inl rfl⟩⟩
  let B₂ : Finset (Fin 6) := pathsEndingAt Finset.univ quartetCaseTwoSrc quartetCaseTwoDst 2
  have hB₂_mem : B₂ ∈ (quartetCaseTwoBins 2).parts := by
    rw [quartetCaseTwoBins_parts_of_ne 2 h2_ne, Finset.mem_singleton]
  have hB₂_cross : 5 ≤ (B₂ ∩ crossingPaths quartetTree 0 1 Finset.univ
      quartetCaseTwoSrc quartetCaseTwoDst).card := by
    have hsub : ({0, 1, 2, 3, 4} : Finset (Fin 6)) ⊆
        B₂ ∩ crossingPaths quartetTree 0 1 Finset.univ quartetCaseTwoSrc quartetCaseTwoDst := by
      intro p hp
      rw [Finset.mem_inter, mem_crossingPaths_iff]
      have hstar2 : (2 : Fin 6) ∈ quartetTree.starLeaves 0 1 := ha2
      have hnot4 : (4 : Fin 6) ∉ quartetTree.starLeaves 0 1 := by rw [mem_starLeaves_iff]; decide
      have hnot5 : (5 : Fin 6) ∉ quartetTree.starLeaves 0 1 := by rw [mem_starLeaves_iff]; decide
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨mem_pathsEndingAt_iff.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
          Finset.mem_univ _, Or.inl ⟨hstar2, hnot4⟩⟩
      · rcases Finset.mem_insert.mp hp with rfl | hp
        · exact ⟨mem_pathsEndingAt_iff.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
            Finset.mem_univ _, Or.inl ⟨hstar2, hnot4⟩⟩
        · rcases Finset.mem_insert.mp hp with rfl | hp
          · exact ⟨mem_pathsEndingAt_iff.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
              Finset.mem_univ _, Or.inl ⟨hstar2, hnot4⟩⟩
          · rcases Finset.mem_insert.mp hp with rfl | hp
            · exact ⟨mem_pathsEndingAt_iff.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
                Finset.mem_univ _, Or.inl ⟨hstar2, hnot5⟩⟩
            · rw [Finset.mem_singleton.mp hp]
              exact ⟨mem_pathsEndingAt_iff.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
                Finset.mem_univ _, Or.inl ⟨hstar2, hnot5⟩⟩
    exact (by decide : 5 ≤ ({0, 1, 2, 3, 4} : Finset (Fin 6)).card).trans
      (Finset.card_le_card hsub)
  refine ⟨hP, hbins, by simp [quartetCap], ⟨ha2, B₂, hB₂_mem, hB₂_cross⟩, ?_⟩
  exact exists_tenColor_step_bound isTree_quartetTree hu Finset.univ
    quartetCaseTwoSrc quartetCaseTwoDst hP quartetCaseTwoBins hbins

end NonVacuityWitnesses

end Papers.arxiv_2609_07949
