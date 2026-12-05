module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Raymond Jiang,
   Krishna Kalathur, "Multi-tier Flexible Graph Connectivity", arXiv:2608.28313,
   https://arxiv.org/abs/2608.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28313.Defs
public import Papers.arxiv_2608_28313.MultiObjMinCut
public import Papers.arxiv_2608_28313.MultigraphFGC
public import Papers.arxiv_2608_28313.LPSolver
public import Papers.arxiv_2608_28313.LPStrength
public import Papers.arxiv_2608_28313.RandomizedRounding
public import Papers.arxiv_2608_28313.MinCardinality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses for Multi-tier Flexible Graph Connectivity

This module constructs a concrete, non-degenerate `3`-tier instance on the complete graph `K_4`
with strictly nested tiers `T_1 ⊊ T_2 ⊊ T_3 = E(K_4)`, strictly increasing connectivity
requirements `0 < q_1 = 1 < q_2 = 2 < q_3 = 3`, and non-uniform strictly positive edge costs
`c : E → {1, 2, 3}`, and directly instantiates all main theorems of `arXiv:2608.28313`
(Theorems 1.1, 1.2, 1.3; Lemmas 1.4, 1.5, 2.3, 2.13) on this witness under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2608_28313.witnessG`: Complete graph `K_4` on `Fin 4`.
- `Papers.arxiv_2608_28313.witnessT`: Strictly nested `3`-tier hierarchy `T_1 ⊊ T_2 ⊊ T_3 = E`.
- `Papers.arxiv_2608_28313.witnessQ`: Strictly increasing requirements `(1, 2, 3)`.
- `Papers.arxiv_2608_28313.witnessCost`: Non-uniform strictly positive edge costs in `{1, 2, 3}`.

## Main results

- `Papers.arxiv_2608_28313.witness_nondegenerate`: Strict nesting, strict requirement increase,
  non-uniformity of edge costs, and infeasibility of `T_1` alone.
- `Papers.arxiv_2608_28313.witness_isTierFGC`: Feasibility of `K_4` under `(witnessT, witnessQ)`.
- `Papers.arxiv_2608_28313.witness_theorem11_endToEnd`,
  `Papers.arxiv_2608_28313.witness_theorem11_exactLP`: Joint-hypothesis instantiation of
  Theorem 1.1 (`logApproxPMF_spec` and `log_approx_from_optimalLP`).
- `Papers.arxiv_2608_28313.witness_theorem12`: Joint-hypothesis instantiation of Theorem 1.2
  (`unitCostTwoApprox_spec`).
- `Papers.arxiv_2608_28313.witness_theorem13`: Joint-hypothesis instantiation of Theorem 1.3
  (`fmgcTwoApprox_spec`).
- `Papers.arxiv_2608_28313.witness_lemma14_lemma15`: Joint-hypothesis instantiation of
  Lemmas 1.4 and 1.5 (`solveMultiObjMinCut_spec` and `verifyTierFGC_spec`).
- `Papers.arxiv_2608_28313.witness_lemma23`: Joint-hypothesis instantiation of Lemma 2.3
  (`ellipsoidSolveLP_spec`).
- `Papers.arxiv_2608_28313.witness_lemma213`: Concrete instantiation of Lemma 2.13
  (`lp_integrality_gap_ge`) for `k = 3`, `n = 4`.
-/

namespace Papers.arxiv_2608_28313

public section

open Cslib.WeightedCut

/-- Concrete witness graph: the complete graph `K_4` on `Fin 4`. -/
abbrev witnessG : SimpleGraph (Fin 4) := ⊤

private lemma mem_witnessG_edgeFinset {a b : Fin 4} (h : a ≠ b) :
    s(a, b) ∈ witnessG.edgeFinset :=
  SimpleGraph.mem_edgeFinset.mpr h

/-- Tier `T_1` (index `0`): the two-edge path `{s(0, 1), s(1, 2)}` in `K_4`. -/
def witnessTier0 : Finset (Sym2 (Fin 4)) :=
  {s((0 : Fin 4), 1), s((1 : Fin 4), 2)}

/-- Tier `T_2` (index `1`): the four-cycle `{s(0, 1), s(1, 2), s(2, 3), s(3, 0)}` in `K_4`. -/
def witnessTier1 : Finset (Sym2 (Fin 4)) :=
  {s((0 : Fin 4), 1), s((1 : Fin 4), 2), s((2 : Fin 4), 3), s((3 : Fin 4), 0)}

/-- Strictly nested `3`-tier system on `K_4`: `T_1 ⊊ T_2 ⊊ T_3 = E(K_4)`. -/
def witnessT : TierSystem witnessG 3 where
  tiers := fun i ↦
    match i.val with
    | 0 => witnessTier0
    | 1 => witnessTier1
    | _ => witnessG.edgeFinset
  subset_edges := by
    intro i e he
    fin_cases i
    · dsimp only at he
      simp only [witnessTier0, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_witnessG_edgeFinset (by decide)
      · exact mem_witnessG_edgeFinset (by decide)
    · dsimp only at he
      simp only [witnessTier1, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact mem_witnessG_edgeFinset (by decide)
      · exact mem_witnessG_edgeFinset (by decide)
      · exact mem_witnessG_edgeFinset (by decide)
      · exact mem_witnessG_edgeFinset (by decide)
    · exact he
  mono := by
    intro i j hij e he
    fin_cases i <;> fin_cases j
    · exact he
    · dsimp only at he ⊢
      simp only [witnessTier0, witnessTier1, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      tauto
    · dsimp only at he ⊢
      simp only [witnessTier0, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact mem_witnessG_edgeFinset (by decide)
      · exact mem_witnessG_edgeFinset (by decide)
    · exact absurd hij (by decide)
    · exact he
    · dsimp only at he ⊢
      simp only [witnessTier1, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact mem_witnessG_edgeFinset (by decide)
      · exact mem_witnessG_edgeFinset (by decide)
      · exact mem_witnessG_edgeFinset (by decide)
      · exact mem_witnessG_edgeFinset (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact he
  top_eq := fun _ ↦ rfl

/-- Strictly increasing `3`-tier connectivity requirements `(q_1, q_2, q_3) = (1, 2, 3)`. -/
def witnessQ : TierReq 3 where
  req := fun i ↦ i.val + 1
  mono := fun _ _ h ↦ Nat.add_le_add_right h 1

/-- Non-uniform strictly positive edge costs: `3` on `T_1`, `2` on `T_2 \ T_1`, and `1` on
`T_3 \ T_2`. -/
def witnessCost (e : Sym2 (Fin 4)) : ℝ :=
  if e ∈ witnessTier0 then 3 else if e ∈ witnessTier1 then 2 else 1

/-- All witness edge costs are non-negative (in fact strictly positive). -/
lemma witnessCost_nonneg : ∀ e ∈ witnessG.edgeFinset, 0 ≤ witnessCost e := by
  intro e _
  unfold witnessCost
  split_ifs <;> norm_num

/-- Non-degeneracy of the `K_4` `3`-tier witness: strict nesting `T_1 ⊊ T_2 ⊊ T_3 = E`, strictly
increasing positive requirements `0 < q_1 < q_2 < q_3`, three distinct edge costs, and
infeasibility of `T_1` alone. -/
theorem witness_nondegenerate :
    witnessT.tiers 0 ⊂ witnessT.tiers 1 ∧
    witnessT.tiers 1 ⊂ witnessT.tiers 2 ∧
    witnessT.tiers 2 = witnessG.edgeFinset ∧
    0 < witnessQ.req 0 ∧
    witnessQ.req 0 < witnessQ.req 1 ∧
    witnessQ.req 1 < witnessQ.req 2 ∧
    witnessCost s((0 : Fin 4), 1) ≠ witnessCost s((2 : Fin 4), 3) ∧
    witnessCost s((2 : Fin 4), 3) ≠ witnessCost s((0 : Fin 4), 2) ∧
    ¬ IsTierFGC witnessT witnessQ (witnessT.tiers 0) := by
  have h01 : witnessT.tiers 0 ⊂ witnessT.tiers 1 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨witnessT.mono (by decide), fun hEq ↦ ?_⟩
    have hmem : s((2 : Fin 4), 3) ∈ witnessT.tiers 1 := by
      change s((2 : Fin 4), 3) ∈ witnessTier1
      simp [witnessTier1]
    rw [← hEq] at hmem
    change s((2 : Fin 4), 3) ∈ witnessTier0 at hmem
    simp [witnessTier0] at hmem
  have h12 : witnessT.tiers 1 ⊂ witnessT.tiers 2 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨witnessT.mono (by decide), fun hEq ↦ ?_⟩
    have hmem : s((0 : Fin 4), 2) ∈ witnessT.tiers 2 := mem_witnessG_edgeFinset (by decide)
    rw [← hEq] at hmem
    change s((0 : Fin 4), 2) ∈ witnessTier1 at hmem
    simp [witnessTier1] at hmem
  have hc01 : witnessCost s((0 : Fin 4), 1) = 3 := by
    unfold witnessCost
    have : s((0 : Fin 4), 1) ∈ witnessTier0 := by simp [witnessTier0]
    simp [this]
  have hc23 : witnessCost s((2 : Fin 4), 3) = 2 := by
    unfold witnessCost
    have h1 : s((2 : Fin 4), 3) ∉ witnessTier0 := by simp [witnessTier0]
    have h2 : s((2 : Fin 4), 3) ∈ witnessTier1 := by simp [witnessTier1]
    simp [h1, h2]
  have hc02 : witnessCost s((0 : Fin 4), 2) = 1 := by
    unfold witnessCost
    have h1 : s((0 : Fin 4), 2) ∉ witnessTier0 := by simp [witnessTier0]
    have h2 : s((0 : Fin 4), 2) ∉ witnessTier1 := by simp [witnessTier1]
    simp [h1, h2]
  have hnot_fgc0 : ¬ IsTierFGC witnessT witnessQ (witnessT.tiers 0) := by
    intro hfgc
    have hnt : IsNonTrivialCut ({(3 : Fin 4)} : Finset (Fin 4)) := by
      rw [isNonTrivialCut_iff_card, Finset.card_singleton, Fintype.card_fin]
      omega
    have hsafe := ((isTierFGC_iff).mp hfgc).2 {(3 : Fin 4)} hnt
    rcases (isSafeCut_iff).mp hsafe with ⟨i, hi⟩
    have hemp : cutEdges (witnessT.tiers 0) {(3 : Fin 4)} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases mem_cutEdges.mp he with ⟨he0, hcr⟩
      change e ∈ witnessTier0 at he0
      simp only [witnessTier0, Finset.mem_insert, Finset.mem_singleton] at he0
      rcases he0 with rfl | rfl <;>
        · rw [crossesCut_mk_iff] at hcr
          simp at hcr
    have hsub : tierCutEdges witnessT (witnessT.tiers 0) {(3 : Fin 4)} i ⊆
        cutEdges (witnessT.tiers 0) {(3 : Fin 4)} := by
      rw [tierCutEdges_eq_cutEdges_inter]
      exact Finset.inter_subset_left
    have hcard0 : (tierCutEdges witnessT (witnessT.tiers 0) {(3 : Fin 4)} i).card = 0 := by
      have := Finset.card_le_card hsub
      rw [hemp, Finset.card_empty] at this
      omega
    have hpos : 1 ≤ witnessQ.req i := Nat.succ_le_succ (Nat.zero_le _)
    omega
  exact ⟨h01, h12, rfl, by decide, by decide, by decide, by rw [hc01, hc23]; norm_num,
    by rw [hc23, hc02]; norm_num, hnot_fgc0⟩

/-- Every nontrivial cut `R ⊆ Fin 4` in `K_4` has at least `3` crossing edges. -/
lemma three_le_card_cutEdges_witnessG {R : Finset (Fin 4)} (hR : IsNonTrivialCut R) :
    3 ≤ (cutEdges witnessG.edgeFinset R).card := by
  let f : (Fin 4 × Fin 4) → Sym2 (Fin 4) := fun p ↦ s(p.1, p.2)
  let pairs := R ×ˢ Rᶜ
  have hinj : Set.InjOn f (pairs : Set (Fin 4 × Fin 4)) := by
    intro p₁ hp₁ p₂ hp₂ hEq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₁) with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp₂) with ⟨h2a, h2b⟩
    rw [Finset.mem_compl] at h1b h2b
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (h2b (h1 ▸ h1a))
  have hsub : pairs.image f ⊆ cutEdges witnessG.edgeFinset R := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    rw [Finset.mem_compl] at hb
    have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
    exact mem_cutEdges.mpr ⟨mem_witnessG_edgeFinset hne,
      (crossesCut_mk_iff R a b).mpr (.inl ⟨ha, hb⟩)⟩
  have hcard_img : (pairs.image f).card = R.card * (4 - R.card) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_compl, Fintype.card_fin]
  have hnt := (isNonTrivialCut_iff_card R).mp hR
  rw [Fintype.card_fin] at hnt
  have hprod : 3 ≤ R.card * (4 - R.card) := by
    rcases hnt with ⟨h1, h2⟩
    interval_cases h : R.card <;> omega
  exact hprod.trans (hcard_img ▸ Finset.card_le_card hsub)

/-- Feasibility of the full edge set `E(K_4)` for `(witnessT, witnessQ)`. -/
theorem witness_isTierFGC : IsTierFGC witnessT witnessQ witnessG.edgeFinset := by
  rw [isTierFGC_iff]
  refine ⟨Finset.Subset.rfl, fun R hR ↦ (isSafeCut_iff).mpr ⟨⟨2, by omega⟩, ?_⟩⟩
  rw [tierCutEdges_top witnessT (by omega : 0 < 3) Finset.Subset.rfl R]
  exact three_le_card_cutEdges_witnessG hR

/-- Joint-hypothesis witness for **Theorem 1.1 (End-to-end form)** (`logApproxPMF_spec`). -/
theorem witness_theorem11_endToEnd :
    (1 / 3 : ℝ) ≤
      ((logApproxPMF witnessG (by omega : 0 < 3) witnessT witnessQ witnessCost).toOuterMeasure
        {F | IsTierFGC witnessT witnessQ F ∧
          ∀ Fstar : Finset (Sym2 (Fin 4)), IsTierFGC witnessT witnessQ Fstar →
            edgeSetCost witnessCost F ≤
              (400 * (3 : ℝ) ^ 2 * Real.log (4 : ℝ)) * edgeSetCost witnessCost Fstar}).toReal := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    logApproxPMF_spec witnessG (by omega : 0 < 3) witnessT witnessQ witnessCost_nonneg
      (by simp) witness_isTierFGC

/-- Joint-hypothesis witness for **Theorem 1.1 (Exact-LP form)** (`log_approx_from_optimalLP`). -/
theorem witness_theorem11_exactLP :
    ∃ xStar : Sym2 (Fin 4) → ℝ,
      IsOptimalLP witnessT witnessQ witnessCost xStar ∧
      (1 / 3 : ℝ) ≤
        ((roundingPMF witnessG 3 xStar).toOuterMeasure
          {F | IsTierFGC witnessT witnessQ F ∧
            ∀ Fstar : Finset (Sym2 (Fin 4)), IsTierFGC witnessT witnessQ Fstar →
              edgeSetCost witnessCost F ≤
                (200 * (3 : ℝ) ^ 2 * Real.log (4 : ℝ)) *
                  edgeSetCost witnessCost Fstar}).toReal := by
  have h1 : IsLPFeasible witnessT witnessQ (edgeIndicator witnessG.edgeFinset) :=
    (isTierFGC_iff_indicator_isLPFeasible witnessT witnessQ Finset.Subset.rfl).mp witness_isTierFGC
  obtain ⟨xStar, hxStar⟩ := exists_isOptimalLP witnessT witnessQ witnessCost ⟨_, h1⟩
  refine ⟨xStar, hxStar, ?_⟩
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    log_approx_from_optimalLP (by omega : 0 < 3) witnessT witnessQ (by decide)
      witnessCost_nonneg (by simp) hxStar

/-- Joint-hypothesis witness for **Theorem 1.2** (`unitCostTwoApprox_spec`): on `(K_4, T, Q)`,
`2 q_3 / q_1 = 6`. -/
theorem witness_theorem12 :
    let F := unitCostAlg witnessG (by omega : 0 < 3) witnessT witnessQ
      (nagamochiIbarakiQECSS witnessG (witnessQ.req ⟨0, by omega⟩))
    IsTierFGC witnessT witnessQ F ∧
      ∀ Fstar : Finset (Sym2 (Fin 4)), IsTierFGC witnessT witnessQ Fstar →
        (F.card : ℝ) ≤ 6 * (Fstar.card : ℝ) := by
  have hspec := unitCostTwoApprox_spec witnessG (by omega : 0 < 3) witnessT witnessQ
    (by decide) (by simp) witness_isTierFGC
  refine ⟨hspec.1, fun Fstar hFstar ↦ ?_⟩
  have hle := hspec.2 Fstar hFstar
  have hratio :
      2 * (witnessQ.req ⟨3 - 1, by omega⟩ : ℝ) / (witnessQ.req ⟨0, by omega⟩ : ℝ) = 6 := by
    change 2 * ((2 + 1 : ℕ) : ℝ) / ((0 + 1 : ℕ) : ℝ) = 6
    norm_num
  rwa [hratio] at hle

/-- Joint-hypothesis witness for **Theorem 1.3** (`fmgcTwoApprox_spec`): on `(K_4, T, Q, c)`,
`fmgcTwoApprox` returns a feasible `k`-tier FMGC multigraph within factor `2` of optimal. -/
theorem witness_theorem13 :
    let x := fmgcTwoApprox (by omega : 0 < 3) witnessT witnessQ witnessCost
    IsFMGCFeasible witnessT witnessQ x ∧
      ∀ xStar : Sym2 (Fin 4) → ℕ, IsFMGCFeasible witnessT witnessQ xStar →
        fmgcCost witnessG witnessCost x ≤ 2 * fmgcCost witnessG witnessCost xStar := by
  have hfeas : ∃ x0 : Sym2 (Fin 4) → ℕ, IsFMGCFeasible witnessT witnessQ x0 := by
    refine ⟨fun _ ↦ 1, isFMGCFeasible_iff.mpr fun R hR ↦ ⟨⟨2, by omega⟩, ?_⟩⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one,
      tierCutEdges_top witnessT (by omega : 0 < 3) Finset.Subset.rfl R]
    exact three_le_card_cutEdges_witnessG hR
  exact fmgcTwoApprox_spec (by omega : 0 < 3) witnessT witnessQ witnessCost_nonneg hfeas

/-- Joint-hypothesis witness for **Lemma 1.4** (`solveMultiObjMinCut_spec`) and **Lemma 1.5**
(`verifyTierFGC_spec`) on `(K_4, T, Q)`. -/
theorem witness_lemma14_lemma15 :
    let mo := solveMultiObjMinCut witnessG (by omega : 0 < 3)
      (verificationWeights witnessT witnessQ)
    let ver := verifyTierFGC (by omega : 0 < 3) witnessT witnessQ
    1 ≤ mo.1 ∧
      mo.2.2 ≤ (2 * 4 + 1) * 4 ^ (2 * 3) + 1 ∧
      ver.1 = true ∧
      ver.2 ≤ (2 * 4 + 1) * 4 ^ (2 * 3) + 1 := by
  have hmo := solveMultiObjMinCut_spec witnessG (by omega : 0 < 3)
    (fun i e _ ↦ verificationWeights_nonneg witnessT witnessQ i e) (by simp)
  have hge1 : 1 ≤ multiObjMinCutVal (G := witnessG) (by omega : 0 < 3)
      (verificationWeights witnessT witnessQ) :=
    (isTierFGC_iff_multiObjMinCut_ge_one (by omega : 0 < 3) witnessT witnessQ
      (by decide) (by simp)).mp witness_isTierFGC
  have hver := verifyTierFGC_spec (by omega : 0 < 3) witnessT witnessQ
  refine ⟨hmo.1.symm ▸ hge1, ?_, hver.1.mpr witness_isTierFGC, ?_⟩
  · simpa only [Fintype.card_fin] using hmo.2.1
  · simpa only [Fintype.card_fin] using hver.2

/-- Joint-hypothesis witness for **Lemma 2.3** (`ellipsoidSolveLP_spec`) with `δ = 1 / 20`,
`ε = 1 / 10`. -/
theorem witness_lemma23 :
    let z := ellipsoidSolveLP witnessT witnessQ witnessCost (1 / 20) (1 / 10)
    IsRelaxedLPFeasible witnessT witnessQ (1 / 20) z ∧
      ∀ x : Sym2 (Fin 4) → ℝ, IsLPFeasible witnessT witnessQ x →
        lpCost witnessG witnessCost z ≤ lpCost witnessG witnessCost x + 1 / 10 :=
  ellipsoidSolveLP_spec (by omega : 0 < 3) witnessT witnessQ (by decide) witnessCost_nonneg
    witness_isTierFGC (by norm_num) (by norm_num) (by norm_num)

/-- Concrete instantiation of **Lemma 2.13** (`lp_integrality_gap_ge`) for `k = 3`, `n = 4`,
demonstrating an integrality gap of at least `2 * 3 * (1 - 1 / 4) = 9 / 2`. -/
theorem witness_lemma213 :
    ∃ (G : SimpleGraph (Fin 4)) (_ : Fintype G.edgeSet) (T : TierSystem G 3) (Q : TierReq 3)
      (c : Sym2 (Fin 4) → ℝ) (xLP : Sym2 (Fin 4) → ℝ),
      (∀ e ∈ G.edgeFinset, 0 ≤ c e) ∧
      IsTierFGC T Q G.edgeFinset ∧
      IsLPFeasible T Q xLP ∧
      0 < lpCost G c xLP ∧
      ∀ F : Finset (Sym2 (Fin 4)), IsTierFGC T Q F →
        (9 / 2 : ℝ) * lpCost G c xLP ≤ edgeSetCost c F := by
  obtain ⟨G, inst, T, Q, c, xLP, hc, hfeas, hLP, hpos, hgap⟩ :=
    lp_integrality_gap_ge (k := 3) (n := 4) (by omega) (by omega)
  refine ⟨G, inst, T, Q, c, xLP, hc, hfeas, hLP, hpos, fun F hF ↦ ?_⟩
  have h := hgap F hF
  have hconst : 2 * ((3 : ℕ) : ℝ) * (1 - 1 / ((4 : ℕ) : ℝ)) = 9 / 2 := by norm_num
  rwa [hconst] at h

end

end Papers.arxiv_2608_28313
