module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34273.WeightedCP

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Instances.Matrix
import PaperLib.LinearAlgebra.Matrix.Diananda
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.3–5.4a & Section 1 (`thm:weighted-main`, `cor:intro-graph`): Path & SDP Bounds

This module formalizes:
- Section 5.3: Lemma 5.4 (`lem:spectral-triangle`), Definition 5.5 (`def:path-cp-bound`), and
  Theorem 5.6 (`thm:weighted-cp`);
- Section 1: Theorem 1.2 (`thm:weighted-main`) and Corollary 1.3 (`cor:intro-graph`);
- Section 5.4 (first part): Definition 5.7 (`def:sdp-bound`) and Proposition 5.8 (`prop:sdp-gw`),
of Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*
(`arXiv:2610.34273`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib Matrix
open scoped RealInnerProductSpace

/-! ### Section 5.3: Path Inequalities and the Weighted Graph Tensor Theorem -/

/-- **Lemma 5.4 (`lem:spectral-triangle`)**: for any three distinct vertices `i, j, k : Fin n`,
any `1 ≤ q`, and any spectral point `φ : TensorSpectrum n F`,
`E_{i,j}^{(q)} ≤ E_{i,k}^{(q)} * E_{k,j}^{(q)}` and
`P_{i,j}^{(φ)} ≤ P_{i,k}^{(φ)} + P_{k,j}^{(φ)}`. -/
theorem lem_spectral_triangle (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∀ {q : ℕ}, 1 ≤ q →
      edgeTensor F n i j q ≤ edgeTensor F n i k q * edgeTensor F n k j q) ∧
    (∀ φ : TensorSpectrum n F,
      spectralEdgeWeight φ i j ≤ spectralEdgeWeight φ i k + spectralEdgeWeight φ k j) := by
  have hedge_le : ∀ {q : ℕ}, 1 ≤ q →
      edgeTensor F n i j q ≤ edgeTensor F n i k q * edgeTensor F n k j q := by
    intro q hq
    have hq_pos : 0 < q := by omega
    rw [edgeTensor_pos _ _ _ _ hq_pos, edgeTensor_pos _ _ _ _ hq_pos,
      edgeTensor_pos _ _ _ _ hq_pos, ← PaperLib.TensorSemiring.ofArray_kroneckerMul]
    refine PaperLib.TensorSemiring.ofArray_le_ofArray_of_restrictsTo ?_
    have hk1 : k ∈ ({i, k} : Finset (Fin n)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
    have hk2 : k ∈ ({k, j} : Finset (Fin n)) := Finset.mem_insert_self k {j}
    have hsub : ({i, j} : Finset (Fin n)) ⊆ ({i, k} : Finset (Fin n)) ∪ {k, j} := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxi | hxj
      · rw [hxi]
        exact Finset.mem_union_left _ (Finset.mem_insert_self i {k})
      · rw [Finset.mem_singleton.mp hxj]
        exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
    exact (subsetGhzArray_subset_restrictsTo (Finset.mem_insert_self i {j}) hsub hq_pos).trans
      (subsetGhzArray_union_restrictsTo hk1 hk2 hq_pos)
  refine ⟨hedge_le, fun φ ↦ ?_⟩
  have h2 : (1 : ℕ) ≤ 2 := by omega
  have hφ_le := φ.apply_mono (hedge_le h2)
  rw [φ.map_mul,
    (lem_edge_weights φ).1 hij |>.2.2 h2,
    (lem_edge_weights φ).1 hik |>.2.2 h2,
    (lem_edge_weights φ).1 hjk.symm |>.2.2 h2,
    Nat.cast_ofNat, ← Real.rpow_add zero_lt_two] at hφ_le
  by_contra hnot
  push Not at hnot
  have hlt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hnot
  linarith

/-- Triangle / path inequalities `P_{i,j} ≤ P_{i,k} + P_{k,j}` for distinct `i, j, k : Fin n`. -/
@[expose] def SatisfiesPathIneq {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → P i j ≤ P i k + P k j

theorem satisfiesPathIneq_iff {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesPathIneq P ↔ ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → P i j ≤ P i k + P k j := Iff.rfl

/-- Feasible set of `U_CP^Δ`: symmetric zero-diagonal nonnegative matrices `P` with
`J - 2 P ∈ COP_n` and `SatisfiesPathIneq P`. -/
@[expose] def cpDeltaDualSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P | P ∈ cpDualSet n ∧ SatisfiesPathIneq P}

/-- **Definition 5.5 (`def:path-cp-bound`)**: path-strengthened completely positive bound
`U_CP^Δ(W)`. -/
@[expose] noncomputable def uCpDelta {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
    cpDeltaDualSet n)

/-- **Definition 5.5 (`def:path-cp-bound`)**: unweighted graph path-strengthened CP bound
`U_CP^Δ(G) = U_CP^Δ(A_G)`. -/
@[expose] noncomputable def uCpDeltaGraph {n : ℕ} (G : _root_.SimpleGraph (Fin n)) : ℝ :=
  uCpDelta (graphWeightMatrix G)

theorem uCpDeltaGraph_eq_uCpDelta {n : ℕ} (G : _root_.SimpleGraph (Fin n)) :
    uCpDeltaGraph G = uCpDelta (graphWeightMatrix G) := rfl

theorem zero_mem_cpDeltaDualSet (n : ℕ) : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ cpDeltaDualSet n :=
  ⟨zero_mem_cpDualSet n, fun _ _ _ _ _ _ ↦ by simp⟩

theorem isCompact_cpDeltaDualSet (n : ℕ) : IsCompact (cpDeltaDualSet n) := by
  refine (isCompact_cpDualSet n).of_isClosed_subset ?_ (fun _ h ↦ h.1)
  have hcont_entry : ∀ i j : Fin n, Continuous (fun P : Matrix (Fin n) (Fin n) ℝ ↦ P i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have heq : cpDeltaDualSet n = cpDualSet n ∩
      (⋂ (i : Fin n) (j : Fin n) (k : Fin n) (_ : i ≠ j) (_ : i ≠ k) (_ : j ≠ k),
        {P | P i j ≤ P i k + P k j}) := by
    ext P
    simp [cpDeltaDualSet, SatisfiesPathIneq]
  rw [heq]
  exact (isCompact_cpDualSet n).isClosed.inter <|
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le (hcont_entry i j) ((hcont_entry i k).add (hcont_entry k j))

theorem isGreatest_uCpDelta {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    IsGreatest
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        cpDeltaDualSet n)
      (uCpDelta W) := by
  have hcont : ContinuousOn
      (fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2)
      (cpDeltaDualSet n) :=
    (continuous_finset_sum _ fun p _ ↦
      continuous_const.mul ((continuous_apply p.2).comp (continuous_apply p.1))).continuousOn
  obtain ⟨P_opt, hP_opt, hmax⟩ :=
    (isCompact_cpDeltaDualSet n).exists_isMaxOn ⟨0, zero_mem_cpDeltaDualSet n⟩ hcont
  have hbdd : BddAbove
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        cpDeltaDualSet n) :=
    ⟨_, by rintro _ ⟨P, hP, rfl⟩; exact hmax hP⟩
  have hval : uCpDelta W = ∑ p ∈ upperPairs n, W p.1 p.2 * P_opt p.1 p.2 := by
    refine le_antisymm (csSup_le ⟨_, ⟨0, zero_mem_cpDeltaDualSet n, rfl⟩⟩ ?_)
      (le_csSup hbdd ⟨P_opt, hP_opt, rfl⟩)
    rintro _ ⟨P, hP, rfl⟩
    exact hmax hP
  refine ⟨⟨P_opt, hP_opt, hval.symm⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  rw [hval]
  exact hmax hP

theorem spectralEdgeWeight_mem_cpDeltaDualSet {n : ℕ} [Fact (2 ≤ n)] {F : Type*} [Field F]
    (φ : TensorSpectrum n F) :
    spectralEdgeWeight φ ∈ cpDeltaDualSet n := by
  refine ⟨⟨⟨spectralEdgeWeight_symm φ, spectralEdgeWeight_diag φ, fun i j ↦ ?_⟩,
      allOnes_sub_two_spectralEdgeWeight_isCopositive φ⟩,
    fun i j k hij hik hjk ↦ (lem_spectral_triangle F hij hik hjk).2 φ⟩
  by_cases hij : i = j
  · subst hij; simp
  · exact (lem_edge_weights φ).1 hij |>.1

/-- **Theorem 5.6 (`thm:weighted-cp`)**: weighted graph tensor bound
`MaxCut(W) ≤ log_2 aR_F(WT(Q)) ≤ U_CP^Δ(W)`, general real-weight inequalities
`MaxCut(W) ≤ Γ_F(W) ≤ U_CP^Δ(W) ≤ U_CP(W) ≤ ∑_{i < j} W_{i,j}`, and unweighted graph specialization
`MaxCut(G) ≤ log_2 aR_F(GT_2(G)) ≤ U_CP^Δ(G)`. -/
theorem thm_weighted_cp (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)] :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    (∀ {Q : Matrix (Fin n) (Fin n) ℕ}, IsDimMatrix Q →
      maxCut (logWeightMatrix Q) ≤ Real.logb 2 (asymptoticRank (weightedGraphTensor F Q)) ∧
      Real.logb 2 (asymptoticRank (weightedGraphTensor F Q)) ≤ uCpDelta (logWeightMatrix Q)) ∧
    (∀ {W : Matrix (Fin n) (Fin n) ℝ}, IsWeightMatrix W →
      maxCut W ≤ weightedGraphExponent F W ∧
      weightedGraphExponent F W ≤ uCpDelta W ∧
      uCpDelta W ≤ uCp W ∧
      uCp W ≤ ∑ p ∈ upperPairs n, W p.1 p.2) ∧
    (∀ G : _root_.SimpleGraph (Fin n),
      graphMaxCut G ≤ Real.logb 2 (asymptoticRank (graphTensor F G 2)) ∧
      Real.logb 2 (asymptoticRank (graphTensor F G 2)) ≤ uCpDeltaGraph G) := by
  have hn2 : 2 ≤ n := Fact.out
  have : NeZero n := ⟨by omega⟩
  have hexp_le_delta : ∀ W : Matrix (Fin n) (Fin n) ℝ,
      weightedGraphExponent F W ≤ uCpDelta W := by
    intro W
    obtain ⟨⟨φ, hφ⟩, _⟩ := isGreatest_weightedGraphExponent F W
    obtain ⟨_, hmax_d⟩ := isGreatest_uCpDelta W
    rw [← hφ]
    exact hmax_d ⟨spectralEdgeWeight φ, spectralEdgeWeight_mem_cpDeltaDualSet φ, rfl⟩
  have hgen : ∀ {W : Matrix (Fin n) (Fin n) ℝ}, IsWeightMatrix W →
      maxCut W ≤ weightedGraphExponent F W ∧
      weightedGraphExponent F W ≤ uCpDelta W ∧
      uCpDelta W ≤ uCp W ∧
      uCp W ≤ ∑ p ∈ upperPairs n, W p.1 p.2 := by
    intro W hW
    obtain ⟨_, ⟨⟨P_cp, hP_cp, hval_cp⟩, hmax_cp⟩, hbnd_cp⟩ := prop_cp_duality hW
    obtain ⟨⟨P_d, hP_d, hval_d⟩, _⟩ := isGreatest_uCpDelta W
    have hdelta_le_cp : uCpDelta W ≤ uCp W := by
      rw [← hval_d]
      exact hmax_cp ⟨P_d, hP_d.1, rfl⟩
    have hcp_le_sum : uCp W ≤ ∑ p ∈ upperPairs n, W p.1 p.2 := by
      rw [← hval_cp]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      exact (mul_le_mul_of_nonneg_left (hbnd_cp P_cp hP_cp p.1 p.2).2
        (hW.nonneg p.1 p.2)).trans_eq (mul_one _)
    -- Prove maxCut W ≤ weightedGraphExponent F W by dyadic rounding W^{(s)}_{i,j} = ⌊s W_{i,j}⌋ /
    -- s!
    have hcut_le_exp : maxCut W ≤ weightedGraphExponent F W := by
      rw [maxCut_eq_sup']
      refine Finset.sup'_le properCuts_nonempty _ fun S hS ↦ ?_
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set C_pairs : ℝ := ((upperPairs n).card : ℝ) + 1
      have hC_pos : 0 < C_pairs := by dsimp [C_pairs]; positivity
      obtain ⟨s, hs_gt⟩ := exists_nat_gt (2 * C_pairs / ε + 1)
      have hs1 : 1 ≤ s := by
        have : 0 < 2 * C_pairs / ε := div_pos (by positivity) hε
        exact_mod_cast (show (1 : ℝ) < (s : ℝ) by linarith).le
      have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
      let Q_s : Matrix (Fin n) (Fin n) ℕ :=
        Matrix.of fun i j ↦ if i = j then 1 else 2 ^ Nat.floor ((s : ℝ) * W i j)
      have hQ_s : IsDimMatrix Q_s := {
        symm := by
          ext i j
          simp only [Matrix.transpose_apply, Q_s, Matrix.of_apply]
          by_cases hij : i = j
          · subst hij; simp
          · rw [ifNeg (Ne.symm hij), ifNeg hij, Matrix.IsSymm.ext_iff.mp hW.symm i j]
        diag_one := fun i ↦ by simp [Q_s]
        entry_pos := fun i j ↦ by
          dsimp [Q_s]; split_ifs
          · exact le_rfl
          · exact Nat.one_le_pow _ 2 zero_lt_two
      }
      let W_s : Matrix (Fin n) (Fin n) ℝ := ((s : ℝ)⁻¹) • logWeightMatrix Q_s
      have hlogQ_entry : ∀ p ∈ upperPairs n,
          logWeightMatrix Q_s p.1 p.2 = (Nat.floor ((s : ℝ) * W p.1 p.2) : ℝ) := fun p hp ↦ by
        have hne : p.1 ≠ p.2 := (mem_upperPairs.mp hp).ne
        simp only [logWeightMatrix_apply, Q_s, Matrix.of_apply, ifNeg hne, Nat.cast_pow,
          Nat.cast_ofNat]
        rw [← Real.rpow_natCast, Real.logb_rpow zero_lt_two (by norm_num)]
      have hdiff_p : ∀ p ∈ upperPairs n,
          0 ≤ W p.1 p.2 - W_s p.1 p.2 ∧ W p.1 p.2 - W_s p.1 p.2 ≤ ((s : ℝ))⁻¹ := by
        intro p hp
        simp only [W_s, Matrix.smul_apply, smul_eq_mul]
        rw [hlogQ_entry p hp]
        have hfl_le : (Nat.floor ((s : ℝ) * W p.1 p.2) : ℝ) ≤ (s : ℝ) * W p.1 p.2 :=
          Nat.floor_le (mul_nonneg hsR_pos.le (hW.nonneg p.1 p.2))
        have hfl_gt := Nat.lt_floor_add_one ((s : ℝ) * W p.1 p.2)
        constructor
        · have hdiv := div_le_div_of_nonneg_right hfl_le hsR_pos.le
          rw [mul_div_cancel_left₀ _ hsR_pos.ne', div_eq_inv_mul] at hdiv
          linarith
        · have hdiv := (div_lt_div_iff_of_pos_right hsR_pos).mpr hfl_gt
          rw [mul_div_cancel_left₀ _ hsR_pos.ne', add_div, one_div, div_eq_inv_mul] at hdiv
          linarith
      -- Apply prop_cut + lem_weighted_spectral_formula to Q_s!
      have hQs_cut : cutWeight (logWeightMatrix Q_s) S ≤
          weightedGraphExponent F (logWeightMatrix Q_s) := by
        have h1 : cutWeight (logWeightMatrix Q_s) S ≤ maxCut (logWeightMatrix Q_s) :=
          Finset.le_sup' (cutWeight (logWeightMatrix Q_s)) hS
        exact h1.trans
          (((prop_cut F).1 hQ_s).trans_eq ((lem_weighted_spectral_formula F).1 hQ_s).symm)
      have hWs_cut : cutWeight W_s S ≤ weightedGraphExponent F W_s := by
        have hscale_cut : cutWeight W_s S = (s : ℝ)⁻¹ * cutWeight (logWeightMatrix Q_s) S := by
          rw [cutWeight_eq_sum, cutWeight_eq_sum]
          dsimp [W_s]
          rw [Finset.mul_sum]
        rw [hscale_cut,
          (lem_weighted_spectral_formula F).2.2.2.1 ((s : ℝ)⁻¹) _ (inv_nonneg.mpr hsR_pos.le)]
        exact mul_le_mul_of_nonneg_left hQs_cut (inv_nonneg.mpr hsR_pos.le)
      -- Bound |cutWeight W S - cutWeight W_s S| and |Γ(W_s) - Γ(W)|!
      have hcut_diff : cutWeight W S - cutWeight W_s S ≤ ((upperPairs n).card : ℝ) * (s : ℝ)⁻¹ := by
        rw [cutWeight_eq_sum, cutWeight_eq_sum]
        rw [← Finset.sum_sub_distrib]
        calc ∑ p ∈ (upperPairs n).filter _, (W p.1 p.2 - W_s p.1 p.2)
            ≤ ∑ p ∈ upperPairs n, (W p.1 p.2 - W_s p.1 p.2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun p hp _ ↦ (hdiff_p p hp).1
          _ ≤ ∑ _ ∈ upperPairs n, ((s : ℝ))⁻¹ := Finset.sum_le_sum fun p hp ↦ (hdiff_p p hp).2
          _ = ((upperPairs n).card : ℝ) * (s : ℝ)⁻¹ := by simp
      have hexp_diff : weightedGraphExponent F W_s - weightedGraphExponent F W ≤
          ((upperPairs n).card : ℝ) * (s : ℝ)⁻¹ := by
        have hlip := (lem_weighted_spectral_formula F).2.2.2.2.2 W_s W
        have habs_sum : ∑ p ∈ upperPairs n, |W_s p.1 p.2 - W p.1 p.2| ≤
            ((upperPairs n).card : ℝ) * (s : ℝ)⁻¹ := by
          calc ∑ p ∈ upperPairs n, |W_s p.1 p.2 - W p.1 p.2|
              = ∑ p ∈ upperPairs n, (W p.1 p.2 - W_s p.1 p.2) :=
                Finset.sum_congr rfl fun p hp ↦ by
                  rw [abs_sub_comm, abs_of_nonneg (hdiff_p p hp).1]
            _ ≤ ∑ _ ∈ upperPairs n, ((s : ℝ))⁻¹ := Finset.sum_le_sum fun p hp ↦ (hdiff_p p hp).2
            _ = ((upperPairs n).card : ℝ) * (s : ℝ)⁻¹ := by simp
        linarith [(abs_le.mp hlip).2]
      have hsmall : 2 * (((upperPairs n).card : ℝ) * (s : ℝ)⁻¹) < ε := by
        have hmul := mul_lt_mul_of_pos_right hs_gt hε
        field_simp at hmul
        have hltC : ((upperPairs n).card : ℝ) < C_pairs := by dsimp [C_pairs]; linarith
        rw [← mul_assoc, mul_inv_lt_iff₀ hsR_pos]
        linarith
      linarith
    exact ⟨hcut_le_exp, hexp_le_delta W, hdelta_le_cp, hcp_le_sum⟩
  refine ⟨fun {Q} hQ ↦ ?_, hgen, fun G ↦ ?_⟩
  · refine ⟨(prop_cut F).1 hQ, ?_⟩
    rw [← (lem_weighted_spectral_formula F).1 hQ]
    exact hexp_le_delta (logWeightMatrix Q)
  · classical
    have hlogG : graphWeightMatrix G = logWeightMatrix (graphDimMatrix G 2) := by
      ext i j; rw [graphWeightMatrix_apply, logWeightMatrix_apply, graphDimMatrix_apply]
      split_ifs <;> simp
    have hgt : graphTensor F G 2 = weightedGraphTensor F (graphDimMatrix G 2) :=
      graphTensor_eq_weightedGraphTensor F G 2
    rw [graphMaxCut_eq_maxCut, uCpDeltaGraph_eq_uCpDelta, hlogG, hgt]
    exact ⟨(prop_cut F).1 (isDimMatrix_graphDimMatrix G Nat.one_le_ofNat),
      by rw [← (lem_weighted_spectral_formula F).1 (isDimMatrix_graphDimMatrix G Nat.one_le_ofNat)]
         exact hexp_le_delta _⟩

/-- **Theorem 1.2 (`thm:weighted-main`)**: headline weighted graph tensor theorem
`MaxCut(W) ≤ log_2 aR_F(WT(Q)) ≤ U_CP^Δ(W)`. -/
theorem thm_weighted_main (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    {Q : Matrix (Fin n) (Fin n) ℕ} (hQ : IsDimMatrix Q) :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    maxCut (logWeightMatrix Q) ≤ Real.logb 2 (asymptoticRank (weightedGraphTensor F Q)) ∧
    Real.logb 2 (asymptoticRank (weightedGraphTensor F Q)) ≤ uCpDelta (logWeightMatrix Q) :=
  (thm_weighted_cp F).1 hQ

/-- **Corollary 1.3 (`cor:intro-graph`)**: headline ordinary graph tensor corollary
`MaxCut(G) ≤ log_2 aR_F(GT_2(G)) ≤ U_CP^Δ(G)`. -/
theorem cor_intro_graph (F : Type*) [Field F] {n : ℕ} [Fact (2 ≤ n)]
    (G : _root_.SimpleGraph (Fin n)) :
    have : NeZero n := ⟨by have : 2 ≤ n := Fact.out; omega⟩
    graphMaxCut G ≤ Real.logb 2 (asymptoticRank (graphTensor F G 2)) ∧
    Real.logb 2 (asymptoticRank (graphTensor F G 2)) ≤ uCpDeltaGraph G :=
  (thm_weighted_cp F).2.2 G

/-- Single nonnegative rank-one cover certificate (`eq:cp-tensor-certificate` specialization):
whenever `0 ≤ b i` and `W i j ≤ b i * b j` for all `i < j`, `U_CP(W) ≤ (∑_i b_i)^2 / 4`. -/
theorem uCp_le_of_rank_one_cover {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsWeightMatrix W) {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i)
    (hcov : ∀ i j : Fin n, i < j → W i j ≤ b i * b j) :
    uCp W ≤ (∑ i : Fin n, b i) ^ 2 / 4 := by
  obtain ⟨hleast, _, _⟩ := prop_cp_duality hW
  have hZ_mem : Matrix.vecMulVec b b ∈ cpCoverFeasible W :=
    ⟨Matrix.isCompletelyPositiveMatrix_vecMulVec_self hb,
      fun i j hij ↦ by simpa [Matrix.vecMulVec_apply] using hcov i j hij⟩
  have hle := hleast.2 ⟨Matrix.vecMulVec b b, hZ_mem, rfl⟩
  dsimp only at hle
  have hsum : ∑ i : Fin n, ∑ j : Fin n, Matrix.vecMulVec b b i j = (∑ i : Fin n, b i) ^ 2 := by
    simp only [Matrix.vecMulVec_apply, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hsum] at hle
  linarith

/-! ### Non-Degenerate Joint-Hypothesis Witness for `thm_weighted_main` -/

/-- Unconditional non-degenerate witness on `Fin 3` with asymmetric dimension matrix
`Q = !![1, 2, 4; 2, 1, 8; 4, 8, 1]` satisfying `IsDimMatrix Q` and `maxCut (logWeightMatrix Q) =
  5`. -/
theorem weighted_main_nonvacuous_witness :
    let Q : Matrix (Fin 3) (Fin 3) ℕ :=
      Matrix.of fun i j ↦
        if i = j then 1
        else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then 2
        else if (i.1 = 0 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 0) then 4
        else 8
    have : Fact (2 ≤ 3) := ⟨by decide⟩
    IsDimMatrix Q ∧
      (5 : ℝ) ≤ Real.logb 2 (asymptoticRank (weightedGraphTensor ℚ Q)) := by
  intro Q
  have : Fact (2 ≤ 3) := ⟨by decide⟩
  have hQ : IsDimMatrix Q := {
    symm := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    diag_one := fun i ↦ by fin_cases i <;> rfl
    entry_pos := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  }
  refine ⟨hQ, ?_⟩
  have hmain := (thm_weighted_main ℚ hQ).1
  -- Cut S = {2} crosses (0, 2) (weight 2) and (1, 2) (weight 3), total weight 5!
  let S : Finset (Fin 3) := {2}
  have hS_mem : S ∈ properCuts 3 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨2, Finset.mem_singleton_self 2⟩, ?_⟩
    intro heq
    have h0 : (0 : Fin 3) ∈ S := heq ▸ Finset.mem_univ 0
    simp [S] at h0
  have hcut_le : cutWeight (logWeightMatrix Q) S ≤ maxCut (logWeightMatrix Q) :=
    Finset.le_sup' (cutWeight (logWeightMatrix Q)) hS_mem
  have hcut_eq : cutWeight (logWeightMatrix Q) S = 5 := by
    have hfilt : (upperPairs 3).filter
        (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S)) = {(0, 2), (1, 2)} := by
      dsimp only [S]; decide
    rw [cutWeight_eq_sum]
    rw [hfilt, Finset.sum_pair (by decide)]
    have h02 : logWeightMatrix Q 0 2 = 2 := by
      have hQ02 : Q 0 2 = 4 := rfl
      rw [logWeightMatrix_apply]
      rw [hQ02, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        Real.logb_rpow zero_lt_two (by norm_num)]
    have h12 : logWeightMatrix Q 1 2 = 3 := by
      have hQ12 : Q 1 2 = 8 := rfl
      rw [logWeightMatrix_apply]
      rw [hQ12, show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num,
        Real.logb_rpow zero_lt_two (by norm_num)]
    rw [h02, h12]
    norm_num
  linarith

/-! ### Section 5.4a: Semidefinite Covering Bound and Goemans–Williamson Duality -/

/-- Feasible set `{Z ∈ 𝕊_+^n | ∀ i < j, W i j ≤ Z i j}` of positive semidefinite covers of `W`. -/
@[expose] def sdpCoverFeasible {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
  : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Z | Z.PosSemidef ∧ ∀ i j : Fin n, i < j → W i j ≤ Z i j}

/-- **Definition 5.7 (`def:sdp-bound`)**: semidefinite covering bound
`U_SDP(W) = (1 / 4) inf {⟨J, Z⟩ | Z ∈ 𝕊_+^n, ∀ i < j, W_{i,j} ≤ Z_{i,j}}`. -/
@[expose] noncomputable def uSdp {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 4 : ℝ) * sInf ((fun Z : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, Z i j) ''
    sdpCoverFeasible W)

/-- **Definition 5.7 (`def:sdp-bound`)**: unweighted graph semidefinite bound
`U_SDP(G) = U_SDP(A_G)`. -/
@[expose] noncomputable def uSdpGraph {n : ℕ} (G : _root_.SimpleGraph (Fin n)) : ℝ :=
  uSdp (graphWeightMatrix G)

theorem uSdpGraph_eq_uSdp {n : ℕ} (G : _root_.SimpleGraph (Fin n)) :
    uSdpGraph G = uSdp (graphWeightMatrix G) := rfl

/-- Goemans–Williamson correlation matrix set `{X ∈ 𝕊_+^n | ∀ i, X i i = 1}`. -/
@[expose] def gwCorrelationSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | X.PosSemidef ∧ ∀ i : Fin n, X i i = 1}

/-- Semidefinite dual set `{P | P = Pᵀ, ∀ i, P i i = 0, J - 2 P ∈ 𝕊_+^n}`. -/
@[expose] def sdpDualSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P | P.IsSymm ∧ (∀ i : Fin n, P i i = 0) ∧ (allOnesMatrix n - (2 : ℝ) • P).PosSemidef}

/-- Every `P ∈ sdpDualSet n` automatically has `0 ≤ P i j ≤ 1` (`P ∈ cpDualSet n`). -/
theorem sdpDualSet_entry_bounds {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ sdpDualSet n)
    (i j : Fin n) : 0 ≤ P i j ∧ P i j ≤ 1 := by
  obtain ⟨hSymm, hDiag, hPsd⟩ := hP
  by_cases hij : i = j
  · subst hij; rw [hDiag i]; exact ⟨le_rfl, zero_le_one⟩
  · -- Test v_- = e_i - e_j to get 4 * P i j ≥ 0, then use cpDualSet_entry_bounds!
    have hnn : ∀ a b : Fin n, 0 ≤ P a b := by
      intro a b
      by_cases hab : a = b
      · subst hab; rw [hDiag a]
      · let v : Fin n → ℝ := Pi.single a 1 - Pi.single b 1
        have hv_quad : 0 ≤ v ⬝ᵥ ((allOnesMatrix n - (2 : ℝ) • P) *ᵥ v) := by
          simpa using hPsd.dotProduct_mulVec_nonneg v
        rw [quadForm_allOnes_sub_two hSymm hDiag v] at hv_quad
        have hv_sum : ∑ k : Fin n, v k = 0 := by
          have hs : ∀ c : Fin n, ∑ k : Fin n, (Pi.single c (1 : ℝ) : Fin n → ℝ) k = 1 := fun c ↦ by
            rw [Finset.sum_eq_single c]
            · simp
            · intro d _ hdc; exact Pi.single_eq_of_ne hdc _
            · intro hc; exact absurd (Finset.mem_univ c) hc
          simp only [v, Pi.sub_apply, Finset.sum_sub_distrib]
          linarith [hs a, hs b]
        rw [hv_sum, zero_pow two_ne_zero, zero_sub] at hv_quad
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have hp : (a, b) ∈ upperPairs n := mem_upperPairs.mpr hlt
          have hsum_eq : ∑ p ∈ upperPairs n, v p.1 * v p.2 * P p.1 p.2 = -P a b := by
            rw [Finset.sum_eq_single (a, b)]
            · simp [v, Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne (Ne.symm hab)]
            · intro q hq hne
              have hq_lt := mem_upperPairs.mp hq
              by_cases h1 : q.1 = a ∨ q.1 = b
              · by_cases h2 : q.2 = a ∨ q.2 = b
                · rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
                  · exfalso; rw [h1a, h2a] at hq_lt; exact lt_irrefl _ hq_lt
                  · exfalso; exact hne (Prod.ext h1a h2b)
                  · exfalso; rw [h1b, h2a] at hq_lt; exact lt_asymm hlt hq_lt
                  · exfalso; rw [h1b, h2b] at hq_lt; exact lt_irrefl _ hq_lt
                · push Not at h2
                  have hv2 : v q.2 = 0 := by
                    simp [v, Pi.single_eq_of_ne h2.1, Pi.single_eq_of_ne h2.2]
                  rw [hv2, mul_zero, zero_mul]
              · push Not at h1
                have hv1 : v q.1 = 0 := by
                  simp [v, Pi.single_eq_of_ne h1.1, Pi.single_eq_of_ne h1.2]
                rw [hv1, zero_mul, zero_mul]
            · intro h; exact absurd hp h
          rw [hsum_eq] at hv_quad
          linarith
        · have hp : (b, a) ∈ upperPairs n := mem_upperPairs.mpr hgt
          have hsum_eq : ∑ p ∈ upperPairs n, v p.1 * v p.2 * P p.1 p.2 = -P b a := by
            rw [Finset.sum_eq_single (b, a)]
            · simp [v, Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne (Ne.symm hab)]
            · intro q hq hne
              have hq_lt := mem_upperPairs.mp hq
              by_cases h1 : q.1 = a ∨ q.1 = b
              · by_cases h2 : q.2 = a ∨ q.2 = b
                · rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
                  · exfalso; rw [h1a, h2a] at hq_lt; exact lt_irrefl _ hq_lt
                  · exfalso; rw [h1a, h2b] at hq_lt; exact lt_asymm hgt hq_lt
                  · exfalso; exact hne (Prod.ext h1b h2a)
                  · exfalso; rw [h1b, h2b] at hq_lt; exact lt_irrefl _ hq_lt
                · push Not at h2
                  have hv2 : v q.2 = 0 := by
                    simp [v, Pi.single_eq_of_ne h2.1, Pi.single_eq_of_ne h2.2]
                  rw [hv2, mul_zero, zero_mul]
              · push Not at h1
                have hv1 : v q.1 = 0 := by
                  simp [v, Pi.single_eq_of_ne h1.1, Pi.single_eq_of_ne h1.2]
                rw [hv1, zero_mul, zero_mul]
            · intro h; exact absurd hp h
          have hsym_ab : P b a = P a b := Matrix.IsSymm.ext_iff.mp hSymm a b
          rw [hsum_eq, hsym_ab] at hv_quad
          linarith
    have hcop : (allOnesMatrix n - (2 : ℝ) • P).IsCopositive :=
      fun v _ ↦ by simpa using hPsd.dotProduct_mulVec_nonneg v
    exact cpDualSet_entry_bounds ⟨⟨hSymm, hDiag, hnn⟩, hcop⟩ i j

theorem sdpDualSet_subset_cpDualSet (n : ℕ) : sdpDualSet n ⊆ cpDualSet n :=
  fun P hP ↦ ⟨⟨hP.1, hP.2.1, fun i j ↦ (sdpDualSet_entry_bounds hP i j).1⟩,
    fun v _ ↦ by simpa using hP.2.2.dotProduct_mulVec_nonneg v⟩

theorem zero_mem_sdpDualSet (n : ℕ) : (0 : Matrix (Fin n) (Fin n) ℝ) ∈ sdpDualSet n := by
  refine ⟨Matrix.isSymm_zero, fun _ ↦ rfl, ?_⟩
  simp only [smul_zero, sub_zero]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (allOnesMatrix_isSymm n) fun v ↦ ?_
  simp only [star_trivial]
  have h : v ⬝ᵥ (allOnesMatrix n *ᵥ v) = (∑ i : Fin n, v i) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, ← Finset.sum_mul, sq]
  rw [h]; exact sq_nonneg _

theorem isCompact_sdpDualSet (n : ℕ) : IsCompact (sdpDualSet n) := by
  have hcont_entry : ∀ i j : Fin n, Continuous (fun P : Matrix (Fin n) (Fin n) ℝ ↦ P i j) :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hc1 : IsClosed (⋂ (i : Fin n) (j : Fin n), {P : Matrix (Fin n) (Fin n) ℝ | P j i = P i j}) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (hcont_entry j i) (hcont_entry i j)
  have hc2 : IsClosed (⋂ i : Fin n, {P : Matrix (Fin n) (Fin n) ℝ | P i i = 0}) :=
    isClosed_iInter fun i ↦ isClosed_eq (hcont_entry i i) continuous_const
  have hc3 : IsClosed
      (⋂ v : Fin n → ℝ, {P : Matrix (Fin n) (Fin n) ℝ |
        0 ≤ v ⬝ᵥ ((allOnesMatrix n - (2 : ℝ) • P) *ᵥ v)}) := by
    refine isClosed_iInter fun v ↦ isClosed_le continuous_const ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_finset_sum _ fun i _ ↦ continuous_const.mul <|
      continuous_finset_sum _ fun j _ ↦
        (continuous_const.sub (continuous_const.mul (hcont_entry i j))).mul continuous_const
  have heq : sdpDualSet n =
      (⋂ (i : Fin n) (j : Fin n), {P : Matrix (Fin n) (Fin n) ℝ | P j i = P i j}) ∩
      (⋂ i : Fin n, {P | P i i = 0}) ∩
      (⋂ v : Fin n → ℝ, {P | 0 ≤ v ⬝ᵥ ((allOnesMatrix n - (2 : ℝ) • P) *ᵥ v)}) := by
    ext P
    constructor
    · rintro ⟨hsym, hdiag, hpsd⟩
      exact ⟨⟨Set.mem_iInter₂.mpr fun i j ↦ Matrix.IsSymm.ext_iff.mp hsym i j,
        Set.mem_iInter.mpr hdiag⟩,
        Set.mem_iInter.mpr fun v ↦ by simpa using hpsd.dotProduct_mulVec_nonneg v⟩
    · rintro ⟨⟨hsym_i, hdiag_i⟩, hpsd_i⟩
      have hsym : P.IsSymm := Matrix.IsSymm.ext_iff.mpr fun i j ↦ Set.mem_iInter₂.mp hsym_i i j
      exact ⟨hsym, fun i ↦ Set.mem_iInter.mp hdiag_i i,
        Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          ((allOnesMatrix_isSymm n).sub (hsym.smul 2))
          fun v ↦ by simpa using Set.mem_iInter.mp hpsd_i v⟩
  refine (isCompact_cpDualSet n).of_isClosed_subset ?_ (sdpDualSet_subset_cpDualSet n)
  rw [heq]
  exact (hc1.inter hc2).inter hc3

/-- **Proposition 5.8 (`prop:sdp-gw`)**: SDP covering strong duality, equivalence with the
Goemans–Williamson relaxation, primal/dual attainment, `MaxCut(W) ≤ U_SDP(W) ≤ U_CP(W)`, and
small-order equality `U_SDP(W) = U_CP(W)` for `n ≤ 4`. -/
theorem prop_sdp_gw {n : ℕ} [Fact (2 ≤ n)] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsWeightMatrix W) :
    IsLeast ((fun Z : Matrix (Fin n) (Fin n) ℝ ↦ (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, Z i j) ''
        sdpCoverFeasible W)
      (uSdp W) ∧
    IsGreatest
      ((fun X : Matrix (Fin n) (Fin n) ℝ ↦
        (1 / 2 : ℝ) * ∑ p ∈ upperPairs n, W p.1 p.2 * (1 - X p.1 p.2)) '' gwCorrelationSet n)
      (uSdp W) ∧
    IsGreatest
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        sdpDualSet n)
      (uSdp W) ∧
    (maxCut W ≤ uSdp W ∧ uSdp W ≤ uCp W) ∧
    (n ≤ 4 → uSdp W = uCp W) := by
  open PaperLib.ConicOptimization in
  let Idx := {p : Fin n × Fin n // p ∈ upperPairs n}
  let E := EuclideanSpace ℝ Idx
  let V := WithLp 2 (SymmMat n × E)
  let fstL : V →ₗ[ℝ] SymmMat n :=
    LinearMap.fst ℝ (SymmMat n) E ∘ₗ (WithLp.linearEquiv 2 ℝ (SymmMat n × E)).toLinearMap
  let sndL : V →ₗ[ℝ] E :=
    LinearMap.snd ℝ (SymmMat n) E ∘ₗ (WithLp.linearEquiv 2 ℝ (SymmMat n × E)).toLinearMap
  have hcont_fst : Continuous (fun v : V ↦ v.fst) := fstL.continuous_of_finiteDimensional
  have hcont_snd : Continuous (fun v : V ↦ v.snd) := sndL.continuous_of_finiteDimensional
  have hcont_snd_p : ∀ p : Idx, Continuous (fun v : V ↦ v.snd p) :=
    fun p ↦ (PiLp.continuous_apply 2 (fun _ : Idx ↦ ℝ) p).comp hcont_snd
  have hcont_mat : ∀ i j : Fin n, Continuous (fun v : V ↦ symmMatVal v.fst i j) :=
    fun i j ↦ (SymmMat.continuous_entry i j).comp hcont_fst
  let K : Set V := {x : V | x.fst ∈ SymmMat.psdCone n ∧ ∀ p : Idx, 0 ≤ x.snd p}
  have hK : IsClosedConvexCone K := {
    isClosed := by
      have hK_eq : K = (fun v : V ↦ v.fst) ⁻¹' (SymmMat.psdCone n) ∩
          ⋂ p : Idx, {v : V | 0 ≤ v.snd p} := by
        ext x
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Set.mem_iInter.mpr h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun p ↦ Set.mem_iInter.mp h2 p⟩⟩
      rw [hK_eq]
      exact ((SymmMat.isClosedConvexCone_psdCone n).isClosed.preimage hcont_fst).inter
        (isClosed_iInter fun p ↦ isClosed_le continuous_const (hcont_snd_p p))
    convex := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦
      ⟨(SymmMat.isClosedConvexCone_psdCone n).convex hx₁.1 hx₂.1 ha hb hab,
       fun p ↦ add_nonneg (mul_nonneg ha (hx₁.2 p)) (mul_nonneg hb (hx₂.2 p))⟩
    zero_mem := ⟨(SymmMat.isClosedConvexCone_psdCone n).zero_mem, fun _ ↦ le_rfl⟩
    smul_mem := fun ht _ hx ↦
      ⟨(SymmMat.isClosedConvexCone_psdCone n).smul_mem ht hx.1, fun p ↦ mul_nonneg ht (hx.2 p)⟩
  }
  have hdualK : ∀ s : V, s ∈ dualCone K ↔
      s.fst ∈ SymmMat.psdCone n ∧ ∀ p : Idx, 0 ≤ s.snd p := by
    intro s
    constructor
    · intro hs
      refine ⟨?_, fun p ↦ ?_⟩
      · rw [← SymmMat.dualCone_psdCone n]
        intro Z hZ
        have h := hs (WithLp.toLp 2 (Z, 0)) ⟨hZ, fun _ ↦ le_rfl⟩
        rw [WithLp.prod_inner_apply] at h
        simpa using h
      · let ep : E := WithLp.toLp 2 fun q : Idx ↦ if q = p then (1 : ℝ) else 0
        have hep_nn : ∀ q : Idx, 0 ≤ ep q := fun q ↦ by
          change 0 ≤ if q = p then (1 : ℝ) else 0
          split_ifs <;> norm_num
        have h := hs (WithLp.toLp 2 (0, ep)) ⟨Matrix.PosSemidef.zero, hep_nn⟩
        rw [WithLp.prod_inner_apply] at h
        change 0 ≤ ⟪s.fst, (0 : SymmMat n)⟫ + ⟪s.snd, ep⟫ at h
        rw [inner_zero_right, zero_add, PiLp.inner_apply, Finset.sum_eq_single p] at h
        · simp only [ep, ↓reduceIte, RCLike.inner_apply, conj_trivial, one_mul] at h
          exact h
        · intro q _ hqp
          simp [ep, hqp]
        · intro hp; exact absurd (Finset.mem_univ p) hp
    · rintro ⟨hs1, hs2⟩ x ⟨hx1, hx2⟩
      rw [WithLp.prod_inner_apply]
      rw [← SymmMat.dualCone_psdCone n] at hs1
      refine add_nonneg (hs1 x.fst hx1) ?_
      rw [PiLp.inner_apply]
      exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hx2 p) (hs2 p)
  let A_fst : SymmMat n →ₗ[ℝ] E :=
    { toFun := fun Z ↦ WithLp.toLp 2 fun p : Idx ↦ symmMatVal Z p.1.1 p.1.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let A : V →ₗ[ℝ] E := A_fst.comp fstL - sndL
  let b : E := WithLp.toLp 2 fun p : Idx ↦ W p.1.1 p.1.2
  let J_sym : SymmMat n := ⟨allOnesMatrix n, allOnesMatrix_isSymm n⟩
  let c : V := WithLp.toLp 2 ((1 / 4 : ℝ) • J_sym, 0)
  let symmFromUpper (y : E) : SymmMat n :=
    ⟨Matrix.of fun i j ↦
      if hij : i < j then (1 / 2 : ℝ) * y ⟨(i, j), mem_upperPairs.mpr hij⟩
      else if hji : j < i then (1 / 2 : ℝ) * y ⟨(j, i), mem_upperPairs.mpr hji⟩
      else 0,
     by
       ext i j
       simp only [Matrix.transpose_apply, Matrix.of_apply]
       rcases lt_trichotomy i j with h | rfl | h
       · rw [difNeg (lt_asymm h), difPos h, difPos h]
       · simp
       · rw [difPos h, difNeg (lt_asymm h), difPos h]⟩
  have hadj_eq : ∀ y : E, A.adjoint y = WithLp.toLp 2 (symmFromUpper y, -y) := by
    intro y
    apply ext_inner_left ℝ
    rintro ⟨⟨Z, s⟩⟩
    rw [LinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
    have hZ_inner : ⟪Z, symmFromUpper y⟫ = ∑ p : Idx, symmMatVal Z p.1.1 p.1.2 * y p := by
      rw [SymmMat.inner_eq_sum]
      change (∑ i : Fin n, ∑ j : Fin n,
          symmMatVal Z i j * symmMatVal (symmFromUpper y) i j) = _
      rw [← Finset.sum_product', Finset.univ_product_univ]
      have hpart : (Finset.univ : Finset (Fin n × Fin n)) =
          (upperPairs n ∪ (upperPairs n).image Prod.swap) ∪
            Finset.univ.filter (fun p ↦ p.1 = p.2) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_univ, Finset.mem_union, mem_upperPairs, Finset.mem_image, Prod.swap,
          Prod.mk.injEq, Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy i j with h | rfl | h
        · exact .inl (.inl h)
        · exact .inr rfl
        · exact .inl (.inr ⟨(j, i), h, rfl, rfl⟩)
      have hd1 : Disjoint (upperPairs n) ((upperPairs n).image Prod.swap) := by
        rw [Finset.disjoint_left]
        intro ⟨i, j⟩ h1 h2
        rw [Finset.mem_image] at h2; obtain ⟨⟨u, v⟩, huv, heq⟩ := h2; cases heq
        exact lt_asymm (mem_upperPairs.mp h1) (mem_upperPairs.mp huv)
      have hd2 : Disjoint (upperPairs n ∪ (upperPairs n).image Prod.swap)
          (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)) := by
        rw [Finset.disjoint_right]
        intro ⟨i, j⟩ hd hmem
        have hij : i = j := (Finset.mem_filter.mp hd).2; subst hij
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact lt_irrefl i (mem_upperPairs.mp h1)
        · rw [Finset.mem_image] at h2; obtain ⟨⟨u, v⟩, huv, heq⟩ := h2; cases heq
          exact lt_irrefl u (mem_upperPairs.mp huv)
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd2, Finset.sum_union hd1]
      have h0 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2),
          symmMatVal Z p.1 p.2 * symmMatVal (symmFromUpper y) p.1 p.2 = 0 :=
        Finset.sum_eq_zero fun ⟨i, j⟩ h ↦ by
          have hij : i = j := (Finset.mem_filter.mp h).2; subst hij; simp [symmFromUpper]
      have h1 : ∑ p ∈ upperPairs n, symmMatVal Z p.1 p.2 * symmMatVal (symmFromUpper y) p.1 p.2 =
          (1 / 2 : ℝ) * ∑ p : Idx, symmMatVal Z p.1.1 p.1.2 * y p := by
        rw [← Finset.sum_coe_sort (upperPairs n), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [symmFromUpper, symmMatVal_mk, Matrix.of_apply, difPos (mem_upperPairs.mp p.2)]
        ring
      have h2 : ∑ p ∈ (upperPairs n).image Prod.swap,
          symmMatVal Z p.1 p.2 * symmMatVal (symmFromUpper y) p.1 p.2 =
          (1 / 2 : ℝ) * ∑ p : Idx, symmMatVal Z p.1.1 p.1.2 * y p := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h),
          ← Finset.sum_coe_sort (upperPairs n), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hlt := mem_upperPairs.mp p.2
        have hZsym : symmMatVal Z p.1.2 p.1.1 = symmMatVal Z p.1.1 p.1.2 :=
          Matrix.IsSymm.ext_iff.mp Z.2 _ _
        simp only [Prod.swap, symmFromUpper, symmMatVal_mk, Matrix.of_apply,
          difNeg (lt_asymm hlt), difPos hlt, hZsym]
        ring
      rw [h0, add_zero, h1, h2]; ring
    rw [hZ_inner, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change y p * (symmMatVal Z p.1.1 p.1.2 - s p) = symmMatVal Z p.1.1 p.1.2 * y p + (-y p) * s p
    ring
  set M_tot : ℝ := ∑ p ∈ upperPairs n, W p.1 p.2
  have hM_nn : 0 ≤ M_tot := Finset.sum_nonneg fun p _ ↦ hW.nonneg p.1 p.2
  let Z_feas : SymmMat n := M_tot • J_sym
  have hZ_psd : Z_feas ∈ SymmMat.psdCone n := by
    have hJ_cp : (allOnesMatrix n).IsCompletelyPositiveMatrix := by
      have heq : allOnesMatrix n = Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℝ)) (fun _ ↦ 1) := by
        ext _ _; simp [Matrix.vecMulVec_apply]
      rw [heq]; exact Matrix.isCompletelyPositiveMatrix_vecMulVec_self fun _ ↦ zero_le_one
    exact (hJ_cp.smul hM_nn).posSemidef
  let x_feas : V := WithLp.toLp 2 (Z_feas,
    WithLp.toLp 2 fun p : Idx ↦ symmMatVal Z_feas p.1.1 p.1.2 - W p.1.1 p.1.2)
  have hx_feas : x_feas ∈ primalFeasible K A b := by
    refine ⟨⟨hZ_psd, fun p ↦ sub_nonneg.mpr ?_⟩, ?_⟩
    · have hle : W p.1.1 p.1.2 ≤ M_tot := Finset.single_le_sum (fun q _ ↦ hW.nonneg q.1 q.2) p.2
      change W p.1.1 p.1.2 ≤ M_tot * 1
      linarith
    · ext p
      change symmMatVal Z_feas p.1.1 p.1.2 - (symmMatVal Z_feas p.1.1 p.1.2 - W p.1.1 p.1.2) =
        W p.1.1 p.1.2
      ring
  let y₀ : E := WithLp.toLp 2 fun _ : Idx ↦ (1 / 4 : ℝ)
  have hy₀_int : c - A.adjoint y₀ ∈ interior (dualCone K) := by
    set S₀ : SymmMat n := (1 / 4 : ℝ) • J_sym - symmFromUpper y₀
    set δ : ℝ := 1 / (16 * (n : ℝ) + 1)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    let U : Set V :=
      (⋂ i : Fin n, ⋂ j : Fin n, {v : V | |symmMatVal v.fst i j - symmMatVal S₀ i j| < δ}) ∩
      (⋂ p : Idx, {v : V | 0 < v.snd p})
    have hU_open : IsOpen U :=
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
        isOpen_lt (((hcont_mat i j).sub continuous_const).abs) continuous_const).inter
        (isOpen_iInter_of_finite fun p ↦ isOpen_lt continuous_const (hcont_snd_p p))
    have hU_sub : U ⊆ dualCone K := by
      intro v hv
      rw [hdualK]
      obtain ⟨hv1, hv2⟩ := hv
      refine ⟨SymmMat.mem_psdCone_iff.mpr fun w ↦ ?_, fun p ↦ (Set.mem_iInter.mp hv2 p).le⟩
      change 0 ≤ w ⬝ᵥ (symmMatVal v.fst *ᵥ w)
      have hS₀_quad : (1 / 8 : ℝ) * ∑ i : Fin n, (w i) ^ 2 ≤ w ⬝ᵥ (symmMatVal S₀ *ᵥ w) := by
        have hS₀_eq : ∀ i j : Fin n,
            symmMatVal S₀ i j = (1 / 8 : ℝ) + if i = j then (1 / 8 : ℝ) else 0 := fun i j ↦ by
          change (1 / 4 : ℝ) * 1 -
              (if hij : i < j then (1 / 2 : ℝ) * (1 / 4 : ℝ)
               else if hji : j < i then (1 / 2 : ℝ) * (1 / 4 : ℝ) else 0) =
            (1 / 8 : ℝ) + if i = j then (1 / 8 : ℝ) else 0
          by_cases hij : i = j
          · subst hij; simp; norm_num
          · rw [ifNeg hij]
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · rw [difPos hlt]; norm_num
            · rw [difNeg (lt_asymm hgt), difPos hgt]; norm_num
        have hexpand : w ⬝ᵥ (symmMatVal S₀ *ᵥ w) =
            (1 / 8 : ℝ) * (∑ i : Fin n, w i) ^ 2 + (1 / 8 : ℝ) * ∑ i : Fin n, (w i) ^ 2 := by
          have h0 : w ⬝ᵥ (symmMatVal S₀ *ᵥ w) =
              (∑ i : Fin n, ∑ j : Fin n, w i * ((1 / 8 : ℝ) * w j)) +
              (∑ i : Fin n, ∑ j : Fin n, w i * (if i = j then (1 / 8 : ℝ) * w j else 0)) := by
            simp only [dotProduct, Matrix.mulVec, hS₀_eq, add_mul, ite_mul, zero_mul,
              Finset.sum_add_distrib, mul_add, Finset.mul_sum]
          have h1 : ∑ i : Fin n, ∑ j : Fin n, w i * ((1 / 8 : ℝ) * w j) =
              (1 / 8 : ℝ) * (∑ i : Fin n, w i) ^ 2 := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          have h2 : ∑ i : Fin n, ∑ j : Fin n, w i * (if i = j then (1 / 8 : ℝ) * w j else 0) =
              (1 / 8 : ℝ) * ∑ i : Fin n, (w i) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_eq_single i]
            · simp [sq]; ring
            · intro j _ hji; simp [hji.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [h0, h1, h2]
        rw [hexpand]
        linarith [sq_nonneg (∑ i : Fin n, w i)]
      have hdiff_quad : -(δ * (∑ i : Fin n, |w i|) ^ 2) ≤
          w ⬝ᵥ (symmMatVal v.fst *ᵥ w) - w ⬝ᵥ (symmMatVal S₀ *ᵥ w) := by
        have hsub_eq : w ⬝ᵥ (symmMatVal v.fst *ᵥ w) - w ⬝ᵥ (symmMatVal S₀ *ᵥ w) =
            ∑ i : Fin n, ∑ j : Fin n, w i * (symmMatVal v.fst i j - symmMatVal S₀ i j) * w j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsub_eq]
        have hterm : ∀ i j : Fin n,
            -(δ * |w i| * |w j|) ≤ w i * (symmMatVal v.fst i j - symmMatVal S₀ i j) * w j :=
          fun i j ↦ by
            have habs : |w i * (symmMatVal v.fst i j - symmMatVal S₀ i j) * w j| ≤
                δ * |w i| * |w j| := by
              rw [abs_mul, abs_mul]
              have h1 : |symmMatVal v.fst i j - symmMatVal S₀ i j| ≤ δ :=
                (Set.mem_iInter₂.mp hv1 i j).le
              calc |w i| * |symmMatVal v.fst i j - symmMatVal S₀ i j| * |w j|
                  ≤ |w i| * δ * |w j| :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
                      (abs_nonneg _)
                _ = δ * |w i| * |w j| := by ring
            exact (abs_le.mp habs).1
        have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
          Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm i j
        have hlhs_eq : ∑ i : Fin n, ∑ j : Fin n, -(δ * |w i| * |w j|) =
            -(δ * (∑ i : Fin n, |w i|) ^ 2) := by
          rw [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      have hcs : (∑ i : Fin n, |w i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (w i) ^ 2 := by
        have h0 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (|w i| - |w j|) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hexp : ∑ i : Fin n, ∑ j : Fin n, (|w i| - |w j|) ^ 2 =
            2 * (n : ℝ) * (∑ i : Fin n, (w i) ^ 2) - 2 * (∑ i : Fin n, |w i|) ^ 2 := by
          have hsub_sq : ∀ i j : Fin n,
              (|w i| - |w j|) ^ 2 = (w i) ^ 2 + (w j) ^ 2 - 2 * (|w i| * |w j|) :=
            fun i j ↦ by rw [sub_sq, sq_abs, sq_abs]; ring
          simp_rw [hsub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          have hs1 : ∑ i : Fin n, ∑ _ : Fin n, (w i) ^ 2 = (n : ℝ) * ∑ i : Fin n, (w i) ^ 2 := by
            simp [Finset.mul_sum]
          have hs2 : ∑ _ : Fin n, ∑ j : Fin n, (w j) ^ 2 = (n : ℝ) * ∑ j : Fin n, (w j) ^ 2 := by
            simp
          have hs3 : ∑ i : Fin n, ∑ j : Fin n, 2 * (|w i| * |w j|) =
              2 * (∑ i : Fin n, |w i|) ^ 2 := by
            rw [sq, Finset.sum_mul]
            simp only [← Finset.mul_sum]
          rw [hs1, hs2, hs3]; ring
        linarith
      have hδn : δ * (n : ℝ) ≤ 1 / 16 := by
        dsimp [δ]
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hbd1 : δ * (∑ i : Fin n, |w i|) ^ 2 ≤ (1 / 16 : ℝ) * ∑ i : Fin n, (w i) ^ 2 := by
        calc δ * (∑ i : Fin n, |w i|) ^ 2
            ≤ δ * ((n : ℝ) * ∑ i : Fin n, (w i) ^ 2) := mul_le_mul_of_nonneg_left hcs hδ_pos.le
          _ = (δ * (n : ℝ)) * ∑ i : Fin n, (w i) ^ 2 := by ring
          _ ≤ (1 / 16 : ℝ) * ∑ i : Fin n, (w i) ^ 2 :=
              mul_le_mul_of_nonneg_right hδn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsum_sq_nn : 0 ≤ ∑ i : Fin n, (w i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    refine interior_maximal hU_sub hU_open ?_
    rw [hadj_eq]
    refine ⟨Set.mem_iInter₂.mpr fun i j ↦ ?_, Set.mem_iInter.mpr fun p ↦ ?_⟩
    · change |symmMatVal ((1 / 4 : ℝ) • J_sym - symmFromUpper y₀) i j - symmMatVal S₀ i j| < δ
      rw [sub_self, abs_zero]
      exact hδ_pos
    · change 0 < (0 : ℝ) - (-(1 / 4 : ℝ))
      norm_num
  obtain ⟨⟨x_opt, hx_opt_feas, hx_opt_val⟩, hprim_eq_dual⟩ :=
    strong_duality_of_dual_slater hK ⟨x_feas, hx_feas⟩ hy₀_int
  have hobj_x : ∀ x : V, ⟪c, x⟫ = (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, symmMatVal x.fst i j := by
    intro x
    rw [WithLp.prod_inner_apply]
    change ⟪(1 / 4 : ℝ) • J_sym, x.fst⟫ + ⟪(0 : E), x.snd⟫ = _
    rw [inner_zero_left, add_zero, inner_smul_left, SymmMat.inner_eq_sum]
    change (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, 1 * symmMatVal x.fst i j = _
    simp
  have hsdp_dnn : ∀ Z ∈ sdpCoverFeasible W, Z.IsDoublyNonnegative := by
    intro Z ⟨hZpsd, hZge⟩
    have hZsym : Z.IsSymm := hZpsd.isHermitian
    refine ⟨hZsym, hZpsd, fun i j ↦ ?_⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hW.nonneg i j).trans (hZge i j hlt)
    · have hv : 0 ≤ (Pi.single i (1 : ℝ)) ⬝ᵥ (Z *ᵥ Pi.single i 1) := by
        simpa using hZpsd.dotProduct_mulVec_nonneg (Pi.single i 1)
      have heq : (Pi.single i (1 : ℝ)) ⬝ᵥ (Z *ᵥ Pi.single i 1) = Z i i := by
        rw [dotProduct, Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, one_mul, Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [Pi.single_eq_of_ne hki]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      rwa [heq] at hv
    · rw [Matrix.IsSymm.ext_iff.mp hZsym j i]
      exact (hW.nonneg j i).trans (hZge j i hgt)
  have hx_opt_cover : symmMatVal x_opt.fst ∈ sdpCoverFeasible W := by
    refine ⟨hx_opt_feas.1.1, fun i j hij ↦ ?_⟩
    have hp : (i, j) ∈ upperPairs n := mem_upperPairs.mpr hij
    have hAp := congrFun (congrArg WithLp.ofLp hx_opt_feas.2) ⟨(i, j), hp⟩
    have hslack := hx_opt_feas.1.2 ⟨(i, j), hp⟩
    change symmMatVal x_opt.fst i j - x_opt.snd ⟨(i, j), hp⟩ = W i j at hAp
    linarith
  have hprim_le_cover : ∀ Z ∈ sdpCoverFeasible W,
      primalVal K A b c ≤ (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, Z i j := by
    intro Z hZ
    have hdnn := hsdp_dnn Z hZ
    let xz : V := WithLp.toLp 2 (⟨Z, hdnn.isSymm⟩,
      WithLp.toLp 2 fun p : Idx ↦ Z p.1.1 p.1.2 - W p.1.1 p.1.2)
    have hxz_feas : xz ∈ primalFeasible K A b :=
      ⟨⟨hZ.1, fun p ↦ sub_nonneg.mpr (hZ.2 p.1.1 p.1.2 (mem_upperPairs.mp p.2))⟩,
       by ext p; change Z p.1.1 p.1.2 - (Z p.1.1 p.1.2 - W p.1.1 p.1.2) = W p.1.1 p.1.2; ring⟩
    have hy₀_feas : y₀ ∈ dualFeasible K A c :=
      show c - A.adjoint y₀ ∈ dualCone K from interior_subset hy₀_int
    have hbdd_prim : BddBelow ((fun x : V ↦ ⟪c, x⟫) '' primalFeasible K A b) :=
      ⟨⟪b, y₀⟫, by rintro _ ⟨x, hx, rfl⟩; exact weak_duality hx hy₀_feas⟩
    exact (csInf_le hbdd_prim ⟨xz, hxz_feas, rfl⟩).trans_eq (hobj_x xz)
  have huSdp_eq_prim : uSdp W = primalVal K A b c := by
    dsimp [uSdp]
    have hbdd_S : BddBelow ((fun Z : Matrix (Fin n) (Fin n) ℝ ↦
        ∑ i : Fin n, ∑ j : Fin n, Z i j) '' sdpCoverFeasible W) :=
      ⟨0, by
        rintro _ ⟨Z, hZ, rfl⟩
        exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hsdp_dnn Z hZ).nonneg i j⟩
    have h1 := csInf_le hbdd_S ⟨symmMatVal x_opt.fst, hx_opt_cover, rfl⟩
    have h2 : 4 * primalVal K A b c ≤
        sInf ((fun Z : Matrix (Fin n) (Fin n) ℝ ↦
          ∑ i : Fin n, ∑ j : Fin n, Z i j) '' sdpCoverFeasible W) := by
      refine le_csInf ⟨_, ⟨symmMatVal x_opt.fst, hx_opt_cover, rfl⟩⟩ ?_
      rintro _ ⟨Z, hZ, rfl⟩
      linarith [hprim_le_cover Z hZ]
    rw [hobj_x] at hx_opt_val
    linarith
  have hprimal_least : IsLeast
      ((fun Z : Matrix (Fin n) (Fin n) ℝ ↦ (1 / 4 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, Z i j) ''
        sdpCoverFeasible W) (uSdp W) := by
    refine ⟨⟨symmMatVal x_opt.fst, hx_opt_cover, by rw [huSdp_eq_prim, ← hx_opt_val, hobj_x]⟩, ?_⟩
    rintro _ ⟨Z, hZ, rfl⟩
    rw [huSdp_eq_prim]; exact hprim_le_cover Z hZ
  have hdual_iff : ∀ y : E, y ∈ dualFeasible K A c ↔
      ((2 : ℝ) • symmMatVal (symmFromUpper y)) ∈ sdpDualSet n := by
    intro y
    change c - A.adjoint y ∈ dualCone K ↔ _
    rw [hdualK, hadj_eq]
    have h1 : (c - WithLp.toLp 2 (symmFromUpper y, -y)).fst =
        (1 / 4 : ℝ) • ⟨allOnesMatrix n - (2 : ℝ) • ((2 : ℝ) • symmMatVal (symmFromUpper y)),
          (allOnesMatrix_isSymm n).sub ((symmFromUpper y).2.smul 2 |>.smul 2)⟩ := by
      ext i j
      change (1 / 4 : ℝ) * 1 - symmMatVal (symmFromUpper y) i j =
        (1 / 4 : ℝ) * (1 - 2 * (2 * symmMatVal (symmFromUpper y) i j))
      ring
    have h2 : ∀ p : Idx, (c - WithLp.toLp 2 (symmFromUpper y, -y)).snd p = y p := fun p ↦ by
      change (0 : ℝ) - (-y p) = y p; ring
    simp_rw [h1, h2]
    constructor
    · rintro ⟨hpsd, _⟩
      refine ⟨(symmFromUpper y).2.smul 2, fun i ↦ by simp [symmFromUpper], ?_⟩
      have h4 := hpsd.smul (show (0 : ℝ) ≤ 4 by norm_num)
      change ((4 : ℝ) • ((1 / 4 : ℝ) •
          (allOnesMatrix n - (2 : ℝ) • ((2 : ℝ) • symmMatVal (symmFromUpper y))))).PosSemidef at h4
      rwa [smul_smul, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, one_smul] at h4
    · intro hPsdp
      refine ⟨hPsdp.2.2.smul (show (0 : ℝ) ≤ 1 / 4 by norm_num), fun p ↦ ?_⟩
      have hnn := (sdpDualSet_entry_bounds hPsdp p.1.1 p.1.2).1
      have hlt := mem_upperPairs.mp p.2
      simp only [Matrix.smul_apply, smul_eq_mul, symmFromUpper, symmMatVal_mk, Matrix.of_apply,
        difPos hlt] at hnn
      linarith
  have hcont_dual : ContinuousOn
      (fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2)
      (sdpDualSet n) :=
    (continuous_finset_sum _ fun p _ ↦
      continuous_const.mul ((continuous_apply p.2).comp (continuous_apply p.1))).continuousOn
  obtain ⟨P_opt, hP_opt, hmax_P⟩ :=
    (isCompact_sdpDualSet n).exists_isMaxOn ⟨0, zero_mem_sdpDualSet n⟩ hcont_dual
  have hset_eq :
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        sdpDualSet n) =
      ((fun y : E ↦ ⟪b, y⟫) '' dualFeasible K A c) := by
    ext val
    constructor
    · rintro ⟨P, hP, rfl⟩
      let yP : E := WithLp.toLp 2 fun p : Idx ↦ P p.1.1 p.1.2
      have h2sym : (2 : ℝ) • symmMatVal (symmFromUpper yP) = P := by
        ext i j
        simp only [Matrix.smul_apply, smul_eq_mul, symmFromUpper, symmMatVal_mk, Matrix.of_apply]
        split_ifs with hlt hgt
        · change 2 * ((1 / 2 : ℝ) * P i j) = P i j; ring
        · have hsym : P j i = P i j := Matrix.IsSymm.ext_iff.mp hP.1 i j
          change 2 * ((1 / 2 : ℝ) * P j i) = P i j
          rw [hsym]; ring
        · have hij : i = j := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          subst hij; simp [hP.2.1 i]
      refine ⟨yP, (hdual_iff yP).mpr (h2sym ▸ hP), ?_⟩
      dsimp only
      rw [PiLp.inner_apply, ← Finset.sum_coe_sort (upperPairs n)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change P p.1.1 p.1.2 * W p.1.1 p.1.2 = W p.1.1 p.1.2 * P p.1.1 p.1.2
      ring
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(2 : ℝ) • symmMatVal (symmFromUpper y), (hdual_iff y).mp hy, ?_⟩
      dsimp only
      rw [PiLp.inner_apply, ← Finset.sum_coe_sort (upperPairs n)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hlt := mem_upperPairs.mp p.2
      simp only [Matrix.smul_apply, smul_eq_mul, symmFromUpper, symmMatVal_mk, Matrix.of_apply,
        difPos hlt]
      change W p.1.1 p.1.2 * (2 * (1 / 2 * y p)) = y p * W p.1.1 p.1.2
      ring
  have huSdp_eq_sup : uSdp W = sSup
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        sdpDualSet n) := by
    rw [hset_eq, ← dualVal, ← hprim_eq_dual, huSdp_eq_prim]
  have hbdd_P : BddAbove
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        sdpDualSet n) :=
    ⟨∑ p ∈ upperPairs n, W p.1 p.2 * P_opt p.1 p.2, by rintro _ ⟨P, hP, rfl⟩; exact hmax_P hP⟩
  have hP_opt_val : ∑ p ∈ upperPairs n, W p.1 p.2 * P_opt p.1 p.2 = uSdp W := by
    rw [huSdp_eq_sup]
    refine le_antisymm (le_csSup hbdd_P ⟨P_opt, hP_opt, rfl⟩)
      (csSup_le ⟨_, ⟨0, zero_mem_sdpDualSet n, rfl⟩⟩ ?_)
    rintro _ ⟨P, hP, rfl⟩
    exact hmax_P hP
  have hdual_greatest : IsGreatest
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        sdpDualSet n) (uSdp W) :=
    ⟨⟨P_opt, hP_opt, hP_opt_val⟩, by rintro _ ⟨P, hP, rfl⟩; rw [← hP_opt_val]; exact hmax_P hP⟩
  -- Equivalence with Goemans-Williamson gwCorrelationSet via X = J - 2 • P ↔ P = (1/2) • (J - X)!
  have hgw_set_eq :
      ((fun X : Matrix (Fin n) (Fin n) ℝ ↦
        (1 / 2 : ℝ) * ∑ p ∈ upperPairs n, W p.1 p.2 * (1 - X p.1 p.2)) '' gwCorrelationSet n) =
      ((fun P : Matrix (Fin n) (Fin n) ℝ ↦ ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2) ''
        sdpDualSet n) := by
    ext val
    constructor
    · rintro ⟨X, ⟨hXpsd, hXdiag⟩, rfl⟩
      let P : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (allOnesMatrix n - X)
      have hXsym : X.IsSymm := hXpsd.isHermitian
      have hJsub : allOnesMatrix n - (2 : ℝ) • P = X := by
        ext i j; simp [P]
      have hP_mem : P ∈ sdpDualSet n :=
        ⟨((allOnesMatrix_isSymm n).sub hXsym).smul (1 / 2),
         fun i ↦ by simp [P, hXdiag i],
         hJsub ▸ hXpsd⟩
      refine ⟨P, hP_mem, ?_⟩
      dsimp only
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [P]; ring
    · rintro ⟨P, ⟨hPsym, hPdiag, hPpsd⟩, rfl⟩
      let X : Matrix (Fin n) (Fin n) ℝ := allOnesMatrix n - (2 : ℝ) • P
      have hX_mem : X ∈ gwCorrelationSet n :=
        ⟨hPpsd, fun i ↦ by simp [X, hPdiag i]⟩
      refine ⟨X, hX_mem, ?_⟩
      dsimp only
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [X]; ring
  have hgw_greatest : IsGreatest
      ((fun X : Matrix (Fin n) (Fin n) ℝ ↦
        (1 / 2 : ℝ) * ∑ p ∈ upperPairs n, W p.1 p.2 * (1 - X p.1 p.2)) '' gwCorrelationSet n)
      (uSdp W) := by
    rw [hgw_set_eq]; exact hdual_greatest
  -- Prove maxCut W ≤ uSdp W (via cut sign vector s_i = ±1) and uSdp W ≤ uCp W!
  have hcut_le_sdp : maxCut W ≤ uSdp W := by
    rw [maxCut_eq_sup']
    refine Finset.sup'_le properCuts_nonempty _ fun S _ ↦ ?_
    classical
    let s : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else -1
    let X : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec s s
    have hX_gw : X ∈ gwCorrelationSet n := by
      refine ⟨?_, fun i ↦ by dsimp [X, Matrix.vecMulVec_apply, s]; split_ifs <;> norm_num⟩
      have hsym : X.IsSymm := by ext i j; simp [X, Matrix.vecMulVec_apply, mul_comm]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun v ↦ ?_
      simp only [star_trivial]
      have hq : v ⬝ᵥ (X *ᵥ v) = (v ⬝ᵥ s) ^ 2 := by
        simp only [X, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum,
          Finset.sum_mul, sq]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hq]; exact sq_nonneg _
    have hval_X : (1 / 2 : ℝ) * ∑ p ∈ upperPairs n, W p.1 p.2 * (1 - X p.1 p.2) =
      cutWeight W S := by
      rw [cutWeight_eq_sum]
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (upperPairs n)
        (fun p ↦ (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))]
      have hrest : ∑ p ∈ (upperPairs n).filter
          (fun p ↦ ¬ ((p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))),
          (1 / 2 : ℝ) * (W p.1 p.2 * (1 - X p.1 p.2)) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          have hnot := (Finset.mem_filter.mp hp).2
          dsimp [X, Matrix.vecMulVec_apply, s]
          by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ S
          · simp [h1, h2]
          · exact absurd (.inl ⟨h1, h2⟩) hnot
          · exact absurd (.inr ⟨h1, h2⟩) hnot
          · simp [h1, h2]
      rw [hrest, add_zero]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (dsimp [X, Matrix.vecMulVec_apply, s]; simp [h1, h2]; ring)
    rw [← hval_X]
    exact hgw_greatest.2 ⟨X, hX_gw, rfl⟩
  have hsdp_le_cp : uSdp W ≤ uCp W := by
    obtain ⟨_, hcp_great, _⟩ := prop_cp_duality hW
    exact hcp_great.2 ⟨P_opt, sdpDualSet_subset_cpDualSet n hP_opt, hP_opt_val⟩
  refine ⟨hprimal_least, hgw_greatest, hdual_greatest, ⟨hcut_le_sdp, hsdp_le_cp⟩, fun hn4 ↦ ?_⟩
  refine le_antisymm hsdp_le_cp ?_
  obtain ⟨⟨Z_opt, hZ_opt, hval_Z⟩, _⟩ := hprimal_least
  obtain ⟨hcp_least, _, _⟩ := prop_cp_duality hW
  have hZ_dnn : Z_opt.IsDoublyNonnegative := hsdp_dnn Z_opt hZ_opt
  have hZ_cp : Z_opt.IsCompletelyPositiveMatrix :=
    (Matrix.isCompletelyPositiveMatrix_iff_isDoublyNonnegative_of_card_le_four
      (by simpa using hn4) Z_opt).mpr hZ_dnn
  rw [← hval_Z]
  exact hcp_least.2 ⟨Z_opt, ⟨hZ_cp, hZ_opt.2⟩, rfl⟩

end Papers.arxiv_2610_34273
