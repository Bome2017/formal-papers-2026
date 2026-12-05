module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Nguyen Hoang Pham,
   Boris Mordukhovich, Son Hoang Truong, Ngoc Anh Tran, and Quyen Phuong Le, "Hidden Convexity in
   Multi-Retailer Cold-Chain Allocation: A Cholesky-Spectral Second-Order Cone Programming
   Approach", arXiv:2610.36350 (v2), https://arxiv.org/abs/2610.36350.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2610_36350.PrimalDualStability
public import PaperLib.Optimization.VariationalAnalysis.Coderivative

import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Order.IntermediateValue

/-!
# Subregularity vs. Local Single-Valuedness Counterexample

This module formalizes the counterexample showing that strong metric subregularity of the
cold-chain KKT generalized equation at a reference equilibrium does not imply local
single-valuedness at nearby perturbed parameters (`\label{thm:stability}` in `arXiv:2610.36350v2`,
`research_v2.tex`), using standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.36350».exists_coldChain_subregular_not_locally_single_valued`:
  explicit regular polyhedral `MultiAgentModel 1 1` whose KKT generalized equation
  `0 ∈ coldChainKKTMap base dDiag w p₀ + N_{K_pd}(w)` is strongly metrically subregular at
  `(w₀, 0)`, yet arbitrarily small positive-definite cost-matrix perturbations admit two distinct
  KKT solutions arbitrarily near `w₀`.

## Source correspondence

- `\label{thm:stability}`, `\label{app:proofs}`:
  `exists_coldChain_subregular_not_locally_single_valued`.
-/

public section

open Filter Set Topology
open scoped Matrix BigOperators NNReal

namespace Papers.arxiv_2610_36350

noncomputable section

section StabilityCounterexample

private lemma primalDualSpace11_norm_sq (w : PrimalDualSpace 1 1) :
    ‖w‖ ^ 2 = ((WithLp.ofLp w).1.ofLp 0).ofLp 0 ^ 2 + (WithLp.ofLp w).2 ^ 2 := by
  have h1 : ‖WithLp.fst w‖ ^ 2 = ((WithLp.ofLp w).1.ofLp 0).ofLp 0 ^ 2 := by
    have hb := EuclideanSpace.norm_sq_eq ((WithLp.fst w).ofLp 0)
    rw [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hb
    have hc : ‖WithLp.fst w‖ ^ 2 = ∑ i : Fin 1, ‖(WithLp.fst w).ofLp i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
    rw [Fin.sum_univ_one] at hc; exact hc.trans hb
  have h2 : ‖WithLp.snd w‖ ^ 2 = (WithLp.ofLp w).2 ^ 2 := by
    change ‖(WithLp.ofLp w).2‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs]
  rw [WithLp.prod_norm_sq_eq_of_L2, h1, h2]

private lemma primalDualSpace11_coord_le_norm (w : PrimalDualSpace 1 1) :
    |((WithLp.ofLp w).1.ofLp 0).ofLp 0| ≤ ‖w‖ ∧ |(WithLp.ofLp w).2| ≤ ‖w‖ := by
  have hsq := primalDualSpace11_norm_sq w
  have h1 : |((WithLp.ofLp w).1.ofLp 0).ofLp 0| ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hsq, sq_abs]; linarith [sq_nonneg (WithLp.ofLp w).2]
  have h2 : |(WithLp.ofLp w).2| ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [hsq, sq_abs]; linarith [sq_nonneg (((WithLp.ofLp w).1.ofLp 0).ofLp 0)]
  exact ⟨by nlinarith [abs_nonneg (((WithLp.ofLp w).1.ofLp 0).ofLp 0), norm_nonneg w],
    by nlinarith [abs_nonneg (WithLp.ofLp w).2, norm_nonneg w]⟩

private def subregWitnessFeas : Set (EuclideanSpace ℝ (Fin 1)) :=
  polyhedralFeasibleSet (Matrix.of ![![-1], ![1]]) ![-1, 2]
    (0 : Matrix (Fin 0) (Fin 1) ℝ) Fin.elim0

private lemma subregWitnessFeas_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ subregWitnessFeas ↔ 1 ≤ x.ofLp 0 ∧ x.ofLp 0 ≤ 2 := by
  rw [subregWitnessFeas, mem_polyhedralFeasibleSet_iff]
  refine ⟨fun ⟨_, hineq, _⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ ?_, fun r ↦ ?_, fun s ↦ Fin.elim0 s⟩⟩
  · have h0 := hineq 0; have h1 := hineq 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · fin_cases j; change (0 : ℝ) ≤ x.ofLp 0; linarith
  · fin_cases r
    · change (-1 : ℝ) * x.ofLp 0 + 0 ≤ -1; linarith
    · change (1 : ℝ) * x.ofLp 0 + 0 ≤ 2; linarith

private def subregWitnessBase : MultiAgentModel 1 1 :=
  { agents := fun _ ↦
      { sigma := oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2],
        costMat := Matrix.diagonal ![1], numLin := WithLp.toLp 2 ![2], numConst := 1,
        denLin := 0, denConst := 1, feasible := subregWitnessFeas },
    riskBudget := 10 }

private def subregWitnessDDiag : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![1 / 2]
private def subregWitnessParam (h : ℝ) : StabilityParam 1 1 :=
  (10, fun _ ↦ ![Real.sqrt (1 / 2)], fun _ _ _ ↦ h)

private lemma subregWitness_costDenominator_pos (h : ℝ) (hh : 0 ≤ h)
    (x : EuclideanSpace ℝ (Fin 1)) :
    0 < (pertAgent subregWitnessBase subregWitnessDDiag
      (subregWitnessParam h) 0).costDenominator x := by
  rw [AgentParams.costDenominator_apply, quadForm_eq_sum]
  simp only [pertAgent_costMat, pertAgent_denLin, pertAgent_denConst, subregWitnessBase,
    subregWitnessParam, Fin.sum_univ_one, Matrix.of_apply, inner_zero_left, add_zero]
  nlinarith [sq_nonneg (x.ofLp 0), mul_nonneg hh (sq_nonneg (x.ofLp 0))]

private lemma subregWitness_G_eval (w : PrimalDualSpace 1 1) (h : ℝ) :
    let x := ((WithLp.ofLp w).1.ofLp 0).ofLp 0; let μ := (WithLp.ofLp w).2
    (((WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag w
        (subregWitnessParam h))).1.ofLp 0).ofLp 0 =
      (-2 * h * x ^ 2 + 2 * (1 - h) * x + 2) / (h * x ^ 2 + 1) ^ 2 + 2 * μ * x) ∧
    ((WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag w
        (subregWitnessParam h))).2 = 10 - x ^ 2) := by
  intro x μ
  have hsig_val : oneFactorRiskMatrix ![Real.sqrt (1 / 2)] ![1 / 2] 0 0 = 1 := by
    rw [oneFactorRiskMatrix_apply, Matrix.diagonal_apply_eq]
    simp only [Matrix.cons_val_zero, Fin.isValue]
    linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  obtain ⟨hG1, hG2⟩ :=
    coldChainKKTMap_apply subregWitnessBase subregWitnessDDiag w (subregWitnessParam h)
  refine ⟨?_, by rw [hG2, Fin.sum_univ_one, quadForm_eq_sum]; simp only [pertAgent_sigma,
    subregWitnessDDiag, subregWitnessParam, Fin.sum_univ_one, hsig_val]; ring⟩
  set a0 := pertAgent subregWitnessBase subregWitnessDDiag (subregWitnessParam h) 0
  have hN : a0.riskNumerator ((WithLp.ofLp w).1.ofLp 0) = x ^ 2 + 2 * x + 1 := by
    rw [AgentParams.riskNumerator_apply, quadForm_eq_sum]
    simp only [a0, pertAgent_sigma, pertAgent_numLin, pertAgent_numConst, subregWitnessBase,
      subregWitnessDDiag, subregWitnessParam, Fin.sum_univ_one, hsig_val, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Fin.isValue]; ring
  have hD : a0.costDenominator ((WithLp.ofLp w).1.ofLp 0) = h * x ^ 2 + 1 := by
    rw [AgentParams.costDenominator_apply, quadForm_eq_sum]
    simp only [a0, pertAgent_costMat, pertAgent_denLin, pertAgent_denConst, subregWitnessBase,
      subregWitnessParam, Fin.sum_univ_one, Matrix.of_apply, inner_zero_left, add_zero]; ring
  have hNG : (a0.numGrad ((WithLp.ofLp w).1.ofLp 0)).ofLp 0 = 2 * x + 2 := by
    rw [AgentParams.numGrad_apply, PiLp.add_apply, symmMulVec_apply]
    simp only [a0, pertAgent_sigma, pertAgent_numLin, subregWitnessBase, subregWitnessDDiag,
      subregWitnessParam, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, Matrix.add_apply, Matrix.transpose_apply, hsig_val,
      Matrix.cons_val_zero, Fin.isValue]; ring
  have hDG : (a0.denGrad ((WithLp.ofLp w).1.ofLp 0)).ofLp 0 = 2 * h * x := by
    rw [AgentParams.denGrad_apply, PiLp.add_apply, symmMulVec_apply]
    simp only [a0, pertAgent_costMat, pertAgent_denLin, subregWitnessBase, subregWitnessParam,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.zero_apply, add_zero]; ring
  have hsym : (symmMulVec a0.sigma ((WithLp.ofLp w).1.ofLp 0)).ofLp 0 = 2 * x := by
    rw [symmMulVec_apply]
    simp only [a0, pertAgent_sigma, subregWitnessDDiag, subregWitnessParam, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.add_apply,
      Matrix.transpose_apply, hsig_val]; ring
  rw [hG1]
  change (a0.efficiencyGrad ((WithLp.ofLp w).1.ofLp 0) +
    μ • symmMulVec a0.sigma ((WithLp.ofLp w).1.ofLp 0)).ofLp 0 = _
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, AgentParams.efficiencyGrad_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, hN, hD, hNG, hDG, hsym, inv_mul_eq_div]; ring

private def subregWitnessW0 : PrimalDualSpace 1 1 :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 ![1]), (0 : ℝ))

private lemma subreg_scalar_bound {x : ℝ} (hx1 : 1 < x) (hx2 : x < 3 / 2) :
    (1 / 4 : ℝ) * (x - 1) ≤ |(-2 * x ^ 2 + 2) / (x ^ 2 + 1) ^ 2| := by
  have hden_pos : 0 < (x ^ 2 + 1) ^ 2 := by positivity
  have hden_le : (x ^ 2 + 1) ^ 2 ≤ 16 := by nlinarith [show x ^ 2 + 1 ≤ 13 / 4 by nlinarith]
  rw [abs_div, abs_of_pos hden_pos, le_div_iff₀ hden_pos, abs_of_nonpos (by nlinarith)]; nlinarith

/-- **KKT counterexample showing strong metric subregularity does not imply local
single-valuedness (`\label{thm:stability}`)**: constructs an explicit regular polyhedral
`MultiAgentModel 1 1` (with `Σ₀ = b₀ b₀ᵀ + diag(1/2) = 1`, `rank(b₀ b₀ᵀ) = 1`, `H₀ = I₁`,
`feasible = [1, 2]`, `R₀ = 10`, `0 < dDiag`) linked at `p₀ = (10, b₀, I₁)` and reference
solution `w₀ = (1, 0)` whose KKT generalized equation
`Φ w = (coldChainKKTMap base dDiag w p₀ + ·) '' N_{coldChainPrimalDualSet base}(w)` satisfies
`0 ∈ Φ w₀` and strong metric subregularity at `(w₀, 0)`, yet for every `r_w > 0` and `δ > 0`
there exists a regular positive-definite cost-matrix perturbation `p ∈ Metric.ball p₀ δ` with
strictly positive denominators admitting two distinct KKT solutions `w₁ ≠ w₂` in `Metric.ball w₀
r_w`
that are both variational equilibria of the perturbed model. -/
theorem exists_coldChain_subregular_not_locally_single_valued :
    ∃ (base : MultiAgentModel 1 1) (dDiag : Fin 1 → Fin 1 → ℝ)
      (w₀ : PrimalDualSpace 1 1) (p₀ : StabilityParam 1 1),
      (∀ i j, 0 < dDiag i j) ∧
      pertAgent base dDiag p₀ = base.agents ∧
      p₀.1 = base.riskBudget ∧
      0 < base.riskBudget ∧
      (∀ i, (base.agents i).IsRegular ∧
        (base.agents i).sigma.PosDef ∧
        (base.agents i).feasible.Nonempty ∧
        IsCompact (base.agents i).feasible ∧
        Convex ℝ (base.agents i).feasible ∧
        (∀ x ∈ (base.agents i).feasible, ∀ j, 0 ≤ x.ofLp j) ∧
        ∀ x ∈ (base.agents i).feasible, 0 < (pertAgent base dDiag p₀ i).costDenominator x) ∧
      (let Φ : PrimalDualSpace 1 1 → Set (PrimalDualSpace 1 1) := fun w ↦
        (coldChainKKTMap base dDiag w p₀ + ·) ''
          {v : PrimalDualSpace 1 1 | w ∈ coldChainPrimalDualSet base ∧
            ∀ y ∈ coldChainPrimalDualSet base, inner ℝ v (y - w) ≤ 0}
       (0 : PrimalDualSpace 1 1) ∈ Φ w₀ ∧
       VariationalAnalysis.IsStronglyMetricallySubregularAt Φ w₀ 0) ∧
      ∀ r_w > 0, ∀ δ > 0, ∃ p ∈ Metric.ball p₀ δ,
        0 < p.1 ∧
        (Matrix.of (p.2.2 0)).PosDef ∧
        (∀ i, (pertAgent base dDiag p i).IsRegular ∧
          ∀ x ∈ (base.agents i).feasible, 0 < (pertAgent base dDiag p i).costDenominator x) ∧
        ∃ w₁ ∈ Metric.ball w₀ r_w, ∃ w₂ ∈ Metric.ball w₀ r_w, w₁ ≠ w₂ ∧
          GameTheory.IsVariationalInequalitySol (coldChainPrimalDualSet base)
            (fun w ↦ coldChainKKTMap base dDiag w p) w₁ ∧
          GameTheory.IsVariationalInequalitySol (coldChainPrimalDualSet base)
            (fun w ↦ coldChainKKTMap base dDiag w p) w₂ ∧
          MultiAgentModel.IsVariationalEquilibrium
            { agents := pertAgent base dDiag p, riskBudget := p.1 } (WithLp.ofLp w₁).1 ∧
          MultiAgentModel.IsVariationalEquilibrium
            { agents := pertAgent base dDiag p, riskBudget := p.1 } (WithLp.ofLp w₂).1 := by
  have hd_pos : ∀ i j : Fin 1, 0 < subregWitnessDDiag i j := fun i j ↦ by
    fin_cases i; fin_cases j; norm_num [subregWitnessDDiag]
  have hpert0 : pertAgent subregWitnessBase subregWitnessDDiag (subregWitnessParam 1) =
      subregWitnessBase.agents := by
    funext i; fin_cases i; apply AgentParams.ext
    · rw [pertAgent_sigma]; rfl
    · rw [pertAgent_costMat]; ext a b; fin_cases a; fin_cases b; rfl
    · rw [pertAgent_numLin]
    · rw [pertAgent_numConst]
    · rw [pertAgent_denLin]
    · rw [pertAgent_denConst]
    · rw [pertAgent_feasible]
  have hSig_pd : (subregWitnessBase.agents 0).sigma.PosDef :=
    oneFactorRiskMatrix_posDef _ fun j ↦ by fin_cases j; norm_num
  have hreg : (subregWitnessBase.agents 0).IsRegular := by
    refine ⟨?_, ![Real.sqrt (1 / 2)], ![1 / 2], fun j ↦ by fin_cases j; norm_num, rfl⟩
    change (Matrix.diagonal ![1]).PosDef
    rw [Matrix.posDef_diagonal_iff]; intro j; fin_cases j; norm_num
  have hfeas_ne : subregWitnessFeas.Nonempty :=
    ⟨WithLp.toLp 2 ![1], (subregWitnessFeas_iff _).mpr ⟨le_rfl, by norm_num⟩⟩
  have hfeas_comp : IsCompact subregWitnessFeas :=
    (isCompact_polyhedralBox ![2]).of_isClosed_subset
      (isClosed_polyhedralFeasibleSet _ _ _ _) fun x hx ↦
        mem_polyhedralBox_iff.mpr ⟨fun j ↦ by
            have hj : j = 0 := Subsingleton.elim j 0
            subst hj; linarith [(subregWitnessFeas_iff x).mp hx |>.1],
          fun j ↦ by
            have hj : j = 0 := Subsingleton.elim j 0
            subst hj; exact (subregWitnessFeas_iff x).mp hx |>.2⟩
  have hfeas_conv : Convex ℝ subregWitnessFeas := convex_polyhedralFeasibleSet _ _ _ _
  have hfeas_nn : ∀ x ∈ subregWitnessFeas, ∀ j : Fin 1, 0 ≤ x.ofLp j := fun x hx j ↦ by
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj; linarith [(subregWitnessFeas_iff x).mp hx |>.1]
  have hK_conv := convex_coldChainPrimalDualSet subregWitnessBase fun _ ↦ hfeas_conv
  have hw0_K : subregWitnessW0 ∈ coldChainPrimalDualSet subregWitnessBase := by
    rw [mem_coldChainPrimalDualSet_iff]
    refine ⟨fun i ↦ ?_, le_rfl⟩
    fin_cases i; exact (subregWitnessFeas_iff _).mpr ⟨show (1 : ℝ) ≤ 1 from le_rfl,
      show (1 : ℝ) ≤ 2 by norm_num⟩
  refine ⟨subregWitnessBase, subregWitnessDDiag, subregWitnessW0, subregWitnessParam 1,
    hd_pos, hpert0, rfl, by norm_num [subregWitnessBase],
    fun i ↦ by fin_cases i; exact ⟨hreg, hSig_pd, hfeas_ne, hfeas_comp, hfeas_conv, hfeas_nn,
      fun x _ ↦ subregWitness_costDenominator_pos 1 zero_le_one x⟩,
    ?_, ?_⟩
  · have hG_p0 : ∀ w : PrimalDualSpace 1 1,
        (((WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag w
          (subregWitnessParam 1))).1.ofLp 0).ofLp 0 =
          (-2 * ((WithLp.ofLp w).1.ofLp 0).ofLp 0 ^ 2 + 2) /
            (((WithLp.ofLp w).1.ofLp 0).ofLp 0 ^ 2 + 1) ^ 2 +
            2 * (WithLp.ofLp w).2 * ((WithLp.ofLp w).1.ofLp 0).ofLp 0) ∧
        ((WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag w
          (subregWitnessParam 1))).2 = 10 - ((WithLp.ofLp w).1.ofLp 0).ofLp 0 ^ 2) := fun w ↦ by
      have h := subregWitness_G_eval w 1; exact ⟨by rw [h.1]; ring, h.2⟩
    have h0_vi : GameTheory.IsVariationalInequalitySol (coldChainPrimalDualSet subregWitnessBase)
        (fun w ↦ coldChainKKTMap subregWitnessBase subregWitnessDDiag w (subregWitnessParam 1))
        subregWitnessW0 :=
      ⟨hw0_K, fun w hw ↦ by
        rw [mem_coldChainPrimalDualSet_iff] at hw
        rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_one, PiLp.inner_apply,
          Fin.sum_univ_one]; simp only [RCLike.inner_apply, conj_trivial]
        have hg := hG_p0 subregWitnessW0
        have hg1 : ((WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag
            subregWitnessW0 (subregWitnessParam 1))).1.ofLp 0).ofLp 0 = 0 := by
          rw [hg.1]; change (-2 * (1 : ℝ) ^ 2 + 2) / ((1 : ℝ) ^ 2 + 1) ^ 2 + 2 * 0 * 1 = 0; norm_num
        have hg2 : (WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag
            subregWitnessW0 (subregWitnessParam 1))).2 = 9 := by
          rw [hg.2]; change (10 : ℝ) - 1 ^ 2 = 9; norm_num
        change ((WithLp.ofLp (w - subregWitnessW0)).1.ofLp 0).ofLp 0 *
            ((WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag subregWitnessW0
              (subregWitnessParam 1))).1.ofLp 0).ofLp 0 + (WithLp.ofLp (w - subregWitnessW0)).2 *
            (WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag subregWitnessW0
              (subregWitnessParam 1))).2 ≥ 0
        rw [hg1, hg2, show (WithLp.ofLp (w - subregWitnessW0)).2 = (WithLp.ofLp w).2 by
          change (WithLp.ofLp w).2 - 0 = _; ring]; linarith [hw.2]⟩
    have h0_nc : -coldChainKKTMap subregWitnessBase subregWitnessDDiag subregWitnessW0
          (subregWitnessParam 1) ∈
        {v : PrimalDualSpace 1 1 | subregWitnessW0 ∈ coldChainPrimalDualSet subregWitnessBase ∧
          ∀ y ∈ coldChainPrimalDualSet subregWitnessBase, inner ℝ v (y - subregWitnessW0) ≤ 0} :=
      ⟨h0_vi.1, fun y hy ↦ by rw [inner_neg_left, neg_nonpos]; exact h0_vi.2 y hy⟩
    have h0_mem : (0 : PrimalDualSpace 1 1) ∈
        (coldChainKKTMap subregWitnessBase subregWitnessDDiag subregWitnessW0
          (subregWitnessParam 1) + ·) ''
          {v : PrimalDualSpace 1 1 | subregWitnessW0 ∈ coldChainPrimalDualSet subregWitnessBase ∧
            ∀ y ∈ coldChainPrimalDualSet subregWitnessBase, inner ℝ v (y - subregWitnessW0) ≤ 0} :=
      ⟨_, h0_nc, add_neg_cancel _⟩
    refine ⟨h0_mem, VariationalAnalysis.isStronglyMetricallySubregularAt_iff.mpr
      ⟨h0_mem, 4, by norm_num, 1 / 2, by norm_num, fun w y hy hw_lt hy_lt ↦ ?_⟩⟩
    rcases hy with ⟨v, hv_nc, rfl⟩
    obtain ⟨hw_mem, hv_ineq⟩ := hv_nc
    rw [mem_coldChainPrimalDualSet_iff] at hw_mem
    set G_w := coldChainKKTMap subregWitnessBase subregWitnessDDiag w (subregWitnessParam 1)
    set x := ((WithLp.ofLp w).1.ofLp 0).ofLp 0; set μ := (WithLp.ofLp w).2
    set y1 := ((WithLp.ofLp (G_w + v)).1.ofLp 0).ofLp 0; set y2 := (WithLp.ofLp (G_w + v)).2
    have hx_bounds := (subregWitnessFeas_iff _).mp (hw_mem.1 0)
    have hμ_nn : 0 ≤ μ := hw_mem.2
    have hx_lt : x < 3 / 2 := by
      have h1 : |x - 1| < 1 / 2 :=
        lt_of_le_of_lt (primalDualSpace11_coord_le_norm (w - subregWitnessW0)).1 hw_lt
      linarith [(abs_lt.mp h1).2]
    have hy_norm := primalDualSpace11_coord_le_norm (G_w + v)
    have hy2_lt : |y2| < 1 / 2 := lt_of_le_of_lt hy_norm.2 (by rwa [sub_zero] at hy_lt)
    have hG_w := hG_p0 w
    have hμ_eq : μ = 0 := by
      by_contra hμ_ne
      have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ_ne)
      have hv_test := hv_ineq (WithLp.toLp 2 ((WithLp.ofLp w).1, 0))
        ((mem_coldChainPrimalDualSet_iff subregWitnessBase).mpr ⟨hw_mem.1, le_rfl⟩)
      rw [WithLp.prod_inner_apply,
        show (WithLp.ofLp (WithLp.toLp 2 ((WithLp.ofLp w).1, (0 : ℝ)) - w)).1 = 0 from
          sub_self (WithLp.ofLp w).1,
        show (WithLp.ofLp (WithLp.toLp 2 ((WithLp.ofLp w).1, (0 : ℝ)) - w)).2 = -μ by
          change (0 : ℝ) - μ = -μ; ring,
        inner_zero_right, zero_add, RCLike.inner_apply, conj_trivial] at hv_test
      have hv2_nonneg : 0 ≤ (WithLp.ofLp v).2 := by nlinarith
      have hy2_eq : y2 = (10 - x ^ 2) + (WithLp.ofLp v).2 := by
        change (WithLp.ofLp G_w).2 + (WithLp.ofLp v).2 = _; rw [hG_w.2]
      linarith [show 7 < y2 by nlinarith [hx_bounds.1, hx_lt, hv2_nonneg], (abs_lt.mp hy2_lt).2]
    by_cases hx1 : x = 1
    · have hw_eq : w = subregWitnessW0 := WithLp.ofLp_injective 2
        (Prod.ext (by ext i j; fin_cases i; fin_cases j; exact hx1) hμ_eq)
      rw [hw_eq, sub_self, norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg _)
    · have hx_gt : 1 < x := lt_of_le_of_ne hx_bounds.1 (Ne.symm hx1)
      have hv1_zero : ((WithLp.ofLp v).1.ofLp 0).ofLp 0 = 0 := by
        set δx : ℝ := min (x - 1) (2 - x)
        have hδx_pos : 0 < δx := lt_min (by linarith) (by linarith)
        let w_p : PrimalDualSpace 1 1 :=
          WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 ![x + δx]), μ)
        let w_m : PrimalDualSpace 1 1 :=
          WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 ![x - δx]), μ)
        have hp_mem : w_p ∈ coldChainPrimalDualSet subregWitnessBase := by
          rw [mem_coldChainPrimalDualSet_iff]
          refine ⟨fun i ↦ ?_, hμ_nn⟩
          fin_cases i; exact (subregWitnessFeas_iff _).mpr
            ⟨by change 1 ≤ x + δx; linarith [min_le_left (x - 1) (2 - x)],
             by change x + δx ≤ 2; linarith [min_le_right (x - 1) (2 - x)]⟩
        have hm_mem : w_m ∈ coldChainPrimalDualSet subregWitnessBase := by
          rw [mem_coldChainPrimalDualSet_iff]
          refine ⟨fun i ↦ ?_, hμ_nn⟩
          fin_cases i; exact (subregWitnessFeas_iff _).mpr
            ⟨by change 1 ≤ x - δx; linarith [min_le_left (x - 1) (2 - x)],
             by change x - δx ≤ 2; linarith [min_le_right (x - 1) (2 - x)]⟩
        have h1 := hv_ineq w_p hp_mem; have h2 := hv_ineq w_m hm_mem
        rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_one, PiLp.inner_apply,
          Fin.sum_univ_one] at h1 h2; simp only [RCLike.inner_apply, conj_trivial] at h1 h2
        rw [show (WithLp.ofLp (w_p - w)).2 = 0 from sub_self μ, zero_mul, add_zero,
          show ((WithLp.ofLp (w_p - w)).1.ofLp 0).ofLp 0 = δx by
            change (x + δx) - x = _; ring] at h1
        rw [show (WithLp.ofLp (w_m - w)).2 = 0 from sub_self μ, zero_mul, add_zero,
          show ((WithLp.ofLp (w_m - w)).1.ofLp 0).ofLp 0 = -δx by
            change (x - δx) - x = _; ring] at h2
        nlinarith
      have hy1_eq : y1 = (-2 * x ^ 2 + 2) / (x ^ 2 + 1) ^ 2 := by
        change ((WithLp.ofLp G_w).1.ofLp 0).ofLp 0 + ((WithLp.ofLp v).1.ofLp 0).ofLp 0 = _
        rw [hG_w.1]
        rw [show (WithLp.ofLp w).2 = 0 from hμ_eq, hv1_zero]; ring
      have hw_norm : ‖w - subregWitnessW0‖ = x - 1 := by
        have hsq := primalDualSpace11_norm_sq (w - subregWitnessW0)
        rw [show ((WithLp.ofLp (w - subregWitnessW0)).1.ofLp 0).ofLp 0 = x - 1 from rfl,
          show (WithLp.ofLp (w - subregWitnessW0)).2 = 0 by
            change μ - 0 = 0; rw [hμ_eq]; ring] at hsq
        nlinarith [norm_nonneg (w - subregWitnessW0)]
      have hy1_abs : (1 / 4 : ℝ) * (x - 1) ≤ |y1| := hy1_eq ▸ subreg_scalar_bound hx_gt hx_lt
      have hy_le : |y1| ≤ ‖G_w + v - 0‖ := by rw [sub_zero]; exact hy_norm.1
      rw [hw_norm]; linarith
  · intro r_w hrw δ hδ
    set ε : ℝ := min (1 / 8 : ℝ) (min (δ / 2) (r_w / 4))
    have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hδ) (by positivity))
    have hε_8 : ε ≤ 1 / 8 := min_le_left _ _
    have hε_δ : ε ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hε_rw : ε ≤ r_w / 4 := (min_le_right _ _).trans (min_le_right _ _)
    let p : StabilityParam 1 1 := subregWitnessParam (1 - ε)
    have hp_ball : p ∈ Metric.ball (subregWitnessParam 1) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [p, subregWitnessParam] using hδ, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]; refine ⟨by simpa [p, subregWitnessParam] using hδ, ?_⟩
      rw [dist_pi_lt_iff hδ]; intro i; fin_cases i; rw [dist_pi_lt_iff hδ]; intro j; fin_cases j
      rw [dist_pi_lt_iff hδ]; intro k; fin_cases k; simp only [p, subregWitnessParam, Real.dist_eq]
      rw [show (1 - ε) - 1 = -ε by ring, abs_neg, abs_of_pos hε_pos]; linarith
    have hH_pd : (Matrix.of (p.2.2 0)).PosDef := by
      rw [show Matrix.of (p.2.2 0) = Matrix.diagonal ![1 - ε] by
        ext i j; fin_cases i; fin_cases j; simp [p, subregWitnessParam], Matrix.posDef_diagonal_iff]
      intro j; fin_cases j; simp; linarith
    have hp_reg : ∀ i : Fin 1, (pertAgent subregWitnessBase subregWitnessDDiag p i).IsRegular :=
      fun i ↦ by
        fin_cases i
        rw [AgentParams.isRegular_iff, pertAgent_costMat, pertAgent_sigma]
        exact ⟨hH_pd, ![Real.sqrt (1 / 2)], ![1 / 2], fun j ↦ by fin_cases j; norm_num, rfl⟩
    let Q : ℝ → ℝ := fun x ↦ -2 * (1 - ε) * x ^ 2 + 2 * ε * x + 2
    have hQ1 : 0 < Q 1 := by dsimp only [Q]; linarith
    have hQ2 : Q (1 + 2 * ε) < 0 := by
      dsimp only [Q]; rw [show -2 * (1 - ε) * (1 + 2 * ε) ^ 2 + 2 * ε * (1 + 2 * ε) + 2 =
        -4 * ε * (1 - ε - 2 * ε ^ 2) by ring]
      nlinarith [show 0 < 1 - ε - 2 * ε ^ 2 by nlinarith]
    obtain ⟨x2, hx2_Icc, hx2_root⟩ := intermediate_value_Icc' (by linarith : (1 : ℝ) ≤ 1 + 2 * ε)
      (show Continuous Q by dsimp only [Q]; fun_prop).continuousOn ⟨hQ2.le, hQ1.le⟩
    have hx2_gt : 1 < x2 :=
      (eq_or_lt_of_le hx2_Icc.1).resolve_left fun hEq ↦ by linarith [hEq ▸ hx2_root, hQ1]
    have hx2_lt : x2 < 1 + 2 * ε :=
      (eq_or_lt_of_le hx2_Icc.2).resolve_left fun hEq ↦ by rw [hEq] at hx2_root; linarith [hQ2]
    let w2 : PrimalDualSpace 1 1 :=
      WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 ![x2]), (0 : ℝ))
    have hw2_ball : w2 ∈ Metric.ball subregWitnessW0 r_w := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq := primalDualSpace11_norm_sq (w2 - subregWitnessW0)
      rw [show ((WithLp.ofLp (w2 - subregWitnessW0)).1.ofLp 0).ofLp 0 = x2 - 1 from rfl,
        show (WithLp.ofLp (w2 - subregWitnessW0)).2 = 0 by change (0 : ℝ) - 0 = 0; ring] at hsq
      rw [show ‖w2 - subregWitnessW0‖ = x2 - 1 by nlinarith [norm_nonneg (w2 - subregWitnessW0)]]
      linarith
    have hw_ne : subregWitnessW0 ≠ w2 := fun h ↦ by
      have hc : ((WithLp.ofLp subregWitnessW0).1.ofLp 0).ofLp 0 =
          ((WithLp.ofLp w2).1.ofLp 0).ofLp 0 := by rw [h]
      change (1 : ℝ) = x2 at hc; linarith
    have hG_p : ∀ w : PrimalDualSpace 1 1,
        (((WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag w p)).1.ofLp
          0).ofLp 0 =
          Q (((WithLp.ofLp w).1.ofLp 0).ofLp 0) /
            ((1 - ε) * ((WithLp.ofLp w).1.ofLp 0).ofLp 0 ^ 2 + 1) ^ 2 +
            2 * (WithLp.ofLp w).2 * ((WithLp.ofLp w).1.ofLp 0).ofLp 0) ∧
        ((WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag w p)).2 =
          10 - ((WithLp.ofLp w).1.ofLp 0).ofLp 0 ^ 2) := fun w ↦ by
      have h := subregWitness_G_eval w (1 - ε); exact ⟨by rw [h.1]; dsimp only [Q]; ring, h.2⟩
    have hw1_sol : GameTheory.IsVariationalInequalitySol (coldChainPrimalDualSet subregWitnessBase)
        (fun w ↦ coldChainKKTMap subregWitnessBase subregWitnessDDiag w p) subregWitnessW0 :=
      ⟨hw0_K, fun w hw ↦ by
        rw [mem_coldChainPrimalDualSet_iff] at hw; have hwx := (subregWitnessFeas_iff _).mp (hw.1 0)
        rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_one, PiLp.inner_apply,
          Fin.sum_univ_one]; simp only [RCLike.inner_apply, conj_trivial]
        have hg := hG_p subregWitnessW0
        change ((WithLp.ofLp (w - subregWitnessW0)).1.ofLp 0).ofLp 0 *
            ((WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag
              subregWitnessW0 p)).1.ofLp 0).ofLp 0 + (WithLp.ofLp (w - subregWitnessW0)).2 *
            (WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag
              subregWitnessW0 p)).2 ≥ 0
        rw [hg.1, hg.2,
          show ((WithLp.ofLp (w - subregWitnessW0)).1.ofLp 0).ofLp 0 =
            ((WithLp.ofLp w).1.ofLp 0).ofLp 0 - 1 from rfl,
          show (WithLp.ofLp (w - subregWitnessW0)).2 = (WithLp.ofLp w).2 by
            change (WithLp.ofLp w).2 - 0 = _; ring,
          show (WithLp.ofLp subregWitnessW0).2 = 0 from rfl,
          show ((WithLp.ofLp subregWitnessW0).1.ofLp 0).ofLp 0 = 1 from rfl]
        have hpos : 0 < Q 1 / ((1 - ε) * 1 ^ 2 + 1) ^ 2 := div_pos hQ1 (sq_pos_of_pos (by linarith))
        linarith [mul_nonneg (show 0 ≤ ((WithLp.ofLp w).1.ofLp 0).ofLp 0 - 1 by linarith [hwx.1])
          hpos.le, mul_nonneg hw.2 (by norm_num : (0 : ℝ) ≤ 10 - 1 ^ 2)]⟩
    have hw2_sol : GameTheory.IsVariationalInequalitySol (coldChainPrimalDualSet subregWitnessBase)
        (fun w ↦ coldChainKKTMap subregWitnessBase subregWitnessDDiag w p) w2 := by
      have hw2_feas : ∀ i : Fin 1, (WithLp.ofLp w2).1.ofLp i ∈ subregWitnessFeas := fun i ↦ by
        fin_cases i; exact (subregWitnessFeas_iff _).mpr ⟨hx2_gt.le, by change x2 ≤ 2; linarith⟩
      refine ⟨(mem_coldChainPrimalDualSet_iff subregWitnessBase).mpr
          ⟨hw2_feas, show (0 : ℝ) ≤ (WithLp.ofLp w2).2 from le_rfl⟩, fun w hw ↦ ?_⟩
      rw [mem_coldChainPrimalDualSet_iff] at hw
      rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_one, PiLp.inner_apply,
        Fin.sum_univ_one]; simp only [RCLike.inner_apply, conj_trivial]
      have hg := hG_p w2
      change ((WithLp.ofLp (w - w2)).1.ofLp 0).ofLp 0 *
          ((WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag w2 p)).1.ofLp
            0).ofLp 0 + (WithLp.ofLp (w - w2)).2 *
          (WithLp.ofLp (coldChainKKTMap subregWitnessBase subregWitnessDDiag w2 p)).2 ≥ 0
      rw [hg.1, hg.2, show (WithLp.ofLp w2).2 = 0 from rfl,
        show ((WithLp.ofLp w2).1.ofLp 0).ofLp 0 = x2 from rfl,
        show (WithLp.ofLp (w - w2)).2 = (WithLp.ofLp w).2 by change (WithLp.ofLp w).2 - 0 = _; ring,
        hx2_root, zero_div, mul_zero, zero_mul, add_zero, mul_zero, zero_add]
      exact mul_nonneg hw.2 (by nlinarith [hx2_gt, show x2 ≤ 2 by linarith])
    have hw1_ve := (isVariationalEquilibrium_of_coldChainKKTSol subregWitnessBase
      subregWitnessDDiag p subregWitnessW0 (fun i j ↦ (hd_pos i j).le) hw1_sol).1
    have hw2_ve := (isVariationalEquilibrium_of_coldChainKKTSol subregWitnessBase
      subregWitnessDDiag p w2 (fun i j ↦ (hd_pos i j).le) hw2_sol).1
    exact ⟨p, hp_ball, by norm_num [p, subregWitnessParam], hH_pd, fun i ↦ ⟨hp_reg i,
      fun x _ ↦ by fin_cases i; exact subregWitness_costDenominator_pos (1 - ε) (by linarith) x⟩,
      subregWitnessW0, Metric.mem_ball_self hrw, w2, hw2_ball, hw_ne,
      hw1_sol, hw2_sol, hw1_ve, hw2_ve⟩

end StabilityCounterexample

end

end Papers.arxiv_2610_36350
