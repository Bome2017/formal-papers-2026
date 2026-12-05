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

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Matrix.Order

/-!
# Strongly Regular Cold-Chain Primal–Dual Stability Witness

This module constructs an explicit non-commuting `2`-retailer, `2`-subgroup polyhedral witness for
`\label{thm:stability}` in `arXiv:2610.36350v2` (`research_v2.tex`),
verifying that all hypotheses of `coldChain_primal_dual_lipschitz_stability` hold jointly on a
genuine regular cold-chain equilibrium and produce a locally unique Lipschitz primal–dual branch
of variational equilibria.

## Main declarations

- `Papers.«arxiv-2610.36350».exists_coldChain_stronglyRegular_stability_witness`:
  non-commuting `MultiAgentModel 2 2` stability witness linked to `p₀` with `0 < dDiag`,
  `IsRegular`, `IsStronglyRegularColdChainKKT`, local uniqueness on `coldChainPrimalDualSet base`,
  uniform denominator positivity and symmetrized positive definiteness on `closedBall p₀ δ`,
  two-point Lipschitz stability, and risk-budget multiplier sensitivity.

## Source correspondence

- `\label{thm:stability}`, `\label{app:proofs}`:
  `exists_coldChain_stronglyRegular_stability_witness`.
-/

public section

open Filter Set Topology
open scoped Matrix BigOperators NNReal

namespace Papers.arxiv_2610_36350

noncomputable section

section StabilityWitness

private lemma hasFDerivAt_efficiencyGrad_of_eq {d : ℕ} (a : AgentParams d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hSig : a.sigma.IsSymm) (hH : a.costMat.IsSymm)
    (hND : a.riskNumerator x₀ = a.costDenominator x₀) (hNG : a.numGrad x₀ = a.denGrad x₀)
    (hD : a.costDenominator x₀ ≠ 0) :
    HasFDerivAt a.efficiencyGrad
      ((2 / a.costDenominator x₀) • (a.sigma - a.costMat).toEuclideanLin.toContinuousLinearMap)
      x₀ := by
  set D0 : ℝ := a.costDenominator x₀
  have hD_has := a.hasFDerivAt_costDenominator x₀
  have hN_has := a.hasFDerivAt_riskNumerator x₀
  have hNG_has : HasFDerivAt a.numGrad
      ((2 : ℝ) • a.sigma.toEuclideanLin.toContinuousLinearMap) x₀ := by
    rw [show a.numGrad = fun x ↦
        ((2 : ℝ) • a.sigma.toEuclideanLin.toContinuousLinearMap) x + a.numLin by
      ext x j; rw [AgentParams.numGrad_apply, symmMulVec_apply, hSig.eq, ← two_smul ℝ a.sigma,
        map_smul, LinearMap.smul_apply]; rfl]
    exact ((2 : ℝ) • a.sigma.toEuclideanLin.toContinuousLinearMap).hasFDerivAt.add_const a.numLin
  have hDG_has : HasFDerivAt a.denGrad
      ((2 : ℝ) • a.costMat.toEuclideanLin.toContinuousLinearMap) x₀ := by
    rw [show a.denGrad = fun x ↦
        ((2 : ℝ) • a.costMat.toEuclideanLin.toContinuousLinearMap) x + a.denLin by
      ext x j; rw [AgentParams.denGrad_apply, symmMulVec_apply, hH.eq, ← two_smul ℝ a.costMat,
        map_smul, LinearMap.smul_apply]; rfl]
    exact ((2 : ℝ) • a.costMat.toEuclideanLin.toContinuousLinearMap).hasFDerivAt.add_const a.denLin
  let numF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ a.costDenominator x • a.numGrad x - a.riskNumerator x • a.denGrad x
  have hnumF_zero : numF x₀ = 0 := by dsimp only [numF]; rw [hND, hNG, sub_self]
  have hnumF_has : HasFDerivAt numF
      ((2 * D0) • (a.sigma - a.costMat).toEuclideanLin.toContinuousLinearMap) x₀ := by
    refine ((hD_has.smul hNG_has).sub (hN_has.smul hDG_has)).congr_fderiv ?_
    ext v j; simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, map_sub, hND, hNG]; ring
  have hsq_has : HasFDerivAt (fun x ↦ a.costDenominator x ^ 2)
      ((2 * D0) • innerSL ℝ (a.denGrad x₀)) x₀ := by
    refine (hD_has.pow 2).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul, D0]; ring
  have hprod := (HasFDerivAt.comp x₀ (hasDerivAt_inv (pow_ne_zero 2 hD)).hasFDerivAt hsq_has).smul
    hnumF_has
  rw [show a.efficiencyGrad = fun x ↦ (Inv.inv ∘ fun z ↦ a.costDenominator z ^ 2) x • numF x by
    ext x j; rw [AgentParams.efficiencyGrad_apply]; rfl]
  refine hprod.congr_fderiv ?_
  ext v j; simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hnumF_zero,
    smul_zero, add_zero, LinearMap.coe_toContinuousLinearMap', PiLp.smul_apply, smul_eq_mul,
    Function.comp_apply, D0]
  field_simp [hD]

private def srWitnessB0 : Fin 2 → ℝ := ![1, 2]
private def srWitnessD0 : Fin 2 → ℝ := ![1, 1]
private def srWitnessSig0 : Matrix (Fin 2) (Fin 2) ℝ := oneFactorRiskMatrix srWitnessB0 srWitnessD0
private def srWitnessH0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1 / 2]
private def srWitnessX0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

private def srWitnessAgent0 : AgentParams 2 :=
  { sigma := srWitnessSig0, costMat := srWitnessH0, numLin := WithLp.toLp 2 ![-15 / 2, -13],
    numConst := 45 / 4, denLin := 0, denConst := 1, feasible := polyhedralBox ![2, 2] }

private def srWitnessBase : MultiAgentModel 2 2 :=
  { agents := fun _ ↦ srWitnessAgent0, riskBudget := 22 }

private def srWitnessDDiag : Fin 2 → Fin 2 → ℝ := fun _ ↦ srWitnessD0
private def srWitnessW0 : PrimalDualSpace 2 2 :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun _ ↦ srWitnessX0), (0 : ℝ))
private def srWitnessP0 : StabilityParam 2 2 :=
  (22, fun _ ↦ srWitnessB0, fun _ i j ↦ srWitnessH0 i j)

private lemma srWitness_coord_dev_le (w : PrimalDualSpace 2 2) (i j : Fin 2) :
    |((WithLp.ofLp w).1.ofLp i).ofLp j - 1| ≤ ‖w - srWitnessW0‖ := by
  have hsub : ((WithLp.ofLp (w - srWitnessW0)).1.ofLp i).ofLp j =
      ((WithLp.ofLp w).1.ofLp i).ofLp j - 1 := by
    change ((WithLp.ofLp w).1.ofLp i).ofLp j - srWitnessX0.ofLp j = _
    fin_cases j <;> rfl
  have h1 : |((WithLp.ofLp w).1.ofLp i).ofLp j - 1| ≤
      ‖(WithLp.ofLp (w - srWitnessW0)).1.ofLp i‖ := by
    rw [← hsub, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le ((WithLp.ofLp (w - srWitnessW0)).1.ofLp i) j
  have h3 : ‖(WithLp.ofLp (w - srWitnessW0)).1‖ ≤ ‖w - srWitnessW0‖ := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (w - srWitnessW0)
    change ‖w - srWitnessW0‖ ^ 2 =
      ‖(WithLp.ofLp (w - srWitnessW0)).1‖ ^ 2 + ‖(WithLp.ofLp (w - srWitnessW0)).2‖ ^ 2 at hsq
    nlinarith [sq_nonneg ‖(WithLp.ofLp (w - srWitnessW0)).2‖,
      norm_nonneg (WithLp.ofLp (w - srWitnessW0)).1, norm_nonneg (w - srWitnessW0)]
  exact h1.trans ((PiLp.norm_apply_le _ i).trans h3)

private lemma perturbed_symm_costMat_posDef (H : Matrix (Fin 2) (Fin 2) ℝ)
    (hH_entry : ∀ a b : Fin 2, |H a b - srWitnessH0 a b| ≤ 1 / 16) :
    ((1 / 2 : ℝ) • (H + Hᵀ)).PosDef := by
  set S : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (H + Hᵀ)
  have hS_herm : S.IsHermitian := by
    ext a b
    simp only [S, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, star_trivial]
    ring
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hS_herm, fun v hv ↦ ?_⟩
  have h00 : 3 / 16 ≤ H 0 0 := by
    have h := hH_entry 0 0
    have hH0 : srWitnessH0 0 0 = 1 / 4 := by simp [srWitnessH0]
    rw [hH0] at h
    linarith [(abs_le.mp h).1]
  have h11 : 7 / 16 ≤ H 1 1 := by
    have h := hH_entry 1 1
    have hH1 : srWitnessH0 1 1 = 1 / 2 := by simp [srWitnessH0]
    rw [hH1] at h
    linarith [(abs_le.mp h).1]
  have h01 : |H 0 1| ≤ 1 / 16 := by
    have h := hH_entry 0 1
    have hH01 : srWitnessH0 0 1 = 0 := by simp [srWitnessH0]
    simpa [hH01] using h
  have h10 : |H 1 0| ≤ 1 / 16 := by
    have h := hH_entry 1 0
    have hH10 : srWitnessH0 1 0 = 0 := by simp [srWitnessH0]
    simpa [hH10] using h
  have hcross : -(1 / 16 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) ≤ (H 0 1 + H 1 0) * (v 0 * v 1) := by
    have hsum_abs : |H 0 1 + H 1 0| ≤ 1 / 8 := (abs_add_le _ _).trans (by linarith)
    have hsq_diff : 0 ≤ (|v 0| - |v 1|) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs, sq_abs] at hsq_diff
    have hprod_abs : |v 0 * v 1| ≤ (v 0 ^ 2 + v 1 ^ 2) / 2 := by
      rw [abs_mul]; linarith
    have hab : |(H 0 1 + H 1 0) * (v 0 * v 1)| ≤ (1 / 16 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by
      rw [abs_mul]
      calc |H 0 1 + H 1 0| * |v 0 * v 1|
          ≤ (1 / 8 : ℝ) * ((v 0 ^ 2 + v 1 ^ 2) / 2) :=
            mul_le_mul hsum_abs hprod_abs (abs_nonneg _) (by norm_num)
        _ = (1 / 16 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by ring
    linarith [(abs_le.mp hab).1]
  have hdot : star v ⬝ᵥ S.mulVec v =
      H 0 0 * v 0 ^ 2 + (H 0 1 + H 1 0) * (v 0 * v 1) + H 1 1 * v 1 ^ 2 := by
    simp only [S, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul, star_trivial, Fin.sum_univ_two]
    ring
  have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
    fin_cases k
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hk) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hk)
  have h00_mul : (3 / 16 : ℝ) * v 0 ^ 2 ≤ H 0 0 * v 0 ^ 2 :=
    mul_le_mul_of_nonneg_right h00 (sq_nonneg _)
  have h11_mul : (7 / 16 : ℝ) * v 1 ^ 2 ≤ H 1 1 * v 1 ^ 2 :=
    mul_le_mul_of_nonneg_right h11 (sq_nonneg _)
  rw [hdot]
  linarith [hv_pos, h00_mul, h11_mul, hcross, sq_nonneg (v 0), sq_nonneg (v 1)]

private lemma srWitness_local_unique_on_pd {r_w δ r_w0 δ0 : ℝ}
    {wStar : StabilityParam 2 2 → PrimalDualSpace 2 2}
    (hrw_le0 : r_w ≤ r_w0) (hrw_half : r_w ≤ 1 / 2) (hδ_le : δ ≤ δ0)
    (huniq0 : ∀ p ∈ Metric.closedBall srWitnessP0 δ0, ∀ w ∈ Metric.closedBall srWitnessW0 r_w0,
      GameTheory.IsVariationalInequalitySol {w : PrimalDualSpace 2 2 | 0 ≤ (WithLp.ofLp w).2}
        (fun w' ↦ coldChainKKTMap srWitnessBase srWitnessDDiag w' p) w → w = wStar p)
    {p : StabilityParam 2 2} (hp : p ∈ Metric.closedBall srWitnessP0 δ)
    {w : PrimalDualSpace 2 2} (hw : w ∈ Metric.closedBall srWitnessW0 r_w)
    (hvi : GameTheory.IsVariationalInequalitySol (coldChainPrimalDualSet srWitnessBase)
      (fun w' ↦ coldChainKKTMap srWitnessBase srWitnessDDiag w' p) w) :
    w = wStar p := by
  have hp0 : p ∈ Metric.closedBall srWitnessP0 δ0 :=
    Metric.closedBall_subset_closedBall hδ_le hp
  have hw0_ball : w ∈ Metric.closedBall srWitnessW0 r_w0 :=
    Metric.closedBall_subset_closedBall hrw_le0 hw
  refine huniq0 p hp0 w hw0_ball ?_
  rw [GameTheory.isVariationalInequalitySol_iff] at hvi ⊢
  obtain ⟨hw_pd, hw_ineq⟩ := hvi
  rw [mem_coldChainPrimalDualSet_iff] at hw_pd
  refine ⟨hw_pd.2, fun u hu ↦ ?_⟩
  set G_w := coldChainKKTMap srWitnessBase srWitnessDDiag w p
  have hw_bounds : ∀ i j : Fin 2,
      1 / 2 ≤ ((WithLp.ofLp w).1.ofLp i).ofLp j ∧
        ((WithLp.ofLp w).1.ofLp i).ofLp j ≤ 3 / 2 := fun i j ↦ by
    have hc := (srWitness_coord_dev_le w i j).trans ((Metric.mem_closedBall.mp hw).trans hrw_half)
    exact ⟨by linarith [(abs_le.mp hc).1], by linarith [(abs_le.mp hc).2]⟩
  have hG1_zero : ∀ (i₀ j₀ : Fin 2), (((WithLp.ofLp G_w).1.ofLp i₀).ofLp j₀) = 0 := by
    intro i₀ j₀
    have hsign : ∀ s : ℝ, |s| = 1 / 4 →
        0 ≤ s * (((WithLp.ofLp G_w).1.ofLp i₀).ofLp j₀) := fun s hs ↦ by
      let x_pert : MultiAgentModel.JointSpace 2 2 := WithLp.toLp 2 fun i ↦
        WithLp.toLp 2 fun j ↦
          ((WithLp.ofLp w).1.ofLp i).ofLp j + if i = i₀ ∧ j = j₀ then s else 0
      let w_pert : PrimalDualSpace 2 2 := WithLp.toLp 2 (x_pert, (WithLp.ofLp w).2)
      have hmem_pert : w_pert ∈ coldChainPrimalDualSet srWitnessBase := by
        rw [mem_coldChainPrimalDualSet_iff]
        refine ⟨fun i ↦ mem_polyhedralBox_iff.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩, hw_pd.2⟩
        · obtain ⟨hlo, _⟩ := hw_bounds i j
          have hs_lo : -(1 / 4 : ℝ) ≤ s := (abs_le.mp hs.le).1
          change 0 ≤ ((WithLp.ofLp w).1.ofLp i).ofLp j + if i = i₀ ∧ j = j₀ then s else 0
          split_ifs <;> linarith
        · obtain ⟨_, hhi⟩ := hw_bounds i j
          have hs_hi : s ≤ 1 / 4 := (abs_le.mp hs.le).2
          have hbox_eq : (![2, 2] : Fin 2 → ℝ) j = 2 := by fin_cases j <;> norm_num
          rw [hbox_eq]
          change ((WithLp.ofLp w).1.ofLp i).ofLp j +
            (if i = i₀ ∧ j = j₀ then s else 0) ≤ 2
          split_ifs <;> linarith
      have htest := hw_ineq w_pert hmem_pert
      rw [WithLp.prod_inner_apply, show (WithLp.ofLp (w_pert - w)).2 = 0 from sub_self _,
        inner_zero_right, add_zero, PiLp.inner_apply] at htest
      have hsum_single : (∑ i : Fin 2, inner ℝ ((WithLp.ofLp G_w).1.ofLp i)
          (((WithLp.ofLp (w_pert - w)).1).ofLp i)) =
          (((WithLp.ofLp G_w).1.ofLp i₀).ofLp j₀) * s := by
        rw [Finset.sum_eq_single i₀]
        · rw [PiLp.inner_apply, Finset.sum_eq_single j₀]
          · simp only [RCLike.inner_apply, conj_trivial]
            have hdiff : ((WithLp.ofLp (w_pert - w)).1.ofLp i₀).ofLp j₀ = s := by
              change (((WithLp.ofLp w).1.ofLp i₀).ofLp j₀ +
                if i₀ = i₀ ∧ j₀ = j₀ then s else 0) -
                ((WithLp.ofLp w).1.ofLp i₀).ofLp j₀ = s
              simp
            rw [hdiff, mul_comm]
          · intro j _ hj
            simp only [RCLike.inner_apply, conj_trivial]
            have hdiff0 : ((WithLp.ofLp (w_pert - w)).1.ofLp i₀).ofLp j = 0 := by
              change (((WithLp.ofLp w).1.ofLp i₀).ofLp j +
                if i₀ = i₀ ∧ j = j₀ then s else 0) -
                ((WithLp.ofLp w).1.ofLp i₀).ofLp j = 0
              simp [hj]
            rw [hdiff0, zero_mul]
          · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
        · intro i _ hi
          rw [PiLp.inner_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp only [RCLike.inner_apply, conj_trivial]
          have hdiff0 : ((WithLp.ofLp (w_pert - w)).1.ofLp i).ofLp j = 0 := by
            change (((WithLp.ofLp w).1.ofLp i).ofLp j +
              if i = i₀ ∧ j = j₀ then s else 0) -
              ((WithLp.ofLp w).1.ofLp i).ofLp j = 0
            simp [hi]
          rw [hdiff0, zero_mul]
        · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
      linarith
    have hp1 := hsign (1 / 4) (by norm_num)
    have hm1 := hsign (-(1 / 4)) (by norm_num)
    linarith
  let u_test : PrimalDualSpace 2 2 := WithLp.toLp 2 ((WithLp.ofLp w).1, (WithLp.ofLp u).2)
  have hu_test_mem : u_test ∈ coldChainPrimalDualSet srWitnessBase :=
    (mem_coldChainPrimalDualSet_iff srWitnessBase).mpr ⟨hw_pd.1, hu⟩
  have htest := hw_ineq u_test hu_test_mem
  have hzero1 : inner ℝ (WithLp.ofLp G_w).1 ((WithLp.ofLp (u - w)).1) = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, hG1_zero i j, mul_zero]
  rw [WithLp.prod_inner_apply, show (WithLp.ofLp (u_test - w)).1 = 0 from sub_self _,
    inner_zero_right, zero_add] at htest
  rw [WithLp.prod_inner_apply, hzero1, zero_add]
  exact htest

/-- **Non-commuting `2`-retailer `2`-subgroup strongly regular stability witness
(`\label{thm:stability}`)**: constructs an explicit regular `MultiAgentModel 2 2` with
`Σ₀ = oneFactorRiskMatrix ![1, 2] ![1, 1]`, `H₀ = Matrix.diagonal ![1 / 4, 1 / 2]`
(`Σ₀ * H₀ ≠ H₀ * Σ₀`), `0 < dDiag`, compact convex nonnegative polyhedral box feasible sets
`polyhedralBox ![2, 2]`, and interior reference equilibrium `w₀ = ((![1, 1], ![1, 1]), 0)` linked
at `p₀ = (22, b₀, H₀)` (`pertAgent base dDiag p₀ = base.agents`, `p₀.1 = base.riskBudget > 0`)
satisfying `IsStronglyRegularColdChainKKT` and yielding a locally unique (on
`coldChainPrimalDualSet base`), two-point Lipschitz branch `wStar` of KKT solutions with uniform
positive risk budgets and cost denominators across `Metric.closedBall p₀ δ`, variational-equilibrium
primal components, and risk-budget multiplier sensitivity. -/
theorem exists_coldChain_stronglyRegular_stability_witness :
    ∃ (base : MultiAgentModel 2 2) (dDiag : Fin 2 → Fin 2 → ℝ)
      (w₀ : PrimalDualSpace 2 2) (p₀ : StabilityParam 2 2) (r_w δ L_μ : ℝ)
      (wStar : StabilityParam 2 2 → PrimalDualSpace 2 2),
      (∀ i j, 0 < dDiag i j) ∧
      pertAgent base dDiag p₀ = base.agents ∧
      p₀.1 = base.riskBudget ∧
      0 < base.riskBudget ∧
      (∀ i, (base.agents i).IsRegular ∧
        (base.agents i).sigma * (base.agents i).costMat ≠
          (base.agents i).costMat * (base.agents i).sigma ∧
        (base.agents i).sigma.PosDef ∧
        (base.agents i).feasible.Nonempty ∧
        IsCompact (base.agents i).feasible ∧
        Convex ℝ (base.agents i).feasible ∧
        ∀ x ∈ (base.agents i).feasible, ∀ j, 0 ≤ x.ofLp j) ∧
      IsStronglyRegularColdChainKKT base dDiag {w | 0 ≤ (WithLp.ofLp w).2} w₀ p₀ ∧
      0 < r_w ∧ 0 < δ ∧ 0 ≤ L_μ ∧ wStar p₀ = w₀ ∧
      (∀ p ∈ Metric.closedBall p₀ δ, 0 < p.1 ∧
        (∀ i, (pertAgent base dDiag p i).sigma.PosDef ∧
          IsOneFactorRiskMatrix (pertAgent base dDiag p i).sigma ∧
          ((1 / 2 : ℝ) • ((pertAgent base dDiag p i).costMat +
            (pertAgent base dDiag p i).costMatᵀ)).PosDef ∧
          ((pertAgent base dDiag p i).costMat.IsSymm → (pertAgent base dDiag p i).IsRegular) ∧
          ∀ x ∈ (base.agents i).feasible,
            0 < (pertAgent base dDiag p i).costDenominator x) ∧
        wStar p ∈ Metric.closedBall w₀ r_w ∧
        GameTheory.IsVariationalInequalitySol (coldChainPrimalDualSet base)
          (fun w ↦ coldChainKKTMap base dDiag w p) (wStar p) ∧
        MultiAgentModel.IsVariationalEquilibrium
          { agents := pertAgent base dDiag p, riskBudget := p.1 } (WithLp.ofLp (wStar p)).1) ∧
      (∀ p ∈ Metric.closedBall p₀ δ, ∀ w ∈ Metric.closedBall w₀ r_w,
        GameTheory.IsVariationalInequalitySol (coldChainPrimalDualSet base)
          (fun w' ↦ coldChainKKTMap base dDiag w' p) w → w = wStar p) ∧
      (∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
        ‖wStar p₁ - wStar p₂‖ ≤ L_μ * dist p₁ p₂) ∧
      (∀ R' : ℝ, |R' - p₀.1| ≤ δ →
        |(wStar (R', p₀.2.1, p₀.2.2)).ofLp.2 - (wStar p₀).ofLp.2| ≤ L_μ * |R' - p₀.1|) := by
  have hd_pos : ∀ i j : Fin 2, 0 < srWitnessDDiag i j := fun _ j ↦ by
    change 0 < srWitnessD0 j
    fin_cases j <;> exact zero_lt_one
  have hSig_pd : srWitnessSig0.PosDef :=
    oneFactorRiskMatrix_posDef srWitnessB0 fun j ↦ by fin_cases j <;> norm_num [srWitnessD0]
  have hSig_symm : srWitnessSig0.IsSymm := oneFactorRiskMatrix_isSymm srWitnessB0 srWitnessD0
  have hH_symm : srWitnessH0.IsSymm := Matrix.isSymm_diagonal _
  have hH_pd : srWitnessH0.PosDef := by
    rw [srWitnessH0, Matrix.posDef_diagonal_iff]; intro j; fin_cases j <;> norm_num
  have hreg : srWitnessAgent0.IsRegular :=
    ⟨hH_pd, srWitnessB0, srWitnessD0, fun j ↦ by fin_cases j <;> simp [srWitnessD0], rfl⟩
  have hfeas_ne : (polyhedralBox ![2, 2]).Nonempty :=
    nonempty_polyhedralBox fun j ↦ by fin_cases j <;> norm_num
  have hfeas_comp : IsCompact (polyhedralBox ![2, 2]) := isCompact_polyhedralBox _
  have hfeas_conv : Convex ℝ (polyhedralBox ![2, 2]) := convex_polyhedralBox _
  have hfeas_nn : ∀ x ∈ polyhedralBox ![2, 2], ∀ j : Fin 2, 0 ≤ x.ofLp j := fun _ hx j ↦
    (mem_polyhedralBox_iff.mp hx).1 j
  have hnoncomm : srWitnessSig0 * srWitnessH0 ≠ srWitnessH0 * srWitnessSig0 := fun heq ↦ by
    have h01 := congrFun (congrFun heq 0) 1
    simp only [srWitnessSig0, srWitnessH0, srWitnessB0, srWitnessD0, oneFactorRiskMatrix_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01; norm_num at h01
  have hpert0 : ∀ i : Fin 2, pertAgent srWitnessBase srWitnessDDiag srWitnessP0 i =
      srWitnessAgent0 := fun _ ↦ by
    apply AgentParams.ext
    · rw [pertAgent_sigma]; rfl
    · rw [pertAgent_costMat]; ext a b; rfl
    · rw [pertAgent_numLin]; rfl
    · rw [pertAgent_numConst]; rfl
    · rw [pertAgent_denLin]; rfl
    · rw [pertAgent_denConst]; rfl
    · rw [pertAgent_feasible]; rfl
  have hSig_x0 : (srWitnessSig0.toEuclideanLin srWitnessX0).ofLp 0 = 4 ∧
      (srWitnessSig0.toEuclideanLin srWitnessX0).ofLp 1 = 7 := by
    constructor <;> · simp only [srWitnessSig0, srWitnessB0, srWitnessD0, srWitnessX0,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      oneFactorRiskMatrix_apply, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hH_x0 : (srWitnessH0.toEuclideanLin srWitnessX0).ofLp 0 = 1 / 4 ∧
      (srWitnessH0.toEuclideanLin srWitnessX0).ofLp 1 = 1 / 2 := by
    constructor <;> · simp only [srWitnessH0, srWitnessX0, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hqSig_x0 : quadForm srWitnessSig0 srWitnessX0 = 11 := by
    rw [quadForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hSig_x0.1, hSig_x0.2]
    simp only [srWitnessX0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hqH_x0 : quadForm srWitnessH0 srWitnessX0 = 3 / 4 := by
    rw [srWitnessH0, quadForm_diagonal, Fin.sum_univ_two]
    simp only [srWitnessX0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hD_x0 : srWitnessAgent0.costDenominator srWitnessX0 = 7 / 4 := by
    rw [AgentParams.costDenominator_apply]
    change quadForm srWitnessH0 srWitnessX0 +
      inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) srWitnessX0 + 1 = 7 / 4
    rw [hqH_x0, inner_zero_left]; norm_num
  have hN_x0 : srWitnessAgent0.riskNumerator srWitnessX0 = 7 / 4 := by
    rw [AgentParams.riskNumerator_apply]
    change quadForm srWitnessSig0 srWitnessX0 +
      inner ℝ (WithLp.toLp 2 ![-15 / 2, -13]) srWitnessX0 + 45 / 4 = 7 / 4
    rw [hqSig_x0, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, srWitnessX0, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hNG_eq_DG : srWitnessAgent0.numGrad srWitnessX0 = srWitnessAgent0.denGrad srWitnessX0 := by
    ext j; rw [AgentParams.numGrad_apply, AgentParams.denGrad_apply, PiLp.add_apply, PiLp.add_apply,
      symmMulVec_apply, symmMulVec_apply]
    have hS2 : ((srWitnessSig0 + srWitnessSig0ᵀ).toEuclideanLin srWitnessX0).ofLp j =
        2 * (srWitnessSig0.toEuclideanLin srWitnessX0).ofLp j := by
      rw [hSig_symm.eq, ← two_smul ℝ srWitnessSig0, map_smul, LinearMap.smul_apply]; rfl
    have hH2 : ((srWitnessH0 + srWitnessH0ᵀ).toEuclideanLin srWitnessX0).ofLp j =
        2 * (srWitnessH0.toEuclideanLin srWitnessX0).ofLp j := by
      rw [hH_symm.eq, ← two_smul ℝ srWitnessH0, map_smul, LinearMap.smul_apply]; rfl
    change ((srWitnessSig0 + srWitnessSig0ᵀ).toEuclideanLin srWitnessX0).ofLp j +
        (WithLp.toLp 2 ![-15 / 2, -13]).ofLp j =
      ((srWitnessH0 + srWitnessH0ᵀ).toEuclideanLin srWitnessX0).ofLp j +
        (0 : EuclideanSpace ℝ (Fin 2)).ofLp j
    rw [hS2, hH2]; fin_cases j
    · change 2 * (srWitnessSig0.toEuclideanLin srWitnessX0).ofLp 0 + (-15 / 2 : ℝ) =
        2 * (srWitnessH0.toEuclideanLin srWitnessX0).ofLp 0 + 0; rw [hSig_x0.1, hH_x0.1]; norm_num
    · change 2 * (srWitnessSig0.toEuclideanLin srWitnessX0).ofLp 1 + (-13 : ℝ) =
        2 * (srWitnessH0.toEuclideanLin srWitnessX0).ofLp 1 + 0; rw [hSig_x0.2, hH_x0.2]; norm_num
  have hEG_x0 : srWitnessAgent0.efficiencyGrad srWitnessX0 = 0 := by
    rw [AgentParams.efficiencyGrad_apply, hN_x0, hD_x0, hNG_eq_DG, sub_self, smul_zero]
  have hG_w0 : coldChainKKTMap srWitnessBase srWitnessDDiag srWitnessW0 srWitnessP0 = 0 := by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · rw [(coldChainKKTMap_apply srWitnessBase srWitnessDDiag srWitnessW0 srWitnessP0).1]; ext i j
      change (((pertAgent srWitnessBase srWitnessDDiag srWitnessP0 i).efficiencyGrad srWitnessX0 +
        (0 : ℝ) • symmMulVec (pertAgent srWitnessBase srWitnessDDiag srWitnessP0 i).sigma
          srWitnessX0).ofLp j) = 0; rw [hpert0 i, hEG_x0, zero_smul, add_zero]; rfl
    · rw [(coldChainKKTMap_apply srWitnessBase srWitnessDDiag srWitnessW0 srWitnessP0).2]
      change srWitnessP0.1 - ∑ i : Fin 2,
        quadForm (pertAgent srWitnessBase srWitnessDDiag srWitnessP0 i).sigma srWitnessX0 = 0
      rw [Fin.sum_univ_two, hpert0 0, hpert0 1]
      change 22 - (quadForm srWitnessSig0 srWitnessX0 + quadForm srWitnessSig0 srWitnessX0) = 0
      rw [hqSig_x0]; norm_num
  let K_uncon : Set (PrimalDualSpace 2 2) := {w | 0 ≤ (WithLp.ofLp w).2}
  have h0_uncon : GameTheory.IsVariationalInequalitySol K_uncon
      (fun w ↦ coldChainKKTMap srWitnessBase srWitnessDDiag w srWitnessP0) srWitnessW0 :=
    ⟨show (0 : ℝ) ≤ (WithLp.ofLp srWitnessW0).2 from le_rfl,
      fun _ _ ↦ by dsimp only; rw [hG_w0, inner_zero_left]⟩
  have hD_p0 : ∀ i : Fin 2, (pertAgent srWitnessBase srWitnessDDiag srWitnessP0 i).costDenominator
      ((WithLp.ofLp srWitnessW0).1.ofLp i) ≠ 0 := fun i ↦ by
    rw [hpert0 i]; change srWitnessAgent0.costDenominator srWitnessX0 ≠ 0; rw [hD_x0]; norm_num
  let idx : Fin 4 → Fin 2 × Fin 2 := fun k ↦
    match k with | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (1, 0) | ⟨3, _⟩ => (1, 1)
  let fwd : PrimalDualSpace 2 2 ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1)) :=
    { toFun := fun w ↦ WithLp.toLp 2
        (WithLp.toLp 2 (fun k : Fin 4 ↦ ((WithLp.ofLp w).1.ofLp (idx k).1).ofLp (idx k).2),
          WithLp.toLp 2 ![(WithLp.ofLp w).2])
      invFun := fun u ↦ WithLp.toLp 2
        (WithLp.toLp 2 ![WithLp.toLp 2 ![(WithLp.ofLp u).1.ofLp 0, (WithLp.ofLp u).1.ofLp 1],
          WithLp.toLp 2 ![(WithLp.ofLp u).1.ofLp 2, (WithLp.ofLp u).1.ofLp 3]],
          (WithLp.ofLp u).2.ofLp 0)
      left_inv := fun w ↦ WithLp.ofLp_injective 2
        (Prod.ext (by ext i j; fin_cases i <;> fin_cases j <;> rfl) rfl)
      right_inv := fun u ↦ WithLp.ofLp_injective 2
        (Prod.ext (by ext k; fin_cases k <;> rfl) (by ext j; fin_cases j; rfl))
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2
        (Prod.ext (by ext k; fin_cases k <;> rfl) (by ext j; fin_cases j; rfl))
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2
        (Prod.ext (by ext k; fin_cases k <;> rfl) (by ext j; fin_cases j; rfl))
      norm_map' := fun w ↦ by
        change ‖WithLp.toLp 2
            (WithLp.toLp 2 (fun k : Fin 4 ↦ ((WithLp.ofLp w).1.ofLp (idx k).1).ofLp (idx k).2),
              WithLp.toLp 2 ![(WithLp.ofLp w).2])‖ = ‖w‖
        have hsq : ‖WithLp.toLp 2
            (WithLp.toLp 2 (fun k : Fin 4 ↦ ((WithLp.ofLp w).1.ofLp (idx k).1).ofLp (idx k).2),
              WithLp.toLp 2 ![(WithLp.ofLp w).2])‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
          have h1 : ‖WithLp.toLp 2
              (fun k : Fin 4 ↦ ((WithLp.ofLp w).1.ofLp (idx k).1).ofLp (idx k).2)‖ ^ 2 =
              ‖(WithLp.ofLp w).1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, PiLp.norm_sq_eq_of_L2,
              Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
              Fin.sum_univ_two, Fin.sum_univ_two]; simp only [idx, Real.norm_eq_abs, sq_abs]; ring
          have h2 : ‖WithLp.toLp 2 ![(WithLp.ofLp w).2]‖ ^ 2 = ‖(WithLp.ofLp w).2‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; rfl
          change ‖WithLp.toLp 2
              (fun k : Fin 4 ↦ ((WithLp.ofLp w).1.ofLp (idx k).1).ofLp (idx k).2)‖ ^ 2 +
              ‖WithLp.toLp 2 ![(WithLp.ofLp w).2]‖ ^ 2 =
            ‖(WithLp.ofLp w).1‖ ^ 2 + ‖(WithLp.ofLp w).2‖ ^ 2; rw [h1, h2]
        simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq }
  let A_block : Matrix (Fin 2) (Fin 2) ℝ := (8 / 7 : ℝ) • (srWitnessSig0 - srWitnessH0)
  let A_lin : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k l ↦
    if (idx k).1 = (idx l).1 then A_block (idx k).2 (idx l).2 else 0
  let M_lin : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun k _ ↦
    (symmMulVec srWitnessSig0 srWitnessX0).ofLp (idx k).2
  have hA_coerc : ∀ v : EuclideanSpace ℝ (Fin 4),
      (4 / 7 : ℝ) * ‖v‖ ^ 2 ≤ inner ℝ (A_lin.toEuclideanLin v) v := fun v ↦ by
    have hq_block : ∀ a b : ℝ, (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) ≤
        a * ((srWitnessSig0 - srWitnessH0) 0 0 * a + (srWitnessSig0 - srWitnessH0) 0 1 * b) +
        b * ((srWitnessSig0 - srWitnessH0) 1 0 * a +
          (srWitnessSig0 - srWitnessH0) 1 1 * b) := fun a b ↦ by
      have h00 : (srWitnessSig0 - srWitnessH0) 0 0 = 7 / 4 := by
        simp [srWitnessSig0, srWitnessH0, srWitnessB0, srWitnessD0, oneFactorRiskMatrix_apply]
        norm_num
      have h01 : (srWitnessSig0 - srWitnessH0) 0 1 = 2 := by
        simp [srWitnessSig0, srWitnessH0, srWitnessB0, srWitnessD0, oneFactorRiskMatrix_apply]
      have h10 : (srWitnessSig0 - srWitnessH0) 1 0 = 2 := by
        simp [srWitnessSig0, srWitnessH0, srWitnessB0, srWitnessD0, oneFactorRiskMatrix_apply]
      have h11 : (srWitnessSig0 - srWitnessH0) 1 1 = 9 / 2 := by
        simp [srWitnessSig0, srWitnessH0, srWitnessB0, srWitnessD0, oneFactorRiskMatrix_apply]
        norm_num
      rw [h00, h01, h10, h11]; nlinarith [sq_nonneg (a + 2 * b)]
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, A_lin, A_block,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, idx, ↓reduceIte, zero_mul, add_zero,
      zero_add, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]
    linarith [hq_block (v.ofLp 0) (v.ofLp 1), hq_block (v.ofLp 2) (v.ofLp 3)]
  have hM_inj : Function.Injective M_lin.mulVec := fun y₁ y₂ hy ↦ by
    ext j; fin_cases j; have h0 := congrFun hy 0
    simp only [M_lin, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, idx] at h0
    have hsym0 : (symmMulVec srWitnessSig0 srWitnessX0).ofLp 0 = 8 := by
      rw [symmMulVec_apply, hSig_symm.eq, ← two_smul ℝ srWitnessSig0, map_smul,
        LinearMap.smul_apply]
      change (2 : ℝ) * (srWitnessSig0.toEuclideanLin srWitnessX0).ofLp 0 = 8
      rw [hSig_x0.1]; norm_num
    rw [hsym0] at h0; change y₁ 0 = y₂ 0; linarith
  let S_dual : Set (EuclideanSpace ℝ (Fin 1)) := {μ | 0 ≤ μ.ofLp 0}
  have hS_ne : S_dual.Nonempty :=
    ⟨0, show (0 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 from le_rfl⟩
  have hS_closed : IsClosed S_dual := isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
  have hS_conv : Convex ℝ S_dual := fun x hx y hy a b ha hb _ ↦
    add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  obtain ⟨lam, hlam, T_std, hT_std⟩ :=
    Optimization.exists_lipschitz_inverse_kkt_linearization hS_ne hS_closed hS_conv
      A_lin M_lin 0 (by norm_num : (0 : ℝ) < 4 / 7) hA_coerc hM_inj
  let L_std : WithLp 2 (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1)) →
      WithLp 2 (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 1)) := fun u ↦
    WithLp.toLp 2 (A_lin.toEuclideanLin (WithLp.ofLp u).1 + M_lin.toEuclideanLin (WithLp.ofLp u).2,
      -M_lin.transpose.toEuclideanLin (WithLp.ofLp u).1 + (0 : ℝ) ^ 2 • (WithLp.ofLp u).2)
  let L_lin : PrimalDualSpace 2 2 →ₗ[ℝ] PrimalDualSpace 2 2 :=
    { toFun := fun v ↦ WithLp.toLp 2 (WithLp.toLp 2 fun i ↦
          A_block.toEuclideanLin ((WithLp.ofLp v).1.ofLp i) +
            (WithLp.ofLp v).2 • symmMulVec srWitnessSig0 srWitnessX0,
        -∑ i : Fin 2, inner ℝ (symmMulVec srWitnessSig0 srWitnessX0) ((WithLp.ofLp v).1.ofLp i))
      map_add' := fun v₁ v₂ ↦ WithLp.ofLp_injective 2 (Prod.ext
        (by ext i j; simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, PiLp.add_apply,
          map_add, add_smul, PiLp.smul_apply, smul_eq_mul]; ring)
        (by simp only [WithLp.ofLp_add, Prod.fst_add, PiLp.add_apply, inner_add_right,
          Finset.sum_add_distrib, neg_add]; rfl))
      map_smul' := fun c v ↦ WithLp.ofLp_injective 2 (Prod.ext
        (by ext i j; simp only [RingHom.id_apply, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
          PiLp.smul_apply, map_smul, PiLp.add_apply, smul_eq_mul]; ring)
        (by change -(∑ i : Fin 2,
              inner ℝ (symmMulVec srWitnessSig0 srWitnessX0) (c • (WithLp.ofLp v).1.ofLp i)) =
            c * -(∑ i : Fin 2,
              inner ℝ (symmMulVec srWitnessSig0 srWitnessX0) ((WithLp.ofLp v).1.ofLp i))
            simp only [real_inner_smul_right, ← Finset.mul_sum]; ring)) }
  let L_op : PrimalDualSpace 2 2 →L[ℝ] PrimalDualSpace 2 2 := L_lin.toContinuousLinearMap
  have hL_hasFDeriv : HasFDerivAt
      (fun w ↦ coldChainKKTMap srWitnessBase srWitnessDDiag w srWitnessP0) L_op srWitnessW0 := by
    let ePD := WithLp.prodContinuousLinearEquiv 2 ℝ (MultiAgentModel.JointSpace 2 2) ℝ
    let projMu : PrimalDualSpace 2 2 →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ (MultiAgentModel.JointSpace 2 2) ℝ).comp ePD.toContinuousLinearMap
    let projX : Fin 2 → PrimalDualSpace 2 2 →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun i ↦
      (PiLp.proj (p := 2) (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) i).comp
        ((ContinuousLinearMap.fst ℝ (MultiAgentModel.JointSpace 2 2) ℝ).comp
          ePD.toContinuousLinearMap)
    have hcomp1 : HasFDerivAt (fun w : PrimalDualSpace 2 2 ↦
          (WithLp.ofLp (coldChainKKTMap srWitnessBase srWitnessDDiag w srWitnessP0)).1)
        ((ContinuousLinearMap.fst ℝ (MultiAgentModel.JointSpace 2 2) ℝ).comp
          (ePD.toContinuousLinearMap.comp L_op)) srWitnessW0 := by
      have hpi : ∀ i : Fin 2, HasFDerivAt (fun w : PrimalDualSpace 2 2 ↦
            (WithLp.ofLp (coldChainKKTMap srWitnessBase srWitnessDDiag w srWitnessP0)).1.ofLp i)
          ((PiLp.proj (p := 2) (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) i).comp
            ((ContinuousLinearMap.fst ℝ (MultiAgentModel.JointSpace 2 2) ℝ).comp
              (ePD.toContinuousLinearMap.comp L_op))) srWitnessW0 := fun i ↦ by
        rw [show (fun w : PrimalDualSpace 2 2 ↦
            (WithLp.ofLp (coldChainKKTMap srWitnessBase srWitnessDDiag w srWitnessP0)).1.ofLp i) =
            fun w ↦ srWitnessAgent0.efficiencyGrad ((WithLp.ofLp w).1.ofLp i) +
              (WithLp.ofLp w).2 • symmMulVec srWitnessSig0 ((WithLp.ofLp w).1.ofLp i) by
          ext w j; rw [(coldChainKKTMap_apply srWitnessBase srWitnessDDiag w srWitnessP0).1]
          change (((pertAgent srWitnessBase srWitnessDDiag srWitnessP0 i).efficiencyGrad
              ((WithLp.ofLp w).1.ofLp i) + (WithLp.ofLp w).2 • symmMulVec
              (pertAgent srWitnessBase srWitnessDDiag srWitnessP0 i).sigma
              ((WithLp.ofLp w).1.ofLp i)).ofLp j) = _; rw [hpert0 i]; rfl]
        have hEG_at : HasFDerivAt srWitnessAgent0.efficiencyGrad
            A_block.toEuclideanLin.toContinuousLinearMap srWitnessX0 := by
          have h := hasFDerivAt_efficiencyGrad_of_eq srWitnessAgent0 srWitnessX0 hSig_symm hH_symm
            (by rw [hN_x0, hD_x0]) hNG_eq_DG (by rw [hD_x0]; norm_num)
          rw [hD_x0] at h; refine h.congr_fderiv ?_
          ext v j; simp only [A_block, srWitnessAgent0, map_smul]; norm_num
        have hsym_lin : HasFDerivAt
            (fun w : PrimalDualSpace 2 2 ↦ symmMulVec srWitnessSig0 ((WithLp.ofLp w).1.ofLp i))
            ((srWitnessSig0 + srWitnessSig0ᵀ).toEuclideanLin.toContinuousLinearMap.comp (projX i))
            srWitnessW0 := by
          rw [show (fun w : PrimalDualSpace 2 2 ↦
              symmMulVec srWitnessSig0 ((WithLp.ofLp w).1.ofLp i)) = fun w ↦
              ((srWitnessSig0 + srWitnessSig0ᵀ).toEuclideanLin.toContinuousLinearMap.comp
                (projX i)) w by ext w j; rw [symmMulVec_apply]; rfl]
          exact ((srWitnessSig0 + srWitnessSig0ᵀ).toEuclideanLin.toContinuousLinearMap.comp
            (projX i)).hasFDerivAt
        refine ((hEG_at.comp srWitnessW0 (projX i).hasFDerivAt).add
          (projMu.hasFDerivAt.smul hsym_lin)).congr_fderiv ?_
        ext v j; have hmu0 : projMu srWitnessW0 = 0 := rfl
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, hmu0, zero_smul, zero_add,
          LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_fst',
          PiLp.proj_apply, L_op, projX, projMu, ePD]; rfl
      exact ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))).symm.hasFDerivAt.comp srWitnessW0
        (hasFDerivAt_pi.mpr hpi)).congr_fderiv (by ext v i j; rfl)
    have hcomp2 : HasFDerivAt (fun w : PrimalDualSpace 2 2 ↦
          (WithLp.ofLp (coldChainKKTMap srWitnessBase srWitnessDDiag w srWitnessP0)).2)
        ((ContinuousLinearMap.snd ℝ (MultiAgentModel.JointSpace 2 2) ℝ).comp
          (ePD.toContinuousLinearMap.comp L_op)) srWitnessW0 := by
      have hq0 := (hasFDerivAt_quadForm srWitnessSig0 srWitnessX0).comp srWitnessW0
        (projX 0).hasFDerivAt
      have hq1 := (hasFDerivAt_quadForm srWitnessSig0 srWitnessX0).comp srWitnessW0
        (projX 1).hasFDerivAt
      rw [show (fun w : PrimalDualSpace 2 2 ↦
          (WithLp.ofLp (coldChainKKTMap srWitnessBase srWitnessDDiag w srWitnessP0)).2) =
          fun w ↦ 22 - ((quadForm srWitnessSig0 ∘ projX 0) w +
            (quadForm srWitnessSig0 ∘ projX 1) w) by
        ext w; rw [(coldChainKKTMap_apply srWitnessBase srWitnessDDiag w srWitnessP0).2,
          Fin.sum_univ_two, hpert0 0, hpert0 1]; rfl]
      refine ((hasFDerivAt_const (22 : ℝ) srWitnessW0).sub (hq0.add hq1)).congr_fderiv ?_
      ext v
      change (0 : ℝ) - (((innerSL ℝ (symmMulVec srWitnessSig0 srWitnessX0)).comp (projX 0)) v +
          ((innerSL ℝ (symmMulVec srWitnessSig0 srWitnessX0)).comp (projX 1)) v) =
        -(∑ i : Fin 2, inner ℝ (symmMulVec srWitnessSig0 srWitnessX0) ((WithLp.ofLp v).1.ofLp i))
      rw [Fin.sum_univ_two, zero_sub]; rfl
    exact (ePD.symm.hasFDerivAt.comp srWitnessW0 (hcomp1.prodMk hcomp2)).congr_fderiv
      (by ext v; rfl)
  have hL_match : ∀ w : PrimalDualSpace 2 2, L_op w = fwd.symm (L_std (fwd w)) := fun w ↦ by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · ext i j
      let yVec : EuclideanSpace ℝ (Fin 4) :=
        A_lin.toEuclideanLin (WithLp.ofLp (fwd w)).1 + M_lin.toEuclideanLin (WithLp.ofLp (fwd w)).2
      have hsym : ∀ r : Fin 2, ((![WithLp.toLp 2 ![yVec.ofLp 0, yVec.ofLp 1],
            WithLp.toLp 2 ![yVec.ofLp 2, yVec.ofLp 3]] i).ofLp r) =
          (if i = 0 then (if r = 0 then yVec.ofLp 0 else yVec.ofLp 1)
           else (if r = 0 then yVec.ofLp 2 else yVec.ofLp 3)) := fun r ↦ by
        fin_cases i <;> fin_cases r <;> rfl
      change ((A_block.toEuclideanLin ((WithLp.ofLp w).1.ofLp i) +
          (WithLp.ofLp w).2 • symmMulVec srWitnessSig0 srWitnessX0).ofLp j) =
        ((![WithLp.toLp 2 ![yVec.ofLp 0, yVec.ofLp 1],
            WithLp.toLp 2 ![yVec.ofLp 2, yVec.ofLp 3]] i).ofLp j)
      rw [hsym j]
      have hfw1 : ∀ k : Fin 4, ((WithLp.ofLp (fwd w)).1).ofLp k =
          ((WithLp.ofLp w).1.ofLp (idx k).1).ofLp (idx k).2 := fun _ ↦ rfl
      have hfw2 : ((WithLp.ofLp (fwd w)).2).ofLp 0 = (WithLp.ofLp w).2 := rfl
      fin_cases i <;> fin_cases j <;> · simp only [yVec, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four,
        Fin.sum_univ_one, hfw1, hfw2, A_lin, M_lin, Matrix.of_apply, idx, zero_mul, add_zero,
        zero_add, show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide]; ring
    · change -(∑ i : Fin 2,
          inner ℝ (symmMulVec srWitnessSig0 srWitnessX0) ((WithLp.ofLp w).1.ofLp i)) =
        ((-M_lin.transpose.toEuclideanLin (WithLp.ofLp (fwd w)).1 +
          (0 : ℝ) ^ 2 • (WithLp.ofLp (fwd w)).2).ofLp 0)
      have hfw1 : ∀ k : Fin 4, ((WithLp.ofLp (fwd w)).1).ofLp k =
          ((WithLp.ofLp w).1.ofLp (idx k).1).ofLp (idx k).2 := fun _ ↦ rfl
      simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, zero_pow,
        Ne.eq_def, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, add_zero,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, M_lin, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_two,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hfw1, idx]; ring
  have hSR : IsStronglyRegularColdChainKKT srWitnessBase srWitnessDDiag K_uncon
      srWitnessW0 srWitnessP0 := by
    let T_pd : PrimalDualSpace 2 2 → PrimalDualSpace 2 2 :=
      fun r ↦ fwd.symm (T_std (fwd (r + L_op srWitnessW0)))
    have hK_eq : ∀ w : PrimalDualSpace 2 2,
        w ∈ K_uncon ↔ fwd w ∈ (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S_dual)) := fun w ↦ by
      simp [K_uncon, S_dual, fwd]
    rw [isStronglyRegularColdChainKKT_iff]
    refine ⟨lam, T_pd, hlam, ?_⟩
    rw [show (fun w ↦ coldChainKKTMap srWitnessBase srWitnessDDiag srWitnessW0 srWitnessP0 +
        fderiv ℝ (fun w' ↦ coldChainKKTMap srWitnessBase srWitnessDDiag w' srWitnessP0)
          srWitnessW0 (w - srWitnessW0)) = fun w ↦ L_op w - L_op srWitnessW0 by
      ext w; rw [hG_w0, zero_add, hL_hasFDeriv.fderiv, map_sub],
      Optimization.isLipschitzVIInverse_iff]
    refine ⟨fun r ↦ ?_, fun r u hu ↦ ?_, fun r₁ r₂ ↦ ?_⟩
    · have hsol := hT_std.sol (fwd (r + L_op srWitnessW0))
      rw [GameTheory.isVariationalInequalitySol_iff] at hsol ⊢
      refine ⟨(hK_eq _).mpr hsol.1, fun w hw ↦ ?_⟩
      have hvi := hsol.2 (fwd w) ((hK_eq w).mp hw)
      have hmap : L_op (T_pd r) - L_op srWitnessW0 - r =
          fwd.symm (L_std (T_std (fwd (r + L_op srWitnessW0))) - fwd (r + L_op srWitnessW0)) := by
        rw [hL_match (T_pd r)]; dsimp only [T_pd]
        rw [fwd.apply_symm_apply, map_sub, fwd.symm_apply_apply]; abel
      rw [hmap, show w - T_pd r = fwd.symm (fwd w - T_std (fwd (r + L_op srWitnessW0))) by
        dsimp only [T_pd]; rw [map_sub, fwd.symm_apply_apply], fwd.symm.inner_map_map]; exact hvi
    · rw [GameTheory.isVariationalInequalitySol_iff] at hu
      have hu_std : GameTheory.IsVariationalInequalitySol
          (WithLp.ofLp ⁻¹' (Set.univ ×ˢ S_dual))
          (fun u' ↦ L_std u' - fwd (r + L_op srWitnessW0)) (fwd u) :=
        ⟨(hK_eq u).mp hu.1, fun y hy ↦ by
          have hvi := hu.2 (fwd.symm y) (by rw [hK_eq, fwd.apply_symm_apply]; exact hy)
          rw [show L_op u - L_op srWitnessW0 - r =
              fwd.symm (L_std (fwd u) - fwd (r + L_op srWitnessW0)) by
            rw [hL_match u, map_sub, fwd.symm_apply_apply]; abel,
            show fwd.symm y - u = fwd.symm (y - fwd u) by rw [map_sub, fwd.symm_apply_apply],
            fwd.symm.inner_map_map] at hvi; exact hvi⟩
      dsimp only [T_pd]; rw [← hT_std.unique hu_std, fwd.symm_apply_apply]
    · dsimp only [T_pd]; rw [← map_sub fwd.symm, fwd.symm.norm_map]
      refine (hT_std.norm_sub_le _ _).trans_eq ?_
      rw [← map_sub fwd,
        show (r₁ + L_op srWitnessW0) - (r₂ + L_op srWitnessW0) = r₁ - r₂ by abel, fwd.norm_map]
  have hpert0_fun : pertAgent srWitnessBase srWitnessDDiag srWitnessP0 = srWitnessBase.agents :=
    funext hpert0
  obtain ⟨r_w0, hrw0_pos, δ0, hδ0_pos, L_μ, hLμ_nn, wStar, hw0, hsol0, huniq0, hlip0, _⟩ :=
    coldChain_primal_dual_lipschitz_stability srWitnessBase srWitnessDDiag hD_p0 h0_uncon hSR
  set r_w : ℝ := min r_w0 (1 / 2)
  have hrw_pos : 0 < r_w := lt_min hrw0_pos (by norm_num)
  have hrw_le0 : r_w ≤ r_w0 := min_le_left _ _
  have hrw_half : r_w ≤ 1 / 2 := min_le_right _ _
  set δ : ℝ := min δ0 (min (r_w / (L_μ + 1)) (1 / 16))
  have hδ_pos : 0 < δ := lt_min hδ0_pos (lt_min (by positivity) (by norm_num))
  have hδ_le : δ ≤ δ0 := min_le_left _ _
  have hδ_rw : δ ≤ r_w / (L_μ + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_16 : δ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hsol_pd : ∀ p ∈ Metric.closedBall srWitnessP0 δ,
      0 < p.1 ∧
      (∀ i, (pertAgent srWitnessBase srWitnessDDiag p i).sigma.PosDef ∧
        IsOneFactorRiskMatrix (pertAgent srWitnessBase srWitnessDDiag p i).sigma ∧
        ((1 / 2 : ℝ) • ((pertAgent srWitnessBase srWitnessDDiag p i).costMat +
          (pertAgent srWitnessBase srWitnessDDiag p i).costMatᵀ)).PosDef ∧
        ((pertAgent srWitnessBase srWitnessDDiag p i).costMat.IsSymm →
          (pertAgent srWitnessBase srWitnessDDiag p i).IsRegular) ∧
        ∀ x ∈ (srWitnessBase.agents i).feasible,
          0 < (pertAgent srWitnessBase srWitnessDDiag p i).costDenominator x) ∧
      wStar p ∈ Metric.closedBall srWitnessW0 r_w ∧
      GameTheory.IsVariationalInequalitySol (coldChainPrimalDualSet srWitnessBase)
        (fun w ↦ coldChainKKTMap srWitnessBase srWitnessDDiag w p) (wStar p) ∧
      MultiAgentModel.IsVariationalEquilibrium
        { agents := pertAgent srWitnessBase srWitnessDDiag p, riskBudget := p.1 }
        (WithLp.ofLp (wStar p)).1 := fun p hp ↦ by
    have hp0 : p ∈ Metric.closedBall srWitnessP0 δ0 :=
      Metric.closedBall_subset_closedBall hδ_le hp
    obtain ⟨_, hvi_uncon⟩ := hsol0 p hp0
    have hp_dist : dist p srWitnessP0 ≤ 1 / 16 := (Metric.mem_closedBall.mp hp).trans hδ_16
    rw [Prod.dist_eq, max_le_iff] at hp_dist
    have hp1_pos : 0 < p.1 := by
      have hR : |p.1 - 22| ≤ 1 / 16 := by simpa [srWitnessP0, Real.dist_eq] using hp_dist.1
      linarith [(abs_le.mp hR).1]
    have hH_dist : dist p.2.2 srWitnessP0.2.2 ≤ 1 / 16 := by
      have h2 := hp_dist.2
      rw [Prod.dist_eq, max_le_iff] at h2
      exact h2.2
    have hparam_i : ∀ i : Fin 2,
        (pertAgent srWitnessBase srWitnessDDiag p i).sigma.PosDef ∧
        IsOneFactorRiskMatrix (pertAgent srWitnessBase srWitnessDDiag p i).sigma ∧
        ((1 / 2 : ℝ) • ((pertAgent srWitnessBase srWitnessDDiag p i).costMat +
          (pertAgent srWitnessBase srWitnessDDiag p i).costMatᵀ)).PosDef ∧
        ((pertAgent srWitnessBase srWitnessDDiag p i).costMat.IsSymm →
          (pertAgent srWitnessBase srWitnessDDiag p i).IsRegular) ∧
        ∀ x ∈ (srWitnessBase.agents i).feasible,
          0 < (pertAgent srWitnessBase srWitnessDDiag p i).costDenominator x := fun i ↦ by
      have hSig_i_pd : (pertAgent srWitnessBase srWitnessDDiag p i).sigma.PosDef := by
        rw [pertAgent_sigma]
        exact oneFactorRiskMatrix_posDef _ (hd_pos i)
      have hSig_i_one : IsOneFactorRiskMatrix
          (pertAgent srWitnessBase srWitnessDDiag p i).sigma := by
        rw [pertAgent_sigma]
        exact ⟨p.2.1 i, srWitnessDDiag i, fun j ↦ (hd_pos i j).le, rfl⟩
      have hH_entry : ∀ a b : Fin 2, |Matrix.of (p.2.2 i) a b - srWitnessH0 a b| ≤ 1 / 16 :=
        fun a b ↦ by
          have hi := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 16)).mp hH_dist i
          have ha := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 16)).mp hi a
          have hb := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 16)).mp ha b
          simpa [srWitnessP0, Real.dist_eq] using hb
      have hS_pd : ((1 / 2 : ℝ) • ((pertAgent srWitnessBase srWitnessDDiag p i).costMat +
          (pertAgent srWitnessBase srWitnessDDiag p i).costMatᵀ)).PosDef := by
        rw [pertAgent_costMat]
        exact perturbed_symm_costMat_posDef (Matrix.of (p.2.2 i)) hH_entry
      have hsym_reg : (pertAgent srWitnessBase srWitnessDDiag p i).costMat.IsSymm →
          (pertAgent srWitnessBase srWitnessDDiag p i).IsRegular := fun hSym ↦ by
        rw [AgentParams.isRegular_iff]
        refine ⟨?_, hSig_i_one⟩
        have hHS : (pertAgent srWitnessBase srWitnessDDiag p i).costMat =
            (1 / 2 : ℝ) • ((pertAgent srWitnessBase srWitnessDDiag p i).costMat +
              (pertAgent srWitnessBase srWitnessDDiag p i).costMatᵀ) := by
          ext a b
          change (pertAgent srWitnessBase srWitnessDDiag p i).costMat a b =
            (1 / 2 : ℝ) * ((pertAgent srWitnessBase srWitnessDDiag p i).costMat a b +
              (pertAgent srWitnessBase srWitnessDDiag p i).costMat b a)
          have := hSym.apply a b
          linarith
        exact hHS ▸ hS_pd
      have hD_pos : ∀ x ∈ (srWitnessBase.agents i).feasible,
          0 < (pertAgent srWitnessBase srWitnessDDiag p i).costDenominator x := fun x _ ↦ by
        rw [AgentParams.costDenominator_apply, pertAgent_denLin, pertAgent_denConst]
        change quadForm (pertAgent srWitnessBase srWitnessDDiag p i).costMat x +
          inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) x + 1 > 0
        rw [inner_zero_left, add_zero]
        have hq_eq : quadForm (pertAgent srWitnessBase srWitnessDDiag p i).costMat x =
            quadForm ((1 / 2 : ℝ) • ((pertAgent srWitnessBase srWitnessDDiag p i).costMat +
              (pertAgent srWitnessBase srWitnessDDiag p i).costMatᵀ)) x := by
          simp only [quadForm_eq_sum, Matrix.smul_apply, Matrix.add_apply,
            Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two]
          ring
        rw [hq_eq]
        linarith [quadForm_nonneg hS_pd.posSemidef x]
      exact ⟨hSig_i_pd, hSig_i_one, hS_pd, hsym_reg, hD_pos⟩
    have hdist_w : ‖wStar p - srWitnessW0‖ ≤ r_w := by
      have h1 := hlip0 p hp0 srWitnessP0 (Metric.mem_closedBall_self hδ0_pos.le)
      rw [hw0] at h1
      have h2 : dist p srWitnessP0 ≤ r_w / (L_μ + 1) :=
        (Metric.mem_closedBall.mp hp).trans hδ_rw
      have h3 : L_μ * dist p srWitnessP0 ≤ (L_μ + 1) * (r_w / (L_μ + 1)) :=
        mul_le_mul (by linarith) h2 dist_nonneg (by positivity)
      have h4 : (L_μ + 1) * (r_w / (L_μ + 1)) = r_w := by
        field_simp [show L_μ + 1 ≠ 0 by linarith]
      linarith
    have hx_mem : ∀ i : Fin 2,
        (WithLp.ofLp (wStar p)).1.ofLp i ∈ polyhedralBox ![2, 2] := fun i ↦ by
      have hcoord : ∀ j : Fin 2,
          |((WithLp.ofLp (wStar p)).1.ofLp i).ofLp j - 1| ≤ 1 / 2 := fun j ↦
        (srWitness_coord_dev_le (wStar p) i j).trans (hdist_w.trans hrw_half)
      rw [mem_polyhedralBox_iff]
      refine ⟨fun j ↦ by linarith [(abs_le.mp (hcoord j)).1], fun j ↦ ?_⟩
      fin_cases j
      · change ((WithLp.ofLp (wStar p)).1.ofLp i).ofLp 0 ≤ 2; linarith [(abs_le.mp (hcoord 0)).2]
      · change ((WithLp.ofLp (wStar p)).1.ofLp i).ofLp 1 ≤ 2; linarith [(abs_le.mp (hcoord 1)).2]
    have hvi_pd : GameTheory.IsVariationalInequalitySol (coldChainPrimalDualSet srWitnessBase)
        (fun w ↦ coldChainKKTMap srWitnessBase srWitnessDDiag w p) (wStar p) :=
      ⟨(mem_coldChainPrimalDualSet_iff srWitnessBase).mpr ⟨hx_mem, hvi_uncon.1⟩,
        fun w hw ↦ hvi_uncon.2 w ((mem_coldChainPrimalDualSet_iff srWitnessBase).mp hw).2⟩
    exact ⟨hp1_pos, hparam_i, hdist_w, hvi_pd, (isVariationalEquilibrium_of_coldChainKKTSol
      srWitnessBase srWitnessDDiag p (wStar p) (fun i j ↦ (hd_pos i j).le) hvi_pd).1⟩
  have hbud_sens : ∀ R' : ℝ, |R' - srWitnessP0.1| ≤ δ →
      |(wStar (R', srWitnessP0.2.1, srWitnessP0.2.2)).ofLp.2 - (wStar srWitnessP0).ofLp.2| ≤
        L_μ * |R' - srWitnessP0.1| := fun R' hR' ↦ by
    let p' : StabilityParam 2 2 := (R', srWitnessP0.2.1, srWitnessP0.2.2)
    have hdist_eq : dist p' srWitnessP0 = |R' - srWitnessP0.1| := by
      simp [p', Prod.dist_eq, Real.dist_eq]
    have hp'_mem : p' ∈ Metric.closedBall srWitnessP0 δ0 := by
      rw [Metric.mem_closedBall, hdist_eq]
      exact hR'.trans hδ_le
    have hnorm_le := hlip0 p' hp'_mem srWitnessP0 (Metric.mem_closedBall_self hδ0_pos.le)
    rw [hdist_eq] at hnorm_le
    have hsq : ((wStar p').ofLp.2 - (wStar srWitnessP0).ofLp.2) ^ 2 ≤
        ‖wStar p' - wStar srWitnessP0‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have hsnd : ‖(wStar p' - wStar srWitnessP0).snd‖ ^ 2 =
          ((wStar p').ofLp.2 - (wStar srWitnessP0).ofLp.2) ^ 2 := by
        change ‖(wStar p').ofLp.2 - (wStar srWitnessP0).ofLp.2‖ ^ 2 = _
        rw [Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖(wStar p' - wStar srWitnessP0).fst‖]
    have habs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at habs
    exact habs.trans hnorm_le
  exact ⟨srWitnessBase, srWitnessDDiag, srWitnessW0, srWitnessP0, r_w, δ, L_μ, wStar,
    hd_pos, hpert0_fun, rfl, by norm_num [srWitnessBase],
    fun _ ↦ ⟨hreg, hnoncomm, hSig_pd, hfeas_ne, hfeas_comp, hfeas_conv, hfeas_nn⟩,
    hSR, hrw_pos, hδ_pos, hLμ_nn, hw0, hsol_pd,
    fun p hp w hw hvi ↦ srWitness_local_unique_on_pd hrw_le0 hrw_half hδ_le huniq0 hp hw hvi,
    fun p₁ hp₁ p₂ hp₂ ↦ hlip0 p₁ (Metric.closedBall_subset_closedBall hδ_le hp₁)
      p₂ (Metric.closedBall_subset_closedBall hδ_le hp₂),
    hbud_sens⟩

end StabilityWitness

end

end Papers.arxiv_2610_36350
