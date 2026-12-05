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

public import Papers.arxiv_2610_36350.VariationalEquilibrium
public import PaperLib.Optimization.NonlinearProgramming.GeneralizedIFT
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Primal–Dual Lipschitz Stability of the Cold-Chain KKT System

This module formalizes primal–dual Lipschitz stability in `\label{ssec:conv-complexity}`
(`\label{thm:stability}`) and `\label{app:proofs}` of `arXiv:2610.36350v2`
(`research_v2.tex`), using standard Lean axioms:

1. **KKT variational mapping and VE bridge (`\label{thm:stability}`)**: `PrimalDualSpace`,
   `StabilityParam`, `pertAgent`, `coldChainPrimalDualSet`, `coldChainKKTMap`,
   `convex_coldChainPrimalDualSet`, and `isVariationalEquilibrium_of_coldChainKKTSol`.
2. **Smoothness and primal–dual Lipschitz stability under strong regularity
   (`\label{thm:stability}`)**: `IsStronglyRegularColdChainKKT`, `contDiffAt_coldChainKKTMap`,
   `primal_dual_lipschitz_stability_of_strongRegularity`, and
   `coldChain_primal_dual_lipschitz_stability`.

(See `StabilityWitness.lean` for the strongly regular `n = 2, d = 2` non-commuting polyhedral
witness and `StabilityCounterexample.lean` for the subregularity vs. local single-valuedness
counterexample.)

## Main declarations

- `Papers.«arxiv-2610.36350».PrimalDualStability`: `PrimalDualSpace`, `StabilityParam`, `pertAgent`,
  `coldChainPrimalDualSet`, `coldChainKKTMap`, `convex_coldChainPrimalDualSet`,
  `isVariationalEquilibrium_of_coldChainKKTSol`, `IsStronglyRegularColdChainKKT`,
  `contDiffAt_coldChainKKTMap`, `primal_dual_lipschitz_stability_of_strongRegularity`,
  `coldChain_primal_dual_lipschitz_stability`.

## Source correspondence

- `\label{thm:stability}`, `\label{app:proofs}`: `coldChainKKTMap`, `coldChainPrimalDualSet`,
  `isVariationalEquilibrium_of_coldChainKKTSol`, `IsStronglyRegularColdChainKKT`,
  `contDiffAt_coldChainKKTMap`, `primal_dual_lipschitz_stability_of_strongRegularity`,
  `coldChain_primal_dual_lipschitz_stability`.
-/

public section

open Filter Set Topology
open scoped Matrix BigOperators NNReal

namespace Papers.arxiv_2610_36350

noncomputable section

section PrimalDualStability

/-- Space of primal–dual pairs `(x, μ) ∈ JointSpace n d × ℝ` with Euclidean `ℓ₂` norm. -/
abbrev PrimalDualSpace (n d : ℕ) := WithLp 2 (MultiAgentModel.JointSpace n d × ℝ)

/-- Perturbation parameter `(R, b, H)` (`\label{thm:stability}`): shared risk budget `R ∈ ℝ`,
thermal loadings `b : Fin n → Fin d → ℝ`, and cost matrices `H : Fin n → Fin d → Fin d → ℝ`. -/
abbrev StabilityParam (n d : ℕ) :=
  ℝ × (Fin n → Fin d → ℝ) × (Fin n → Fin d → Fin d → ℝ)

/-- Perturbed single-agent parameter record from `base` with loading `p.2.1 i` (keeping `dDiag i`)
and cost matrix `Matrix.of (p.2.2 i)`. -/
def pertAgent {n d : ℕ} (base : MultiAgentModel n d) (dDiag : Fin n → Fin d → ℝ)
    (p : StabilityParam n d) (i : Fin n) : AgentParams d :=
  { sigma := oneFactorRiskMatrix (p.2.1 i) (dDiag i), costMat := Matrix.of (p.2.2 i),
    numLin := (base.agents i).numLin, numConst := (base.agents i).numConst,
    denLin := (base.agents i).denLin, denConst := (base.agents i).denConst,
    feasible := (base.agents i).feasible }

/-- Definitional unfolding of `pertAgent`. -/
lemma pertAgent_def {n d : ℕ} (base : MultiAgentModel n d) (dDiag : Fin n → Fin d → ℝ) :
    pertAgent base dDiag = fun p i ↦
      { sigma := oneFactorRiskMatrix (p.2.1 i) (dDiag i), costMat := Matrix.of (p.2.2 i),
        numLin := (base.agents i).numLin, numConst := (base.agents i).numConst,
        denLin := (base.agents i).denLin, denConst := (base.agents i).denConst,
        feasible := (base.agents i).feasible } := by rfl

@[simp, grind =] lemma pertAgent_sigma {n d : ℕ} (base : MultiAgentModel n d)
    (dDiag : Fin n → Fin d → ℝ) (p : StabilityParam n d) (i : Fin n) :
    (pertAgent base dDiag p i).sigma = oneFactorRiskMatrix (p.2.1 i) (dDiag i) := by rfl

@[simp, grind =] lemma pertAgent_costMat {n d : ℕ} (base : MultiAgentModel n d)
    (dDiag : Fin n → Fin d → ℝ) (p : StabilityParam n d) (i : Fin n) :
    (pertAgent base dDiag p i).costMat = Matrix.of (p.2.2 i) := by rfl

@[simp, grind =] lemma pertAgent_numLin {n d : ℕ} (base : MultiAgentModel n d)
    (dDiag : Fin n → Fin d → ℝ) (p : StabilityParam n d) (i : Fin n) :
    (pertAgent base dDiag p i).numLin = (base.agents i).numLin := by rfl

@[simp, grind =] lemma pertAgent_numConst {n d : ℕ} (base : MultiAgentModel n d)
    (dDiag : Fin n → Fin d → ℝ) (p : StabilityParam n d) (i : Fin n) :
    (pertAgent base dDiag p i).numConst = (base.agents i).numConst := by rfl

@[simp, grind =] lemma pertAgent_denLin {n d : ℕ} (base : MultiAgentModel n d)
    (dDiag : Fin n → Fin d → ℝ) (p : StabilityParam n d) (i : Fin n) :
    (pertAgent base dDiag p i).denLin = (base.agents i).denLin := by rfl

@[simp, grind =] lemma pertAgent_denConst {n d : ℕ} (base : MultiAgentModel n d)
    (dDiag : Fin n → Fin d → ℝ) (p : StabilityParam n d) (i : Fin n) :
    (pertAgent base dDiag p i).denConst = (base.agents i).denConst := by rfl

@[simp, grind =] lemma pertAgent_feasible {n d : ℕ} (base : MultiAgentModel n d)
    (dDiag : Fin n → Fin d → ℝ) (p : StabilityParam n d) (i : Fin n) :
    (pertAgent base dDiag p i).feasible = (base.agents i).feasible := by rfl

/-- Primal–dual constraint set `K_pd = (∏_i X_i) × ℝ₊` associated with `base`. -/
def coldChainPrimalDualSet {n d : ℕ} (base : MultiAgentModel n d) : Set (PrimalDualSpace n d) :=
  {w | (∀ i, (WithLp.ofLp w).1.ofLp i ∈ (base.agents i).feasible) ∧ 0 ≤ (WithLp.ofLp w).2}

/-- Definitional unfolding of `coldChainPrimalDualSet`. -/
lemma coldChainPrimalDualSet_def {n d : ℕ} (base : MultiAgentModel n d) :
    coldChainPrimalDualSet base =
      {w | (∀ i, (WithLp.ofLp w).1.ofLp i ∈ (base.agents i).feasible) ∧
        0 ≤ (WithLp.ofLp w).2} := by rfl

@[simp, grind =] lemma mem_coldChainPrimalDualSet_iff {n d : ℕ} (base : MultiAgentModel n d)
    {w : PrimalDualSpace n d} :
    w ∈ coldChainPrimalDualSet base ↔
      (∀ i, (WithLp.ofLp w).1.ofLp i ∈ (base.agents i).feasible) ∧ 0 ≤ (WithLp.ofLp w).2 := by rfl

/-- Convexity of `coldChainPrimalDualSet base` whenever every retailer feasible set is convex. -/
theorem convex_coldChainPrimalDualSet {n d : ℕ} (base : MultiAgentModel n d)
    (hconv : ∀ i, Convex ℝ (base.agents i).feasible) : Convex ℝ (coldChainPrimalDualSet base) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  rw [mem_coldChainPrimalDualSet_iff] at hw₁ hw₂ ⊢
  exact ⟨fun i ↦ hconv i (hw₁.1 i) (hw₂.1 i) ha hb hab,
    add_nonneg (mul_nonneg ha hw₁.2) (mul_nonneg hb hw₂.2)⟩

/-- Coupled cold-chain primal–dual KKT variational mapping `G(w, p)` (`\label{thm:stability}`):
primal block `∇φ_i(x_i) + μ • (Σ_i + Σ_iᵀ) x_i` and dual block `R - ∑ i, x_iᵀ Σ_i(b_i) x_i`. -/
def coldChainKKTMap {n d : ℕ} (base : MultiAgentModel n d) (dDiag : Fin n → Fin d → ℝ)
    (w : PrimalDualSpace n d) (p : StabilityParam n d) : PrimalDualSpace n d :=
  WithLp.toLp 2 (WithLp.toLp 2 fun i ↦
      (pertAgent base dDiag p i).efficiencyGrad ((WithLp.ofLp w).1.ofLp i) +
        (WithLp.ofLp w).2 • symmMulVec (pertAgent base dDiag p i).sigma ((WithLp.ofLp w).1.ofLp i),
    p.1 - ∑ i : Fin n, quadForm (pertAgent base dDiag p i).sigma ((WithLp.ofLp w).1.ofLp i))

/-- Definitional unfolding of `coldChainKKTMap`. -/
lemma coldChainKKTMap_def {n d : ℕ} (base : MultiAgentModel n d) (dDiag : Fin n → Fin d → ℝ) :
    coldChainKKTMap base dDiag = fun w p ↦ WithLp.toLp 2 (WithLp.toLp 2 fun i ↦
      (pertAgent base dDiag p i).efficiencyGrad ((WithLp.ofLp w).1.ofLp i) +
        (WithLp.ofLp w).2 • symmMulVec (pertAgent base dDiag p i).sigma ((WithLp.ofLp w).1.ofLp i),
      p.1 - ∑ i : Fin n,
        quadForm (pertAgent base dDiag p i).sigma ((WithLp.ofLp w).1.ofLp i)) := by rfl

/-- Component-wise evaluation of `coldChainKKTMap`. -/
lemma coldChainKKTMap_apply {n d : ℕ} (base : MultiAgentModel n d) (dDiag : Fin n → Fin d → ℝ)
    (w : PrimalDualSpace n d) (p : StabilityParam n d) :
    (WithLp.ofLp (coldChainKKTMap base dDiag w p)).1 = (WithLp.toLp 2 fun i ↦
        (pertAgent base dDiag p i).efficiencyGrad ((WithLp.ofLp w).1.ofLp i) +
          (WithLp.ofLp w).2 •
            symmMulVec (pertAgent base dDiag p i).sigma ((WithLp.ofLp w).1.ofLp i)) ∧
      (WithLp.ofLp (coldChainKKTMap base dDiag w p)).2 = p.1 - ∑ i : Fin n,
        quadForm (pertAgent base dDiag p i).sigma ((WithLp.ofLp w).1.ofLp i) := ⟨rfl, rfl⟩

/-- **KKT-to-VE bridge (`\label{thm:stability}`)**: any solution `wStar = (xStar, μStar)` of
`VI(coldChainPrimalDualSet base, coldChainKKTMap base dDiag · p)` with `dDiag ≥ 0` yields a
`MultiAgentModel.IsVariationalEquilibrium` `xStar` for `{ agents := pertAgent base dDiag p,
riskBudget := p.1 }`, dual feasibility `0 ≤ μStar`, shared-budget feasibility, and complementary
slackness `μStar * (p.1 - ∑ i, quadForm Σ_i xStar_i) = 0`. -/
theorem isVariationalEquilibrium_of_coldChainKKTSol {n d : ℕ}
    (base : MultiAgentModel n d) (dDiag : Fin n → Fin d → ℝ) (p : StabilityParam n d)
    (wStar : PrimalDualSpace n d) (hd : ∀ i j, 0 ≤ dDiag i j)
    (hsol : GameTheory.IsVariationalInequalitySol (coldChainPrimalDualSet base)
      (fun w ↦ coldChainKKTMap base dDiag w p) wStar) :
    let M : MultiAgentModel n d := { agents := pertAgent base dDiag p, riskBudget := p.1 }
    M.IsVariationalEquilibrium (WithLp.ofLp wStar).1 ∧ 0 ≤ (WithLp.ofLp wStar).2 ∧
      ∑ i : Fin n, quadForm (pertAgent base dDiag p i).sigma ((WithLp.ofLp wStar).1.ofLp i) ≤ p.1 ∧
      (WithLp.ofLp wStar).2 * (p.1 - ∑ i : Fin n,
        quadForm (pertAgent base dDiag p i).sigma ((WithLp.ofLp wStar).1.ofLp i)) = 0 := by
  intro M
  obtain ⟨hw_mem, hvi⟩ := GameTheory.isVariationalInequalitySol_iff.mp hsol
  rw [mem_coldChainPrimalDualSet_iff] at hw_mem
  set xStar := (WithLp.ofLp wStar).1; set μStar := (WithLp.ofLp wStar).2
  set res : ℝ := p.1 - ∑ i : Fin n, quadForm (pertAgent base dDiag p i).sigma (xStar.ofLp i)
  have hG2 : (WithLp.ofLp (coldChainKKTMap base dDiag wStar p)).2 = res :=
    (coldChainKKTMap_apply base dDiag wStar p).2
  have hres_nn : 0 ≤ res := by
    let w' : PrimalDualSpace n d := WithLp.toLp 2 (xStar, μStar + 1)
    have htest := hvi w' ⟨hw_mem.1, by change 0 ≤ μStar + 1; linarith [hw_mem.2]⟩
    rw [WithLp.prod_inner_apply, show (WithLp.ofLp (w' - wStar)).1 = 0 from sub_self xStar,
      show (WithLp.ofLp (w' - wStar)).2 = 1 by change (μStar + 1) - μStar = 1; ring,
      hG2, inner_zero_right, zero_add, RCLike.inner_apply, conj_trivial, one_mul] at htest
    exact htest
  have hcomp : μStar * res = 0 := by
    let w0 : PrimalDualSpace n d := WithLp.toLp 2 (xStar, 0)
    have htest := hvi w0 ⟨hw_mem.1, le_rfl⟩
    rw [WithLp.prod_inner_apply, show (WithLp.ofLp (w0 - wStar)).1 = 0 from sub_self xStar,
      show (WithLp.ofLp (w0 - wStar)).2 = -μStar by change (0 : ℝ) - μStar = -μStar; ring,
      hG2, inner_zero_right, zero_add, RCLike.inner_apply, conj_trivial] at htest
    exact le_antisymm (by linarith) (mul_nonneg hw_mem.2 hres_nn)
  have hbud : ∑ i : Fin n,
      quadForm (pertAgent base dDiag p i).sigma (xStar.ofLp i) ≤ p.1 := by linarith [hres_nn]
  refine ⟨(MultiAgentModel.isVariationalEquilibrium_iff (M := M)).mpr
      ⟨⟨hw_mem.1, ?_⟩, fun y hy ↦ ?_⟩,
    hw_mem.2, hbud, hcomp⟩
  · rw [MultiAgentModel.sharedRiskConstraint_apply, MultiAgentModel.aggregateRisk_apply]
    change ∑ i : Fin n, quadForm (pertAgent base dDiag p i).sigma (xStar.ofLp i) - p.1 ≤ 0
    linarith [hbud]
  · let wy : PrimalDualSpace n d := WithLp.toLp 2 (y, μStar)
    have htest := hvi wy ⟨hy.1, hw_mem.2⟩
    rw [WithLp.prod_inner_apply, show (WithLp.ofLp (wy - wStar)).2 = 0 from sub_self μStar,
      inner_zero_right, add_zero, (coldChainKKTMap_apply base dDiag wStar p).1,
      PiLp.inner_apply] at htest
    have hgrad_sum : inner ℝ (M.pseudoGradient xStar) (y - xStar) + μStar * ∑ i : Fin n,
        inner ℝ (symmMulVec (pertAgent base dDiag p i).sigma (xStar.ofLp i))
          (y.ofLp i - xStar.ofLp i) ≥ 0 := by
      rw [PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      have heq : ∀ i : Fin n, inner ℝ ((M.pseudoGradient xStar).ofLp i) ((y - xStar).ofLp i) +
            μStar * inner ℝ (symmMulVec (pertAgent base dDiag p i).sigma (xStar.ofLp i))
              (y.ofLp i - xStar.ofLp i) =
          inner ℝ ((pertAgent base dDiag p i).efficiencyGrad (xStar.ofLp i) +
            μStar • symmMulVec (pertAgent base dDiag p i).sigma (xStar.ofLp i))
            ((WithLp.ofLp (wy - wStar)).1.ofLp i) := fun i ↦ by
        rw [MultiAgentModel.pseudoGradient_ofLp, inner_add_left, real_inner_smul_left]; rfl
      simpa only [heq] using htest
    have hquad_le : ∀ i : Fin n,
        inner ℝ (symmMulVec (pertAgent base dDiag p i).sigma (xStar.ofLp i))
          (y.ofLp i - xStar.ofLp i) ≤
        quadForm (pertAgent base dDiag p i).sigma (y.ofLp i) -
          quadForm (pertAgent base dDiag p i).sigma (xStar.ofLp i) := fun i ↦ by
      set SigI := (pertAgent base dDiag p i).sigma
      have hsym : SigI.IsSymm := oneFactorRiskMatrix_isSymm (p.2.1 i) (dDiag i)
      have h0 : 0 ≤ quadForm SigI (y.ofLp i - xStar.ofLp i) :=
        quadForm_nonneg (oneFactorRiskMatrix_posSemidef (p.2.1 i) (hd i)) _
      have hcomm : inner ℝ (xStar.ofLp i) (SigI.toEuclideanLin (y.ofLp i)) =
          inner ℝ (SigI.toEuclideanLin (xStar.ofLp i)) (y.ofLp i) := by
        have ht := Matrix.inner_toEuclideanLin_eq_inner_transpose SigI (y.ofLp i) (xStar.ofLp i)
        rw [hsym.eq] at ht
        calc inner ℝ (xStar.ofLp i) (SigI.toEuclideanLin (y.ofLp i))
            = inner ℝ (SigI.toEuclideanLin (y.ofLp i)) (xStar.ofLp i) := real_inner_comm _ _
          _ = inner ℝ (y.ofLp i) (SigI.toEuclideanLin (xStar.ofLp i)) := ht.symm
          _ = inner ℝ (SigI.toEuclideanLin (xStar.ofLp i)) (y.ofLp i) := real_inner_comm _ _
      have hdiff : quadForm SigI (y.ofLp i - xStar.ofLp i) =
          quadForm SigI (y.ofLp i) - 2 * inner ℝ (SigI.toEuclideanLin (xStar.ofLp i)) (y.ofLp i) +
            quadForm SigI (xStar.ofLp i) := by
        simp only [quadForm_apply, map_sub, inner_sub_left, inner_sub_right]
        rw [hcomm, real_inner_comm (y.ofLp i) (SigI.toEuclideanLin (xStar.ofLp i))]; ring
      have hsymv : symmMulVec SigI (xStar.ofLp i) =
          (2 : ℝ) • SigI.toEuclideanLin (xStar.ofLp i) := by
        rw [symmMulVec_apply, hsym.eq, ← two_smul ℝ SigI, map_smul, LinearMap.smul_apply]
      have hqx : inner ℝ (SigI.toEuclideanLin (xStar.ofLp i)) (xStar.ofLp i) =
          quadForm SigI (xStar.ofLp i) := by rw [real_inner_comm, quadForm_apply]
      rw [hsymv, real_inner_smul_left, inner_sub_right, hqx]; linarith
    have hsum_le : ∑ i : Fin n,
        inner ℝ (symmMulVec (pertAgent base dDiag p i).sigma (xStar.ofLp i))
          (y.ofLp i - xStar.ofLp i) ≤
        (∑ i : Fin n, quadForm (pertAgent base dDiag p i).sigma (y.ofLp i)) -
          (∑ i : Fin n, quadForm (pertAgent base dDiag p i).sigma (xStar.ofLp i)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun i _ ↦ hquad_le i
    have hy_bud : ∑ i : Fin n, quadForm (pertAgent base dDiag p i).sigma (y.ofLp i) ≤ p.1 := by
      have h2 := hy.2
      rw [MultiAgentModel.sharedRiskConstraint_apply, MultiAgentModel.aggregateRisk_apply] at h2
      change ∑ i : Fin n, quadForm (pertAgent base dDiag p i).sigma (y.ofLp i) - p.1 ≤ 0 at h2
      linarith
    have hmul_le : μStar * ∑ i : Fin n,
        inner ℝ (symmMulVec (pertAgent base dDiag p i).sigma (xStar.ofLp i))
          (y.ofLp i - xStar.ofLp i) ≤ 0 :=
      (mul_le_mul_of_nonneg_left hsum_le hw_mem.2).trans
        ((mul_le_mul_of_nonneg_left (by linarith [hy_bud]) hw_mem.2).trans_eq hcomp)
    linarith

/-- Robinson's strong regularity of the linearized KKT variational inequality at `(w₀, p₀)`:
`w ↦ G(w₀, p₀) + D_w G(w₀, p₀)(w - w₀)` admits a `lam`-Lipschitz VI inverse on `K_pd`. -/
def IsStronglyRegularColdChainKKT {n d : ℕ} (base : MultiAgentModel n d)
    (dDiag : Fin n → Fin d → ℝ) (K_pd : Set (PrimalDualSpace n d))
    (w₀ : PrimalDualSpace n d) (p₀ : StabilityParam n d) : Prop :=
  ∃ (lam : ℝ) (T : PrimalDualSpace n d → PrimalDualSpace n d), 0 < lam ∧
    Optimization.IsLipschitzVIInverse K_pd (fun w ↦ coldChainKKTMap base dDiag w₀ p₀ +
      fderiv ℝ (fun w' ↦ coldChainKKTMap base dDiag w' p₀) w₀ (w - w₀)) lam T

/-- Definitional unfolding of `IsStronglyRegularColdChainKKT`. -/
lemma isStronglyRegularColdChainKKT_def {n d : ℕ} (base : MultiAgentModel n d)
    (dDiag : Fin n → Fin d → ℝ) (K_pd : Set (PrimalDualSpace n d))
    (w₀ : PrimalDualSpace n d) (p₀ : StabilityParam n d) :
    IsStronglyRegularColdChainKKT base dDiag K_pd w₀ p₀ =
      (∃ (lam : ℝ) (T : PrimalDualSpace n d → PrimalDualSpace n d), 0 < lam ∧
        Optimization.IsLipschitzVIInverse K_pd (fun w ↦ coldChainKKTMap base dDiag w₀ p₀ +
          fderiv ℝ (fun w' ↦ coldChainKKTMap base dDiag w' p₀) w₀ (w - w₀)) lam T) := by rfl

@[simp, grind =] lemma isStronglyRegularColdChainKKT_iff {n d : ℕ} (base : MultiAgentModel n d)
    (dDiag : Fin n → Fin d → ℝ) (K_pd : Set (PrimalDualSpace n d))
    (w₀ : PrimalDualSpace n d) (p₀ : StabilityParam n d) :
    IsStronglyRegularColdChainKKT base dDiag K_pd w₀ p₀ ↔
      ∃ (lam : ℝ) (T : PrimalDualSpace n d → PrimalDualSpace n d), 0 < lam ∧
        Optimization.IsLipschitzVIInverse K_pd (fun w ↦ coldChainKKTMap base dDiag w₀ p₀ +
          fderiv ℝ (fun w' ↦ coldChainKKTMap base dDiag w' p₀) w₀ (w - w₀)) lam T := by rfl

private lemma contDiffAt_proj_x {n d : ℕ} (i : Fin n) (j : Fin d)
    (z : PrimalDualSpace n d × StabilityParam n d) :
    ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦
      ((WithLp.ofLp u.1).1.ofLp i).ofLp j) z :=
  (contDiffAt_piLp_apply (p := 2) (i := j)).comp z
    ((contDiffAt_piLp_apply (p := 2) (i := i)).comp z
      (contDiff_fst.contDiffAt.comp z (WithLp.contDiff_ofLp.contDiffAt.comp z contDiffAt_fst)))

private lemma contDiffAt_proj_b {n d : ℕ} (i : Fin n) (j : Fin d)
    (z : PrimalDualSpace n d × StabilityParam n d) :
    ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦ u.2.2.1 i j) z :=
  ContinuousLinearMap.contDiff
    { toFun := fun u : PrimalDualSpace n d × StabilityParam n d ↦ u.2.2.1 i j,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_fst.comp (continuous_snd.comp continuous_snd))) } |>.contDiffAt

private lemma contDiffAt_proj_H {n d : ℕ} (i : Fin n) (j k : Fin d)
    (z : PrimalDualSpace n d × StabilityParam n d) :
    ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦ u.2.2.2 i j k) z :=
  ContinuousLinearMap.contDiff
    { toFun := fun u : PrimalDualSpace n d × StabilityParam n d ↦ u.2.2.2 i j k,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply k).comp ((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))) } |>.contDiffAt

private lemma contDiffAt_sigma_entry {n d : ℕ} (dDiag : Fin n → Fin d → ℝ)
    (i : Fin n) (j k : Fin d) (z : PrimalDualSpace n d × StabilityParam n d) :
    ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦
      oneFactorRiskMatrix (u.2.2.1 i) (dDiag i) j k) z := by
  rw [show (fun u : PrimalDualSpace n d × StabilityParam n d ↦
      oneFactorRiskMatrix (u.2.2.1 i) (dDiag i) j k) =
      fun u ↦ u.2.2.1 i j * u.2.2.1 i k + Matrix.diagonal (dDiag i) j k from
    funext fun u ↦ oneFactorRiskMatrix_apply (u.2.2.1 i) (dDiag i) j k]
  exact ((contDiffAt_proj_b i j z).mul (contDiffAt_proj_b i k z)).add contDiffAt_const

private lemma contDiffAt_quadForm_sigma {n d : ℕ} (dDiag : Fin n → Fin d → ℝ)
    (i : Fin n) (z : PrimalDualSpace n d × StabilityParam n d) :
    ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦
      quadForm (oneFactorRiskMatrix (u.2.2.1 i) (dDiag i)) ((WithLp.ofLp u.1).1.ofLp i)) z := by
  rw [show (fun u : PrimalDualSpace n d × StabilityParam n d ↦
      quadForm (oneFactorRiskMatrix (u.2.2.1 i) (dDiag i)) ((WithLp.ofLp u.1).1.ofLp i)) =
      fun u ↦ ∑ j : Fin d, ∑ k : Fin d,
        ((WithLp.ofLp u.1).1.ofLp i).ofLp j * oneFactorRiskMatrix (u.2.2.1 i) (dDiag i) j k *
          ((WithLp.ofLp u.1).1.ofLp i).ofLp k from funext fun _ ↦ quadForm_eq_sum _ _]
  exact ContDiffAt.sum fun j _ ↦ ContDiffAt.sum fun k _ ↦
    ((contDiffAt_proj_x i j z).mul (contDiffAt_sigma_entry dDiag i j k z)).mul
      (contDiffAt_proj_x i k z)

private lemma contDiffAt_symmMulVec_sigma_coord {n d : ℕ} (dDiag : Fin n → Fin d → ℝ)
    (i : Fin n) (j : Fin d) (z : PrimalDualSpace n d × StabilityParam n d) :
    ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦
      (symmMulVec (oneFactorRiskMatrix (u.2.2.1 i) (dDiag i))
        ((WithLp.ofLp u.1).1.ofLp i)).ofLp j) z := by
  rw [show (fun u : PrimalDualSpace n d × StabilityParam n d ↦
      (symmMulVec (oneFactorRiskMatrix (u.2.2.1 i) (dDiag i))
        ((WithLp.ofLp u.1).1.ofLp i)).ofLp j) = fun u ↦ ∑ k : Fin d,
        (oneFactorRiskMatrix (u.2.2.1 i) (dDiag i) j k +
          oneFactorRiskMatrix (u.2.2.1 i) (dDiag i) k j) *
          ((WithLp.ofLp u.1).1.ofLp i).ofLp k by
    ext u; rw [symmMulVec_apply]; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.transpose_apply]]
  exact ContDiffAt.sum fun k _ ↦
    ((contDiffAt_sigma_entry dDiag i j k z).add (contDiffAt_sigma_entry dDiag i k j z)).mul
      (contDiffAt_proj_x i k z)

/-- **Joint `C²` smoothness of the KKT map (`\label{thm:stability}`)**: whenever every agent's cost
denominator `D_i(x_{0,i})` is nonzero at `(w₀, p₀)`, `Function.uncurry (coldChainKKTMap base dDiag)`
is twice continuously differentiable at `(w₀, p₀)`. -/
theorem contDiffAt_coldChainKKTMap {n d : ℕ} (base : MultiAgentModel n d)
    (dDiag : Fin n → Fin d → ℝ) (w₀ : PrimalDualSpace n d) (p₀ : StabilityParam n d)
    (hD : ∀ i : Fin n,
      (pertAgent base dDiag p₀ i).costDenominator ((WithLp.ofLp w₀).1.ofLp i) ≠ 0) :
    ContDiffAt ℝ 2 (Function.uncurry (coldChainKKTMap base dDiag)) (w₀, p₀) := by
  have hlin : ∀ (v : EuclideanSpace ℝ (Fin d)) (i : Fin n),
      ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦
        inner ℝ v ((WithLp.ofLp u.1).1.ofLp i)) (w₀, p₀) := fun v i ↦ by
    rw [show (fun u : PrimalDualSpace n d × StabilityParam n d ↦
        inner ℝ v ((WithLp.ofLp u.1).1.ofLp i)) = fun u ↦
        ∑ j : Fin d, ((WithLp.ofLp u.1).1.ofLp i).ofLp j * v.ofLp j from
      funext fun _ ↦ by simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]]
    exact ContDiffAt.sum fun j _ ↦ (contDiffAt_proj_x i j (w₀, p₀)).mul contDiffAt_const
  have h1 : ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦
      (WithLp.ofLp (coldChainKKTMap base dDiag u.1 u.2)).1) (w₀, p₀) := by
    rw [contDiffAt_piLp]; intro i; rw [contDiffAt_piLp]; intro j
    have hN : ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦
        (pertAgent base dDiag u.2 i).riskNumerator ((WithLp.ofLp u.1).1.ofLp i)) (w₀, p₀) := by
      rw [show (fun u : PrimalDualSpace n d × StabilityParam n d ↦
          (pertAgent base dDiag u.2 i).riskNumerator ((WithLp.ofLp u.1).1.ofLp i)) =
          fun u ↦ quadForm (oneFactorRiskMatrix (u.2.2.1 i) (dDiag i))
            ((WithLp.ofLp u.1).1.ofLp i) + inner ℝ (base.agents i).numLin
            ((WithLp.ofLp u.1).1.ofLp i) + (base.agents i).numConst from
        funext fun _ ↦ AgentParams.riskNumerator_apply _ _]
      exact ((contDiffAt_quadForm_sigma dDiag i (w₀, p₀)).add
        (hlin (base.agents i).numLin i)).add contDiffAt_const
    have hDen : ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦
        (pertAgent base dDiag u.2 i).costDenominator ((WithLp.ofLp u.1).1.ofLp i)) (w₀, p₀) := by
      rw [show (fun u : PrimalDualSpace n d × StabilityParam n d ↦
          (pertAgent base dDiag u.2 i).costDenominator ((WithLp.ofLp u.1).1.ofLp i)) =
          fun u ↦ (∑ k : Fin d, ∑ l : Fin d, ((WithLp.ofLp u.1).1.ofLp i).ofLp k *
            u.2.2.2 i k l * ((WithLp.ofLp u.1).1.ofLp i).ofLp l) +
            inner ℝ (base.agents i).denLin ((WithLp.ofLp u.1).1.ofLp i) +
            (base.agents i).denConst from funext fun u ↦ by
        rw [AgentParams.costDenominator_apply, quadForm_eq_sum]; rfl]
      exact ((ContDiffAt.sum fun k _ ↦ ContDiffAt.sum fun l _ ↦
        ((contDiffAt_proj_x i k (w₀, p₀)).mul (contDiffAt_proj_H i k l (w₀, p₀))).mul
          (contDiffAt_proj_x i l (w₀, p₀))).add
        (hlin (base.agents i).denLin i)).add contDiffAt_const
    have hNG : ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦
        ((pertAgent base dDiag u.2 i).numGrad ((WithLp.ofLp u.1).1.ofLp i)).ofLp j) (w₀, p₀) := by
      rw [show (fun u : PrimalDualSpace n d × StabilityParam n d ↦
          ((pertAgent base dDiag u.2 i).numGrad ((WithLp.ofLp u.1).1.ofLp i)).ofLp j) =
          fun u ↦ (symmMulVec (oneFactorRiskMatrix (u.2.2.1 i) (dDiag i))
            ((WithLp.ofLp u.1).1.ofLp i)).ofLp j + (base.agents i).numLin.ofLp j from
        funext fun _ ↦ by rw [AgentParams.numGrad_apply, PiLp.add_apply]; rfl]
      exact (contDiffAt_symmMulVec_sigma_coord dDiag i j (w₀, p₀)).add contDiffAt_const
    have hDG : ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦
        ((pertAgent base dDiag u.2 i).denGrad ((WithLp.ofLp u.1).1.ofLp i)).ofLp j) (w₀, p₀) := by
      rw [show (fun u : PrimalDualSpace n d × StabilityParam n d ↦
          ((pertAgent base dDiag u.2 i).denGrad ((WithLp.ofLp u.1).1.ofLp i)).ofLp j) =
          fun u ↦ (∑ k : Fin d, (u.2.2.2 i j k + u.2.2.2 i k j) *
            ((WithLp.ofLp u.1).1.ofLp i).ofLp k) + (base.agents i).denLin.ofLp j from
        funext fun u ↦ by
          rw [AgentParams.denGrad_apply, PiLp.add_apply, symmMulVec_apply]
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            Matrix.add_apply, Matrix.transpose_apply]; rfl]
      exact (ContDiffAt.sum fun k _ ↦ ((contDiffAt_proj_H i j k (w₀, p₀)).add
        (contDiffAt_proj_H i k j (w₀, p₀))).mul
        (contDiffAt_proj_x i k (w₀, p₀))).add contDiffAt_const
    rw [show (fun u : PrimalDualSpace n d × StabilityParam n d ↦
        ((WithLp.ofLp (coldChainKKTMap base dDiag u.1 u.2)).1.ofLp i).ofLp j) = fun u ↦
        ((pertAgent base dDiag u.2 i).costDenominator ((WithLp.ofLp u.1).1.ofLp i) ^ 2)⁻¹ *
          ((pertAgent base dDiag u.2 i).costDenominator ((WithLp.ofLp u.1).1.ofLp i) *
            ((pertAgent base dDiag u.2 i).numGrad ((WithLp.ofLp u.1).1.ofLp i)).ofLp j -
          (pertAgent base dDiag u.2 i).riskNumerator ((WithLp.ofLp u.1).1.ofLp i) *
            ((pertAgent base dDiag u.2 i).denGrad ((WithLp.ofLp u.1).1.ofLp i)).ofLp j) +
        (WithLp.ofLp u.1).2 * (symmMulVec (oneFactorRiskMatrix (u.2.2.1 i) (dDiag i))
          ((WithLp.ofLp u.1).1.ofLp i)).ofLp j by
      ext u; rw [(coldChainKKTMap_apply base dDiag u.1 u.2).1]
      change (((pertAgent base dDiag u.2 i).efficiencyGrad ((WithLp.ofLp u.1).1.ofLp i) +
        (WithLp.ofLp u.1).2 • symmMulVec (pertAgent base dDiag u.2 i).sigma
          ((WithLp.ofLp u.1).1.ofLp i)).ofLp j) = _
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, AgentParams.efficiencyGrad_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, pertAgent_sigma]]
    have hmu : ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦
        (WithLp.ofLp u.1).2) (w₀, p₀) :=
      contDiff_snd.contDiffAt.comp (w₀, p₀)
        (WithLp.contDiff_ofLp.contDiffAt.comp (w₀, p₀) contDiffAt_fst)
    exact (((hDen.pow 2).inv (pow_ne_zero 2 (hD i))).mul ((hDen.mul hNG).sub (hN.mul hDG))).add
      (hmu.mul (contDiffAt_symmMulVec_sigma_coord dDiag i j (w₀, p₀)))
  have h2 : ContDiffAt ℝ 2 (fun u : PrimalDualSpace n d × StabilityParam n d ↦
      (WithLp.ofLp (coldChainKKTMap base dDiag u.1 u.2)).2) (w₀, p₀) := by
    rw [show (fun u : PrimalDualSpace n d × StabilityParam n d ↦
        (WithLp.ofLp (coldChainKKTMap base dDiag u.1 u.2)).2) = fun u ↦ u.2.1 - ∑ i : Fin n,
        quadForm (oneFactorRiskMatrix (u.2.2.1 i) (dDiag i)) ((WithLp.ofLp u.1).1.ofLp i) from
      funext fun u ↦ (coldChainKKTMap_apply base dDiag u.1 u.2).2]
    exact (contDiff_fst.contDiffAt.comp (w₀, p₀) contDiffAt_snd).sub
      (ContDiffAt.sum fun i _ ↦ contDiffAt_quadForm_sigma dDiag i (w₀, p₀))
  exact (WithLp.contDiff_toLp (p := 2) (𝕜 := ℝ)
    (E := MultiAgentModel.JointSpace n d) (F := ℝ) (n := 2)).contDiffAt.comp (w₀, p₀) (h1.prodMk h2)

/-- **Primal–dual Lipschitz stability under strong regularity (`\label{thm:stability}`)**:
abstract strong-regularity stability theorem producing a locally unique, two-point Lipschitz
primal–dual solution map `wStar` and the risk-budget multiplier sensitivity bound. -/
theorem primal_dual_lipschitz_stability_of_strongRegularity {n d : ℕ}
    {K_pd : Set (PrimalDualSpace n d)}
    {G : PrimalDualSpace n d → StabilityParam n d → PrimalDualSpace n d}
    {L T : PrimalDualSpace n d → PrimalDualSpace n d}
    {w₀ : PrimalDualSpace n d} {p₀ : StabilityParam n d} {r_w r_p lam κ L_p : ℝ}
    (hrw : 0 < r_w) (hrp : 0 < r_p) (hlam : 0 < lam) (hκ : 0 ≤ κ)
    (hcontr : lam * κ < 1) (hLp : 0 ≤ L_p)
    (h0 : GameTheory.IsVariationalInequalitySol K_pd (fun w ↦ G w p₀) w₀)
    (hT : Optimization.IsLipschitzVIInverse K_pd L lam T)
    (hrem : ∀ p ∈ Metric.closedBall p₀ r_p,
      ∀ w₁ ∈ Metric.closedBall w₀ r_w, ∀ w₂ ∈ Metric.closedBall w₀ r_w,
        ‖(G w₁ p - L w₁) - (G w₂ p - L w₂)‖ ≤ κ * ‖w₁ - w₂‖)
    (hGp : ∀ w ∈ Metric.closedBall w₀ r_w,
      ∀ p₁ ∈ Metric.closedBall p₀ r_p, ∀ p₂ ∈ Metric.closedBall p₀ r_p,
        ‖G w p₁ - G w p₂‖ ≤ L_p * dist p₁ p₂) :
    ∃ δ > 0, ∃ L_μ ≥ 0, ∃ wStar : StabilityParam n d → PrimalDualSpace n d,
      wStar p₀ = w₀ ∧
      (∀ p ∈ Metric.closedBall p₀ δ, wStar p ∈ Metric.closedBall w₀ r_w ∧
        GameTheory.IsVariationalInequalitySol K_pd (fun w ↦ G w p) (wStar p)) ∧
      (∀ p ∈ Metric.closedBall p₀ δ, ∀ w ∈ Metric.closedBall w₀ r_w,
        GameTheory.IsVariationalInequalitySol K_pd (fun w' ↦ G w' p) w → w = wStar p) ∧
      (∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
        ‖wStar p₁ - wStar p₂‖ ≤ L_μ * dist p₁ p₂) ∧
      (∀ R' : ℝ, |R' - p₀.1| ≤ δ →
        |(wStar (R', p₀.2.1, p₀.2.2)).ofLp.2 - (wStar p₀).ofLp.2| ≤ L_μ * |R' - p₀.1|) := by
  obtain ⟨δ, hδ_pos, _, wStar, hw0, hsol, huniq, _, hlip⟩ :=
    Optimization.exists_implicit_vi_sol_of_strongRegularity hrw hrp hlam hκ hcontr hLp h0 hT
      hrem hGp
  set L_μ : ℝ := lam * L_p / (1 - lam * κ)
  have hLμ_nn : 0 ≤ L_μ := div_nonneg (mul_nonneg hlam.le hLp) (sub_pos.mpr hcontr).le
  refine ⟨δ, hδ_pos, L_μ, hLμ_nn, wStar, hw0, hsol, huniq, hlip, fun R' hR' ↦ ?_⟩
  let p' : StabilityParam n d := (R', p₀.2.1, p₀.2.2)
  have hdist_eq : dist p' p₀ = |R' - p₀.1| := by simp [p', Prod.dist_eq, Real.dist_eq]
  have hnorm_le := hlip p' (by rw [Metric.mem_closedBall, hdist_eq]; exact hR') p₀
    (Metric.mem_closedBall_self hδ_pos.le)
  rw [hdist_eq] at hnorm_le
  have hsq : ((wStar p').ofLp.2 - (wStar p₀).ofLp.2) ^ 2 ≤ ‖wStar p' - wStar p₀‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hsnd : ‖(wStar p' - wStar p₀).snd‖ ^ 2 = ((wStar p').ofLp.2 - (wStar p₀).ofLp.2) ^ 2 := by
      change ‖(wStar p').ofLp.2 - (wStar p₀).ofLp.2‖ ^ 2 = _; rw [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ‖(wStar p' - wStar p₀).fst‖]
  have habs := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at habs; exact habs.trans hnorm_le

private lemma hasFDerivAt_prodMk_const_right {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : E) (y : F) : HasFDerivAt (fun x' : E ↦ (x', y)) (ContinuousLinearMap.inl ℝ E F) x := by
  simpa [show (fun x' : E ↦ ContinuousLinearMap.inl ℝ E F x' + ((0 : E), y)) = fun x' ↦ (x', y) by
    ext x' <;> simp] using
    ((ContinuousLinearMap.inl ℝ E F).hasFDerivAt (x := x)).add_const ((0 : E), y)

private lemma hasFDerivAt_prodMk_const_left {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : E) (y : F) : HasFDerivAt (fun y' : F ↦ (x, y')) (ContinuousLinearMap.inr ℝ E F) y := by
  simpa [show (fun y' : F ↦ ContinuousLinearMap.inr ℝ E F y' + (x, (0 : F))) = fun y' ↦ (x, y') by
    ext y' <;> simp] using
    ((ContinuousLinearMap.inr ℝ E F).hasFDerivAt (x := y)).add_const (x, (0 : F))

private lemma exists_lip_rem_and_param_of_contDiffAt_one {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : E → P → E} {w₀ : E} {p₀ : P} {ε : ℝ}
    (hC1 : ContDiffAt ℝ 1 (Function.uncurry G) (w₀, p₀)) (hε : 0 < ε) :
    ∃ r > 0, ∃ L_p ≥ 0,
      (∀ p ∈ Metric.closedBall p₀ r, ∀ w₁ ∈ Metric.closedBall w₀ r, ∀ w₂ ∈ Metric.closedBall w₀ r,
        ‖(G w₁ p - (G w₀ p₀ + fderiv ℝ (fun w' ↦ G w' p₀) w₀ (w₁ - w₀))) -
          (G w₂ p - (G w₀ p₀ + fderiv ℝ (fun w' ↦ G w' p₀) w₀ (w₂ - w₀)))‖ ≤ ε * ‖w₁ - w₂‖) ∧
      (∀ w ∈ Metric.closedBall w₀ r, ∀ p₁ ∈ Metric.closedBall p₀ r, ∀ p₂ ∈ Metric.closedBall p₀ r,
        ‖G w p₁ - G w p₂‖ ≤ L_p * dist p₁ p₂) := by
  let Gunc : E × P → E := Function.uncurry G
  have hcont_fd : ContinuousAt (fderiv ℝ Gunc) (w₀, p₀) := hC1.continuousAt_fderiv (by norm_num)
  have hev_diff : ∀ᶠ z in 𝓝 (w₀, p₀), DifferentiableAt ℝ Gunc z :=
    (hC1.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hev_close : ∀ᶠ z in 𝓝 (w₀, p₀), ‖fderiv ℝ Gunc z - fderiv ℝ Gunc (w₀, p₀)‖ ≤ ε :=
    (Metric.tendsto_nhds.mp hcont_fd.tendsto ε hε).mono fun z hz ↦ by
      rw [dist_eq_norm] at hz; exact hz.le
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.mem_nhds_iff.mp (hev_diff.and hev_close)
  set r : ℝ := r0 / 2; have hr_pos : 0 < r := half_pos hr0_pos
  have hball_sub : ∀ w ∈ Metric.closedBall w₀ r, ∀ p ∈ Metric.closedBall p₀ r,
      (w, p) ∈ Metric.ball (w₀, p₀) r0 := fun w hw p hp ↦ by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; rw [Metric.mem_closedBall] at hw hp
    exact ⟨lt_of_le_of_lt hw (by dsimp [r]; linarith), lt_of_le_of_lt hp (by dsimp [r]; linarith)⟩
  set Jw0 : E →L[ℝ] E := fderiv ℝ (fun w' ↦ G w' p₀) w₀
  have hG0 : HasFDerivAt Gunc (fderiv ℝ Gunc (w₀, p₀)) (w₀, p₀) :=
    (hr0_sub (Metric.mem_ball_self hr0_pos)).1.hasFDerivAt
  have hJw0_eq : Jw0 = (fderiv ℝ Gunc (w₀, p₀)).comp (ContinuousLinearMap.inl ℝ E P) := by
    have hc := hG0.comp w₀ (hasFDerivAt_prodMk_const_right w₀ p₀)
    simpa only [Jw0, Gunc, Function.comp_def, Function.uncurry_apply_pair] using hc.fderiv
  have hinl : ‖ContinuousLinearMap.inl ℝ E P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]
  have hinr : ‖ContinuousLinearMap.inr ℝ E P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [Prod.norm_def]
  set L_p : ℝ := ‖fderiv ℝ Gunc (w₀, p₀)‖ + ε
  have hLp_nn : 0 ≤ L_p := add_nonneg (norm_nonneg _) hε.le
  refine ⟨r, hr_pos, L_p, hLp_nn, fun p hp w₁ hw₁ w₂ hw₂ ↦ ?_, fun w hw p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  · let f : E → E := fun w ↦ G w p - (G w₀ p₀ + Jw0 (w - w₀))
    have hf_has : ∀ w ∈ Metric.closedBall w₀ r, HasFDerivAt f
        ((fderiv ℝ Gunc (w, p)).comp (ContinuousLinearMap.inl ℝ E P) - Jw0) w := fun w hw ↦ by
      have hG_z : HasFDerivAt Gunc (fderiv ℝ Gunc (w, p)) (w, p) :=
        (hr0_sub (hball_sub w hw p hp)).1.hasFDerivAt
      have hG_wp : HasFDerivAt (Gunc ∘ fun w' ↦ (w', p))
          ((fderiv ℝ Gunc (w, p)).comp (ContinuousLinearMap.inl ℝ E P)) w :=
        hG_z.comp w (hasFDerivAt_prodMk_const_right w p)
      have hL_w : HasFDerivAt (fun w' ↦ G w₀ p₀ + Jw0 (w' - w₀)) Jw0 w := by
        rw [show (fun w' ↦ G w₀ p₀ + Jw0 (w' - w₀)) = fun w' ↦ Jw0 w' + (G w₀ p₀ - Jw0 w₀) by
          ext w'; rw [map_sub]; abel]
        exact Jw0.hasFDerivAt.add_const _
      exact hG_wp.sub hL_w
    have hf_bound : ∀ w ∈ Metric.closedBall w₀ r, ‖fderiv ℝ f w‖ ≤ ε := fun w hw ↦ by
      rw [(hf_has w hw).fderiv, hJw0_eq, show
        (fderiv ℝ Gunc (w, p)).comp (ContinuousLinearMap.inl ℝ E P) -
        (fderiv ℝ Gunc (w₀, p₀)).comp (ContinuousLinearMap.inl ℝ E P) =
        (fderiv ℝ Gunc (w, p) - fderiv ℝ Gunc (w₀, p₀)).comp (ContinuousLinearMap.inl ℝ E P) by
          ext v; simp]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul (hr0_sub (hball_sub w hw p hp)).2 hinl (norm_nonneg _) hε.le).trans_eq
          (mul_one ε))
    exact (convex_closedBall w₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hf_has w hw).differentiableAt) hf_bound hw₂ hw₁
  · let g : P → E := Gunc ∘ fun p' ↦ (w, p')
    have hg_has : ∀ p ∈ Metric.closedBall p₀ r,
        HasFDerivAt g ((fderiv ℝ Gunc (w, p)).comp (ContinuousLinearMap.inr ℝ E P)) p := fun p hp ↦
      have hG_z : HasFDerivAt Gunc (fderiv ℝ Gunc (w, p)) (w, p) :=
        (hr0_sub (hball_sub w hw p hp)).1.hasFDerivAt
      hG_z.comp p (hasFDerivAt_prodMk_const_left w p)
    have hg_bound : ∀ p ∈ Metric.closedBall p₀ r, ‖fderiv ℝ g p‖ ≤ L_p := fun p hp ↦ by
      rw [(hg_has p hp).fderiv]
      have hfd_le : ‖fderiv ℝ Gunc (w, p)‖ ≤ L_p := by
        have htri : ‖fderiv ℝ Gunc (w, p)‖ ≤
            ‖fderiv ℝ Gunc (w, p) - fderiv ℝ Gunc (w₀, p₀)‖ + ‖fderiv ℝ Gunc (w₀, p₀)‖ := by
          simpa only [sub_add_cancel] using
            norm_add_le (fderiv ℝ Gunc (w, p) - fderiv ℝ Gunc (w₀, p₀)) (fderiv ℝ Gunc (w₀, p₀))
        linarith [(hr0_sub (hball_sub w hw p hp)).2]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hfd_le hinr (norm_nonneg _) hLp_nn).trans_eq (mul_one L_p))
    simpa only [g, Function.comp_apply, Function.uncurry_apply_pair, Gunc, dist_eq_norm] using
      (convex_closedBall p₀ r).norm_image_sub_le_of_norm_fderiv_le
        (fun p hp ↦ (hg_has p hp).differentiableAt) hg_bound hp₂ hp₁

/-- **KKT primal–dual Lipschitz stability (`\label{thm:stability}`)**: assuming only nonzero agent
cost denominators at `(w₀, p₀)`, stationarity `w₀` of `VI(K_pd, coldChainKKTMap base dDiag · p₀)`,
and Robinson strong regularity `IsStronglyRegularColdChainKKT base dDiag K_pd w₀ p₀`, the KKT
variational inequality admits a locally unique, two-point Lipschitz primal–dual solution map `wStar`
on a neighborhood of `p₀`, together with the risk-budget multiplier sensitivity bound. -/
theorem coldChain_primal_dual_lipschitz_stability {n d : ℕ}
    (base : MultiAgentModel n d) (dDiag : Fin n → Fin d → ℝ)
    {K_pd : Set (PrimalDualSpace n d)} {w₀ : PrimalDualSpace n d} {p₀ : StabilityParam n d}
    (hD : ∀ i : Fin n,
      (pertAgent base dDiag p₀ i).costDenominator ((WithLp.ofLp w₀).1.ofLp i) ≠ 0)
    (h0 : GameTheory.IsVariationalInequalitySol K_pd (fun w ↦ coldChainKKTMap base dDiag w p₀) w₀)
    (hSR : IsStronglyRegularColdChainKKT base dDiag K_pd w₀ p₀) :
    ∃ r_w > 0, ∃ δ > 0, ∃ L_μ ≥ 0, ∃ wStar : StabilityParam n d → PrimalDualSpace n d,
      wStar p₀ = w₀ ∧
      (∀ p ∈ Metric.closedBall p₀ δ, wStar p ∈ Metric.closedBall w₀ r_w ∧
        GameTheory.IsVariationalInequalitySol K_pd
          (fun w ↦ coldChainKKTMap base dDiag w p) (wStar p)) ∧
      (∀ p ∈ Metric.closedBall p₀ δ, ∀ w ∈ Metric.closedBall w₀ r_w,
        GameTheory.IsVariationalInequalitySol K_pd
          (fun w' ↦ coldChainKKTMap base dDiag w' p) w → w = wStar p) ∧
      (∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
        ‖wStar p₁ - wStar p₂‖ ≤ L_μ * dist p₁ p₂) ∧
      (∀ R' : ℝ, |R' - p₀.1| ≤ δ →
        |(wStar (R', p₀.2.1, p₀.2.2)).ofLp.2 - (wStar p₀).ofLp.2| ≤ L_μ * |R' - p₀.1|) := by
  obtain ⟨lam, T, hlam, hT⟩ := hSR
  have hC1 : ContDiffAt ℝ 1 (Function.uncurry (coldChainKKTMap base dDiag)) (w₀, p₀) :=
    (contDiffAt_coldChainKKTMap base dDiag w₀ p₀ hD).of_le (by norm_num)
  set ε : ℝ := min 1 (1 / (2 * lam)); have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  obtain ⟨r, hr_pos, L_p, hLp_nn, hrem, hGp⟩ :=
    exists_lip_rem_and_param_of_contDiffAt_one hC1 hε_pos
  have hcontr : lam * ε < 1 := by
    have hle := mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (2 * lam))) hlam.le
    have hhalf : lam * (1 / (2 * lam)) = 1 / 2 := by field_simp [hlam.ne']
    linarith
  obtain ⟨δ, hδ_pos, L_μ, hLμ_nn, wStar, hw0, hsol, huniq, hlip, hbud⟩ :=
    primal_dual_lipschitz_stability_of_strongRegularity hr_pos hr_pos hlam hε_pos.le hcontr hLp_nn
      h0 hT hrem hGp
  exact ⟨r, hr_pos, δ, hδ_pos, L_μ, hLμ_nn, wStar, hw0, hsol, huniq, hlip, hbud⟩

end PrimalDualStability

end

end Papers.arxiv_2610_36350
