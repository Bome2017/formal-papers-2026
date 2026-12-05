module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Jannis Krüger,
   "Convergence of the Safeguarded Augmented Lagrangian Method under the Polyak-Lojasiewicz
   constraint qualification for Constrained Composite Optimization", arXiv:2606.25567v1,
   https://arxiv.org/abs/2606.25567. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25567.PLCQConvergence
public import Papers.arxiv_2606_25567.SurrogateSparsity
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sparse Portfolio Optimization Model and Non-Degenerate Intended-Domain Witness

Formalization of the MCP-regularized Markowitz mean–variance sparse portfolio optimization model
`\eqref{eq:portfolioSparse}` from Section 5.2 of Kanzow and Krüger (`arXiv:2606.25567v1`), together
with standing regularity (`sparsePortfolioProgram_isRegular`), feasibility characterization
(`sparsePortfolioProgram_isFeasible_iff`), and a complete non-degenerate `n = 2` intended-domain
witness (`portfolioWitnessProgram`, `portfolioWitnessX`) verifying joint consistency of standing
regularity, feasibility, PŁCQ, local optimality, M-stationarity, CAM-stationarity, and SALM
iterate convergence.

## Main declarations

- `Papers.arxiv_2606_25567.sparsePortfolioProgram`,
  `Papers.arxiv_2606_25567.sparsePortfolioProgram_isRegular`,
  `Papers.arxiv_2606_25567.sparsePortfolioProgram_isFeasible_iff`: the Markowitz sparse
  portfolio optimization model with MCP sparsity penalty, standing $C^1$ plus local Lipschitz
  regularity, and feasible-set characterization.
- `Papers.arxiv_2606_25567.portfolioWitnessProgram`,
  `Papers.arxiv_2606_25567.portfolioWitnessX`: concrete non-degenerate `2`-asset portfolio
  problem with positive-definite covariance $Q = 2 I_2$, return vector $\mu = (1, 2)^T$, minimum
  return $\varrho = 1$, MCP regularization $\beta = 1/2$, $\delta = 1$, and interior-orthant
  solution $x^* = (1/2, 1/2)^T$.
- `Papers.arxiv_2606_25567.portfolioWitnessProgram_isRegular`,
  `Papers.arxiv_2606_25567.portfolioWitnessX_isFeasible`,
  `Papers.arxiv_2606_25567.portfolioWitnessX_isLocalMinOn`,
  `Papers.arxiv_2606_25567.portfolioWitnessProgram_hasPLCQ`,
  `Papers.arxiv_2606_25567.portfolioWitnessX_isMStationary`,
  `Papers.arxiv_2606_25567.portfolioWitnessSALM_isSALMSequence`,
  `Papers.arxiv_2606_25567.portfolioWitnessX_isCAMStationary`: full verification of all paper
  hypotheses and convergence conclusions on the non-degenerate `n = 2` portfolio instance.

## Source correspondence

Anchored to `SALM_PLCQ.tex` (`arXiv:2606.25567v1`, Section 5.2):
- `\eqref{eq:portfolioSparse}` with $\varphi = \varphi_\delta^{\mathrm{MCP}}$:
  `sparsePortfolioProgram`, `sparsePortfolioProgram_isRegular`,
  `sparsePortfolioProgram_isFeasible_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set InnerProductSpace VariationalAnalysis
open scoped Topology Gradient Matrix

namespace Papers.arxiv_2606_25567

private noncomputable def coordCLM' (n : ℕ) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
    (EuclideanSpace.equiv (Fin n) ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ))

private noncomputable def basisVec' (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

private lemma ite_true_val' {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split_ifs
  rfl

private lemma toDual_eq_innerSL' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

/-! ### MCP-Regularized Markowitz Sparse Portfolio Program -/

/-- The sparse Markowitz mean–variance portfolio optimization program `\eqref{eq:portfolioSparse}`
with covariance matrix `Q`, expected return vector `muVec`, minimum return threshold `varrho`,
regularization weight `beta`, and MCP scale parameter `delta`:
- objective `(1 / 2) * x^T Q x + beta * ∑ i, mcpPenalty delta (x_i)`,
- inequality constraints `g_0(x) = varrho - ⟪muVec, x⟫ ≤ 0` and `g_{i+1}(x) = -x_i ≤ 0`,
- budget equality constraint `h_0(x) = ∑ i, x_i - 1 = 0`. -/
noncomputable def sparsePortfolioProgram {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (muVec : EuclideanSpace ℝ (Fin n))
    (varrho beta delta : ℝ) : CompositeProgram n (n + 1) 1 where
  f := fun x ↦ (1 / 2 : ℝ) * ⟪x, (EuclideanSpace.equiv (Fin n) ℝ).symm (Q *ᵥ x.ofLp)⟫_ℝ
  φ := fun x ↦ beta * separableSurrogate mcpPenalty (fun _ ↦ delta) x
  g := fun x ↦ WithLp.toLp 2 (Fin.cases (varrho - ⟪muVec, x⟫_ℝ) (fun i ↦ -x i))
  h := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (∑ i : Fin n, x i) - 1)

/-- Definitional unfolding of `sparsePortfolioProgram`. -/
theorem sparsePortfolioProgram_def {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (muVec : EuclideanSpace ℝ (Fin n))
    (varrho beta delta : ℝ) :
    sparsePortfolioProgram Q muVec varrho beta delta =
      { f := fun x ↦ (1 / 2 : ℝ) * ⟪x, (EuclideanSpace.equiv (Fin n) ℝ).symm (Q *ᵥ x.ofLp)⟫_ℝ
        φ := fun x ↦ beta * separableSurrogate mcpPenalty (fun _ ↦ delta) x
        g := fun x ↦ WithLp.toLp 2 (Fin.cases (varrho - ⟪muVec, x⟫_ℝ) (fun i ↦ -x i))
        h := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (∑ i : Fin n, x i) - 1) } := rfl

/-- Feasibility characterization for `sparsePortfolioProgram`: `μ^T x ≥ ϱ`, `x ≥ 0`, and
`∑ i, x_i = 1`. -/
theorem sparsePortfolioProgram_isFeasible_iff {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (muVec : EuclideanSpace ℝ (Fin n))
    (varrho beta delta : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} :
    (sparsePortfolioProgram Q muVec varrho beta delta).IsFeasible x ↔
      varrho ≤ ⟪muVec, x⟫_ℝ ∧ (∀ i : Fin n, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1 := by
  rw [CompositeProgram.isFeasible_iff]
  constructor
  · rintro ⟨hg, hh⟩
    have h0 : (sparsePortfolioProgram Q muVec varrho beta delta).g x 0 ≤ 0 := hg 0
    change varrho - ⟪muVec, x⟫_ℝ ≤ 0 at h0
    have hi : ∀ i : Fin n, 0 ≤ x i := by
      intro i
      have hsi := hg i.succ
      change -x i ≤ 0 at hsi
      linarith
    have hh0 : (sparsePortfolioProgram Q muVec varrho beta delta).h x 0 = 0 := by
      rw [hh]; rfl
    change (∑ i : Fin n, x i) - 1 = 0 at hh0
    exact ⟨by linarith, hi, by linarith⟩
  · rintro ⟨hret, hnonneg, hsum⟩
    refine ⟨fun k ↦ ?_, ?_⟩
    · induction k using Fin.cases with
      | zero =>
        change varrho - ⟪muVec, x⟫_ℝ ≤ 0
        linarith
      | succ i =>
        change -x i ≤ 0
        linarith [hnonneg i]
    · ext j
      fin_cases j
      change (∑ i : Fin n, x i) - 1 = 0
      linarith

/-- For `β ≥ 0` and `δ > 0`, `sparsePortfolioProgram` satisfies the standing regularity assumptions
(`f, g, h` are `C^1` and `φ` is globally, hence locally, Lipschitz continuous). -/
theorem sparsePortfolioProgram_isRegular {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (muVec : EuclideanSpace ℝ (Fin n))
    (varrho : ℝ) {beta delta : ℝ} (hbeta : 0 ≤ beta) (hdelta : 0 < delta) :
    (sparsePortfolioProgram Q muVec varrho beta delta).IsRegular := by
  rw [CompositeProgram.isRegular_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hf_eq : (sparsePortfolioProgram Q muVec varrho beta delta).f =
        fun x : EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * ∑ i : Fin n, (∑ j : Fin n, Q i j * x j) * x i := by
      ext x
      simp only [sparsePortfolioProgram, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rfl
    rw [hf_eq]
    exact contDiff_const.mul (ContDiff.sum fun i _ ↦
      (ContDiff.sum fun j _ ↦ contDiff_const.mul (coordCLM' n j).contDiff).mul
        (coordCLM' n i).contDiff)
  · rw [contDiff_euclideanSpace_iff]
    intro k
    induction k using Fin.cases with
    | zero =>
      change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ varrho - ⟪muVec, x⟫_ℝ)
      exact contDiff_const.sub (contDiff_const.inner (𝕜 := ℝ) contDiff_id)
    | succ i =>
      change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ -x i)
      exact (coordCLM' n i).contDiff.neg
  · rw [contDiff_euclideanSpace_iff]
    intro _
    change ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ (∑ i : Fin n, x i) - 1)
    exact (ContDiff.sum fun i _ ↦ (coordCLM' n i).contDiff).sub contDiff_const
  · have hlip_surr : LipschitzWith (∑ _ : Fin n, (2 / delta).toNNReal)
        (separableSurrogate mcpPenalty (fun _ ↦ delta)) :=
      lipschitzWith_separableSurrogate fun _ ↦ lipschitzWith_mcpPenalty hdelta
    have hlip_phi : LipschitzWith (beta.toNNReal * ∑ _ : Fin n, (2 / delta).toNNReal)
        (sparsePortfolioProgram Q muVec varrho beta delta).φ := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [sparsePortfolioProgram, Real.dist_eq, NNReal.coe_mul,
        Real.coe_toNNReal _ hbeta]
      rw [← mul_sub, abs_mul, abs_of_nonneg hbeta, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.dist_eq] using hlip_surr.dist_le_mul x y) hbeta
    exact hlip_phi.locallyLipschitz

/-! ### Non-Degenerate `n = 2` Portfolio Witness -/

/-- Covariance matrix `Q = 2 I_2` for the `n = 2` portfolio witness. -/
def portfolioWitnessQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 0

/-- Return vector `μ = (1, 2)^T` for the `n = 2` portfolio witness. -/
noncomputable def portfolioWitnessMu : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 2]

/-- Non-degenerate `2`-asset MCP portfolio optimization program with `Q = 2 I_2`, `μ = (1, 2)^T`,
`ϱ = 1`, `β = 1 / 2`, and `δ = 1`. -/
noncomputable def portfolioWitnessProgram : CompositeProgram 2 3 1 :=
  sparsePortfolioProgram portfolioWitnessQ portfolioWitnessMu 1 (1 / 2) 1

/-- Primal feasible optimal portfolio `x* = (1 / 2, 1 / 2)^T`. -/
noncomputable def portfolioWitnessX : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / 2, 1 / 2]

/-- Dual multiplier `μ* = (-3 / 2)` for the budget constraint. -/
noncomputable def portfolioWitnessMuDual : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![-3 / 2]

/-- Standing regularity holds for `portfolioWitnessProgram`. -/
theorem portfolioWitnessProgram_isRegular : portfolioWitnessProgram.IsRegular :=
  sparsePortfolioProgram_isRegular portfolioWitnessQ portfolioWitnessMu 1
    (by norm_num) zero_lt_one

/-- `x* = (1 / 2, 1 / 2)^T` is feasible for `portfolioWitnessProgram`. -/
theorem portfolioWitnessX_isFeasible :
    portfolioWitnessProgram.IsFeasible portfolioWitnessX := by
  rw [portfolioWitnessProgram, sparsePortfolioProgram_isFeasible_iff]
  refine ⟨?_, fun i ↦ ?_, ?_⟩
  · simp [portfolioWitnessMu, portfolioWitnessX, PiLp.inner_apply, Fin.sum_univ_two]
  · fin_cases i <;> simp [portfolioWitnessX]
  · simp [portfolioWitnessX, Fin.sum_univ_two]
    norm_num

private lemma portfolioWitnessProgram_f_apply (y : EuclideanSpace ℝ (Fin 2)) :
    portfolioWitnessProgram.f y = (y 0) ^ 2 + (y 1) ^ 2 := by
  have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm (portfolioWitnessQ *ᵥ y.ofLp)) 0 =
      2 * y 0 := by
    change (portfolioWitnessQ *ᵥ y.ofLp) 0 = 2 * y 0
    simp [portfolioWitnessQ, Matrix.mulVec, dotProduct]
  have h1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm (portfolioWitnessQ *ᵥ y.ofLp)) 1 =
      2 * y 1 := by
    change (portfolioWitnessQ *ᵥ y.ofLp) 1 = 2 * y 1
    simp [portfolioWitnessQ, Matrix.mulVec, dotProduct]
  simp only [portfolioWitnessProgram, sparsePortfolioProgram, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.isValue, h0, h1, RCLike.inner_apply, conj_trivial]
  ring

private lemma portfolioWitnessProgram_phi_eq_on_box {y : EuclideanSpace ℝ (Fin 2)}
    (hy0 : |y 0| ≤ 1) (hy1 : |y 1| ≤ 1) :
    portfolioWitnessProgram.φ y =
      (1 / 2 : ℝ) * ((2 * |y 0| - (y 0) ^ 2) + (2 * |y 1| - (y 1) ^ 2)) := by
  simp only [portfolioWitnessProgram, sparsePortfolioProgram, separableSurrogate_apply,
    Fin.sum_univ_two, mcpPenalty_def]
  rw [ite_true_val' hy0, ite_true_val' hy1]
  ring

/-- `x* = (1 / 2, 1 / 2)^T` is a local (and global) constrained minimizer of
`portfolioWitnessProgram`. -/
theorem portfolioWitnessX_isLocalMinOn :
    IsLocalMinOn (fun y ↦ portfolioWitnessProgram.f y + portfolioWitnessProgram.φ y)
      portfolioWitnessProgram.feasibleSet portfolioWitnessX := by
  have hmin : IsMinOn (fun y ↦ portfolioWitnessProgram.f y + portfolioWitnessProgram.φ y)
      portfolioWitnessProgram.feasibleSet portfolioWitnessX := by
    intro y hy
    rw [CompositeProgram.mem_feasibleSet_iff, portfolioWitnessProgram,
      sparsePortfolioProgram_isFeasible_iff] at hy
    rcases hy with ⟨_, hnn, hsum⟩
    rw [Fin.sum_univ_two] at hsum
    have hy0_nn : 0 ≤ y 0 := hnn 0
    have hy1_nn : 0 ≤ y 1 := hnn 1
    have hy0_abs : |y 0| ≤ 1 := by rw [abs_of_nonneg hy0_nn]; linarith
    have hy1_abs : |y 1| ≤ 1 := by rw [abs_of_nonneg hy1_nn]; linarith
    have hx0_abs : |portfolioWitnessX 0| ≤ 1 := by
      simp [portfolioWitnessX]; norm_num
    have hx1_abs : |portfolioWitnessX 1| ≤ 1 := by
      simp [portfolioWitnessX]; norm_num
    change portfolioWitnessProgram.f portfolioWitnessX +
        portfolioWitnessProgram.φ portfolioWitnessX ≤
      portfolioWitnessProgram.f y + portfolioWitnessProgram.φ y
    rw [portfolioWitnessProgram_f_apply y, portfolioWitnessProgram_f_apply portfolioWitnessX,
      portfolioWitnessProgram_phi_eq_on_box hy0_abs hy1_abs,
      portfolioWitnessProgram_phi_eq_on_box hx0_abs hx1_abs,
      abs_of_nonneg hy0_nn, abs_of_nonneg hy1_nn]
    have hx0_v : portfolioWitnessX 0 = 1 / 2 := rfl
    have hx1_v : portfolioWitnessX 1 = 1 / 2 := rfl
    rw [hx0_v, hx1_v]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ((y 0 - 1 / 2) ^ 2 + (y 1 - 1 / 2) ^ 2) := by positivity
    have hid : (y 0) ^ 2 + (y 1) ^ 2 +
        (1 / 2 : ℝ) * ((2 * y 0 - (y 0) ^ 2) + (2 * y 1 - (y 1) ^ 2)) -
        ((1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 +
          (1 / 2 : ℝ) * ((2 * |1 / 2| - (1 / 2 : ℝ) ^ 2) + (2 * |1 / 2| - (1 / 2 : ℝ) ^ 2))) =
        (1 / 2 : ℝ) * ((y 0 - 1 / 2) ^ 2 + (y 1 - 1 / 2) ^ 2) +
          (3 / 2 : ℝ) * ((y 0 + y 1) - 1) := by
      have habs : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
      rw [habs]
      ring
    rw [hsum, sub_self, mul_zero, add_zero] at hid
    linarith
  exact hmin.isLocalMinOn

private lemma hasGradientAt_witness_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) (basisVec' 2 i) x := by
  have heq : toDual ℝ (EuclideanSpace ℝ (Fin 2)) (basisVec' 2 i) = coordCLM' 2 i := by
    ext v
    simp [basisVec', coordCLM', PiLp.inner_apply]
  rw [hasGradientAt_iff_hasFDerivAt, heq]
  exact (coordCLM' 2 i).hasFDerivAt

private lemma gradient_witness_f (x : EuclideanSpace ℝ (Fin 2)) :
    gradient portfolioWitnessProgram.f x =
      (2 * x 0) • basisVec' 2 0 + (2 * x 1) • basisVec' 2 1 := by
  have heq : portfolioWitnessProgram.f =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 + (y 1) ^ 2 :=
    funext portfolioWitnessProgram_f_apply
  rw [heq]
  have hg0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2)
      ((2 * x 0) • basisVec' 2 0) x := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 0) (x 0) := by
      simpa using hasDerivAt_pow 2 (x 0)
    exact hasGradientAt_comp_real (k := fun s : ℝ ↦ s ^ 2)
      (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) hp (hasGradientAt_witness_coord 0 x)
  have hg1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
      ((2 * x 1) • basisVec' 2 1) x := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x 1) (x 1) := by
      simpa using hasDerivAt_pow 2 (x 1)
    exact hasGradientAt_comp_real (k := fun s : ℝ ↦ s ^ 2)
      (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) hp (hasGradientAt_witness_coord 1 x)
  have hsum : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2 + (y 1) ^ 2)
      ((2 * x 0) • basisVec' 2 0 + (2 * x 1) • basisVec' 2 1) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hg0.hasFDerivAt.add hg1.hasFDerivAt
  exact hsum.gradient

private lemma gradient_witness_h0 (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ portfolioWitnessProgram.h y 0) x =
      basisVec' 2 0 + basisVec' 2 1 := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ portfolioWitnessProgram.h y 0) =
      fun y ↦ y 0 + y 1 - 1 := by
    ext y
    simp [portfolioWitnessProgram, sparsePortfolioProgram, Fin.sum_univ_two]
  rw [heq]
  have h0 := hasGradientAt_witness_coord 0 x
  have h1 := hasGradientAt_witness_coord 1 x
  have hc := hasGradientAt_const x (1 : ℝ)
  have htot : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + y 1 - 1)
      (basisVec' 2 0 + basisVec' 2 1) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact ((h0.hasFDerivAt.add h1.hasFDerivAt).sub hc.hasFDerivAt).congr_fderiv
      (by ext v; simp)
  exact htot.gradient

private lemma witness_phi_subgradient_mem :
    ((1 / 2 : ℝ) • basisVec' 2 0 + (1 / 2 : ℝ) • basisVec' 2 1) ∈
      innerLimitingSubdiff (fun y ↦ (portfolioWitnessProgram.φ y : EReal))
        portfolioWitnessX := by
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ (y 0 - (1 / 2 : ℝ) * (y 0) ^ 2) + (y 1 - (1 / 2 : ℝ) * (y 1) ^ 2)
  have hev : portfolioWitnessProgram.φ =ᶠ[𝓝 portfolioWitnessX] ψ := by
    filter_upwards [Metric.ball_mem_nhds portfolioWitnessX (by norm_num : (0 : ℝ) < 1 / 4)]
      with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hc0 : |y 0 - 1 / 2| < 1 / 4 := by
      have h1 := PiLp.norm_apply_le (y - portfolioWitnessX) 0
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans_lt hy
    have hc1 : |y 1 - 1 / 2| < 1 / 4 := by
      have h1 := PiLp.norm_apply_le (y - portfolioWitnessX) 1
      simp only [PiLp.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans_lt hy
    rw [abs_sub_lt_iff] at hc0 hc1
    have hy0_nn : 0 ≤ y 0 := by linarith
    have hy1_nn : 0 ≤ y 1 := by linarith
    have hy0_abs : |y 0| ≤ 1 := by rw [abs_of_nonneg hy0_nn]; linarith
    have hy1_abs : |y 1| ≤ 1 := by rw [abs_of_nonneg hy1_nn]; linarith
    rw [portfolioWitnessProgram_phi_eq_on_box hy0_abs hy1_abs,
      abs_of_nonneg hy0_nn, abs_of_nonneg hy1_nn]
    dsimp only [ψ]
    ring
  have hd0 : HasDerivAt (fun s : ℝ ↦ s - (1 / 2 : ℝ) * s ^ 2) (1 / 2 : ℝ)
      (portfolioWitnessX 0) := by
    have hpow : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2)
        ((1 / 2 : ℝ) * (2 * portfolioWitnessX 0)) (portfolioWitnessX 0) := by
      simpa using (hasDerivAt_pow 2 (portfolioWitnessX 0)).const_mul (1 / 2 : ℝ)
    refine ((hasDerivAt_id (portfolioWitnessX 0)).sub hpow).congr_deriv ?_
    have hx0 : portfolioWitnessX 0 = 1 / 2 := rfl
    rw [hx0]
    ring
  have hd1 : HasDerivAt (fun s : ℝ ↦ s - (1 / 2 : ℝ) * s ^ 2) (1 / 2 : ℝ)
      (portfolioWitnessX 1) := by
    have hpow : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2)
        ((1 / 2 : ℝ) * (2 * portfolioWitnessX 1)) (portfolioWitnessX 1) := by
      simpa using (hasDerivAt_pow 2 (portfolioWitnessX 1)).const_mul (1 / 2 : ℝ)
    refine ((hasDerivAt_id (portfolioWitnessX 1)).sub hpow).congr_deriv ?_
    have hx1 : portfolioWitnessX 1 = 1 / 2 := rfl
    rw [hx1]
    ring
  have hg0 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - (1 / 2 : ℝ) * (y 0) ^ 2)
      ((1 / 2 : ℝ) • basisVec' 2 0) portfolioWitnessX :=
    hasGradientAt_comp_real (k := fun s : ℝ ↦ s - (1 / 2 : ℝ) * s ^ 2)
      (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      hd0 (hasGradientAt_witness_coord 0 portfolioWitnessX)
  have hg1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 - (1 / 2 : ℝ) * (y 1) ^ 2)
      ((1 / 2 : ℝ) • basisVec' 2 1) portfolioWitnessX :=
    hasGradientAt_comp_real (k := fun s : ℝ ↦ s - (1 / 2 : ℝ) * s ^ 2)
      (g := fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      hd1 (hasGradientAt_witness_coord 1 portfolioWitnessX)
  have hgrad_psi : HasGradientAt ψ
      ((1 / 2 : ℝ) • basisVec' 2 0 + (1 / 2 : ℝ) • basisVec' 2 1) portfolioWitnessX := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hg0.hasFDerivAt.add hg1.hasFDerivAt
  have hgrad_phi : HasGradientAt portfolioWitnessProgram.φ
      ((1 / 2 : ℝ) • basisVec' 2 0 + (1 / 2 : ℝ) • basisVec' 2 1) portfolioWitnessX :=
    hgrad_psi.congr_of_eventuallyEq hev
  have hfd : HasFDerivAt portfolioWitnessProgram.φ
      (innerSL ℝ ((1 / 2 : ℝ) • basisVec' 2 0 + (1 / 2 : ℝ) • basisVec' 2 1))
      portfolioWitnessX := by
    rw [← toDual_eq_innerSL']
    exact hgrad_phi.hasFDerivAt
  exact innerFrechetSubdiff_subset_innerLimitingSubdiff _ _
    ((mem_innerFrechetSubdiff_iff).2 hfd.mem_frechetSubdiff)

/-- `(x*, 0, μ*)` is an M-stationary point of `portfolioWitnessProgram`. -/
theorem portfolioWitnessX_isMStationary :
    portfolioWitnessProgram.IsMStationary portfolioWitnessX 0 portfolioWitnessMuDual := by
  rw [CompositeProgram.isMStationary_iff]
  refine ⟨fun _ ↦ le_rfl, ?_, portfolioWitnessX_isFeasible.2, portfolioWitnessX_isFeasible.1,
    by simp⟩
  refine ⟨(1 / 2 : ℝ) • basisVec' 2 0 + (1 / 2 : ℝ) • basisVec' 2 1,
    witness_phi_subgradient_mem, ?_⟩
  rw [gradient_witness_f]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  rw [gradient_witness_h0]
  have hg_sum : (∑ i : Fin 3, (0 : EuclideanSpace ℝ (Fin 3)) i •
      gradient (fun y ↦ portfolioWitnessProgram.g y i) portfolioWitnessX) = 0 := by
    simp
  rw [hg_sum, add_zero]
  have hx0 : portfolioWitnessX 0 = 1 / 2 := rfl
  have hx1 : portfolioWitnessX 1 = 1 / 2 := rfl
  have hmu0 : portfolioWitnessMuDual 0 = -3 / 2 := rfl
  rw [hx0, hx1, hmu0, smul_add]
  module

/-- PŁCQ holds at `x* = (1 / 2, 1 / 2)^T` for `portfolioWitnessProgram` with constant
`ν = 1 / 2` and radius `δ = 1 / 8`. -/
theorem portfolioWitnessProgram_hasPLCQ :
    portfolioWitnessProgram.HasPLCQ portfolioWitnessX := by
  rw [CompositeProgram.hasPLCQ_iff]
  refine ⟨portfolioWitnessX_isFeasible, 1 / 2, by norm_num, 1 / 8, by norm_num, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hc0 : |y 0 - 1 / 2| < 1 / 8 := by
    have h1 := PiLp.norm_apply_le (y - portfolioWitnessX) 0
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at h1
    exact h1.trans_lt hy
  have hc1 : |y 1 - 1 / 2| < 1 / 8 := by
    have h1 := PiLp.norm_apply_le (y - portfolioWitnessX) 1
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at h1
    exact h1.trans_lt hy
  rw [abs_sub_lt_iff] at hc0 hc1
  have hg0_neg : portfolioWitnessProgram.g y 0 < 0 := by
    simp only [portfolioWitnessProgram, sparsePortfolioProgram, portfolioWitnessMu,
      PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    change 1 - (y 0 * 1 + y 1 * 2) < 0
    linarith
  have hg1_neg : portfolioWitnessProgram.g y 1 < 0 := by
    change -y 0 < 0
    linarith
  have hg2_neg : portfolioWitnessProgram.g y 2 < 0 := by
    change -y 1 < 0
    linarith
  have hmax0 : max 0 (portfolioWitnessProgram.g y 0) = 0 := max_eq_left hg0_neg.le
  have hmax1 : max 0 (portfolioWitnessProgram.g y 1) = 0 := max_eq_left hg1_neg.le
  have hmax2 : max 0 (portfolioWitnessProgram.g y 2) = 0 := max_eq_left hg2_neg.le
  have hpos_g0 : posPart (portfolioWitnessProgram.g y) = 0 := by
    ext i
    fin_cases i
    · exact hmax0
    · exact hmax1
    · exact hmax2
  obtain ⟨_, hgrad_phi⟩ := CompositeProgram.contDiff_and_hasGradientAt_infeasMeasure
    portfolioWitnessProgram_isRegular.contDiff_g portfolioWitnessProgram_isRegular.contDiff_h y
  have hgrad_eq : gradient portfolioWitnessProgram.infeasMeasure y =
      (y 0 + y 1 - 1) • (basisVec' 2 0 + basisVec' 2 1) := by
    have hh0_val : portfolioWitnessProgram.h y 0 = y 0 + y 1 - 1 := by
      simp [portfolioWitnessProgram, sparsePortfolioProgram, Fin.sum_univ_two]
    rw [hgrad_phi.gradient]
    simp only [Fin.sum_univ_three, Fin.isValue, hmax0, hmax1, hmax2, zero_smul, add_zero,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, gradient_witness_h0,
      zero_add, hh0_val]
  have hnorm_sum_e : ‖basisVec' 2 0 + basisVec' 2 1‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2), EuclideanSpace.real_norm_sq_eq,
      Real.sq_sqrt (by norm_num)]
    simp [basisVec', Fin.sum_univ_two]
    norm_num
  have hnorm_grad : ‖gradient portfolioWitnessProgram.infeasMeasure y‖ =
      |y 0 + y 1 - 1| * Real.sqrt 2 := by
    rw [hgrad_eq, norm_smul, hnorm_sum_e, Real.norm_eq_abs]
  have hphi_eq : portfolioWitnessProgram.infeasMeasure y =
      (1 / 2 : ℝ) * (y 0 + y 1 - 1) ^ 2 := by
    rw [CompositeProgram.infeasMeasure_apply, hpos_g0, norm_zero, zero_pow two_ne_zero, zero_add]
    have hh_sq : ‖portfolioWitnessProgram.h y‖ ^ 2 = (y 0 + y 1 - 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [portfolioWitnessProgram, sparsePortfolioProgram, Fin.sum_univ_two]
    rw [hh_sq]
  have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * ‖gradient portfolioWitnessProgram.infeasMeasure y‖ := by
    positivity
  rw [← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt ?_
  rw [hphi_eq, hnorm_grad, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
  linarith

/-- Stationary SALM sequence at `(x*, 0, μ*)` for `portfolioWitnessProgram`. -/
theorem portfolioWitnessSALM_isSALMSequence :
    portfolioWitnessProgram.IsSALMSequence 1 (-2) 2 (1 / 2) 2
      (fun _ ↦ 0) (fun _ ↦ portfolioWitnessMuDual) (fun k ↦ 1 / ((k : ℝ) + 1))
      (fun _ ↦ portfolioWitnessX) (fun _ ↦ 0) (fun _ ↦ portfolioWitnessMuDual)
      (fun _ ↦ 1) := by
  rw [CompositeProgram.isSALMSequence_def]
  refine ⟨zero_lt_one, by norm_num, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
    fun _ j ↦ ?_, fun _ ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat,
    fun _ ↦ le_rfl, zero_lt_one, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_, ?_⟩
  · fin_cases j
    simp [portfolioWitnessMuDual]
    norm_num
  · intro k
    rw [isEpsStationaryReal_iff]
    refine ⟨0, ?_, by simp only [norm_zero, one_div, inv_nonneg]; positivity⟩
    rw [CompositeProgram.innerLimitingSubdiff_augLagrangian_eq
      portfolioWitnessProgram_isRegular.contDiff_f
      portfolioWitnessProgram_isRegular.contDiff_g
      portfolioWitnessProgram_isRegular.contDiff_h
      zero_lt_one]
    obtain ⟨_, hstat_eq, hh_zero, hg_le, _⟩ := portfolioWitnessX_isMStationary
    rcases hstat_eq with ⟨z, hz, hz_eq⟩
    refine ⟨z, hz, ?_⟩
    have hh0 : portfolioWitnessProgram.h portfolioWitnessX 0 = 0 := by rw [hh_zero]; rfl
    have hmax_zero : ∀ i : Fin 3,
        max 0 ((0 : EuclideanSpace ℝ (Fin 3)) i +
          1 * portfolioWitnessProgram.g portfolioWitnessX i) = 0 := by
      intro i
      simpa using hg_le i
    have hg_zero : (∑ i : Fin 3,
        max 0 ((0 : EuclideanSpace ℝ (Fin 3)) i +
          1 * portfolioWitnessProgram.g portfolioWitnessX i) •
          gradient (fun y ↦ portfolioWitnessProgram.g y i) portfolioWitnessX) =
        ∑ i : Fin 3, (0 : EuclideanSpace ℝ (Fin 3)) i •
          gradient (fun y ↦ portfolioWitnessProgram.g y i) portfolioWitnessX := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hmax_zero i]
      rfl
    have hh_eq : (∑ j : Fin 1,
        (portfolioWitnessMuDual j + 1 * portfolioWitnessProgram.h portfolioWitnessX j) •
          gradient (fun y ↦ portfolioWitnessProgram.h y j) portfolioWitnessX) =
        ∑ j : Fin 1, portfolioWitnessMuDual j •
          gradient (fun y ↦ portfolioWitnessProgram.h y j) portfolioWitnessX := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      fin_cases j
      simp [hh0]
    rw [hg_zero, hh_eq]
    exact hz_eq
  · intro k i
    have hg_le : portfolioWitnessProgram.g portfolioWitnessX i ≤ 0 :=
      portfolioWitnessX_isFeasible.1 i
    simpa using hg_le
  · intro k j
    fin_cases j
    have hh0 : portfolioWitnessProgram.h portfolioWitnessX 0 = 0 := by
      rw [portfolioWitnessX_isFeasible.2]; rfl
    simp [hh0]
  · intro k
    have hh_zero : ‖portfolioWitnessProgram.h portfolioWitnessX‖ = 0 := by
      rw [portfolioWitnessX_isFeasible.2, norm_zero]
    have hg_zero : ‖vecMin (-portfolioWitnessProgram.g portfolioWitnessX)
        (0 : EuclideanSpace ℝ (Fin 3))‖ = 0 := by
      rw [← sq_eq_zero_iff, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : portfolioWitnessProgram.g portfolioWitnessX i ≤ 0 :=
        portfolioWitnessX_isFeasible.1 i
      simp only [vecMin_apply, PiLp.neg_apply, PiLp.zero_apply]
      rw [min_eq_right (neg_nonneg.2 hi)]
      ring
    simp [hh_zero, hg_zero]

/-- Both `camStationary_of_plcq_salm` (via PŁCQ + SALM) and `camStationary_of_isLocalMinOn` (via
local optimality) establish CAM-stationarity of `x* = (1 / 2, 1 / 2)^T`. -/
theorem portfolioWitnessX_isCAMStationary :
    portfolioWitnessProgram.IsCAMStationary portfolioWitnessX :=
  portfolioWitnessProgram.camStationary_of_plcq_salm portfolioWitnessProgram_isRegular
    portfolioWitnessProgram_hasPLCQ portfolioWitnessSALM_isSALMSequence strictMono_id
    tendsto_const_nhds

end Papers.arxiv_2606_25567
