/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Landi, A. Scaravelli, M. C. Tesi, C.
   Testa, "Spreading of pathological proteins through brain networks: a case study for
   Alzheimers disease", arXiv:2603.18755 (v1), https://arxiv.org/abs/2603.18755v1, DOI:
   https://doi.org/10.3934/mbe.2026024. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Compartmental
public import Papers.arxiv_2603_18755.GraphOperators
public import Papers.arxiv_2603_18755.WeightedConnectomes

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Macroscopic $A\beta$–$\tau$ Spreading ODE System (`arXiv:2603.18755v1`, Section 2)

This module formalizes Section 2 (`\eqref{eq:system}`, equations `\eqref{eq:u1}`–`\eqref{eq:w}`)
and its core qualitative and well-posedness theory for Landi, Scaravelli, Tesi, and Testa
(`arXiv:2603.18755v1`) on canonical `EuclideanSpace ℝ V` carriers and reusable `PaperLib`
compartmental ODE machinery (`ODE.nonnegOrthant`, `ODE.boxCube`, `ODE.clampCube`,
`ODE.mem_nonnegOrthant_of_inward`, `ODE.existsUnique_sol_on_Icc_of_lipschitz`,
`ODE.norm_sol_sub_le_of_perturbed`):

1. **Vector helpers and aggregation identities**: constant node vectors `constVec`, coordinatewise
   positive part `posPartVec` (`1`-Lipschitz), localized entorhinal source indicator
   `entorhinalSource`, the explicit aggregation sum `abetaAggregSum` matching
   $\sum_{3 \le j+k < 6} u_j \odot u_k$, and the exact dissipation identity
   $\mathrm{aggr}_1 + \mathrm{aggr}_2 + \mathrm{aggr}_3 = -(\alpha/2)(u_1 + u_2)^2$.
2. **Model rates and weight-balanced Laplacian cancellation**: `SpreadingRates`, minimum $A\beta$
   clearance `SpreadingRates.sigmaMin`, admissibility and positivity predicates
   `SpreadingRates.IsAdmissible` and `SpreadingRates.IsPositive`, and zero-sum Laplacian
   conservation `sum_psdLaplacianCLM_eq_zero` on weight-balanced directed connectomes.
3. **Differential equations and global well-posedness**: exact right-hand sides `abetaRhs1`,
   `abetaRhs2`, `abetaRhs3`, and `tauRhs`, literal fast-timescale correspondence
   `hasDerivAt_smul_abeta_iff`, solution predicates `IsAbetaSolutionOn` and
   `IsSpreadingSolutionOn`, a priori total-$A\beta$ mass bound `abeta_total_mass_le`, and global
   existence, uniqueness, forward nonnegativity, and mass bounds `existsUnique_abeta_sol_on_Icc`,
   `existsUnique_tau_sol_on_Icc`, and `existsUnique_spreading_sol_on_Icc`.
4. **Qualitative invariance, monotonicity, and spectral $L^2$ bounds**: forward nonnegativity
   `tau_nonneg_of_nsdLaplacian` under NSD diffusion, threshold gating
   `tau_synergy_vanishes_below_threshold`, comparison and parameter/source monotonicity
   (`tau_mono_of_nsdLaplacian`, `tau_mono_cw_of_nsdLaplacian`,
   `tau_mono_source_of_nsdLaplacian`), and the $L^2$ spectral-convolution Grönwall bound
   `norm_tau_sol_le_of_graphConv`.

## Main declarations

- `Papers.arxiv_2603_18755.constVec`, `Papers.arxiv_2603_18755.posPartVec`,
  `Papers.arxiv_2603_18755.entorhinalSource`, `Papers.arxiv_2603_18755.abetaAggregSum`,
  `Papers.arxiv_2603_18755.abetaAggreg_total_apply`
- `Papers.arxiv_2603_18755.SpreadingRates`,
  `Papers.arxiv_2603_18755.SpreadingRates.IsAdmissible`,
  `Papers.arxiv_2603_18755.SpreadingRates.IsPositive`,
  `Papers.arxiv_2603_18755.sum_psdLaplacianCLM_eq_zero`
- `Papers.arxiv_2603_18755.abetaRhs1`, `Papers.arxiv_2603_18755.abetaRhs2`,
  `Papers.arxiv_2603_18755.abetaRhs3`, `Papers.arxiv_2603_18755.tauRhs`,
  `Papers.arxiv_2603_18755.hasDerivAt_smul_abeta_iff`,
  `Papers.arxiv_2603_18755.IsAbetaSolutionOn`,
  `Papers.arxiv_2603_18755.IsSpreadingSolutionOn`,
  `Papers.arxiv_2603_18755.totalAbetaMass`
- `Papers.arxiv_2603_18755.abeta_total_mass_le`,
  `Papers.arxiv_2603_18755.existsUnique_abeta_sol_on_Icc`,
  `Papers.arxiv_2603_18755.existsUnique_tau_sol_on_Icc`,
  `Papers.arxiv_2603_18755.existsUnique_spreading_sol_on_Icc`
- `Papers.arxiv_2603_18755.tau_nonneg_of_nsdLaplacian`,
  `Papers.arxiv_2603_18755.tau_synergy_vanishes_below_threshold`,
  `Papers.arxiv_2603_18755.tau_mono_of_nsdLaplacian`,
  `Papers.arxiv_2603_18755.tau_mono_cw_of_nsdLaplacian`,
  `Papers.arxiv_2603_18755.tau_mono_source_of_nsdLaplacian`,
  `Papers.arxiv_2603_18755.norm_tau_sol_le_of_graphConv`

## Source correspondence

`main_arxiv_2.tex`:
- Section 2 (`L175–220`, `\eqref{eq:system}`, `\eqref{eq:u1}`–`\eqref{eq:w}`, `\eqref{eq:diff}`,
  `\eqref{eq:conv}`): `SpreadingRates`, `abetaRhs1`–`abetaRhs3`, `tauRhs`,
  `hasDerivAt_smul_abeta_iff`, `IsAbetaSolutionOn`, `IsSpreadingSolutionOn`, `totalAbetaMass`,
  `abeta_total_mass_le`, `existsUnique_spreading_sol_on_Icc`, `tau_nonneg_of_nsdLaplacian`,
  `tau_synergy_vanishes_below_threshold`, `tau_mono_of_nsdLaplacian`,
  `norm_tau_sol_le_of_graphConv`.

## Formalization Notes

None (Erratum 1 and Erratum 3 connectome counterexamples live in `GraphOperators`, and the $K_2$
ODE-trajectory witness for Erratum 1 lives in `Benchmarks`).
-/

@[expose] public section

namespace Papers.arxiv_2603_18755

open Filter intervalIntegral Matrix Real Set
open scoped NNReal RealInnerProductSpace

local instance instContinuousSMulEuclideanSpaceDynamics {V : Type*} :
    ContinuousSMul ℝ (EuclideanSpace ℝ V) where
  continuous_smul := continuous_induced_rng.mpr (continuous_pi fun i ↦
    continuous_fst.mul ((continuous_apply i).comp (continuous_induced_dom.comp continuous_snd)))

/-! ### 1. Vector Helpers, Entorhinal Indicator, and Aggregation Identities -/

section VectorHelpers

variable {V : Type*}

/-- Spatially constant vector on `EuclideanSpace ℝ V` taking value `c` at every node. -/
def constVec (c : ℝ) : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ ↦ c)

/-- Definitional unfolding of `constVec`. -/
theorem constVec_def (c : ℝ) : constVec (V := V) c = WithLp.toLp 2 (fun _ ↦ c) := rfl

@[simp, grind =] theorem constVec_apply (c : ℝ) (i : V) : constVec c i = c := rfl

/-- Constant zero vector coincides with `0`. -/
@[simp] theorem constVec_zero : constVec (V := V) 0 = 0 := rfl

/-- Addition of constant vectors commutes with `constVec`. -/
theorem constVec_add (a b : ℝ) : constVec (V := V) (a + b) = constVec a + constVec b := rfl

/-- Subtraction of constant vectors commutes with `constVec`. -/
theorem constVec_sub (a b : ℝ) : constVec (V := V) (a - b) = constVec a - constVec b := rfl

/-- Scalar multiplication commutes with `constVec`. -/
theorem constVec_smul (r c : ℝ) : constVec (V := V) (r * c) = r • constVec c := rfl

/-- Coordinatewise positive part `x ↦ (max (x i) 0)` on `EuclideanSpace ℝ V`. -/
def posPartVec (x : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun i ↦ max (x i) 0)

/-- Definitional unfolding of `posPartVec`. -/
theorem posPartVec_def (x : EuclideanSpace ℝ V) :
    posPartVec x = WithLp.toLp 2 (fun i ↦ max (x i) 0) := rfl

@[simp, grind =] theorem posPartVec_apply (x : EuclideanSpace ℝ V) (i : V) :
    posPartVec x i = max (x i) 0 := rfl

/-- Every coordinate of `posPartVec x` is nonnegative. -/
theorem posPartVec_nonneg (x : EuclideanSpace ℝ V) (i : V) : 0 ≤ posPartVec x i :=
  le_max_right _ _

/-- `posPartVec` fixes vectors in `ODE.nonnegOrthant V`. -/
theorem posPartVec_eq_self {x : EuclideanSpace ℝ V} (hx : ∀ i, 0 ≤ x i) :
    posPartVec x = x := by
  ext i; rw [posPartVec_apply, max_eq_left (hx i)]

/-- `posPartVec x = 0` iff every coordinate of `x` is nonpositive. -/
theorem posPartVec_eq_zero_iff (x : EuclideanSpace ℝ V) :
    posPartVec x = 0 ↔ ∀ i, x i ≤ 0 := by
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi : posPartVec x i = (0 : EuclideanSpace ℝ V) i := by rw [h]
    rw [posPartVec_apply, PiLp.zero_apply] at hi
    exact hi ▸ le_max_left (x i) 0
  · ext i; rw [posPartVec_apply, PiLp.zero_apply, max_eq_right (h i)]

/-- `posPartVec` is globally `1`-Lipschitz on `EuclideanSpace ℝ V`. -/
theorem lipschitzWith_one_posPartVec [Fintype V] : LipschitzWith 1 (posPartVec (V := V)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : |max (x i) 0 - max (y i) 0| ≤ |x i - y i| := by
    rcases le_total (x i) 0 with hx | hx <;> rcases le_total (y i) 0 with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · simp only [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy]
      rw [abs_of_nonpos (by linarith)]; linarith
    · simp only [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
      rw [abs_of_nonneg (by linarith)]; linarith
    · simp [max_eq_left hx, max_eq_left hy]
  simpa only [PiLp.sub_apply, posPartVec_apply, sq_abs] using sq_le_sq.mpr hcoord

/-- Localized indicator source vector `(s_w)_j = 1` if `j ∈ S` and `0` otherwise, modeling a
region-localized $\tau$ source (such as the entorhinal cortex region `S`). -/
def entorhinalSource [DecidableEq V] (S : Finset V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun i ↦ if i ∈ S then 1 else 0)

/-- Definitional unfolding of `entorhinalSource`. -/
theorem entorhinalSource_def [DecidableEq V] (S : Finset V) :
    entorhinalSource S = WithLp.toLp 2 (fun i ↦ if i ∈ S then 1 else 0) := rfl

@[simp, grind =] theorem entorhinalSource_apply [DecidableEq V] (S : Finset V) (i : V) :
    entorhinalSource S i = if i ∈ S then 1 else 0 := rfl

/-- Every coordinate of `entorhinalSource S` is nonnegative. -/
theorem entorhinalSource_nonneg [DecidableEq V] (S : Finset V) (i : V) :
    0 ≤ entorhinalSource S i := by
  rw [entorhinalSource_apply]; split_ifs <;> norm_num

/-- Total mass of `entorhinalSource S` equals the cardinality of `S`. -/
theorem sum_entorhinalSource [Fintype V] [DecidableEq V] (S : Finset V) :
    ∑ i : V, entorhinalSource S i = (S.card : ℝ) := by simp

/-- Aggregation sum $\sum_{3 \le j+k < 6} u_j \odot u_k$ over ordered species indices
`j, k ∈ {1, 2, 3}` entering the $A\beta$ plaque equation. -/
def abetaAggregSum (u : Fin 3 → EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  ∑ p : Fin 3 × Fin 3,
    if 3 ≤ (p.1.val + 1) + (p.2.val + 1) ∧ (p.1.val + 1) + (p.2.val + 1) < 6 then
      vecHadamard (u p.1) (u p.2)
    else 0

/-- Definitional unfolding of `abetaAggregSum`. -/
theorem abetaAggregSum_def (u : Fin 3 → EuclideanSpace ℝ V) :
    abetaAggregSum u = ∑ p : Fin 3 × Fin 3,
      if 3 ≤ (p.1.val + 1) + (p.2.val + 1) ∧ (p.1.val + 1) + (p.2.val + 1) < 6 then
        vecHadamard (u p.1) (u p.2)
      else 0 := rfl

/-- Explicit expansion of `abetaAggregSum ![u₁, u₂, u₃]` into binary Hadamard products:
`2 (u₁ ⊙ u₂) + 2 (u₁ ⊙ u₃) + u₂ ⊙ u₂ + 2 (u₂ ⊙ u₃)`. -/
theorem abetaAggregSum_eq (u₁ u₂ u₃ : EuclideanSpace ℝ V) :
    abetaAggregSum ![u₁, u₂, u₃] =
      (2 : ℝ) • vecHadamard u₁ u₂ + (2 : ℝ) • vecHadamard u₁ u₃ +
        vecHadamard u₂ u₂ + (2 : ℝ) • vecHadamard u₂ u₃ := by
  ext i; rw [abetaAggregSum_def, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    vecHadamard_apply]
  norm_num; ring

@[simp, grind =] theorem abetaAggregSum_apply (u₁ u₂ u₃ : EuclideanSpace ℝ V) (i : V) :
    abetaAggregSum ![u₁, u₂, u₃] i =
      2 * (u₁ i * u₂ i) + 2 * (u₁ i * u₃ i) + u₂ i * u₂ i + 2 * (u₂ i * u₃ i) := by
  rw [abetaAggregSum_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecHadamard_apply]

/-- Exact $A\beta$ aggregation dissipation identity at each vertex `i`: summing the nonlinear
aggregation terms across the monomer, dimer, and plaque equations collapses identically to
`-(α / 2) * (u₁ i + u₂ i) ^ 2`. -/
theorem abetaAggreg_total_apply (α : ℝ) (u₁ u₂ u₃ : EuclideanSpace ℝ V) (i : V) :
    (-(α • vecHadamard u₁ (u₁ + u₂ + u₃)) i) +
        (((α / 2) • vecHadamard u₁ u₁ - α • vecHadamard u₂ (u₁ + u₂ + u₃)) i) +
        ((α / 2) • abetaAggregSum ![u₁, u₂, u₃]) i =
      -(α / 2) * (u₁ i + u₂ i) ^ 2 := by
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecHadamard_apply,
    abetaAggregSum_apply]; ring

end VectorHelpers

/-! ### 2. Model Parameters, Table 2 Constants, and Connectome Operators -/

section ParametersAndOperators

/-- Scalar kinetic, diffusion, synergy, and clearance parameters for the four-compartment
$A\beta$–$\tau$ spreading system: fast timescale `eps`, diffusivities `gamma1`, `gamma2`, `gamma3`,
aggregation rate `alpha`, $A\beta$ source `cu1`, $A\beta$–$\tau$ synergy coefficient `cw` and
threshold `uw`, and clearance rates `sigma1`, `sigma2`, `sigma3`, `sigma4`. -/
@[ext]
structure SpreadingRates where
  /-- Fast $A\beta$ timescale parameter $\epsilon > 0$. -/
  eps : ℝ
  /-- Monomer diffusion coefficient $\gamma_1$. -/
  gamma1 : ℝ
  /-- Dimer diffusion coefficient $\gamma_2$. -/
  gamma2 : ℝ
  /-- $\tau$ spreading coefficient $\gamma_3$. -/
  gamma3 : ℝ
  /-- $A\beta$ aggregation rate constant $\alpha$. -/
  alpha : ℝ
  /-- Constant $A\beta$ monomer source $C_{\mathbf{u}_1}$. -/
  cu1 : ℝ
  /-- $A\beta$-induced $\tau$ production coefficient $C_{\mathbf{w}}$. -/
  cw : ℝ
  /-- $A\beta$ dimer concentration threshold $U_{\mathbf{w}}$. -/
  uw : ℝ
  /-- $A\beta$ monomer clearance rate $\sigma_1$. -/
  sigma1 : ℝ
  /-- $A\beta$ dimer clearance rate $\sigma_2$. -/
  sigma2 : ℝ
  /-- $A\beta$ plaque clearance rate $\sigma_3$. -/
  sigma3 : ℝ
  /-- Toxic $\tau$ clearance rate $\sigma_4$. -/
  sigma4 : ℝ

/-- Minimum $A\beta$ clearance rate $\sigma_{\min} = \min(\sigma_1, \sigma_2, \sigma_3)$. -/
def SpreadingRates.sigmaMin (p : SpreadingRates) : ℝ :=
  min p.sigma1 (min p.sigma2 p.sigma3)

/-- Definitional unfolding of `SpreadingRates.sigmaMin`. -/
theorem SpreadingRates.sigmaMin_def (p : SpreadingRates) :
    p.sigmaMin = min p.sigma1 (min p.sigma2 p.sigma3) := rfl

/-- Minimum $A\beta$ clearance rate bounds `sigma1` from below. -/
theorem SpreadingRates.sigmaMin_le_one (p : SpreadingRates) : p.sigmaMin ≤ p.sigma1 :=
  min_le_left _ _

/-- Minimum $A\beta$ clearance rate bounds `sigma2` from below. -/
theorem SpreadingRates.sigmaMin_le_two (p : SpreadingRates) : p.sigmaMin ≤ p.sigma2 :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- Minimum $A\beta$ clearance rate bounds `sigma3` from below. -/
theorem SpreadingRates.sigmaMin_le_three (p : SpreadingRates) : p.sigmaMin ≤ p.sigma3 :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- Strict positivity of all 12 kinetic, diffusion, source, synergy, threshold, and clearance
parameters in `SpreadingRates`. -/
def SpreadingRates.IsPositive (p : SpreadingRates) : Prop :=
  0 < p.eps ∧ 0 < p.gamma1 ∧ 0 < p.gamma2 ∧ 0 < p.gamma3 ∧ 0 < p.alpha ∧ 0 < p.cu1 ∧
    0 < p.cw ∧ 0 < p.uw ∧ 0 < p.sigma1 ∧ 0 < p.sigma2 ∧ 0 < p.sigma3 ∧ 0 < p.sigma4

/-- Definitional equivalence for `SpreadingRates.IsPositive`. -/
theorem SpreadingRates.isPositive_def (p : SpreadingRates) :
    p.IsPositive ↔
      0 < p.eps ∧ 0 < p.gamma1 ∧ 0 < p.gamma2 ∧ 0 < p.gamma3 ∧ 0 < p.alpha ∧ 0 < p.cu1 ∧
        0 < p.cw ∧ 0 < p.uw ∧ 0 < p.sigma1 ∧ 0 < p.sigma2 ∧ 0 < p.sigma3 ∧ 0 < p.sigma4 :=
  Iff.rfl

/-- Physical admissibility for global well-posedness and orthant invariance: `0 < eps`,
`0 < sigma1, sigma2, sigma3`, and nonnegativity of the remaining kinetic rates. -/
def SpreadingRates.IsAdmissible (p : SpreadingRates) : Prop :=
  0 < p.eps ∧ 0 ≤ p.gamma1 ∧ 0 ≤ p.gamma2 ∧ 0 ≤ p.gamma3 ∧ 0 ≤ p.alpha ∧ 0 ≤ p.cu1 ∧
    0 ≤ p.cw ∧ 0 < p.sigma1 ∧ 0 < p.sigma2 ∧ 0 < p.sigma3 ∧ 0 ≤ p.sigma4

/-- Definitional equivalence for `SpreadingRates.IsAdmissible`. -/
theorem SpreadingRates.isAdmissible_def (p : SpreadingRates) :
    p.IsAdmissible ↔
      0 < p.eps ∧ 0 ≤ p.gamma1 ∧ 0 ≤ p.gamma2 ∧ 0 ≤ p.gamma3 ∧ 0 ≤ p.alpha ∧ 0 ≤ p.cu1 ∧
        0 ≤ p.cw ∧ 0 < p.sigma1 ∧ 0 < p.sigma2 ∧ 0 < p.sigma3 ∧ 0 ≤ p.sigma4 :=
  Iff.rfl

/-- Every strictly positive `SpreadingRates` satisfies `SpreadingRates.IsAdmissible`. -/
theorem SpreadingRates.IsPositive.isAdmissible {p : SpreadingRates} (hp : p.IsPositive) :
    p.IsAdmissible :=
  ⟨hp.1, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.1.le, hp.2.2.2.2.1.le, hp.2.2.2.2.2.1.le,
    hp.2.2.2.2.2.2.1.le, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.le⟩

/-- Minimum $A\beta$ clearance rate `sigmaMin` is strictly positive whenever `p.IsAdmissible`. -/
theorem SpreadingRates.IsAdmissible.sigmaMin_pos {p : SpreadingRates} (hp : p.IsAdmissible) :
    0 < p.sigmaMin :=
  lt_min hp.2.2.2.2.2.2.2.1 (lt_min hp.2.2.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.2.2.1)

/-- Every row sum of `psdLaplacianCLM W x` sums to zero across nodes whenever `W` is
weight-balanced. -/
theorem sum_psdLaplacianCLM_eq_zero {V : Type*} [Fintype V] [DecidableEq V] {W : Matrix V V ℝ}
    (hbal : W.IsWeightBalanced) (x : EuclideanSpace ℝ V) :
    ∑ i : V, psdLaplacianCLM W x i = 0 := by
  rw [psdLaplacianCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, psdWeightedLaplacian_def]
  calc
    ∑ i : V, (W.outLaplacian *ᵥ x.ofLp) i
        = (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (W.outLaplacian *ᵥ x.ofLp) := by simp [dotProduct]
    _ = ((fun _ : V ↦ (1 : ℝ)) ᵥ* W.outLaplacian) ⬝ᵥ x.ofLp := Matrix.dotProduct_mulVec _ _ _
    _ = 0 := by simp [(Matrix.isWeightBalanced_iff_vecMul_one_outLaplacian W).mp hbal]

end ParametersAndOperators

/-! ### 3. Differential Equations `\eqref{eq:system}` and Packed $A\beta$ Vector Field -/

section SpreadingEquations

variable {V : Type*}

/-- Divided right-hand side for the $A\beta$ monomer equation:
$\epsilon^{-1}(-\gamma_1 L_{A\beta} u_1 + C_{u_1} - \alpha u_1 \odot (u_1 + u_2 + u_3)
 - \sigma_1 u_1)$. -/
noncomputable def abetaRhs1 (p : SpreadingRates)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
    (u₁ u₂ u₃ : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  p.eps⁻¹ • (-(p.gamma1 • L_ab u₁) + constVec p.cu1 -
    p.alpha • vecHadamard u₁ (u₁ + u₂ + u₃) - p.sigma1 • u₁)

/-- Definitional unfolding of `abetaRhs1`. -/
theorem abetaRhs1_def (p : SpreadingRates)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
    (u₁ u₂ u₃ : EuclideanSpace ℝ V) :
    abetaRhs1 p L_ab u₁ u₂ u₃ =
      p.eps⁻¹ • (-(p.gamma1 • L_ab u₁) + constVec p.cu1 -
        p.alpha • vecHadamard u₁ (u₁ + u₂ + u₃) - p.sigma1 • u₁) := rfl

@[simp, grind =] theorem abetaRhs1_apply (p : SpreadingRates)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
    (u₁ u₂ u₃ : EuclideanSpace ℝ V) (i : V) :
    abetaRhs1 p L_ab u₁ u₂ u₃ i =
      p.eps⁻¹ * (-(p.gamma1 * L_ab u₁ i) + p.cu1 -
        p.alpha * (u₁ i * (u₁ i + u₂ i + u₃ i)) - p.sigma1 * u₁ i) := by
  simp [abetaRhs1_def]

/-- Divided right-hand side for the $A\beta$ dimer equation:
$\epsilon^{-1}(-\gamma_2 L_{A\beta} u_2 + \frac{\alpha}{2} u_1 \odot u_1
 - \alpha u_2 \odot (u_1 + u_2 + u_3) - \sigma_2 u_2)$. -/
noncomputable def abetaRhs2 (p : SpreadingRates)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
    (u₁ u₂ u₃ : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  p.eps⁻¹ • (-(p.gamma2 • L_ab u₂) + (p.alpha / 2) • vecHadamard u₁ u₁ -
    p.alpha • vecHadamard u₂ (u₁ + u₂ + u₃) - p.sigma2 • u₂)

/-- Definitional unfolding of `abetaRhs2`. -/
theorem abetaRhs2_def (p : SpreadingRates)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
    (u₁ u₂ u₃ : EuclideanSpace ℝ V) :
    abetaRhs2 p L_ab u₁ u₂ u₃ =
      p.eps⁻¹ • (-(p.gamma2 • L_ab u₂) + (p.alpha / 2) • vecHadamard u₁ u₁ -
        p.alpha • vecHadamard u₂ (u₁ + u₂ + u₃) - p.sigma2 • u₂) := rfl

@[simp, grind =] theorem abetaRhs2_apply (p : SpreadingRates)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
    (u₁ u₂ u₃ : EuclideanSpace ℝ V) (i : V) :
    abetaRhs2 p L_ab u₁ u₂ u₃ i =
      p.eps⁻¹ * (-(p.gamma2 * L_ab u₂ i) + p.alpha / 2 * (u₁ i * u₁ i) -
        p.alpha * (u₂ i * (u₁ i + u₂ i + u₃ i)) - p.sigma2 * u₂ i) := by
  simp [abetaRhs2_def]

/-- Divided right-hand side for the $A\beta$ plaque equation:
$\epsilon^{-1}(\frac{\alpha}{2} \sum_{3 \le j+k < 6} u_j \odot u_k - \sigma_3 u_3)$. -/
noncomputable def abetaRhs3 (p : SpreadingRates)
    (u₁ u₂ u₃ : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  p.eps⁻¹ • ((p.alpha / 2) • abetaAggregSum ![u₁, u₂, u₃] - p.sigma3 • u₃)

/-- Definitional unfolding of `abetaRhs3`. -/
theorem abetaRhs3_def (p : SpreadingRates)
    (u₁ u₂ u₃ : EuclideanSpace ℝ V) :
    abetaRhs3 p u₁ u₂ u₃ =
      p.eps⁻¹ • ((p.alpha / 2) • abetaAggregSum ![u₁, u₂, u₃] - p.sigma3 • u₃) := rfl

@[simp, grind =] theorem abetaRhs3_apply (p : SpreadingRates)
    (u₁ u₂ u₃ : EuclideanSpace ℝ V) (i : V) :
    abetaRhs3 p u₁ u₂ u₃ i =
      p.eps⁻¹ * (p.alpha / 2 * (2 * (u₁ i * u₂ i) + 2 * (u₁ i * u₃ i) +
        u₂ i * u₂ i + 2 * (u₂ i * u₃ i)) - p.sigma3 * u₃ i) := by
  simp [abetaRhs3_def]

/-- Right-hand side for the toxic $\tau$ equation:
$\gamma_3 K[w] + C_w (u_2 - U_w)^+ + s_w(t) - \sigma_4 w$. -/
noncomputable def tauRhs (p : SpreadingRates)
    (K : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (sw : ℝ → EuclideanSpace ℝ V)
    (t : ℝ) (u₂ w : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  p.gamma3 • K w + p.cw • posPartVec (u₂ - constVec p.uw) + sw t - p.sigma4 • w

/-- Definitional unfolding of `tauRhs`. -/
theorem tauRhs_def (p : SpreadingRates)
    (K : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (sw : ℝ → EuclideanSpace ℝ V)
    (t : ℝ) (u₂ w : EuclideanSpace ℝ V) :
    tauRhs p K sw t u₂ w =
      p.gamma3 • K w + p.cw • posPartVec (u₂ - constVec p.uw) + sw t - p.sigma4 • w := rfl

@[simp, grind =] theorem tauRhs_apply (p : SpreadingRates)
    (K : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (sw : ℝ → EuclideanSpace ℝ V)
    (t : ℝ) (u₂ w : EuclideanSpace ℝ V) (i : V) :
    tauRhs p K sw t u₂ w i =
      p.gamma3 * K w i + p.cw * max (u₂ i - p.uw) 0 + sw t i - p.sigma4 * w i := by
  simp [tauRhs_def]

/-- Equivalence between `HasDerivAt u (eps⁻¹ • rhs) t` and the fast-timescale derivative
identity `HasDerivAt (fun s ↦ eps • u s) rhs t` for `eps ≠ 0`. -/
theorem hasDerivAt_smul_abeta_iff {eps : ℝ} (heps : eps ≠ 0)
    {u : ℝ → EuclideanSpace ℝ V} {rhs : EuclideanSpace ℝ V} {t : ℝ} :
    HasDerivAt (fun s ↦ eps • u s) rhs t ↔ HasDerivAt u (eps⁻¹ • rhs) t := by
  have hsmul (c : ℝ) {f : ℝ → EuclideanSpace ℝ V} {f' : EuclideanSpace ℝ V}
      (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ c • f s) (c • f') t := by
    rw [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS] at hf ⊢
    let T : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V :=
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ V)
    refine (T.isBigOTVS_comp.trans_isLittleOTVS hf).congr_left fun p ↦ ?_
    change T (f p.1 - f p.2 - ContinuousLinearMap.toSpanSingleton ℝ f' (p.1 - p.2)) =
      c • f p.1 - c • f p.2 - ContinuousLinearMap.toSpanSingleton ℝ (c • f') (p.1 - p.2)
    rw [map_sub, map_sub, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.toSpanSingleton_apply]
    simp only [T, smul_apply, ContinuousLinearMap.id_apply]
    rw [smul_comm c (p.1 - p.2) f']
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [smul_smul, inv_mul_cancel₀ heps, one_smul] using hsmul eps⁻¹ h
  · simpa only [smul_smul, mul_inv_cancel₀ heps, one_smul] using hsmul eps h

/-- Predicate asserting that `(u₁, u₂, u₃)` solves the decoupled three-compartment $A\beta$
subsystem on `Icc a b`. -/
def IsAbetaSolutionOn (p : SpreadingRates) (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
    (a b : ℝ) (u₁ u₂ u₃ : ℝ → EuclideanSpace ℝ V) : Prop :=
  ContinuousOn u₁ (Icc a b) ∧ ContinuousOn u₂ (Icc a b) ∧ ContinuousOn u₃ (Icc a b) ∧
    ∀ t ∈ Ioo a b,
      HasDerivAt u₁ (abetaRhs1 p L_ab (u₁ t) (u₂ t) (u₃ t)) t ∧
      HasDerivAt u₂ (abetaRhs2 p L_ab (u₁ t) (u₂ t) (u₃ t)) t ∧
      HasDerivAt u₃ (abetaRhs3 p (u₁ t) (u₂ t) (u₃ t)) t

/-- Definitional unfolding of `IsAbetaSolutionOn`. -/
theorem isAbetaSolutionOn_def (p : SpreadingRates)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
    (a b : ℝ) (u₁ u₂ u₃ : ℝ → EuclideanSpace ℝ V) :
    IsAbetaSolutionOn p L_ab a b u₁ u₂ u₃ =
      (ContinuousOn u₁ (Icc a b) ∧ ContinuousOn u₂ (Icc a b) ∧ ContinuousOn u₃ (Icc a b) ∧
        ∀ t ∈ Ioo a b,
          HasDerivAt u₁ (abetaRhs1 p L_ab (u₁ t) (u₂ t) (u₃ t)) t ∧
          HasDerivAt u₂ (abetaRhs2 p L_ab (u₁ t) (u₂ t) (u₃ t)) t ∧
          HasDerivAt u₃ (abetaRhs3 p (u₁ t) (u₂ t) (u₃ t)) t) := rfl

/-- Characterization of `IsAbetaSolutionOn`. -/
@[grind =] theorem isAbetaSolutionOn_iff (p : SpreadingRates)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
    (a b : ℝ) (u₁ u₂ u₃ : ℝ → EuclideanSpace ℝ V) :
    IsAbetaSolutionOn p L_ab a b u₁ u₂ u₃ ↔
      ContinuousOn u₁ (Icc a b) ∧ ContinuousOn u₂ (Icc a b) ∧ ContinuousOn u₃ (Icc a b) ∧
        ∀ t ∈ Ioo a b,
          HasDerivAt u₁ (abetaRhs1 p L_ab (u₁ t) (u₂ t) (u₃ t)) t ∧
          HasDerivAt u₂ (abetaRhs2 p L_ab (u₁ t) (u₂ t) (u₃ t)) t ∧
          HasDerivAt u₃ (abetaRhs3 p (u₁ t) (u₂ t) (u₃ t)) t := Iff.rfl

/-- Predicate asserting that `(u₁, u₂, u₃, w)` solves the full coupled four-compartment
$A\beta$–$\tau$ spreading system on `Icc a b`. -/
def IsSpreadingSolutionOn (p : SpreadingRates)
    (L_ab K : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (sw : ℝ → EuclideanSpace ℝ V)
    (a b : ℝ) (u₁ u₂ u₃ w : ℝ → EuclideanSpace ℝ V) : Prop :=
  IsAbetaSolutionOn p L_ab a b u₁ u₂ u₃ ∧ ContinuousOn w (Icc a b) ∧
    ∀ t ∈ Ioo a b, HasDerivAt w (tauRhs p K sw t (u₂ t) (w t)) t

/-- Definitional unfolding of `IsSpreadingSolutionOn`. -/
theorem isSpreadingSolutionOn_def (p : SpreadingRates)
    (L_ab K : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (sw : ℝ → EuclideanSpace ℝ V)
    (a b : ℝ) (u₁ u₂ u₃ w : ℝ → EuclideanSpace ℝ V) :
    IsSpreadingSolutionOn p L_ab K sw a b u₁ u₂ u₃ w =
      (IsAbetaSolutionOn p L_ab a b u₁ u₂ u₃ ∧ ContinuousOn w (Icc a b) ∧
        ∀ t ∈ Ioo a b, HasDerivAt w (tauRhs p K sw t (u₂ t) (w t)) t) := rfl

/-- Characterization of `IsSpreadingSolutionOn`. -/
@[grind =] theorem isSpreadingSolutionOn_iff (p : SpreadingRates)
    (L_ab K : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (sw : ℝ → EuclideanSpace ℝ V)
    (a b : ℝ) (u₁ u₂ u₃ w : ℝ → EuclideanSpace ℝ V) :
    IsSpreadingSolutionOn p L_ab K sw a b u₁ u₂ u₃ w ↔
      IsAbetaSolutionOn p L_ab a b u₁ u₂ u₃ ∧ ContinuousOn w (Icc a b) ∧
        ∀ t ∈ Ioo a b, HasDerivAt w (tauRhs p K sw t (u₂ t) (w t)) t := Iff.rfl

/-- Total node-summed $A\beta$ concentration $\sum_{i \in V} (u_1(i) + u_2(i) + u_3(i))$. -/
def totalAbetaMass [Fintype V] (u₁ u₂ u₃ : EuclideanSpace ℝ V) : ℝ :=
  ∑ i : V, (u₁ i + u₂ i + u₃ i)

/-- Definitional unfolding of `totalAbetaMass`. -/
theorem totalAbetaMass_def [Fintype V] (u₁ u₂ u₃ : EuclideanSpace ℝ V) :
    totalAbetaMass u₁ u₂ u₃ = ∑ i : V, (u₁ i + u₂ i + u₃ i) := rfl

section PackedField

private def abetaPack (u₁ u₂ u₃ : EuclideanSpace ℝ V) : EuclideanSpace ℝ (Fin 3 × V) :=
  WithLp.toLp 2 (fun q ↦ match q.1 with
    | 0 => u₁ q.2
    | 1 => u₂ q.2
    | 2 => u₃ q.2)

private def abetaProj (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3 × V)) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun i ↦ x (k, i))

private theorem abetaProj_apply (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3 × V)) (i : V) :
    abetaProj k x i = x (k, i) := rfl

private theorem abetaProj_zero_abetaPack (u₁ u₂ u₃ : EuclideanSpace ℝ V) :
    abetaProj 0 (abetaPack u₁ u₂ u₃) = u₁ := rfl

private theorem abetaProj_one_abetaPack (u₁ u₂ u₃ : EuclideanSpace ℝ V) :
    abetaProj 1 (abetaPack u₁ u₂ u₃) = u₂ := rfl

private theorem abetaProj_two_abetaPack (u₁ u₂ u₃ : EuclideanSpace ℝ V) :
    abetaProj 2 (abetaPack u₁ u₂ u₃) = u₃ := rfl

private theorem abetaPack_apply_zero (u₁ u₂ u₃ : EuclideanSpace ℝ V) (i : V) :
    abetaPack u₁ u₂ u₃ (0, i) = u₁ i := rfl

private theorem abetaPack_apply_one (u₁ u₂ u₃ : EuclideanSpace ℝ V) (i : V) :
    abetaPack u₁ u₂ u₃ (1, i) = u₂ i := rfl

private theorem abetaPack_apply_two (u₁ u₂ u₃ : EuclideanSpace ℝ V) (i : V) :
    abetaPack u₁ u₂ u₃ (2, i) = u₃ i := rfl

private theorem abetaPack_proj (x : EuclideanSpace ℝ (Fin 3 × V)) :
    abetaPack (abetaProj 0 x) (abetaProj 1 x) (abetaProj 2 x) = x := by
  ext ⟨k, i⟩; fin_cases k <;> rfl

private theorem abetaPack_sub (u₁ u₂ u₃ v₁ v₂ v₃ : EuclideanSpace ℝ V) :
    abetaPack u₁ u₂ u₃ - abetaPack v₁ v₂ v₃ = abetaPack (u₁ - v₁) (u₂ - v₂) (u₃ - v₃) := by
  ext ⟨k, i⟩; fin_cases k <;> rfl

private noncomputable def abetaField (p : SpreadingRates)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (x : EuclideanSpace ℝ (Fin 3 × V)) :
    EuclideanSpace ℝ (Fin 3 × V) :=
  abetaPack
    (abetaRhs1 p L_ab (abetaProj 0 x) (abetaProj 1 x) (abetaProj 2 x))
    (abetaRhs2 p L_ab (abetaProj 0 x) (abetaProj 1 x) (abetaProj 2 x))
    (abetaRhs3 p (abetaProj 0 x) (abetaProj 1 x) (abetaProj 2 x))

private theorem abetaField_apply_zero (p : SpreadingRates)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (x : EuclideanSpace ℝ (Fin 3 × V)) (i : V)
      :
    abetaField p L_ab x (0, i) =
      abetaRhs1 p L_ab (abetaProj 0 x) (abetaProj 1 x) (abetaProj 2 x) i := rfl

private theorem abetaField_apply_one (p : SpreadingRates)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (x : EuclideanSpace ℝ (Fin 3 × V)) (i : V)
      :
    abetaField p L_ab x (1, i) =
      abetaRhs2 p L_ab (abetaProj 0 x) (abetaProj 1 x) (abetaProj 2 x) i := rfl

private theorem abetaField_apply_two (p : SpreadingRates)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (x : EuclideanSpace ℝ (Fin 3 × V)) (i : V)
      :
    abetaField p L_ab x (2, i) =
      abetaRhs3 p (abetaProj 0 x) (abetaProj 1 x) (abetaProj 2 x) i := rfl

private theorem norm_abetaProj_le [Fintype V] (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3 × V)) :
    ‖abetaProj k x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun k' : Fin 3 ↦ ∑ i : V, x (k', i) ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)

private theorem norm_abetaPack_le_add [Fintype V] (a b c : EuclideanSpace ℝ V) :
    ‖abetaPack a b c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have hsq : ‖abetaPack a b c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [abetaPack_apply_zero, abetaPack_apply_one, abetaPack_apply_two,
      EuclideanSpace.real_norm_sq_eq]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hsq]
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]

private noncomputable def abetaProjCLM [Fintype V] (k : Fin 3) :
    EuclideanSpace ℝ (Fin 3 × V) →L[ℝ] EuclideanSpace ℝ V :=
  ({ toFun := abetaProj k
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace ℝ (Fin 3 × V) →ₗ[ℝ] EuclideanSpace ℝ V).toContinuousLinearMap

private theorem isAbetaSolutionOn_iff_abetaPack [Finite V] {p : SpreadingRates}
    {L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V} {a b : ℝ}
    {u₁ u₂ u₃ : ℝ → EuclideanSpace ℝ V} :
    IsAbetaSolutionOn p L_ab a b u₁ u₂ u₃ ↔
      ContinuousOn (fun t ↦ abetaPack (u₁ t) (u₂ t) (u₃ t)) (Icc a b) ∧
        ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ abetaPack (u₁ s) (u₂ s) (u₃ s))
          (abetaField p L_ab (abetaPack (u₁ t) (u₂ t) (u₃ t))) t := by
  have := Fintype.ofFinite V
  let x : ℝ → EuclideanSpace ℝ (Fin 3 × V) := fun t ↦ abetaPack (u₁ t) (u₂ t) (u₃ t)
  constructor
  · rintro ⟨h1, h2, h3, hd⟩
    refine ⟨?_, fun t ht ↦ ?_⟩
    · have hpi : ContinuousOn (fun t q ↦ x t q) (Icc a b) := by
        rw [continuousOn_pi]
        intro ⟨k, i⟩
        fin_cases k
        · exact (EuclideanSpace.proj i).continuous.comp_continuousOn h1
        · exact (EuclideanSpace.proj i).continuous.comp_continuousOn h2
        · exact (EuclideanSpace.proj i).continuous.comp_continuousOn h3
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 × V ↦ ℝ)).symm.continuous
        |>.comp_continuousOn hpi
    · have hpi : HasDerivAt (fun s q ↦ x s q) (fun q ↦ abetaField p L_ab (x t) q) t := by
        rw [hasDerivAt_pi]
        intro ⟨k, i⟩
        have ⟨d1, d2, d3⟩ := hd t ht
        fin_cases k
        · exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t d1
        · exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t d2
        · exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t d3
      exact (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 3 × V ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi
  · rintro ⟨hx, hd⟩
    refine ⟨(abetaProjCLM 0).continuous.comp_continuousOn hx,
      (abetaProjCLM 1).continuous.comp_continuousOn hx,
      (abetaProjCLM 2).continuous.comp_continuousOn hx, fun t ht ↦ ?_⟩
    have hcomp (k : Fin 3) : HasDerivAt (fun s ↦ abetaProj k (x s))
        (abetaProj k (abetaField p L_ab (x t))) t := by
      change HasDerivAt (abetaProjCLM k ∘ x) (abetaProjCLM k (abetaField p L_ab (x t))) t
      exact (abetaProjCLM k).hasFDerivAt.comp_hasDerivAt t (hd t ht)
    exact ⟨hcomp 0, hcomp 1, hcomp 2⟩

private theorem norm_vecHadamard_sub_le_of_bounds [Fintype V] {Ma Mb : ℝ} (hMa : 0 ≤ Ma)
    (hMb : 0 ≤ Mb) (a b a' b' : EuclideanSpace ℝ V)
    (ha : ∀ i, |a i| ≤ Ma) (hb' : ∀ i, |b' i| ≤ Mb) :
    ‖vecHadamard a b - vecHadamard a' b'‖ ≤ Ma * ‖b - b'‖ + Mb * ‖a - a'‖ := by
  have hsplit : vecHadamard a b - vecHadamard a' b' =
      vecHadamard a (b - b') + vecHadamard (a - a') b' := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, vecHadamard_apply]; ring
  have h1 : ‖vecHadamard a (b - b')‖ ≤ Ma * ‖b - b'‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMa (norm_nonneg _)), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [vecHadamard_apply, PiLp.sub_apply, mul_pow]
    have hsq := (sq_le_sq₀ (abs_nonneg _) hMa).mpr (ha i)
    rw [sq_abs] at hsq
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have h2 : ‖vecHadamard (a - a') b'‖ ≤ Mb * ‖a - a'‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMb (norm_nonneg _)), mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [vecHadamard_apply, PiLp.sub_apply, mul_pow]
    rw [mul_comm (Mb ^ 2)]
    have hsq := (sq_le_sq₀ (abs_nonneg _) hMb).mpr (hb' i)
    rw [sq_abs] at hsq
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private theorem norm_abetaProj_sub_le [Fintype V] (k : Fin 3)
    (x y : EuclideanSpace ℝ (Fin 3 × V)) : ‖abetaProj k x - abetaProj k y‖ ≤ ‖x - y‖ := by
  simpa [show abetaProj k x - abetaProj k y = abetaProj k (x - y) by ext i; rfl] using
    norm_abetaProj_le k (x - y)

private theorem norm_abetaHadamard_sub_le [Fintype V] {M : ℝ} (hM : 0 ≤ M)
    {x y : EuclideanSpace ℝ (Fin 3 × V)} (hx : ∀ q, |x q| ≤ M) (hy : ∀ q, |y q| ≤ M)
    (k₁ k₂ : Fin 3) :
    ‖vecHadamard (abetaProj k₁ x) (abetaProj k₂ x) -
        vecHadamard (abetaProj k₁ y) (abetaProj k₂ y)‖ ≤ 2 * M * ‖x - y‖ := by
  have hvh := norm_vecHadamard_sub_le_of_bounds hM hM
    (abetaProj k₁ x) (abetaProj k₂ x) (abetaProj k₁ y) (abetaProj k₂ y)
    (fun i ↦ hx (k₁, i)) (fun i ↦ hy (k₂, i))
  exact hvh.trans (by
    nlinarith [hM, norm_abetaProj_sub_le k₁ x y, norm_abetaProj_sub_le k₂ x y])

private theorem norm_abetaHadamard_sum_sub_le [Fintype V] {M : ℝ} (hM : 0 ≤ M)
    {x y : EuclideanSpace ℝ (Fin 3 × V)} (hx : ∀ q, |x q| ≤ M) (hy : ∀ q, |y q| ≤ M)
    (k : Fin 3) :
    let sx := abetaProj 0 x + abetaProj 1 x + abetaProj 2 x
    let sy := abetaProj 0 y + abetaProj 1 y + abetaProj 2 y
    ‖vecHadamard (abetaProj k x) sx - vecHadamard (abetaProj k y) sy‖ ≤ 6 * M * ‖x - y‖ := by
  intro sx sy
  have had_sum : ‖sx - sy‖ ≤ 3 * ‖x - y‖ := by
    rw [show sx - sy = (abetaProj 0 x - abetaProj 0 y) + (abetaProj 1 x - abetaProj 1 y) +
      (abetaProj 2 x - abetaProj 2 y) by dsimp [sx, sy]; abel]
    have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (norm_abetaProj_sub_le 0 x y) (norm_abetaProj_sub_le 1 x y))) (norm_abetaProj_sub_le 2 x y))
    linarith
  have hsum_v : ∀ i, |sy i| ≤ 3 * M := fun i ↦ by
    change |abetaProj 0 y i + abetaProj 1 y i + abetaProj 2 y i| ≤ 3 * M
    have h0 : |abetaProj 0 y i| ≤ M := by simpa only [abetaProj_apply] using hy (0, i)
    have h1 : |abetaProj 1 y i| ≤ M := by simpa only [abetaProj_apply] using hy (1, i)
    have h2 : |abetaProj 2 y i| ≤ M := by simpa only [abetaProj_apply] using hy (2, i)
    have htri := (abs_add_le (abetaProj 0 y i + abetaProj 1 y i) (abetaProj 2 y i)).trans
      (add_le_add (abs_add_le (abetaProj 0 y i) (abetaProj 1 y i)) le_rfl)
    linarith
  have hvh := norm_vecHadamard_sub_le_of_bounds hM (by linarith : 0 ≤ 3 * M)
    (abetaProj k x) sx (abetaProj k y) sy (fun i ↦ hx (k, i)) hsum_v
  exact hvh.trans (by nlinarith [hM, had_sum, norm_abetaProj_sub_le k x y])

private theorem norm_abetaRhs_sub_le [Fintype V] {p : SpreadingRates} (hp : 0 < p.eps)
    (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) {M : ℝ} (hM : 0 ≤ M)
    {x y : EuclideanSpace ℝ (Fin 3 × V)} (hx : ∀ q, |x q| ≤ M) (hy : ∀ q, |y q| ≤ M) :
    ‖abetaField p L_ab x - abetaField p L_ab y‖ ≤
      p.eps⁻¹ * ((|p.gamma1| + |p.gamma2|) * ‖L_ab‖ + 20 * |p.alpha| * M +
        (|p.sigma1| + |p.sigma2| + |p.sigma3|)) * ‖x - y‖ := by
  set u₁ := abetaProj 0 x; set u₂ := abetaProj 1 x; set u₃ := abetaProj 2 x
  set v₁ := abetaProj 0 y; set v₂ := abetaProj 1 y; set v₃ := abetaProj 2 y
  have hn (k : Fin 3) := norm_abetaProj_sub_le k x y
  have hprod (k₁ k₂ : Fin 3) := norm_abetaHadamard_sub_le hM hx hy k₁ k₂
  have hprod_sum (k : Fin 3) := norm_abetaHadamard_sum_sub_le hM hx hy k
  have hL (γ : ℝ) (k : Fin 3) :
      ‖γ • L_ab (abetaProj k x - abetaProj k y)‖ ≤ |γ| * ‖L_ab‖ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((L_ab.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hn k) (norm_nonneg _))) (abs_nonneg _)
  have hs (σ : ℝ) (k : Fin 3) : ‖σ • (abetaProj k x - abetaProj k y)‖ ≤ |σ| * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hn k) (abs_nonneg _)
  have hlin1 : ‖abetaRhs1 p L_ab u₁ u₂ u₃ - abetaRhs1 p L_ab v₁ v₂ v₃‖ ≤
      p.eps⁻¹ * (|p.gamma1| * ‖L_ab‖ + 6 * |p.alpha| * M + |p.sigma1|) * ‖x - y‖ := by
    rw [show abetaRhs1 p L_ab u₁ u₂ u₃ - abetaRhs1 p L_ab v₁ v₂ v₃ =
        p.eps⁻¹ • (-(p.gamma1 • L_ab (u₁ - v₁)) -
          p.alpha • (vecHadamard u₁ (u₁ + u₂ + u₃) - vecHadamard v₁ (v₁ + v₂ + v₃)) -
          p.sigma1 • (u₁ - v₁)) by ext i; simp [abetaRhs1, map_sub]; ring]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    have ha : ‖p.alpha • (vecHadamard u₁ (u₁ + u₂ + u₃) - vecHadamard v₁ (v₁ + v₂ + v₃))‖ ≤
        6 * |p.alpha| * M * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      linarith [mul_le_mul_of_nonneg_left (hprod_sum 0) (abs_nonneg p.alpha)]
    have htri : ‖-(p.gamma1 • L_ab (u₁ - v₁)) -
        p.alpha • (vecHadamard u₁ (u₁ + u₂ + u₃) - vecHadamard v₁ (v₁ + v₂ + v₃)) -
        p.sigma1 • (u₁ - v₁)‖ ≤
        (|p.gamma1| * ‖L_ab‖ + 6 * |p.alpha| * M + |p.sigma1|) * ‖x - y‖ := by
      refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
      rw [norm_neg]
      linarith [hL p.gamma1 0, hs p.sigma1 0]
    exact (mul_le_mul_of_nonneg_left htri (inv_pos.mpr hp).le).trans_eq (by ring)
  have hlin2 : ‖abetaRhs2 p L_ab u₁ u₂ u₃ - abetaRhs2 p L_ab v₁ v₂ v₃‖ ≤
      p.eps⁻¹ * (|p.gamma2| * ‖L_ab‖ + 7 * |p.alpha| * M + |p.sigma2|) * ‖x - y‖ := by
    rw [show abetaRhs2 p L_ab u₁ u₂ u₃ - abetaRhs2 p L_ab v₁ v₂ v₃ =
        p.eps⁻¹ • (-(p.gamma2 • L_ab (u₂ - v₂)) +
          (p.alpha / 2) • (vecHadamard u₁ u₁ - vecHadamard v₁ v₁) -
          p.alpha • (vecHadamard u₂ (u₁ + u₂ + u₃) - vecHadamard v₂ (v₁ + v₂ + v₃)) -
          p.sigma2 • (u₂ - v₂)) by ext i; simp [abetaRhs2, map_sub]; ring]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    have hb : ‖(p.alpha / 2) • (vecHadamard u₁ u₁ - vecHadamard v₁ v₁)‖ ≤
        |p.alpha| * M * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      linarith [mul_le_mul_of_nonneg_left (hprod 0 0) (by positivity : 0 ≤ |p.alpha| / 2)]
    have ha : ‖p.alpha • (vecHadamard u₂ (u₁ + u₂ + u₃) - vecHadamard v₂ (v₁ + v₂ + v₃))‖ ≤
        6 * |p.alpha| * M * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      linarith [mul_le_mul_of_nonneg_left (hprod_sum 1) (abs_nonneg p.alpha)]
    have htri : ‖-(p.gamma2 • L_ab (u₂ - v₂)) +
        (p.alpha / 2) • (vecHadamard u₁ u₁ - vecHadamard v₁ v₁) -
        p.alpha • (vecHadamard u₂ (u₁ + u₂ + u₃) - vecHadamard v₂ (v₁ + v₂ + v₃)) -
        p.sigma2 • (u₂ - v₂)‖ ≤
        (|p.gamma2| * ‖L_ab‖ + 7 * |p.alpha| * M + |p.sigma2|) * ‖x - y‖ := by
      refine (norm_sub_le _ _).trans
        ((add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans
          ?_)
      rw [norm_neg]
      linarith [hL p.gamma2 1, hs p.sigma2 1]
    exact (mul_le_mul_of_nonneg_left htri (inv_pos.mpr hp).le).trans_eq (by ring)
  have hlin3 : ‖abetaRhs3 p u₁ u₂ u₃ - abetaRhs3 p v₁ v₂ v₃‖ ≤
      p.eps⁻¹ * (7 * |p.alpha| * M + |p.sigma3|) * ‖x - y‖ := by
    let aggDiff : EuclideanSpace ℝ V :=
      (2 : ℝ) • (vecHadamard u₁ u₂ - vecHadamard v₁ v₂) +
        (2 : ℝ) • (vecHadamard u₁ u₃ - vecHadamard v₁ v₃) +
        (vecHadamard u₂ u₂ - vecHadamard v₂ v₂) +
        (2 : ℝ) • (vecHadamard u₂ u₃ - vecHadamard v₂ v₃)
    rw [show abetaRhs3 p u₁ u₂ u₃ - abetaRhs3 p v₁ v₂ v₃ =
        p.eps⁻¹ • ((p.alpha / 2) • aggDiff - p.sigma3 • (u₃ - v₃)) by
      ext i; simp [abetaRhs3, aggDiff]; ring]
    have hag : ‖aggDiff‖ ≤ 14 * M * ‖x - y‖ := by
      have hsc (a b : Fin 3) : ‖(2 : ℝ) • (vecHadamard (abetaProj a x) (abetaProj b x) -
          vecHadamard (abetaProj a y) (abetaProj b y))‖ ≤ 4 * M * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs, show |(2 : ℝ)| = 2 by norm_num]
        linarith [hprod a b]
      refine (norm_add_le _ _).trans
        ((add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans
          ?_)
      linarith [hsc 0 1, hsc 0 2, hprod 1 1, hsc 1 2]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    have ha : ‖(p.alpha / 2) • aggDiff‖ ≤ 7 * |p.alpha| * M * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      linarith [mul_le_mul_of_nonneg_left hag (by positivity : 0 ≤ |p.alpha| / 2)]
    have htri : ‖(p.alpha / 2) • aggDiff - p.sigma3 • (u₃ - v₃)‖ ≤
        (7 * |p.alpha| * M + |p.sigma3|) * ‖x - y‖ :=
      (norm_sub_le _ _).trans (by linarith [hs p.sigma3 2])
    exact (mul_le_mul_of_nonneg_left htri (inv_pos.mpr hp).le).trans_eq (by ring)
  rw [abetaField, abetaField, abetaPack_sub]
  refine (norm_abetaPack_le_add _ _ _).trans ((add_le_add (add_le_add hlin1 hlin2) hlin3).trans ?_)
  linarith [show p.eps⁻¹ * (|p.gamma1| * ‖L_ab‖ + 6 * |p.alpha| * M + |p.sigma1|) * ‖x - y‖ +
      p.eps⁻¹ * (|p.gamma2| * ‖L_ab‖ + 7 * |p.alpha| * M + |p.sigma2|) * ‖x - y‖ +
      p.eps⁻¹ * (7 * |p.alpha| * M + |p.sigma3|) * ‖x - y‖ =
      p.eps⁻¹ * ((|p.gamma1| + |p.gamma2|) * ‖L_ab‖ + 20 * |p.alpha| * M +
        (|p.sigma1| + |p.sigma2| + |p.sigma3|)) * ‖x - y‖ by ring]

private theorem lipschitzOnWith_abetaField_boxCube [Fintype V] {p : SpreadingRates}
    (hp : 0 < p.eps) (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (l u : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L (abetaField p L_ab) (ODE.boxCube (Fin 3 × V) l u) := by
  let M : ℝ := max |l| |u|
  let C : ℝ := p.eps⁻¹ * ((|p.gamma1| + |p.gamma2|) * ‖L_ab‖ + 20 * |p.alpha| * M +
    (|p.sigma1| + |p.sigma2| + |p.sigma3|))
  have hM : 0 ≤ M := le_trans (abs_nonneg l) (le_max_left _ _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal C hC, dist_eq_norm, dist_eq_norm]
  have hbnd : ∀ z ∈ ODE.boxCube (Fin 3 × V) l u, ∀ q : Fin 3 × V, |z q| ≤ M := fun z hz q ↦ by
    have hzq := hz q
    exact abs_le.mpr ⟨by linarith [neg_abs_le l, le_max_left |l| |u|],
      by linarith [le_abs_self u, le_max_right |l| |u|]⟩
  exact norm_abetaRhs_sub_le hp L_ab hM (hbnd x hx) (hbnd y hy)

private theorem abetaField_inward [Fintype V] [DecidableEq V] {p : SpreadingRates}
    (hp : p.IsAdmissible) {W_ab : Matrix V V ℝ} (hW : ∀ i j, i ≠ j → 0 ≤ W_ab i j) :
    ∀ y ∈ ODE.nonnegOrthant (Fin 3 × V), ∀ q : Fin 3 × V, y q = 0 →
      0 ≤ abetaField p (psdLaplacianCLM W_ab) y q := by
  intro y hy ⟨k, i⟩ hyq
  have hlap (u : EuclideanSpace ℝ V) (hu_nn : ∀ j, 0 ≤ u j) (hui : u i = 0) :
      0 ≤ -(psdLaplacianCLM W_ab u i) := by
    rw [psdLaplacianCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, psdWeightedLaplacian_def,
      Matrix.outLaplacian_mulVec_apply]
    simp only [hui, zero_sub, mul_neg, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [hui]
    · exact mul_nonneg (hW i j hij) (hu_nn j)
  have heps : 0 ≤ p.eps⁻¹ := (inv_pos.mpr hp.1).le
  fin_cases k
  · change 0 ≤ abetaField p (psdLaplacianCLM W_ab) y (0, i)
    have hu1 : abetaProj 0 y i = 0 := hyq
    have hL := hlap (abetaProj 0 y) (fun j ↦ hy (0, j)) hu1
    rw [abetaField_apply_zero, abetaRhs1]
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
      vecHadamard_apply, constVec_apply, hu1, zero_mul, mul_zero, sub_zero]
    exact mul_nonneg heps (add_nonneg (by rw [← mul_neg]; exact mul_nonneg hp.2.1 hL)
      hp.2.2.2.2.2.1)
  · change 0 ≤ abetaField p (psdLaplacianCLM W_ab) y (1, i)
    have hu2 : abetaProj 1 y i = 0 := hyq
    have hL := hlap (abetaProj 1 y) (fun j ↦ hy (1, j)) hu2
    rw [abetaField_apply_one, abetaRhs2]
    simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, smul_eq_mul,
      vecHadamard_apply, hu2, zero_mul, mul_zero, sub_zero]
    exact mul_nonneg heps (add_nonneg (by rw [← mul_neg]; exact mul_nonneg hp.2.2.1 hL)
      (mul_nonneg (div_nonneg hp.2.2.2.2.1 zero_le_two) (mul_self_nonneg _)))
  · change 0 ≤ abetaField p (psdLaplacianCLM W_ab) y (2, i)
    have hu3 : y (2, i) = 0 := hyq
    rw [abetaField_apply_two, abetaRhs3]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abetaAggregSum_apply,
      abetaProj_apply, hu3, mul_zero, add_zero, sub_zero]
    exact mul_nonneg heps (mul_nonneg (div_nonneg hp.2.2.2.2.1 zero_le_two)
      (add_nonneg (mul_nonneg zero_le_two (mul_nonneg (hy (0, i)) (hy (1, i))))
        (mul_self_nonneg (y (1, i)))))

end PackedField

end SpreadingEquations

/-! ### 4. A Priori $L^1$ Mass Bound and Global Well-Posedness on `[a, b]` -/

section WellPosedness

variable {V : Type*}

/-- **A priori total-$A\beta$ mass dissipation bound**: along any nonnegative solution
`(u₁, u₂, u₃)` of the decoupled $A\beta$ subsystem on `Icc a b` with weight-balanced `W_ab`,
the node-summed $A\beta$ mass `totalAbetaMass (u₁ t) (u₂ t) (u₃ t)` cannot exceed
`max (totalAbetaMass (u₁ a) (u₂ a) (u₃ a)) ((Fintype.card V : ℝ) * p.cu1 / p.sigmaMin)`. -/
theorem abeta_total_mass_le [Fintype V] [DecidableEq V] {p : SpreadingRates} (hp : p.IsAdmissible)
    {W_ab : Matrix V V ℝ} (hbal : W_ab.IsWeightBalanced) {a b : ℝ}
    {u₁ u₂ u₃ : ℝ → EuclideanSpace ℝ V}
    (hsol : IsAbetaSolutionOn p (psdLaplacianCLM W_ab) a b u₁ u₂ u₃)
    (hnn : ∀ t ∈ Icc a b, ∀ i, 0 ≤ u₁ t i ∧ 0 ≤ u₂ t i ∧ 0 ≤ u₃ t i) :
    ∀ t ∈ Icc a b, totalAbetaMass (u₁ t) (u₂ t) (u₃ t) ≤
      max (totalAbetaMass (u₁ a) (u₂ a) (u₃ a))
        ((Fintype.card V : ℝ) * p.cu1 / p.sigmaMin) := by
  intro t ht
  set M_eq : ℝ := (Fintype.card V : ℝ) * p.cu1 / p.sigmaMin
  let M : ℝ → ℝ := fun s ↦ totalAbetaMass (u₁ s) (u₂ s) (u₃ s)
  let f : ℝ → ℝ := fun s ↦ M s - M_eq
  let M' : ℝ → ℝ := fun s ↦ ∑ i : V, (abetaRhs1 p (psdLaplacianCLM W_ab) (u₁ s) (u₂ s) (u₃ s) i +
    abetaRhs2 p (psdLaplacianCLM W_ab) (u₁ s) (u₂ s) (u₃ s) i +
    abetaRhs3 p (u₁ s) (u₂ s) (u₃ s) i)
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hcoord (u : ℝ → EuclideanSpace ℝ V) (hu : ContinuousOn u (Icc a b)) (i : V) :
      ContinuousOn (fun s ↦ u s i) (Icc a t) :=
    ((EuclideanSpace.proj i).continuous.comp_continuousOn hu).mono hsub
  have hf_cont : ContinuousOn f (Icc a t) := by
    have h1 := hcoord u₁ hsol.1
    have h2 := hcoord u₂ hsol.2.1
    have h3 := hcoord u₃ hsol.2.2.1
    change ContinuousOn (fun s ↦ (∑ i : V, (u₁ s i + u₂ s i + u₃ s i)) - M_eq) (Icc a t)
    fun_prop
  have hf_deriv : ∀ s ∈ Ioo a t, HasDerivAt f (M' s) s := fun s hs ↦ by
    have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
    obtain ⟨d1, d2, d3⟩ := hsol.2.2.2 s hs_ab
    have hsum_d : HasDerivAt M (M' s) s := HasDerivAt.fun_sum fun i _ ↦
      (((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s d1).add
        ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s d2)).add
        ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s d3)
    exact hsum_d.sub_const M_eq
  have hineq : ∀ s ∈ Ioo a t, M' s ≤ -(p.sigmaMin / p.eps) * f s := fun s hs ↦ by
    have hs_ab : s ∈ Icc a b := Ioo_subset_Icc_self ⟨hs.1, hs.2.trans_le ht.2⟩
    have hlap1 := sum_psdLaplacianCLM_eq_zero hbal (u₁ s)
    have hlap2 := sum_psdLaplacianCLM_eq_zero hbal (u₂ s)
    have hsum_expand : p.eps * M' s =
        (Fintype.card V : ℝ) * p.cu1 -
          p.gamma1 * (∑ i : V, psdLaplacianCLM W_ab (u₁ s) i) -
          p.gamma2 * (∑ i : V, psdLaplacianCLM W_ab (u₂ s) i) -
          (p.alpha / 2) * (∑ i : V, (u₁ s i + u₂ s i) ^ 2) -
          ∑ i : V, (p.sigma1 * u₁ s i + p.sigma2 * u₂ s i + p.sigma3 * u₃ s i) := by
      have hterm (i : V) :
          p.eps * (abetaRhs1 p (psdLaplacianCLM W_ab) (u₁ s) (u₂ s) (u₃ s) i +
            abetaRhs2 p (psdLaplacianCLM W_ab) (u₁ s) (u₂ s) (u₃ s) i +
            abetaRhs3 p (u₁ s) (u₂ s) (u₃ s) i) =
            p.cu1 - p.gamma1 * psdLaplacianCLM W_ab (u₁ s) i -
              p.gamma2 * psdLaplacianCLM W_ab (u₂ s) i -
              (p.alpha / 2) * (u₁ s i + u₂ s i) ^ 2 -
              (p.sigma1 * u₁ s i + p.sigma2 * u₂ s i + p.sigma3 * u₃ s i) := by
        have hagg := abetaAggreg_total_apply p.alpha (u₁ s) (u₂ s) (u₃ s) i
        simp only [abetaRhs1, abetaRhs2, abetaRhs3, PiLp.smul_apply, PiLp.sub_apply,
          PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, constVec_apply] at hagg ⊢
        rw [← mul_add, ← mul_add, ← mul_assoc, mul_inv_cancel₀ hp.1.ne', one_mul]
        linarith
      rw [Finset.mul_sum]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hagg_nonneg : 0 ≤ (p.alpha / 2) * ∑ i : V, (u₁ s i + u₂ s i) ^ 2 :=
      mul_nonneg (div_nonneg hp.2.2.2.2.1 zero_le_two)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hclr_ge : p.sigmaMin * M s ≤
        ∑ i : V, (p.sigma1 * u₁ s i + p.sigma2 * u₂ s i + p.sigma3 * u₃ s i) := by
      dsimp only [M]
      rw [totalAbetaMass_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hnn s hs_ab i
      have h1 := mul_le_mul_of_nonneg_right p.sigmaMin_le_one hi.1
      have h2 := mul_le_mul_of_nonneg_right p.sigmaMin_le_two hi.2.1
      have h3 := mul_le_mul_of_nonneg_right p.sigmaMin_le_three hi.2.2
      linarith
    have hpe : p.eps * M' s ≤ (Fintype.card V : ℝ) * p.cu1 - p.sigmaMin * M s := by
      rw [hsum_expand, hlap1, hlap2]; linarith
    have hsmin : p.sigmaMin ≠ 0 := hp.sigmaMin_pos.ne'
    have hrhs : -(p.sigmaMin / p.eps) * f s =
        ((Fintype.card V : ℝ) * p.cu1 - p.sigmaMin * M s) / p.eps := by
      dsimp [f, M_eq]
      field_simp [hp.1.ne', hsmin]
      ring
    rw [hrhs, le_div_iff₀ hp.1, mul_comm (M' s) p.eps]
    exact hpe
  have hcomp := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 hf_cont continuousOn_const
    intervalIntegrable_const hf_deriv hineq
  have hexp_pos : 0 < Real.exp (∫ _ in a..t, -(p.sigmaMin / p.eps)) := Real.exp_pos _
  have hexp_le_one : Real.exp (∫ _ in a..t, -(p.sigmaMin / p.eps)) ≤ 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1)
      (neg_nonpos.mpr (div_nonneg hp.sigmaMin_pos.le hp.1.le))
  have hf_bound : f t ≤ max (f a) 0 := by
    rcases le_total (f a) 0 with hfa | hfa
    · exact hcomp.trans <| (mul_nonpos_of_nonpos_of_nonneg hfa hexp_pos.le).trans (le_max_right _ _)
    · exact hcomp.trans <| (mul_le_of_le_one_right hfa hexp_le_one).trans (le_max_left _ _)
  dsimp only [f, M] at hf_bound
  rcases le_total (totalAbetaMass (u₁ a) (u₂ a) (u₃ a)) M_eq with hma | hma
  · rw [max_eq_right (sub_nonpos.mpr hma)] at hf_bound
    exact (sub_le_iff_le_add'.mp hf_bound).trans (by linarith [le_max_right (M a) M_eq])
  · rw [max_eq_left (sub_nonneg.mpr hma)] at hf_bound
    exact (by linarith : totalAbetaMass (u₁ t) (u₂ t) (u₃ t) ≤ M a).trans (le_max_left (M a) M_eq)

private theorem mem_boxCube_zero_of_totalAbetaMass_lt [Fintype V] {R : ℝ}
    {x : EuclideanSpace ℝ (Fin 3 × V)} (hx_nn : x ∈ ODE.nonnegOrthant (Fin 3 × V))
    (hM : totalAbetaMass (abetaProj 0 x) (abetaProj 1 x) (abetaProj 2 x) < R) :
    x ∈ ODE.boxCube (Fin 3 × V) 0 R := by
  intro ⟨k, i⟩
  refine ⟨hx_nn (k, i), ?_⟩
  have hsum_i : x (k, i) ≤ abetaProj 0 x i + abetaProj 1 x i + abetaProj 2 x i := by
    change x (k, i) ≤ x (0, i) + x (1, i) + x (2, i)
    fin_cases k <;> simp <;> linarith [hx_nn (0, i), hx_nn (1, i), hx_nn (2, i)]
  have hxi_le : x (k, i) ≤ totalAbetaMass (abetaProj 0 x) (abetaProj 1 x) (abetaProj 2 x) :=
    hsum_i.trans (Finset.single_le_sum (fun j _ ↦
      add_nonneg (add_nonneg (hx_nn (0, j)) (hx_nn (1, j))) (hx_nn (2, j))) (Finset.mem_univ i))
  exact hxi_le.trans hM.le

private theorem norm_le_mem_boxCube_neg_self [Fintype V] {B : ℝ} (hB : 0 ≤ B)
    {z : EuclideanSpace ℝ (Fin 3 × V)} (hz : ‖z‖ ≤ B) :
    z ∈ ODE.boxCube (Fin 3 × V) (-B) B := fun q ↦ by
  have hsq : |z q| ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)
  have habs : |z q| ≤ B := (sq_le_sq₀ (abs_nonneg _) hB).mp
    (hsq.trans (pow_le_pow_left₀ (norm_nonneg z) hz 2))
  exact ⟨by linarith [neg_abs_le (z q)], by linarith [le_abs_self (z q)]⟩

private theorem continuousOn_totalAbetaMass_abetaProj [Fintype V] {a b : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3 × V)} (hx : ContinuousOn x (Icc a b)) :
    ContinuousOn (fun t ↦ totalAbetaMass (abetaProj 0 (x t))
      (abetaProj 1 (x t)) (abetaProj 2 (x t))) (Icc a b) := by
  have hp_cont (k : Fin 3) (i : V) : ContinuousOn (fun t ↦ x t (k, i)) (Icc a b) :=
    (EuclideanSpace.proj (k, i)).continuous.comp_continuousOn hx
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  exact ((hp_cont 0 i).add (hp_cont 1 i)).add (hp_cont 2 i)

private theorem eqOn_abeta_sol_on_Icc [Finite V] {p : SpreadingRates}
    (hp : 0 < p.eps) (L_ab : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) {a b R : ℝ} (hR : 0 ≤ R)
    {u₁ u₂ u₃ v₁ v₂ v₃ : ℝ → EuclideanSpace ℝ V}
    (hu_sol : IsAbetaSolutionOn p L_ab a b u₁ u₂ u₃)
    (hv_sol : IsAbetaSolutionOn p L_ab a b v₁ v₂ v₃)
    (hu_box : ∀ t ∈ Ioo a b, abetaPack (u₁ t) (u₂ t) (u₃ t) ∈ ODE.boxCube (Fin 3 × V) 0 R)
    (hva : v₁ a = u₁ a) (hvb : v₂ a = u₂ a) (hvc : v₃ a = u₃ a) :
    EqOn v₁ u₁ (Icc a b) ∧ EqOn v₂ u₂ (Icc a b) ∧ EqOn v₃ u₃ (Icc a b) := by
  have := Fintype.ofFinite V
  let x : ℝ → EuclideanSpace ℝ (Fin 3 × V) := fun t ↦ abetaPack (u₁ t) (u₂ t) (u₃ t)
  let y : ℝ → EuclideanSpace ℝ (Fin 3 × V) := fun t ↦ abetaPack (v₁ t) (v₂ t) (v₃ t)
  obtain ⟨hx_cont, hx_dIoo⟩ := isAbetaSolutionOn_iff_abetaPack.mp hu_sol
  obtain ⟨hy_cont, hy_dIoo⟩ := isAbetaSolutionOn_iff_abetaPack.mp hv_sol
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
  let B : ℝ := max R C
  have hB : 0 ≤ B := hR.trans (le_max_left R C)
  obtain ⟨LB, hLipB⟩ := lipschitzOnWith_abetaField_boxCube hp L_ab (-B) B (V := V)
  have hgr := ODE.norm_sol_sub_le_of_perturbed (v₁ := fun _ ↦ abetaField p L_ab)
    (v₂ := fun _ ↦ abetaField p L_ab) (s := fun _ ↦ ODE.boxCube (Fin 3 × V) (-B) B)
    (L := LB) (δ := 0) hy_cont hy_dIoo
    (fun t ht ↦ norm_le_mem_boxCube_neg_self hB ((hC t (Ioo_subset_Icc_self ht)).trans
      (le_max_right R C)))
    hx_cont hx_dIoo
    (fun t ht q ↦ ⟨by linarith [(hu_box t ht q).1], (hu_box t ht q).2.trans (le_max_left R C)⟩)
    (fun _ _ u hu w hw ↦ hLipB.norm_sub_le hu hw) (fun _ _ ↦ by simp)
  have hy_eq_x : ∀ t ∈ Icc a b, y t = x t := fun t ht ↦ by
    have ht_gr := hgr t ht
    have hy_a : abetaPack (v₁ a) (v₂ a) (v₃ a) = abetaPack (u₁ a) (u₂ a) (u₃ a) := by
      rw [hva, hvb, hvc]
    rw [hy_a, sub_self, norm_zero, gronwallBound_ε0_δ0] at ht_gr
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ht_gr)
  exact ⟨fun t ht ↦ congrArg (abetaProj 0) (hy_eq_x t ht),
    fun t ht ↦ congrArg (abetaProj 1) (hy_eq_x t ht),
    fun t ht ↦ congrArg (abetaProj 2) (hy_eq_x t ht)⟩

private theorem mem_boxCube_of_clamped_abeta_sol [Fintype V] [DecidableEq V] {p : SpreadingRates}
    (hp : p.IsAdmissible) {W_ab : Matrix V V ℝ} (hW_bal : W_ab.IsWeightBalanced)
    {a b R : ℝ}
    {vClamp : ℝ → EuclideanSpace ℝ (Fin 3 × V) → EuclideanSpace ℝ (Fin 3 × V)}
    (hv_eq : ∀ z ∈ ODE.boxCube (Fin 3 × V) 0 R,
      vClamp 0 z = abetaField p (psdLaplacianCLM W_ab) z)
    (hx_v : ∀ s, vClamp s = vClamp 0)
    {x : ℝ → EuclideanSpace ℝ (Fin 3 × V)} (hx_cont : ContinuousOn x (Icc a b))
    (hx_dIoo : ∀ s ∈ Ioo a b, HasDerivAt x (vClamp s (x s)) s)
    (hx_nn : ∀ t ∈ Icc a b, x t ∈ ODE.nonnegOrthant (Fin 3 × V))
    (hMa_lt : totalAbetaMass (abetaProj 0 (x a)) (abetaProj 1 (x a)) (abetaProj 2 (x a)) < R)
    (hEq_le : (Fintype.card V : ℝ) * p.cu1 / p.sigmaMin < R) :
    ∀ t ∈ Icc a b, x t ∈ ODE.boxCube (Fin 3 × V) 0 R := by
  let u₁ : ℝ → EuclideanSpace ℝ V := fun t ↦ abetaProj 0 (x t)
  let u₂ : ℝ → EuclideanSpace ℝ V := fun t ↦ abetaProj 1 (x t)
  let u₃ : ℝ → EuclideanSpace ℝ V := fun t ↦ abetaProj 2 (x t)
  have hx_pack : (fun t ↦ abetaPack (u₁ t) (u₂ t) (u₃ t)) = x :=
    funext fun t ↦ abetaPack_proj (x t)
  let Kset : Set ℝ := {t ∈ Icc a b | R ≤ totalAbetaMass (u₁ t) (u₂ t) (u₃ t)}
  have hM_cont : ContinuousOn (fun t ↦ totalAbetaMass (u₁ t) (u₂ t) (u₃ t)) (Icc a b) :=
    continuousOn_totalAbetaMass_abetaProj hx_cont
  have hK_empty : Kset = ∅ := by
    by_contra hne
    have hK_closed : IsClosed Kset :=
      hM_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨t₁, ht₁_mem, ht₁_min⟩ :=
      (isCompact_Icc.of_isClosed_subset hK_closed fun _ h ↦ h.1).exists_isLeast
        (Set.nonempty_iff_ne_empty.mpr hne)
    have hat₁ : a < t₁ := by
      by_contra hle
      have hle' : t₁ = a := le_antisymm (not_lt.mp hle) ht₁_mem.1.1
      linarith [ht₁_mem.2, hle' ▸ hMa_lt]
    have hx_sub_box : ∀ s ∈ Ioo a t₁, x s ∈ ODE.boxCube (Fin 3 × V) 0 R := fun s hs ↦ by
      have hs_ab : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩
      exact mem_boxCube_zero_of_totalAbetaMass_lt (hx_nn s hs_ab)
        (by by_contra hge; exact hs.2.not_ge (ht₁_min ⟨hs_ab, not_lt.mp hge⟩))
    have hx_sub_sol : IsAbetaSolutionOn p (psdLaplacianCLM W_ab) a t₁ u₁ u₂ u₃ := by
      rw [isAbetaSolutionOn_iff_abetaPack, hx_pack]
      refine ⟨hx_cont.mono (Icc_subset_Icc le_rfl ht₁_mem.1.2), fun s hs ↦ ?_⟩
      have hd_s := hx_dIoo s ⟨hs.1, hs.2.trans_le ht₁_mem.1.2⟩
      rwa [hx_v s, hv_eq (x s) (hx_sub_box s hs)] at hd_s
    have hM_t1_le := abeta_total_mass_le hp hW_bal hx_sub_sol
      (fun s hs i ↦ ⟨hx_nn s ⟨hs.1, hs.2.trans ht₁_mem.1.2⟩ (0, i),
        hx_nn s ⟨hs.1, hs.2.trans ht₁_mem.1.2⟩ (1, i),
        hx_nn s ⟨hs.1, hs.2.trans ht₁_mem.1.2⟩ (2, i)⟩)
      t₁ ⟨hat₁.le, le_rfl⟩
    have hmax_lt : max (totalAbetaMass (u₁ a) (u₂ a) (u₃ a))
        ((Fintype.card V : ℝ) * p.cu1 / p.sigmaMin) < R := max_lt hMa_lt hEq_le
    linarith [ht₁_mem.2, hM_t1_le]
  intro t ht
  refine mem_boxCube_zero_of_totalAbetaMass_lt (hx_nn t ht) ?_
  by_contra hge
  have ht_mem : t ∈ Kset := ⟨ht, not_lt.mp hge⟩
  rw [hK_empty] at ht_mem
  exact ht_mem

private theorem exists_abeta_clamped_box_sol [Fintype V] [DecidableEq V] {p : SpreadingRates}
    (hp : p.IsAdmissible) {W_ab : Matrix V V ℝ} (hW_nn : ∀ i j, i ≠ j → 0 ≤ W_ab i j)
    (hW_bal : W_ab.IsWeightBalanced) {a b : ℝ} (hab : a ≤ b)
    (u₁₀ u₂₀ u₃₀ : EuclideanSpace ℝ V)
    (hu₁₀ : ∀ i, 0 ≤ u₁₀ i) (hu₂₀ : ∀ i, 0 ≤ u₂₀ i) (hu₃₀ : ∀ i, 0 ≤ u₃₀ i) :
    let R₀ : ℝ := max (totalAbetaMass u₁₀ u₂₀ u₃₀) ((Fintype.card V : ℝ) * p.cu1 / p.sigmaMin)
    let R : ℝ := R₀ + 1
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3 × V),
      ContinuousOn x (Icc a b) ∧ x a = abetaPack u₁₀ u₂₀ u₃₀ ∧
      (∀ t ∈ Ioo a b, HasDerivAt x (abetaField p (psdLaplacianCLM W_ab) (x t)) t) ∧
      (∀ t ∈ Icc a b, x t ∈ ODE.nonnegOrthant (Fin 3 × V)) ∧
      (∀ t ∈ Icc a b, x t ∈ ODE.boxCube (Fin 3 × V) 0 R) := by
  intro R₀ R
  have hR₀ : 0 ≤ R₀ :=
    (Finset.sum_nonneg fun i _ ↦
      add_nonneg (add_nonneg (hu₁₀ i) (hu₂₀ i)) (hu₃₀ i)).trans (le_max_left _ _)
  have hR : 0 ≤ R := by linarith
  obtain ⟨L, hLip⟩ := lipschitzOnWith_abetaField_boxCube hp.1 (psdLaplacianCLM W_ab) 0 R (V := V)
  let vClamp : ℝ → EuclideanSpace ℝ (Fin 3 × V) → EuclideanSpace ℝ (Fin 3 × V) :=
    fun _ z ↦ abetaField p (psdLaplacianCLM W_ab) (ODE.clampCube hR z)
  have hv_lip : ∀ t ∈ Icc a b, LipschitzWith L (vClamp t) := fun _ _ ↦
    LipschitzWith.of_dist_le_mul fun y z ↦
      (hLip.dist_le_mul _ (ODE.clampCube_mem_boxCube hR y) _
        (ODE.clampCube_mem_boxCube hR z)).trans <| mul_le_mul_of_nonneg_left
          (by simpa only [NNReal.coe_one, one_mul] using
            (ODE.lipschitzWith_one_clampCube hR).dist_le_mul y z) L.2
  let x₀ : EuclideanSpace ℝ (Fin 3 × V) := abetaPack u₁₀ u₂₀ u₃₀
  have hx₀_nn : x₀ ∈ ODE.nonnegOrthant (Fin 3 × V) := fun ⟨k, i⟩ ↦ by
    fin_cases k <;> [exact hu₁₀ i; exact hu₂₀ i; exact hu₃₀ i]
  obtain ⟨x, hx_cont, hx_a, _, hx_dIoo, -, -⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (E := EuclideanSpace ℝ (Fin 3 × V)) (v := vClamp)
      hab (fun _ ↦ continuousOn_const) hv_lip x₀
  have hx_nn : ∀ t ∈ Icc a b, x t ∈ ODE.nonnegOrthant (Fin 3 × V) :=
    ODE.mem_nonnegOrthant_of_inward (v := vClamp) hx_cont hx_dIoo (hx_a ▸ hx₀_nn)
      (fun t ht y z ↦ (hv_lip t (Ioo_subset_Icc_self ht)).norm_sub_le y z)
      (fun t _ y _ q hq ↦ abetaField_inward hp hW_nn _
        (fun r ↦ (ODE.clampCube_mem_boxCube hR y r).1)
        q (ODE.clampCube_apply_eq_left_of_le hR hq.le))
  have ha_eq : totalAbetaMass (abetaProj 0 (x a)) (abetaProj 1 (x a)) (abetaProj 2 (x a)) =
      totalAbetaMass u₁₀ u₂₀ u₃₀ := by
    rw [hx_a, abetaProj_zero_abetaPack, abetaProj_one_abetaPack, abetaProj_two_abetaPack]
  have hx_box : ∀ t ∈ Icc a b, x t ∈ ODE.boxCube (Fin 3 × V) 0 R :=
    mem_boxCube_of_clamped_abeta_sol hp hW_bal
      (fun z hz ↦ by dsimp only [vClamp]; rw [ODE.clampCube_eq_self hR hz])
      (fun _ ↦ rfl) hx_cont hx_dIoo hx_nn
      (ha_eq ▸ (le_max_left _ _).trans_lt (lt_add_one R₀))
      ((le_max_right (totalAbetaMass u₁₀ u₂₀ u₃₀) _).trans_lt (lt_add_one R₀))
  refine ⟨x, hx_cont, hx_a, fun s hs ↦ ?_, hx_nn, hx_box⟩
  have hd_s := hx_dIoo s hs
  dsimp only [vClamp] at hd_s
  rw [ODE.clampCube_eq_self hR (hx_box s (Ioo_subset_Icc_self hs))] at hd_s
  exact hd_s

/-- **Global existence, uniqueness, forward nonnegativity, and exact $L^1$ mass bound for the
decoupled $A\beta$ subsystem on any closed interval `Icc a b`**:
given `p.IsAdmissible`, a weight-balanced matrix `W_ab` with nonnegative off-diagonal entries,
and nonnegative initial data `(u₁₀, u₂₀, u₃₀)`, there exists a unique continuous solution on
`Icc a b`, remaining nonnegative and bounded by
`max (totalAbetaMass u₁₀ u₂₀ u₃₀) ((Fintype.card V : ℝ) * p.cu1 / p.sigmaMin)`. -/
theorem existsUnique_abeta_sol_on_Icc [Fintype V] [DecidableEq V] {p : SpreadingRates}
    (hp : p.IsAdmissible) {W_ab : Matrix V V ℝ} (hW_nn : ∀ i j, i ≠ j → 0 ≤ W_ab i j)
    (hW_bal : W_ab.IsWeightBalanced) {a b : ℝ} (hab : a ≤ b)
    (u₁₀ u₂₀ u₃₀ : EuclideanSpace ℝ V)
    (hu₁₀ : ∀ i, 0 ≤ u₁₀ i) (hu₂₀ : ∀ i, 0 ≤ u₂₀ i) (hu₃₀ : ∀ i, 0 ≤ u₃₀ i) :
    ∃ u₁ u₂ u₃ : ℝ → EuclideanSpace ℝ V,
      IsAbetaSolutionOn p (psdLaplacianCLM W_ab) a b u₁ u₂ u₃ ∧
      u₁ a = u₁₀ ∧ u₂ a = u₂₀ ∧ u₃ a = u₃₀ ∧
      (∀ t ∈ Icc a b, ∀ i, 0 ≤ u₁ t i ∧ 0 ≤ u₂ t i ∧ 0 ≤ u₃ t i) ∧
      (∀ t ∈ Icc a b, totalAbetaMass (u₁ t) (u₂ t) (u₃ t) ≤
        max (totalAbetaMass u₁₀ u₂₀ u₃₀) ((Fintype.card V : ℝ) * p.cu1 / p.sigmaMin)) ∧
      ∀ v₁ v₂ v₃ : ℝ → EuclideanSpace ℝ V,
        IsAbetaSolutionOn p (psdLaplacianCLM W_ab) a b v₁ v₂ v₃ →
        v₁ a = u₁₀ → v₂ a = u₂₀ → v₃ a = u₃₀ →
        EqOn v₁ u₁ (Icc a b) ∧ EqOn v₂ u₂ (Icc a b) ∧ EqOn v₃ u₃ (Icc a b) := by
  let R₀ : ℝ := max (totalAbetaMass u₁₀ u₂₀ u₃₀) ((Fintype.card V : ℝ) * p.cu1 / p.sigmaMin)
  let R : ℝ := R₀ + 1
  have hR₀ : 0 ≤ R₀ :=
    (Finset.sum_nonneg fun i _ ↦
      add_nonneg (add_nonneg (hu₁₀ i) (hu₂₀ i)) (hu₃₀ i)).trans (le_max_left _ _)
  have hR : 0 ≤ R := by linarith
  obtain ⟨x, hx_cont, hx_a, hx_dIoo, hx_nn, hx_box⟩ :=
    exists_abeta_clamped_box_sol hp hW_nn hW_bal hab u₁₀ u₂₀ u₃₀ hu₁₀ hu₂₀ hu₃₀
  let u₁ : ℝ → EuclideanSpace ℝ V := fun t ↦ abetaProj 0 (x t)
  let u₂ : ℝ → EuclideanSpace ℝ V := fun t ↦ abetaProj 1 (x t)
  let u₃ : ℝ → EuclideanSpace ℝ V := fun t ↦ abetaProj 2 (x t)
  have hx_pack : (fun t ↦ abetaPack (u₁ t) (u₂ t) (u₃ t)) = x :=
    funext fun t ↦ abetaPack_proj (x t)
  have hu_a : u₁ a = u₁₀ ∧ u₂ a = u₂₀ ∧ u₃ a = u₃₀ := by
    simp only [u₁, u₂, u₃, hx_a, abetaProj_zero_abetaPack, abetaProj_one_abetaPack,
      abetaProj_two_abetaPack, and_self]
  have hx_sol : IsAbetaSolutionOn p (psdLaplacianCLM W_ab) a b u₁ u₂ u₃ := by
    rw [isAbetaSolutionOn_iff_abetaPack, hx_pack]
    exact ⟨hx_cont, hx_dIoo⟩
  have hx_nn_comp : ∀ t ∈ Icc a b, ∀ i, 0 ≤ u₁ t i ∧ 0 ≤ u₂ t i ∧ 0 ≤ u₃ t i := fun t ht i ↦
    ⟨hx_nn t ht (0, i), hx_nn t ht (1, i), hx_nn t ht (2, i)⟩
  have hx_mass := abeta_total_mass_le hp hW_bal hx_sol hx_nn_comp
  rw [hu_a.1, hu_a.2.1, hu_a.2.2] at hx_mass
  refine ⟨u₁, u₂, u₃, hx_sol, hu_a.1, hu_a.2.1, hu_a.2.2, hx_nn_comp, hx_mass,
    fun v₁ v₂ v₃ hv_sol hv₁_a hv₂_a hv₃_a ↦ ?_⟩
  exact eqOn_abeta_sol_on_Icc hp.1 (psdLaplacianCLM W_ab) hR hx_sol hv_sol
    (fun t ht ↦ by
      have hxt := hx_box t (Ioo_subset_Icc_self ht)
      rwa [← congrFun hx_pack t] at hxt)
    (by rw [hu_a.1, hv₁_a]) (by rw [hu_a.2.1, hv₂_a]) (by rw [hu_a.2.2, hv₃_a])

private theorem norm_tauRhs_sub_le [Fintype V] (p : SpreadingRates)
    (K : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (sw : ℝ → EuclideanSpace ℝ V)
    (t : ℝ) (u₂ y z : EuclideanSpace ℝ V) :
    ‖tauRhs p K sw t u₂ y - tauRhs p K sw t u₂ z‖ ≤
      (|p.gamma3| * ‖K‖ + |p.sigma4|) * ‖y - z‖ := by
  have hdiff : tauRhs p K sw t u₂ y - tauRhs p K sw t u₂ z =
      p.gamma3 • K (y - z) - p.sigma4 • (y - z) := by
    simp only [tauRhs_def, map_sub]; ext i; simp; ring
  rw [hdiff]
  calc ‖p.gamma3 • K (y - z) - p.sigma4 • (y - z)‖
    _ ≤ ‖p.gamma3 • K (y - z)‖ + ‖p.sigma4 • (y - z)‖ := norm_sub_le _ _
    _ = |p.gamma3| * ‖K (y - z)‖ + |p.sigma4| * ‖y - z‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ |p.gamma3| * (‖K‖ * ‖y - z‖) + |p.sigma4| * ‖y - z‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (K.le_opNorm (y - z)) (abs_nonneg p.gamma3)) le_rfl
    _ = (|p.gamma3| * ‖K‖ + |p.sigma4|) * ‖y - z‖ := by ring

/-- **Global existence and uniqueness for the toxic $\tau$ equation on `Icc a b`**:
holds for **every** continuous linear operator `K : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V`
(covering both NSD graph diffusion and spectral graph convolution) and arbitrary continuous
`u₂, sw`. -/
theorem existsUnique_tau_sol_on_Icc [Finite V] (p : SpreadingRates)
    (K : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) {u₂ sw : ℝ → EuclideanSpace ℝ V}
    {a b : ℝ} (hab : a ≤ b) (hu₂ : ContinuousOn u₂ (Icc a b))
    (hsw : ContinuousOn sw (Icc a b)) (w₀ : EuclideanSpace ℝ V) :
    ∃ w : ℝ → EuclideanSpace ℝ V,
      ContinuousOn w (Icc a b) ∧ w a = w₀ ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt w (tauRhs p K sw t (u₂ t) (w t)) (Icc a b) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt w (tauRhs p K sw t (u₂ t) (w t)) t) ∧
      ∀ z : ℝ → EuclideanSpace ℝ V, ContinuousOn z (Icc a b) → z a = w₀ →
        (∀ t ∈ Ioo a b, HasDerivAt z (tauRhs p K sw t (u₂ t) (z t)) t) → EqOn z w (Icc a b) := by
  have := Fintype.ofFinite V
  let L : ℝ := |p.gamma3| * ‖K‖ + |p.sigma4|
  have hL : 0 ≤ L := by positivity
  let v : ℝ → EuclideanSpace ℝ V → EuclideanSpace ℝ V := fun t w ↦ tauRhs p K sw t (u₂ t) w
  have hv_cont : ∀ w, ContinuousOn (fun t ↦ v t w) (Icc a b) := fun w ↦ by
    have hp1 : ContinuousOn (fun _ : ℝ ↦ p.gamma3 • K w) (Icc a b) := continuousOn_const
    have hp2 : ContinuousOn (fun _ : ℝ ↦ p.sigma4 • w) (Icc a b) := continuousOn_const
    have hlin : ContinuousOn (fun t ↦ u₂ t - constVec p.uw) (Icc a b) :=
      hu₂.sub continuousOn_const
    have hsyn : ContinuousOn (fun t ↦ p.cw • posPartVec (u₂ t - constVec p.uw)) (Icc a b) :=
      (continuousOn_const (c := p.cw)).smul
        (lipschitzWith_one_posPartVec.continuous.comp_continuousOn hlin)
    exact ((hp1.add hsyn).add hsw).sub hp2
  have hv_lip : ∀ t ∈ Icc a b, LipschitzWith L.toNNReal (v t) := fun t _ ↦
    LipschitzWith.of_dist_le_mul fun y z ↦ by
      rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm]
      exact norm_tauRhs_sub_le p K sw t (u₂ t) y z
  obtain ⟨w, hw_cont, hw_a, hw_dIcc, hw_dIoo, -, hw_uniq⟩ :=
    ODE.existsUnique_sol_on_Icc_of_lipschitz (v := v) hab hv_cont hv_lip w₀
  exact ⟨w, hw_cont, hw_a, hw_dIcc, hw_dIoo, hw_uniq⟩

/-- **Global well-posedness of the full coupled $A\beta$–$\tau$ spreading system on any compact
horizon `Icc a b`** (including `[0, 500]`): combines decoupled $A\beta$ solvability,
nonnegativity, and $L^1$ boundedness with global linear-Lipschitz $\tau$ solvability for **any**
operator `K`. -/
theorem existsUnique_spreading_sol_on_Icc [Fintype V] [DecidableEq V] {p : SpreadingRates}
    (hp : p.IsAdmissible) {W_ab : Matrix V V ℝ} (hW_nn : ∀ i j, i ≠ j → 0 ≤ W_ab i j)
    (hW_bal : W_ab.IsWeightBalanced) (K : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V)
    {a b : ℝ} (hab : a ≤ b) {sw : ℝ → EuclideanSpace ℝ V} (hsw : ContinuousOn sw (Icc a b))
    (u₁₀ u₂₀ u₃₀ w₀ : EuclideanSpace ℝ V)
    (hu₁₀ : ∀ i, 0 ≤ u₁₀ i) (hu₂₀ : ∀ i, 0 ≤ u₂₀ i) (hu₃₀ : ∀ i, 0 ≤ u₃₀ i) :
    ∃ u₁ u₂ u₃ w : ℝ → EuclideanSpace ℝ V,
      IsSpreadingSolutionOn p (psdLaplacianCLM W_ab) K sw a b u₁ u₂ u₃ w ∧
      u₁ a = u₁₀ ∧ u₂ a = u₂₀ ∧ u₃ a = u₃₀ ∧ w a = w₀ ∧
      (∀ t ∈ Icc a b, ∀ i, 0 ≤ u₁ t i ∧ 0 ≤ u₂ t i ∧ 0 ≤ u₃ t i) ∧
      (∀ t ∈ Icc a b, totalAbetaMass (u₁ t) (u₂ t) (u₃ t) ≤
        max (totalAbetaMass u₁₀ u₂₀ u₃₀) ((Fintype.card V : ℝ) * p.cu1 / p.sigmaMin)) ∧
      ∀ v₁ v₂ v₃ z : ℝ → EuclideanSpace ℝ V,
        IsSpreadingSolutionOn p (psdLaplacianCLM W_ab) K sw a b v₁ v₂ v₃ z →
        v₁ a = u₁₀ → v₂ a = u₂₀ → v₃ a = u₃₀ → z a = w₀ →
        EqOn v₁ u₁ (Icc a b) ∧ EqOn v₂ u₂ (Icc a b) ∧
          EqOn v₃ u₃ (Icc a b) ∧ EqOn z w (Icc a b) := by
  obtain ⟨u₁, u₂, u₃, hu_sol, hu1_a, hu2_a, hu3_a, hu_nn, hu_mass, hu_uniq⟩ :=
    existsUnique_abeta_sol_on_Icc hp hW_nn hW_bal hab u₁₀ u₂₀ u₃₀ hu₁₀ hu₂₀ hu₃₀
  obtain ⟨w, hw_cont, hw_a, _, hw_dIoo, hw_uniq⟩ :=
    existsUnique_tau_sol_on_Icc p K hab hu_sol.2.1 hsw w₀
  refine ⟨u₁, u₂, u₃, w, ⟨hu_sol, hw_cont, hw_dIoo⟩, hu1_a, hu2_a, hu3_a, hw_a, hu_nn, hu_mass,
    fun v₁ v₂ v₃ z hz hv1_a hv2_a hv3_a hz_a ↦ ?_⟩
  obtain ⟨ev1, ev2, ev3⟩ := hu_uniq v₁ v₂ v₃ hz.1 hv1_a hv2_a hv3_a
  have hzw := hw_uniq z hz.2.1 hz_a fun t ht ↦ by
    have hzd := hz.2.2 t ht
    rwa [ev2 (Ioo_subset_Icc_self ht)] at hzd
  exact ⟨ev1, ev2, ev3, hzw⟩

end WellPosedness

/-! ### 5. Qualitative Invariance, Threshold Gating, Monotonicity, and $L^2$ Growth -/

section QualitativeProperties

variable {V : Type*}

/-- **Forward nonnegativity of $\tau$ under NSD graph diffusion `nsdLaplacianCLM W_tau`**:
if off-diagonal weights `W_tau i j ≥ 0`, `0 ≤ gamma3`, `0 ≤ cw`, the $\tau$ source `sw t` is
nonnegative on `Ioo a b`, and `0 ≤ w a i` at all nodes, then `0 ≤ w t i` for all `t ∈ Icc a b`. -/
theorem tau_nonneg_of_nsdLaplacian [Fintype V] [DecidableEq V] {p : SpreadingRates}
    (hg3 : 0 ≤ p.gamma3) (hcw : 0 ≤ p.cw) {W_tau : Matrix V V ℝ}
    (hW : ∀ i j, i ≠ j → 0 ≤ W_tau i j) {u₂ sw w : ℝ → EuclideanSpace ℝ V} {a b : ℝ}
    (hw_cont : ContinuousOn w (Icc a b))
    (hw_deriv : ∀ t ∈ Ioo a b, HasDerivAt w (tauRhs p (nsdLaplacianCLM W_tau) sw t (u₂ t) (w t)) t)
    (hw_a : ∀ i, 0 ≤ w a i) (hsw : ∀ t ∈ Ioo a b, ∀ i, 0 ≤ sw t i) :
    ∀ t ∈ Icc a b, ∀ i, 0 ≤ w t i := by
  let v : ℝ → EuclideanSpace ℝ V → EuclideanSpace ℝ V :=
    fun t y ↦ tauRhs p (nsdLaplacianCLM W_tau) sw t (u₂ t) y
  let L : ℝ := |p.gamma3| * ‖nsdLaplacianCLM W_tau‖ + |p.sigma4|
  refine ODE.mem_nonnegOrthant_of_inward (v := v) (L := L) hw_cont hw_deriv hw_a
    (fun t _ y z ↦ norm_tauRhs_sub_le p (nsdLaplacianCLM W_tau) sw t (u₂ t) y z) ?_
  · intro t ht y hy i hyi
    have hnsd : 0 ≤ nsdLaplacianCLM W_tau y i := by
      rw [nsdLaplacianCLM_apply, Matrix.toLpLin_apply, WithLp.ofLp_toLp, nsdWeightedLaplacian_def,
        Matrix.neg_mulVec, Pi.neg_apply, Matrix.outLaplacian_mulVec_apply]
      simp only [hyi, zero_sub, mul_neg, Finset.sum_neg_distrib, neg_neg]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [hyi]
      · exact mul_nonneg (hW i j hij) (hy j)
    simp only [v, tauRhs, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hyi, mul_zero, sub_zero]
    exact add_nonneg (add_nonneg (mul_nonneg hg3 hnsd)
      (mul_nonneg hcw (posPartVec_nonneg _ i))) (hsw t ht i)

/-- **Threshold gating**: whenever dimer concentrations satisfy `u₂ i ≤ p.uw` at all nodes, the
$A\beta$–$\tau$ synergy term vanishes identically and `tauRhs` reduces to the decoupled $\tau$-only
linear operator plus source minus clearance. -/
theorem tau_synergy_vanishes_below_threshold (p : SpreadingRates)
    (K : EuclideanSpace ℝ V →L[ℝ] EuclideanSpace ℝ V) (sw : ℝ → EuclideanSpace ℝ V) (t : ℝ)
    {u₂ w : EuclideanSpace ℝ V} (hu₂ : ∀ i, u₂ i ≤ p.uw) :
    tauRhs p K sw t u₂ w = p.gamma3 • K w + sw t - p.sigma4 • w := by
  have hpos0 : posPartVec (u₂ - constVec p.uw) = 0 :=
    (posPartVec_eq_zero_iff _).mpr fun i ↦ by
      simpa only [PiLp.sub_apply, constVec_apply] using sub_nonpos.mpr (hu₂ i)
  rw [tauRhs, hpos0, smul_zero, add_zero]

/-- **Coordinatewise monotonicity of $\tau$ under NSD diffusion `nsdLaplacianCLM W_tau`**:
increasing initial $\tau$, synergy rate `cw`, dimer profile `u₂`, or exogenous source `sw` cannot
decrease `w t i` on `Icc a b`. -/
theorem tau_mono_of_nsdLaplacian [Fintype V] [DecidableEq V] {p₁ p₂ : SpreadingRates}
    (heq_g3 : p₁.gamma3 = p₂.gamma3) (heq_s4 : p₁.sigma4 = p₂.sigma4) (heq_uw : p₁.uw = p₂.uw)
    (hg3 : 0 ≤ p₁.gamma3) (hcw₁ : 0 ≤ p₁.cw) (hcw_le : p₁.cw ≤ p₂.cw)
    {W_tau : Matrix V V ℝ} (hW : ∀ i j, i ≠ j → 0 ≤ W_tau i j)
    {u₂₁ u₂₂ sw₁ sw₂ w₁ w₂ : ℝ → EuclideanSpace ℝ V} {a b : ℝ}
    (hw1_cont : ContinuousOn w₁ (Icc a b)) (hw2_cont : ContinuousOn w₂ (Icc a b))
    (hw1_d : ∀ t ∈ Ioo a b,
      HasDerivAt w₁ (tauRhs p₁ (nsdLaplacianCLM W_tau) sw₁ t (u₂₁ t) (w₁ t)) t)
    (hw2_d : ∀ t ∈ Ioo a b,
      HasDerivAt w₂ (tauRhs p₂ (nsdLaplacianCLM W_tau) sw₂ t (u₂₂ t) (w₂ t)) t)
    (ha_le : ∀ i, w₁ a i ≤ w₂ a i)
    (hu₂_le : ∀ t ∈ Ioo a b, ∀ i, u₂₁ t i ≤ u₂₂ t i)
    (hsw_le : ∀ t ∈ Ioo a b, ∀ i, sw₁ t i ≤ sw₂ t i) :
    ∀ t ∈ Icc a b, ∀ i, w₁ t i ≤ w₂ t i := by
  let z : ℝ → EuclideanSpace ℝ V := fun t ↦ w₂ t - w₁ t
  let delta : ℝ → EuclideanSpace ℝ V := fun t ↦
    (p₂.cw • posPartVec (u₂₂ t - constVec p₂.uw) - p₁.cw • posPartVec (u₂₁ t - constVec p₁.uw)) +
      (sw₂ t - sw₁ t)
  have hz_d : ∀ t ∈ Ioo a b, HasDerivAt z
      (tauRhs p₁ (nsdLaplacianCLM W_tau) delta t (constVec p₁.uw) (z t)) t := fun t ht ↦ by
    have hsub_d := (hw2_d t ht).sub (hw1_d t ht)
    convert hsub_d using 1
    ext i
    have hpos0 : posPartVec (constVec (V := V) p₁.uw - constVec p₁.uw) = 0 :=
      (posPartVec_eq_zero_iff _).mpr fun _ ↦ by simp
    simp only [tauRhs, z, delta, hpos0, smul_zero, add_zero, map_sub, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, heq_g3, heq_s4]
    ring
  have hdelta_nn : ∀ t ∈ Ioo a b, ∀ i, 0 ≤ delta t i := fun t ht i ↦ by
    have hpos_le : posPartVec (u₂₁ t - constVec p₁.uw) i ≤
        posPartVec (u₂₂ t - constVec p₂.uw) i := by
      simp only [posPartVec_apply, PiLp.sub_apply, constVec_apply, heq_uw]
      exact max_le_max (sub_le_sub_right (hu₂_le t ht i) _) le_rfl
    have hsyn : p₁.cw * posPartVec (u₂₁ t - constVec p₁.uw) i ≤
        p₂.cw * posPartVec (u₂₂ t - constVec p₂.uw) i :=
      mul_le_mul hcw_le hpos_le (posPartVec_nonneg _ i) (hcw₁.trans hcw_le)
    simp only [delta, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [hsw_le t ht i]
  have hz_nn := tau_nonneg_of_nsdLaplacian (p := p₁) hg3 hcw₁ hW
    (hw2_cont.sub hw1_cont) hz_d (fun i ↦ sub_nonneg.mpr (ha_le i)) hdelta_nn
  exact fun t ht i ↦ sub_nonneg.mp (hz_nn t ht i)

/-- **Monotonicity in the $A\beta$–$\tau$ synergy parameter $C_{\mathbf{w}}$** for NSD diffusion. -/
theorem tau_mono_cw_of_nsdLaplacian [Fintype V] [DecidableEq V] (p : SpreadingRates)
    {cw₁ cw₂ : ℝ} (hg3 : 0 ≤ p.gamma3) (hcw₁ : 0 ≤ cw₁) (hcw : cw₁ ≤ cw₂)
    {W_tau : Matrix V V ℝ} (hW : ∀ i j, i ≠ j → 0 ≤ W_tau i j)
    {u₂ sw w₁ w₂ : ℝ → EuclideanSpace ℝ V} {a b : ℝ}
    (hw1_cont : ContinuousOn w₁ (Icc a b)) (hw2_cont : ContinuousOn w₂ (Icc a b))
    (hw1_d : ∀ t ∈ Ioo a b,
      HasDerivAt w₁ (tauRhs { p with cw := cw₁ } (nsdLaplacianCLM W_tau) sw t (u₂ t) (w₁ t)) t)
    (hw2_d : ∀ t ∈ Ioo a b,
      HasDerivAt w₂ (tauRhs { p with cw := cw₂ } (nsdLaplacianCLM W_tau) sw t (u₂ t) (w₂ t)) t)
    (ha_le : ∀ i, w₁ a i ≤ w₂ a i) :
    ∀ t ∈ Icc a b, ∀ i, w₁ t i ≤ w₂ t i :=
  tau_mono_of_nsdLaplacian (p₁ := { p with cw := cw₁ }) (p₂ := { p with cw := cw₂ })
    rfl rfl rfl hg3 hcw₁ hcw hW hw1_cont hw2_cont hw1_d hw2_d ha_le
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)

/-- **Monotonicity in the $\tau$ source $s_{\mathbf{w}}$** for NSD diffusion. -/
theorem tau_mono_source_of_nsdLaplacian [Fintype V] [DecidableEq V] {p : SpreadingRates}
    (hg3 : 0 ≤ p.gamma3) (hcw : 0 ≤ p.cw) {W_tau : Matrix V V ℝ}
    (hW : ∀ i j, i ≠ j → 0 ≤ W_tau i j) {u₂ sw₁ sw₂ w₁ w₂ : ℝ → EuclideanSpace ℝ V} {a b : ℝ}
    (hw1_cont : ContinuousOn w₁ (Icc a b)) (hw2_cont : ContinuousOn w₂ (Icc a b))
    (hw1_d : ∀ t ∈ Ioo a b,
      HasDerivAt w₁ (tauRhs p (nsdLaplacianCLM W_tau) sw₁ t (u₂ t) (w₁ t)) t)
    (hw2_d : ∀ t ∈ Ioo a b,
      HasDerivAt w₂ (tauRhs p (nsdLaplacianCLM W_tau) sw₂ t (u₂ t) (w₂ t)) t)
    (ha_le : ∀ i, w₁ a i ≤ w₂ a i) (hsw : ∀ t ∈ Ioo a b, ∀ i, sw₁ t i ≤ sw₂ t i) :
    ∀ t ∈ Icc a b, ∀ i, w₁ t i ≤ w₂ t i :=
  tau_mono_of_nsdLaplacian rfl rfl rfl hg3 hcw le_rfl hW hw1_cont hw2_cont hw1_d hw2_d ha_le
    (fun _ _ _ ↦ le_rfl) hsw

/-- **$L^2$ Grönwall growth bound under spectral graph convolution**: if `w` solves the toxic
$\tau$ ODE with `K = graphConvCLM U k` on `Ioo a b`, and
`‖p.cw • posPartVec (u₂ t - constVec p.uw) + sw t‖ ≤ F` on `Ioo a b`, then `‖w t‖` is bounded
explicitly on `Icc a b` using the spectral infinity norm `max_m |graphFourier U k m|`. -/
theorem norm_tau_sol_le_of_graphConv [Fintype V] [DecidableEq V] [Nonempty V]
    (p : SpreadingRates) (U : Matrix.unitaryGroup V ℝ) (k : EuclideanSpace ℝ V)
    {u₂ sw w : ℝ → EuclideanSpace ℝ V} {a b F : ℝ}
    (hw_cont : ContinuousOn w (Icc a b))
    (hw_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt w (tauRhs p (graphConvCLM U k) sw t (u₂ t) (w t)) t)
    (hF : ∀ t ∈ Ioo a b, ‖p.cw • posPartVec (u₂ t - constVec p.uw) + sw t‖ ≤ F) :
    let specSup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun m ↦ |graphFourier U k m|
    ∀ t ∈ Icc a b, ‖w t‖ ≤ gronwallBound ‖w a‖ (|p.gamma3| * specSup + |p.sigma4|) F (t - a) := by
  intro specSup t ht
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := w)
    (f' := fun r ↦ tauRhs p (graphConvCLM U k) sw r (u₂ r) (w r))
    (t₀ := a) (δ := ‖w a‖) (K := |p.gamma3| * specSup + |p.sigma4|) (ε := F)
    ⟨le_rfl, ht.1.trans ht.2⟩ hw_cont hw_deriv le_rfl
  refine (hgr ?_ t ht).trans ?_
  · intro r hr
    rw [tauRhs]
    have hsplit : p.gamma3 • graphConvCLM U k (w r) +
        p.cw • posPartVec (u₂ r - constVec p.uw) + sw r - p.sigma4 • w r =
        (p.gamma3 • graphConv U k (w r) - p.sigma4 • w r) +
          (p.cw • posPartVec (u₂ r - constVec p.uw) + sw r) := by
      rw [graphConvCLM_apply]; ext i; simp; ring
    rw [hsplit]
    have hk : ‖p.gamma3 • graphConv U k (w r)‖ ≤ |p.gamma3| * specSup * ‖w r‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_graphConv_le_sup_mul U k (w r)) (abs_nonneg _)
    have hs : ‖p.sigma4 • w r‖ ≤ |p.sigma4| * ‖w r‖ := by rw [norm_smul, Real.norm_eq_abs]
    have htri := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hk hs))
      (hF r hr))
    simpa only [add_mul] using htri
  · rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]

end QualitativeProperties

end Papers.arxiv_2603_18755
