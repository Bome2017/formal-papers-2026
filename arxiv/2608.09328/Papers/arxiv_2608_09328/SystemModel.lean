module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomaan A. Kherani, Urbashi Mitra,
   "MaxModShift: Model Privacy via Designed Shifts", arXiv:2608.09328 (v1),
   https://arxiv.org/abs/2608.09328v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# System Model, ModShift Signal Model, and Jacobian Carrier

This module formalizes the federated learning system model, the additive circularly symmetric
complex Gaussian wireless channel, the rank-one linear model-shift precoding scheme (`ModShift`),
the multi-round cumulative model-shift trajectory between the eavesdropper and the central server,
and the numerator-layout Jacobian matrix carrier used across the shift-design optimization theory.

## Main declarations

* `Papers.arxiv_2608_09328.LocalDataset`, `Papers.arxiv_2608_09328.localDataMatrix`,
  `Papers.arxiv_2608_09328.totalSamples`, `Papers.arxiv_2608_09328.globalLoss`,
  `Papers.arxiv_2608_09328.localGradient`: client feature-label datasets, global sample count,
  empirical global objective, and local sample-averaged client gradients on
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2608_09328.hasGradientAt_globalLoss`,
  `Papers.arxiv_2608_09328.gradient_globalLoss`: exact convex-combination decomposition of the
  global loss gradient into sample-weighted client gradients.
* `Papers.arxiv_2608_09328.localEpochModel`, `Papers.arxiv_2608_09328.localUpdateDiff`,
  `Papers.arxiv_2608_09328.fedAvgStep`, `Papers.arxiv_2608_09328.fedAvgTrajectory`: multi-epoch
  local gradient descent, transmitted model-difference vectors, and Federated Averaging server
  updates (`fedAvgStep_localUpdateDiff_eq_weighted_sum`, `fedAvgStep_localUpdateDiff_one`).
* `Papers.arxiv_2608_09328.realToComplexVec`, `Papers.arxiv_2608_09328.complexRealPartVec`,
  `Papers.arxiv_2608_09328.channelNoiseCov`, `Papers.arxiv_2608_09328.channelNoiseLaw`,
  `Papers.arxiv_2608_09328.receivedSignalLaw`,
  `Papers.arxiv_2608_09328.map_add_channelNoiseLaw`: complex baseband embedding, noise covariance
  positive (semi)definiteness, and proper complex Gaussian received-signal laws.
* `Papers.arxiv_2608_09328.shiftScalar`, `Papers.arxiv_2608_09328.shiftMatrix`,
  `Papers.arxiv_2608_09328.shiftedDiff`, `Papers.arxiv_2608_09328.det_shiftMatrix`,
  `Papers.arxiv_2608_09328.orthProjCompl`, `Papers.arxiv_2608_09328.bobCompensate`: rank-one
  shift operator `I + u γᵀ`, Weinstein–Aronszajn determinant `1 + ⟪γ, u⟫_ℝ`, orthogonal-complement
  norm decompositions at singularity `⟪γ, u⟫_ℝ = -1`, and exact server shift compensation.
* `Papers.arxiv_2608_09328.eveComplexStep`, `Papers.arxiv_2608_09328.eveExpectedStep`,
  `Papers.arxiv_2608_09328.bobExpectedTrajectory`,
  `Papers.arxiv_2608_09328.eveExpectedTrajectory`,
  `Papers.arxiv_2608_09328.eveExpectedTrajectory_sub_bobExpectedTrajectory`,
  `Papers.arxiv_2608_09328.norm_sq_eveExpectedTrajectory_sub_bobExpectedTrajectory`: Eve's
  aggregation rule and closed-form telescoping cumulative model shift over `N` communication rounds.
* `Papers.arxiv_2608_09328.jacobianMatrix`,
  `Papers.arxiv_2608_09328.vecMul_jacobianMatrix_eq_zero_iff`,
  `Papers.arxiv_2608_09328.fderiv_inner_self_apply`,
  `Papers.arxiv_2608_09328.toEuclideanLin_symm_fderiv_shiftedDiff`: numerator-layout Jacobian
  matrix of a state-dependent shift design `h` and Fréchet derivative of
  `δ ↦ shiftedDiff u (h δ) δ`.

## Source correspondence

* `main.tex` (`arXiv:2608.09328v1`):
  - `\label{sec-sys}` (Section II, lines 107–126): `LocalDataset`, `localDataMatrix`,
    `totalSamples`, `globalLoss`, `localGradient`, `hasGradientAt_globalLoss`,
    `gradient_globalLoss`.
  - `\label{algo}` (Algorithm 1, lines 127–144): `localEpochModel`, `localUpdateDiff`,
    `localUpdateDiff_eq_neg_smul_sum`, `fedAvgStep`, `fedAvgTrajectory`,
    `fedAvgStep_localUpdateDiff_eq_weighted_sum`, `fedAvgStep_localUpdateDiff_one`.
  - `\label{Bob1}` (Section II, lines 146–152): `realToComplexVec`, `complexRealPartVec`,
    `channelNoiseCov`, `posSemidef_channelNoiseCov`, `posDef_channelNoiseCov`, `channelNoiseLaw`,
    `receivedSignalLaw`, `map_add_channelNoiseLaw`.
  - `\label{modshiftprop}` (Section III, lines 157–177): `shiftScalar`, `shiftMatrix`,
    `shiftedDiff`, `toEuclideanLin_shiftMatrix_apply`, `det_shiftMatrix`,
    `det_shiftMatrix_eq_zero_iff`, `shiftedDiff_self_of_inner_eq_neg_one`, `orthProjCompl`,
    `bobCompensate`, `map_bobCompensate_receivedSignalLaw`, `eveComplexStep`,
    `eveExpectedStep`, `bobExpectedTrajectory`, `eveExpectedTrajectory`,
    `eveExpectedTrajectory_sub_bobExpectedTrajectory`,
    `norm_sq_eveExpectedTrajectory_sub_bobExpectedTrajectory`.
  - `\label{pde}` (Section IV, lines 204–211): `jacobianMatrix`, `jacobianMatrix_mulVec`,
    `toEuclideanLin_jacobianMatrix`, `vecMul_jacobianMatrix_eq_zero_iff`,
    `vecMul_jacobianMatrix_eq_zero_iff_adjoint`, `fderiv_inner_self_apply`,
    `fderiv_shiftedDiff_apply`, `toEuclideanLin_symm_fderiv_shiftedDiff`,
    `jacobianMatrix_shiftedDiff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2608_09328

/-! ### Section II: Federated Learning Datasets, Global Objective, and Local Gradients -/

section DatasetsAndGradients

/-- Local dataset at client `k` with `m_k` feature-label samples `(x_{k,i}, y_{k,i})` in
`EuclideanSpace ℝ (Fin d) × ℝ`. -/
abbrev LocalDataset (d m_k : ℕ) : Type :=
  Fin m_k → EuclideanSpace ℝ (Fin d) × ℝ

/-- Matrix representation `D_k ∈ ℝ^{(d + 1) × m_k}` whose `i`-th column stacks the feature vector
`x_{k,i} ∈ ℝ^d` above its scalar label `y_{k,i} ∈ ℝ`. -/
def localDataMatrix {d m_k : ℕ} (D_k : LocalDataset d m_k) :
    Matrix (Fin (d + 1)) (Fin m_k) ℝ :=
  Matrix.of fun r i ↦ Fin.lastCases (D_k i).2 (fun j ↦ (D_k i).1 j) r

/-- Definitional formula for `localDataMatrix`. -/
theorem localDataMatrix_def {d m_k : ℕ} (D_k : LocalDataset d m_k) :
    localDataMatrix D_k =
      Matrix.of fun r i ↦ Fin.lastCases (D_k i).2 (fun j ↦ (D_k i).1 j) r :=
  rfl

@[simp, grind =]
theorem localDataMatrix_castSucc {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (j : Fin d) (i : Fin m_k) :
    localDataMatrix D_k j.castSucc i = (D_k i).1 j := by
  simp [localDataMatrix]

@[simp, grind =]
theorem localDataMatrix_last {d m_k : ℕ} (D_k : LocalDataset d m_k) (i : Fin m_k) :
    localDataMatrix D_k (Fin.last d) i = (D_k i).2 := by
  simp [localDataMatrix]

/-- Total sample count `m = ∑_{k=1}^K m_k` across all `K` participating clients. -/
def totalSamples {K : ℕ} (m : Fin K → ℕ) : ℕ :=
  ∑ k, m k

/-- Definitional formula for `totalSamples`. -/
theorem totalSamples_def {K : ℕ} (m : Fin K → ℕ) :
    totalSamples m = ∑ k, m k :=
  rfl

/-- Positivity of `totalSamples m` whenever at least one client holds a nonempty dataset. -/
theorem totalSamples_pos_of_exists_pos {K : ℕ} {m : Fin K → ℕ} (hm : ∃ k, 0 < m k) :
    0 < totalSamples m := by
  rcases hm with ⟨k, hk⟩
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨k, Finset.mem_univ k, hk⟩

/-- Positivity of `totalSamples m` for a nonempty client network with positive local sample
counts. -/
theorem totalSamples_pos {K : ℕ} [NeZero K] {m : Fin K → ℕ} (hm : ∀ k, 0 < m k) :
    0 < totalSamples m :=
  totalSamples_pos_of_exists_pos ⟨⟨0, NeZero.pos K⟩, hm _⟩

/-- Sum of normalized client sample weights `∑_k m_k / m = 1` whenever `0 < totalSamples m`. -/
theorem sum_sampleWeight_eq_one {K : ℕ} {m : Fin K → ℕ} (hm : 0 < totalSamples m) :
    ∑ k, ((m k : ℝ) / (totalSamples m : ℝ)) = 1 := by
  have hmR : (totalSamples m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [← Finset.sum_div, ← Nat.cast_sum, ← totalSamples_def, div_self hmR]

/-- Global empirical loss `F(w) = (1 / m) ∑_k ∑_i l(w, x_{k,i}, y_{k,i})` across all clients. -/
def globalLoss {K d : ℕ} (m : Fin K → ℕ) (D : ∀ k, LocalDataset d (m k))
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (totalSamples m : ℝ)) * ∑ k, ∑ i, l w (D k i).1 (D k i).2

/-- Definitional formula for `globalLoss`. -/
theorem globalLoss_def {K d : ℕ} (m : Fin K → ℕ) (D : ∀ k, LocalDataset d (m k))
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    globalLoss m D l w = (1 / (totalSamples m : ℝ)) * ∑ k, ∑ i, l w (D k i).1 (D k i).2 :=
  rfl

/-- Sample-averaged local gradient `g_k(w, D_k) = (1 / m_k) ∑_i ∇_w l(w, x_{k,i}, y_{k,i})`
computed by client `k` at model parameter `w`. -/
def localGradient {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (m_k : ℝ)) • ∑ i, gradient (fun w' ↦ l w' (D_k i).1 (D_k i).2) w

/-- Definitional formula for `localGradient`. -/
theorem localGradient_def {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    localGradient D_k l w =
      (1 / (m_k : ℝ)) • ∑ i, gradient (fun w' ↦ l w' (D_k i).1 (D_k i).2) w :=
  rfl

/-- Equivalence between scaling the sum of per-sample gradients and summing scaled per-sample
gradients in `localGradient`. -/
theorem localGradient_eq_sum_smul {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    localGradient D_k l w =
      ∑ i, (1 / (m_k : ℝ)) • gradient (fun w' ↦ l w' (D_k i).1 (D_k i).2) w := by
  rw [localGradient_def, Finset.smul_sum]

private lemma hasGradientAt_sum {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (s : Finset ι) {f : ι → F → ℝ} {g : ι → F} {x : F}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (g i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, g i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi ↦ (hf i hi).hasFDerivAt

private lemma hasGradientAt_const_mul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (c : ℝ) {f : F → ℝ} {g x : F} (hf : HasGradientAt f g x) :
    HasGradientAt (fun y ↦ c * f y) (c • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact hf.hasFDerivAt.fun_const_smul c

/-- When each sample loss is differentiable at `w` and all clients have positive sample counts,
`globalLoss m D l` has gradient equal to the sample-weighted sum of `localGradient (D k) l w`. -/
theorem hasGradientAt_globalLoss {K d : ℕ} {m : Fin K → ℕ}
    (hm : ∀ k, 0 < m k) {D : ∀ k, LocalDataset d (m k)}
    {l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin d)}
    (hl : ∀ k i, DifferentiableAt ℝ (fun w' ↦ l w' (D k i).1 (D k i).2) w) :
    HasGradientAt (globalLoss m D l)
      (∑ k, ((m k : ℝ) / (totalSamples m : ℝ)) • localGradient (D k) l w) w := by
  have hinner : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      HasGradientAt (fun w' ↦ ∑ i, l w' (D k i).1 (D k i).2)
        (∑ i, gradient (fun w' ↦ l w' (D k i).1 (D k i).2) w) w :=
    fun k _ ↦ hasGradientAt_sum Finset.univ fun i _ ↦ (hl k i).hasGradientAt
  have houter := hasGradientAt_const_mul (1 / (totalSamples m : ℝ))
    (hasGradientAt_sum Finset.univ hinner)
  have hvec : ((1 / (totalSamples m : ℝ)) •
        ∑ k, ∑ i, gradient (fun w' ↦ l w' (D k i).1 (D k i).2) w) =
      ∑ k, ((m k : ℝ) / (totalSamples m : ℝ)) • localGradient (D k) l w := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmk : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm k).ne'
    rw [localGradient_def, smul_smul]
    congr 1
    field_simp [hmk]
  change HasGradientAt (fun y ↦ (1 / (totalSamples m : ℝ)) * ∑ k, ∑ i, l y (D k i).1 (D k i).2) _ w
  rwa [← hvec]

/-- Exact aggregation formula `∇ F(w) = ∑_k (m_k / m) g_k(w, D_k)` for the global loss gradient. -/
theorem gradient_globalLoss {K d : ℕ} {m : Fin K → ℕ}
    (hm : ∀ k, 0 < m k) {D : ∀ k, LocalDataset d (m k)}
    {l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin d)}
    (hl : ∀ k i, DifferentiableAt ℝ (fun w' ↦ l w' (D k i).1 (D k i).2) w) :
    gradient (globalLoss m D l) w =
      ∑ k, ((m k : ℝ) / (totalSamples m : ℝ)) • localGradient (D k) l w :=
  (hasGradientAt_globalLoss hm hl).gradient

end DatasetsAndGradients

/-! ### Section II: Multi-Epoch Local Gradient Descent and Federated Averaging -/

section FedAvgAlgorithm

/-- Local model iterate `w_{k,r}(n)` at client `k` after `r` local gradient descent epochs with
learning rate `η` starting from the broadcast server model `w`. -/
def localEpochModel {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w
  | r + 1 => localEpochModel D_k l η w r - η • localGradient D_k l (localEpochModel D_k l η w r)

@[simp, grind =]
theorem localEpochModel_zero {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    localEpochModel D_k l η w 0 = w :=
  rfl

@[simp, grind =]
theorem localEpochModel_succ {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    localEpochModel D_k l η w (r + 1) =
      localEpochModel D_k l η w r - η • localGradient D_k l (localEpochModel D_k l η w r) :=
  rfl

/-- Local model update difference `δ_k(n) = w_{k,R}(n) - w(n)` transmitted by client `k` after `R`
local gradient descent epochs. -/
def localUpdateDiff {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (η : ℝ) (R : ℕ) (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  localEpochModel D_k l η w R - w

/-- Definitional formula for `localUpdateDiff`. -/
theorem localUpdateDiff_def {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (η : ℝ) (R : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    localUpdateDiff D_k l η R w = localEpochModel D_k l η w R - w :=
  rfl

@[simp, grind =]
theorem localUpdateDiff_zero {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    localUpdateDiff D_k l η 0 w = 0 := by
  simp [localUpdateDiff]

@[simp]
theorem localUpdateDiff_one {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (η : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    localUpdateDiff D_k l η 1 w = -η • localGradient D_k l w := by
  simp [localUpdateDiff, neg_smul]

/-- Telescoping expansion `δ_k(n) = -η ∑_{r=0}^{R-1} g_k(w_{k,r}(n), D_k)` of the `R`-epoch local
model difference. -/
theorem localUpdateDiff_eq_neg_smul_sum {d m_k : ℕ} (D_k : LocalDataset d m_k)
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (η : ℝ) (R : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    localUpdateDiff D_k l η R w =
      -η • ∑ r ∈ Finset.range R, localGradient D_k l (localEpochModel D_k l η w r) := by
  induction R with
  | zero => simp
  | succ r ih =>
    rw [localUpdateDiff_def, localEpochModel_succ, sub_right_comm, ← localUpdateDiff_def, ih,
      Finset.sum_range_succ, smul_add, neg_smul, neg_smul, sub_eq_add_neg]

/-- One communication round of Federated Averaging at the server:
`w(n + 1) = w(n) + ∑_k (m_k / m) δ_k(n)`. -/
def fedAvgStep {K d : ℕ} (m : Fin K → ℕ) (δ : Fin K → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  w + ∑ k, ((m k : ℝ) / (totalSamples m : ℝ)) • δ k

/-- Definitional formula for `fedAvgStep`. -/
theorem fedAvgStep_def {K d : ℕ} (m : Fin K → ℕ) (δ : Fin K → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    fedAvgStep m δ w = w + ∑ k, ((m k : ℝ) / (totalSamples m : ℝ)) • δ k :=
  rfl

/-- Multi-round Federated Averaging model trajectory `w(n)` driven by `R`-epoch local gradient
descent across all `K` clients. -/
def fedAvgTrajectory {K d : ℕ} (m : Fin K → ℕ) (D : ∀ k, LocalDataset d (m k))
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (η : ℝ) (R : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | n + 1 =>
      let wn := fedAvgTrajectory m D l η R w₀ n
      fedAvgStep m (fun k ↦ localUpdateDiff (D k) l η R wn) wn

@[simp, grind =]
theorem fedAvgTrajectory_zero {K d : ℕ} (m : Fin K → ℕ) (D : ∀ k, LocalDataset d (m k))
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (η : ℝ) (R : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) :
    fedAvgTrajectory m D l η R w₀ 0 = w₀ :=
  rfl

@[simp, grind =]
theorem fedAvgTrajectory_succ {K d : ℕ} (m : Fin K → ℕ) (D : ∀ k, LocalDataset d (m k))
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (η : ℝ) (R : ℕ) (w₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    fedAvgTrajectory m D l η R w₀ (n + 1) =
      fedAvgStep m (fun k ↦ localUpdateDiff (D k) l η R (fedAvgTrajectory m D l η R w₀ n))
        (fedAvgTrajectory m D l η R w₀ n) :=
  rfl

/-- Equivalence between aggregating client model differences `δ_k(n) = w_{k,R}(n) - w(n)` and
taking the sample-weighted convex combination `∑_k (m_k / m) w_{k,R}(n)` of local models. -/
theorem fedAvgStep_localUpdateDiff_eq_weighted_sum {K d : ℕ} {m : Fin K → ℕ}
    (hm : 0 < totalSamples m) (D : ∀ k, LocalDataset d (m k))
    (l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (η : ℝ) (R : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    fedAvgStep m (fun k ↦ localUpdateDiff (D k) l η R w) w =
      ∑ k, ((m k : ℝ) / (totalSamples m : ℝ)) • localEpochModel (D k) l η w R := by
  simp only [fedAvgStep_def, localUpdateDiff_def, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, sum_sampleWeight_eq_one hm, one_smul]
  abel

/-- For single-epoch local updates (`R = 1`), one Federated Averaging step equals exact full-batch
gradient descent `w - η • ∇ F(w)` on `globalLoss`. -/
theorem fedAvgStep_localUpdateDiff_one {K d : ℕ} {m : Fin K → ℕ}
    (hm : ∀ k, 0 < m k) {D : ∀ k, LocalDataset d (m k)}
    {l : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (η : ℝ) {w : EuclideanSpace ℝ (Fin d)}
    (hl : ∀ k i, DifferentiableAt ℝ (fun w' ↦ l w' (D k i).1 (D k i).2) w) :
    fedAvgStep m (fun k ↦ localUpdateDiff (D k) l η 1 w) w =
      w - η • gradient (globalLoss m D l) w := by
  rw [fedAvgStep_def, gradient_globalLoss hm hl, Finset.smul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [localUpdateDiff_one, neg_smul, smul_neg, smul_comm]

end FedAvgAlgorithm

/-! ### Section II: Orthogonal Flat-Fading Proper Complex Gaussian Channel Model -/

section ChannelModel

/-- Embedding of a real Euclidean vector `x ∈ ℝ^d` into complex baseband coordinates `Fin d → ℂ`. -/
def realToComplexVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℂ :=
  fun i ↦ (x i : ℂ)

/-- Extraction of the real coordinate part of a complex baseband vector `z : Fin d → ℂ` as a vector
in `EuclideanSpace ℝ (Fin d)`. -/
def complexRealPartVec {d : ℕ} (z : Fin d → ℂ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (z i).re

@[simp, grind =]
theorem realToComplexVec_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    realToComplexVec x i = (x i : ℂ) :=
  rfl

@[simp]
theorem realToComplexVec_re {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (realToComplexVec x i).re = x i :=
  Complex.ofReal_re _

@[simp]
theorem realToComplexVec_im {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (realToComplexVec x i).im = 0 :=
  Complex.ofReal_im _

@[simp, grind =]
theorem realToComplexVec_zero {d : ℕ} :
    realToComplexVec (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i
  simp

@[simp]
theorem realToComplexVec_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (x + y) = realToComplexVec x + realToComplexVec y := by
  ext i
  simp

@[simp]
theorem realToComplexVec_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (x - y) = realToComplexVec x - realToComplexVec y := by
  ext i
  simp

@[simp]
theorem realToComplexVec_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (-x) = -realToComplexVec x := by
  ext i
  simp

@[simp]
theorem realToComplexVec_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    realToComplexVec (c • x) = (c : ℂ) • realToComplexVec x := by
  ext i
  simp

@[simp, grind =]
theorem complexRealPartVec_apply {d : ℕ} (z : Fin d → ℂ) (i : Fin d) :
    complexRealPartVec z i = (z i).re :=
  rfl

@[simp, grind =]
theorem complexRealPartVec_zero {d : ℕ} :
    complexRealPartVec (0 : Fin d → ℂ) = 0 := by
  ext i
  simp

@[simp]
theorem complexRealPartVec_add {d : ℕ} (z w : Fin d → ℂ) :
    complexRealPartVec (z + w) = complexRealPartVec z + complexRealPartVec w := by
  ext i
  simp

@[simp]
theorem complexRealPartVec_sub {d : ℕ} (z w : Fin d → ℂ) :
    complexRealPartVec (z - w) = complexRealPartVec z - complexRealPartVec w := by
  ext i
  simp

@[simp]
theorem complexRealPartVec_real_smul {d : ℕ} (c : ℝ) (z : Fin d → ℂ) :
    complexRealPartVec (c • z) = c • complexRealPartVec z := by
  ext i
  simp

@[simp]
theorem complexRealPartVec_realToComplexVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    complexRealPartVec (realToComplexVec x) = x := by
  ext i
  simp

/-- Isotropic complex baseband noise covariance `(σ² / h²) I_d` after flat-fading channel
equalization by known channel gain `h`. -/
def channelNoiseCov (d : ℕ) (σ h : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  ((σ ^ 2 / h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- Definitional formula for `channelNoiseCov`. -/
theorem channelNoiseCov_def (d : ℕ) (σ h : ℝ) :
    channelNoiseCov d σ h = ((σ ^ 2 / h ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) :=
  rfl

open scoped ComplexOrder in
/-- `channelNoiseCov d σ h` is Hermitian positive semidefinite for all `σ, h : ℝ`. -/
theorem posSemidef_channelNoiseCov (d : ℕ) (σ h : ℝ) :
    (channelNoiseCov d σ h).PosSemidef := by
  have hnn : (0 : ℂ) ≤ ((σ ^ 2 / h ^ 2 : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (by positivity)
  exact Matrix.PosSemidef.one.smul hnn

open scoped ComplexOrder in
/-- `channelNoiseCov d σ h` is strictly positive definite whenever `σ ≠ 0` and `h ≠ 0`. -/
theorem posDef_channelNoiseCov (d : ℕ) {σ h : ℝ} (hσ : σ ≠ 0) (hh : h ≠ 0) :
    (channelNoiseCov d σ h).PosDef := by
  have hpos : (0 : ℂ) < ((σ ^ 2 / h ^ 2 : ℝ) : ℂ) :=
    Complex.zero_lt_real.mpr (div_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hh))
  exact Matrix.PosDef.one.smul hpos

/-- Centered circularly symmetric complex Gaussian noise law `𝒞𝒩(0, (σ² / h²) I_d)`. -/
def channelNoiseLaw (d : ℕ) (σ h : ℝ) : Measure (Fin d → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0 (channelNoiseCov d σ h)

/-- Definitional formula for `channelNoiseLaw`. -/
theorem channelNoiseLaw_def (d : ℕ) (σ h : ℝ) :
    channelNoiseLaw d σ h =
      TauCeti.Probability.properComplexGaussianMeasure 0 (channelNoiseCov d σ h) :=
  rfl

/-- `channelNoiseLaw d σ h` is a probability measure on `Fin d → ℂ`. -/
instance instIsProbabilityMeasureChannelNoiseLaw (d : ℕ) (σ h : ℝ) :
    IsProbabilityMeasure (channelNoiseLaw d σ h) := by
  rw [channelNoiseLaw_def]
  infer_instance

/-- Received complex baseband signal law `𝒞𝒩(μ, (σ² / h²) I_d)` when real vector `μ ∈ ℝ^d` is
transmitted over the equalized orthogonal channel. -/
def receivedSignalLaw {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ h : ℝ) : Measure (Fin d → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ) (channelNoiseCov d σ h)

/-- Definitional formula for `receivedSignalLaw`. -/
theorem receivedSignalLaw_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ h : ℝ) :
    receivedSignalLaw μ σ h =
      TauCeti.Probability.properComplexGaussianMeasure (realToComplexVec μ)
        (channelNoiseCov d σ h) :=
  rfl

/-- `receivedSignalLaw μ σ h` is a probability measure on `Fin d → ℂ`. -/
instance instIsProbabilityMeasureReceivedSignalLaw {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (σ h : ℝ) : IsProbabilityMeasure (receivedSignalLaw μ σ h) := by
  rw [receivedSignalLaw_def]
  infer_instance

/-- Additive channel law identity: translating `z ∼ 𝒞𝒩(0, (σ² / h²) I_d)` by `realToComplexVec μ`
yields `receivedSignalLaw μ σ h` for all `σ, h : ℝ`. -/
theorem map_add_channelNoiseLaw {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (σ h : ℝ) :
    (channelNoiseLaw d σ h).map (fun z ↦ realToComplexVec μ + z) = receivedSignalLaw μ σ h := by
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin d → ℂ)
    (posSemidef_channelNoiseCov d σ h) (1 : Matrix (Fin d) (Fin d) ℂ) (realToComplexVec μ)
  simp only [Matrix.one_mulVec, zero_add, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one] at haff
  rw [channelNoiseLaw_def, receivedSignalLaw_def, ← haff]
  exact congrArg (fun f ↦ Measure.map f _) (funext fun z ↦ add_comm _ z)

end ChannelModel

/-! ### Section III: ModShift Linear Precoding, Singularity, and Cumulative Model Shift -/

section ModShiftModel

/-- Scalar model-shift coefficient `s_k(n) = γ_k(n)ᵀ δ_k(n) = ⟪γ, δ⟫_ℝ` shared with Bob over the
low-rate secret channel. -/
def shiftScalar {d : ℕ} (γ δ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪γ, δ⟫_ℝ

/-- Definitional formula for `shiftScalar`. -/
theorem shiftScalar_def {d : ℕ} (γ δ : EuclideanSpace ℝ (Fin d)) :
    shiftScalar γ δ = ⟪γ, δ⟫_ℝ :=
  rfl

/-- Rank-one perturbation shift matrix `S_k(n) = I_d + u γ_k(n)ᵀ`. -/
def shiftMatrix {d : ℕ} (u γ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  1 + Matrix.replicateCol Unit u.ofLp * Matrix.replicateRow Unit γ.ofLp

/-- Definitional formula for `shiftMatrix`. -/
theorem shiftMatrix_def {d : ℕ} (u γ : EuclideanSpace ℝ (Fin d)) :
    shiftMatrix u γ = 1 + Matrix.replicateCol Unit u.ofLp * Matrix.replicateRow Unit γ.ofLp :=
  rfl

@[simp, grind =]
theorem shiftMatrix_apply {d : ℕ} (u γ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    shiftMatrix u γ i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j + u i * γ j := by
  simp [shiftMatrix, Matrix.mul_apply]

/-- Transposing `shiftMatrix u γ` swaps the shift direction `u` and design vector `γ`. -/
@[simp]
theorem shiftMatrix_transpose {d : ℕ} (u γ : EuclideanSpace ℝ (Fin d)) :
    (shiftMatrix u γ)ᵀ = shiftMatrix γ u := by
  ext i j
  simp [shiftMatrix_apply, Matrix.one_apply, eq_comm, mul_comm]

/-- Shifted model difference `δ_k^E(n) = δ_k(n) + (γ_k(n)ᵀ δ_k(n)) u` transmitted over the
uplink. -/
def shiftedDiff {d : ℕ} (u γ δ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  δ + ⟪γ, δ⟫_ℝ • u

/-- Definitional formula for `shiftedDiff`. -/
theorem shiftedDiff_def {d : ℕ} (u γ δ : EuclideanSpace ℝ (Fin d)) :
    shiftedDiff u γ δ = δ + ⟪γ, δ⟫_ℝ • u :=
  rfl

/-- Matrix-vector equivalence `S_k(n) δ_k(n) = δ_k(n) + (γ_k(n)ᵀ δ_k(n)) u` for `shiftMatrix`. -/
@[simp]
theorem toEuclideanLin_shiftMatrix_apply {d : ℕ} (u γ δ : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (shiftMatrix u γ) δ = shiftedDiff u γ δ := by
  apply PiLp.ext
  intro i
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, shiftedDiff, Matrix.mulVec, dotProduct, shiftMatrix_apply,
    add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Weinstein–Aronszajn determinant identity `det(I_d + u γᵀ) = 1 + ⟪γ, u⟫_ℝ`. -/
theorem det_shiftMatrix {d : ℕ} (u γ : EuclideanSpace ℝ (Fin d)) :
    (shiftMatrix u γ).det = 1 + ⟪γ, u⟫_ℝ := by
  rw [shiftMatrix_def, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Singularity characterization `det(S_k(n)) = 0 ↔ ⟪γ, u⟫_ℝ = -1`. -/
theorem det_shiftMatrix_eq_zero_iff {d : ℕ} (u γ : EuclideanSpace ℝ (Fin d)) :
    (shiftMatrix u γ).det = 0 ↔ ⟪γ, u⟫_ℝ = -1 := by
  rw [det_shiftMatrix]
  constructor <;> intro h <;> linarith

/-- Under the singularity condition `⟪γ, u⟫_ℝ = -1`, the shift direction `u` lies in the kernel of
`shiftedDiff u γ`. -/
theorem shiftedDiff_self_of_inner_eq_neg_one {d : ℕ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hγu : ⟪γ, u⟫_ℝ = -1) :
    shiftedDiff u γ u = 0 := by
  rw [shiftedDiff_def, hγu, neg_one_smul, add_neg_cancel]

/-- Orthogonal projection `x - (⟪x, u⟫_ℝ / ‖u‖²) u` of `x` onto the orthogonal complement of `u`. -/
def orthProjCompl {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - (⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u

/-- Definitional formula for `orthProjCompl`. -/
theorem orthProjCompl_def {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) :
    orthProjCompl u x = x - (⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u :=
  rfl

/-- `orthProjCompl u x` is orthogonal to `u` whenever `u ≠ 0`. -/
theorem inner_orthProjCompl_self {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪orthProjCompl u x, u⟫_ℝ = 0 := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [orthProjCompl_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hu2, sub_self]

/-- Symmetric orthogonality `⟪u, orthProjCompl u x⟫_ℝ = 0` whenever `u ≠ 0`. -/
theorem inner_self_orthProjCompl {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪u, orthProjCompl u x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_orthProjCompl_self hu]

/-- Pythagorean squared-norm identity `‖orthProjCompl u x‖² = ‖x‖² - ⟪x, u⟫_ℝ² / ‖u‖²` for
`u ≠ 0`. -/
theorem norm_sq_orthProjCompl {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖orthProjCompl u x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  have hx : x = orthProjCompl u x + (⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u := by
    simp [orthProjCompl_def]
  have horth : ⟪orthProjCompl u x, (⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_orthProjCompl_self hu, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (orthProjCompl u x) ((⟪x, u⟫_ℝ / ‖u‖ ^ 2) • u) horth
  rw [← hx, norm_smul, Real.norm_eq_abs] at hpyth
  have hterm : (|⟪x, u⟫_ℝ / ‖u‖ ^ 2| * ‖u‖) ^ 2 = ⟪x, u⟫_ℝ ^ 2 / ‖u‖ ^ 2 := by
    rw [mul_pow, sq_abs, div_pow]
    field_simp [hu2]
  linarith

/-- Denominator-cleared Lagrange–Cauchy–Schwarz identity
`‖u‖² ‖orthProjCompl u x‖² = ‖u‖² ‖x‖² - ⟪x, u⟫_ℝ²` for `u ≠ 0`. -/
theorem mul_norm_sq_orthProjCompl {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 * ‖orthProjCompl u x‖ ^ 2 = ‖u‖ ^ 2 * ‖x‖ ^ 2 - ⟪x, u⟫_ℝ ^ 2 := by
  have hu2 : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [norm_sq_orthProjCompl hu, mul_sub, mul_div_cancel₀ _ hu2]

/-- Orthogonal decomposition of `shiftedDiff u γ x` into its component orthogonal to `u` and its
component along `u` whenever `⟪γ, u⟫_ℝ = -1`. -/
theorem shiftedDiff_eq_orthProjCompl_add {d : ℕ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hγu : ⟪γ, u⟫_ℝ = -1) (x : EuclideanSpace ℝ (Fin d)) :
    shiftedDiff u γ x =
      orthProjCompl u x + ⟪orthProjCompl u γ, orthProjCompl u x⟫_ℝ • u := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hγu
  have hinner : ⟪orthProjCompl u γ, orthProjCompl u x⟫_ℝ =
      ⟪γ, x⟫_ℝ + ⟪x, u⟫_ℝ / ‖u‖ ^ 2 := by
    calc
      ⟪orthProjCompl u γ, orthProjCompl u x⟫_ℝ = ⟪γ, orthProjCompl u x⟫_ℝ := by
        rw [orthProjCompl_def (u := u) (x := γ), inner_sub_left, inner_smul_left,
          inner_self_orthProjCompl hu, mul_zero, sub_zero]
      _ = ⟪γ, x⟫_ℝ - (⟪x, u⟫_ℝ / ‖u‖ ^ 2) * ⟪γ, u⟫_ℝ := by
        rw [orthProjCompl_def, inner_sub_right, inner_smul_right]
      _ = ⟪γ, x⟫_ℝ + ⟪x, u⟫_ℝ / ‖u‖ ^ 2 := by
        rw [hγu]
        ring
  rw [hinner, orthProjCompl_def, shiftedDiff_def, add_smul]
  abel

/-- Squared-norm identity `‖shiftedDiff u γ x‖² = ‖orthProjCompl u x‖² + ⟪γ_⊥, x_⊥⟫_ℝ² ‖u‖²`
at the singular-FIM hyperplane `⟪γ, u⟫_ℝ = -1`. -/
theorem norm_sq_shiftedDiff_of_inner_eq_neg_one {d : ℕ} {u γ : EuclideanSpace ℝ (Fin d)}
    (hγu : ⟪γ, u⟫_ℝ = -1) (x : EuclideanSpace ℝ (Fin d)) :
    ‖shiftedDiff u γ x‖ ^ 2 =
      ‖orthProjCompl u x‖ ^ 2 + ⟪orthProjCompl u γ, orthProjCompl u x⟫_ℝ ^ 2 * ‖u‖ ^ 2 := by
  have hu : u ≠ 0 := by
    rintro rfl
    simp at hγu
  rw [shiftedDiff_eq_orthProjCompl_add hγu x]
  set c : ℝ := ⟪orthProjCompl u γ, orthProjCompl u x⟫_ℝ
  have horth : ⟪orthProjCompl u x, c • u⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_orthProjCompl_self hu, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (orthProjCompl u x) (c • u)
    horth
  simp only [sq] at hpyth ⊢
  rw [hpyth, norm_smul, Real.norm_eq_abs]
  have habs : |c| * ‖u‖ * (|c| * ‖u‖) = c * c * (‖u‖ * ‖u‖) := by
    calc
      |c| * ‖u‖ * (|c| * ‖u‖) = |c| ^ 2 * (‖u‖ * ‖u‖) := by ring
      _ = c * c * (‖u‖ * ‖u‖) := by rw [sq_abs, sq]
  linarith

/-- Bob's shift-compensation map `y ↦ y - s u` using the scalar `s = γ_k(n)ᵀ δ_k(n)` received over
the secret channel and the pre-agreed shift direction `u`. -/
def bobCompensate {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : Fin d → ℂ) : Fin d → ℂ :=
  y - realToComplexVec (s • u)

/-- Definitional formula for `bobCompensate`. -/
theorem bobCompensate_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : Fin d → ℂ) :
    bobCompensate u s y = y - realToComplexVec (s • u) :=
  rfl

/-- `bobCompensate u s` is Borel measurable on `Fin d → ℂ`. -/
@[fun_prop]
theorem measurable_bobCompensate {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Measurable (bobCompensate u s) := by
  unfold bobCompensate
  fun_prop

/-- Samplewise exact shift cancellation at Bob: subtracting `realToComplexVec (⟪γ, δ⟫_ℝ • u)` from
`realToComplexVec (shiftedDiff u γ δ) + z` recovers the unshifted noisy signal
`realToComplexVec δ + z`. -/
@[simp]
theorem bobCompensate_shiftedDiff_add {d : ℕ} (u γ δ : EuclideanSpace ℝ (Fin d))
    (z : Fin d → ℂ) :
    bobCompensate u ⟪γ, δ⟫_ℝ (realToComplexVec (shiftedDiff u γ δ) + z) =
      realToComplexVec δ + z := by
  simp only [bobCompensate_def, shiftedDiff_def, realToComplexVec_add]
  abel

/-- Measure-level shift compensation: pushing Bob's shifted received law
`receivedSignalLaw (shiftedDiff u γ δ) σ_B h_B` forward along `bobCompensate u ⟪γ, δ⟫_ℝ`
recovers the exact unshifted channel law `receivedSignalLaw δ σ_B h_B`. -/
theorem map_bobCompensate_receivedSignalLaw {d : ℕ} (u γ δ : EuclideanSpace ℝ (Fin d))
    (σ_B h_B : ℝ) :
    (receivedSignalLaw (shiftedDiff u γ δ) σ_B h_B).map (bobCompensate u ⟪γ, δ⟫_ℝ) =
      receivedSignalLaw δ σ_B h_B := by
  rw [← map_add_channelNoiseLaw (shiftedDiff u γ δ) σ_B h_B, ← map_add_channelNoiseLaw δ σ_B h_B,
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact congrArg (fun f ↦ Measure.map f _)
    (funext fun z ↦ bobCompensate_shiftedDiff_add u γ δ z)

/-- Eve's complex baseband model-aggregation step
`w^E(n + 1) = w^E(n) + ∑_k (m_k / m) y_k^E(n)`. -/
def eveComplexStep {K d : ℕ} (m : Fin K → ℕ) (yE : Fin K → Fin d → ℂ) (wE : Fin d → ℂ) :
    Fin d → ℂ :=
  wE + ∑ k, (((m k : ℝ) / (totalSamples m : ℝ) : ℝ) : ℂ) • yE k

/-- Definitional formula for `eveComplexStep`. -/
theorem eveComplexStep_def {K d : ℕ} (m : Fin K → ℕ) (yE : Fin K → Fin d → ℂ) (wE : Fin d → ℂ) :
    eveComplexStep m yE wE = wE + ∑ k, (((m k : ℝ) / (totalSamples m : ℝ) : ℝ) : ℂ) • yE k :=
  rfl

/-- Eve's deterministic/expected model-update step in ℝ^d:
`w^E(n + 1) = w^E(n) + ∑_k (m_k / m) S_k(n) δ_k(n)`. -/
def eveExpectedStep {K d : ℕ} (m : Fin K → ℕ) (u : EuclideanSpace ℝ (Fin d))
    (γ δ : Fin K → EuclideanSpace ℝ (Fin d)) (wE : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  fedAvgStep m (fun k ↦ shiftedDiff u (γ k) (δ k)) wE

/-- Definitional formula for `eveExpectedStep`. -/
theorem eveExpectedStep_def {K d : ℕ} (m : Fin K → ℕ) (u : EuclideanSpace ℝ (Fin d))
    (γ δ : Fin K → EuclideanSpace ℝ (Fin d)) (wE : EuclideanSpace ℝ (Fin d)) :
    eveExpectedStep m u γ δ wE = fedAvgStep m (fun k ↦ shiftedDiff u (γ k) (δ k)) wE :=
  rfl

/-- Compatibility between `eveComplexStep` on noiseless shifted transmissions and
`eveExpectedStep`. -/
theorem eveComplexStep_realToComplexVec {K d : ℕ} (m : Fin K → ℕ) (u : EuclideanSpace ℝ (Fin d))
    (γ δ : Fin K → EuclideanSpace ℝ (Fin d)) (wE : EuclideanSpace ℝ (Fin d)) :
    eveComplexStep m (fun k ↦ realToComplexVec (shiftedDiff u (γ k) (δ k)))
        (realToComplexVec wE) =
      realToComplexVec (eveExpectedStep m u γ δ wE) := by
  ext i
  simp [eveComplexStep, eveExpectedStep, fedAvgStep]

/-- Bob's noiseless/expected global model trajectory across communication rounds `n : ℕ` from
initial model `w₀`. -/
def bobExpectedTrajectory {K d : ℕ} (m : Fin K → ℕ) (δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d))
    (w₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | n + 1 => fedAvgStep m (fun k ↦ δ k n) (bobExpectedTrajectory m δ w₀ n)

/-- Eve's noiseless/expected global model trajectory across communication rounds `n : ℕ` from
initial model `w₀` under shift vectors `γ k n`. -/
def eveExpectedTrajectory {K d : ℕ} (m : Fin K → ℕ) (u : EuclideanSpace ℝ (Fin d))
    (γ δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d))
    (w₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | n + 1 => eveExpectedStep m u (fun k ↦ γ k n) (fun k ↦ δ k n)
      (eveExpectedTrajectory m u γ δ w₀ n)

@[simp, grind =]
theorem bobExpectedTrajectory_zero {K d : ℕ} (m : Fin K → ℕ)
    (δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) (w₀ : EuclideanSpace ℝ (Fin d)) :
    bobExpectedTrajectory m δ w₀ 0 = w₀ :=
  rfl

@[simp, grind =]
theorem bobExpectedTrajectory_succ {K d : ℕ} (m : Fin K → ℕ)
    (δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) (w₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    bobExpectedTrajectory m δ w₀ (n + 1) =
      fedAvgStep m (fun k ↦ δ k n) (bobExpectedTrajectory m δ w₀ n) :=
  rfl

@[simp, grind =]
theorem eveExpectedTrajectory_zero {K d : ℕ} (m : Fin K → ℕ) (u : EuclideanSpace ℝ (Fin d))
    (γ δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) (w₀ : EuclideanSpace ℝ (Fin d)) :
    eveExpectedTrajectory m u γ δ w₀ 0 = w₀ :=
  rfl

@[simp, grind =]
theorem eveExpectedTrajectory_succ {K d : ℕ} (m : Fin K → ℕ) (u : EuclideanSpace ℝ (Fin d))
    (γ δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d)) (w₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    eveExpectedTrajectory m u γ δ w₀ (n + 1) =
      eveExpectedStep m u (fun k ↦ γ k n) (fun k ↦ δ k n)
        (eveExpectedTrajectory m u γ δ w₀ n) :=
  rfl

/-- Exact telescoping cumulative model-shift identity across `N` rounds:
`w^E(N) - w(N) = ((1 / m) ∑_k ∑_{n=0}^{N-1} m_k ⟪γ_k(n), δ_k(n)⟫_ℝ) • u`. -/
theorem eveExpectedTrajectory_sub_bobExpectedTrajectory {K d : ℕ} (m : Fin K → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (γ δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d))
    (w₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    eveExpectedTrajectory m u γ δ w₀ N - bobExpectedTrajectory m δ w₀ N =
      ((1 / (totalSamples m : ℝ)) *
        ∑ k, ∑ n ∈ Finset.range N, (m k : ℝ) * ⟪γ k n, δ k n⟫_ℝ) • u := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep :
        eveExpectedTrajectory m u γ δ w₀ (N + 1) - bobExpectedTrajectory m δ w₀ (N + 1) =
          (eveExpectedTrajectory m u γ δ w₀ N - bobExpectedTrajectory m δ w₀ N) +
            ((1 / (totalSamples m : ℝ)) * ∑ k, (m k : ℝ) * ⟪γ k N, δ k N⟫_ℝ) • u := by
      simp only [eveExpectedTrajectory_succ, bobExpectedTrajectory_succ, eveExpectedStep,
        fedAvgStep_def, shiftedDiff_def, smul_add, Finset.sum_add_distrib, smul_smul]
      have hsum :
          ∑ k, ((m k : ℝ) / (totalSamples m : ℝ) * ⟪γ k N, δ k N⟫_ℝ) • u =
            ((1 / (totalSamples m : ℝ)) * ∑ k, (m k : ℝ) * ⟪γ k N, δ k N⟫_ℝ) • u := by
        rw [← Finset.sum_smul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsum]
      abel
    rw [hstep, ih, ← add_smul]
    congr 1
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, mul_add]

/-- Squared Euclidean norm of the cumulative model shift after `N` rounds, matching the exact
objective `(1 / m²) (∑_k ∑_{n=0}^{N-1} m_k ⟪γ_k(n), δ_k(n)⟫_ℝ)² ‖u‖²` of the MaxModShift design
problems. -/
theorem norm_sq_eveExpectedTrajectory_sub_bobExpectedTrajectory {K d : ℕ} (m : Fin K → ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (γ δ : Fin K → ℕ → EuclideanSpace ℝ (Fin d))
    (w₀ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    ‖eveExpectedTrajectory m u γ δ w₀ N - bobExpectedTrajectory m δ w₀ N‖ ^ 2 =
      (1 / (totalSamples m : ℝ) ^ 2) *
        (∑ k, ∑ n ∈ Finset.range N, (m k : ℝ) * ⟪γ k n, δ k n⟫_ℝ) ^ 2 * ‖u‖ ^ 2 := by
  rw [eveExpectedTrajectory_sub_bobExpectedTrajectory, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

end ModShiftModel

/-! ### Section IV: Numerator-Layout Jacobian Matrix Carrier and Shift-Map Derivative -/

section JacobianCarrier

/-- Numerator-layout Jacobian matrix `(∇ h(δ))_{i,j} = ∂h_i / ∂δ_j` of a vector field
`h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` at `δ`. -/
def jacobianMatrix {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ h δ (EuclideanSpace.single j 1)) i

/-- Definitional formula for `jacobianMatrix`. -/
theorem jacobianMatrix_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) :
    jacobianMatrix h δ = Matrix.of fun i j ↦ (fderiv ℝ h δ (EuclideanSpace.single j 1)) i :=
  rfl

@[simp, grind =]
theorem jacobianMatrix_apply {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    jacobianMatrix h δ i j = (fderiv ℝ h δ (EuclideanSpace.single j 1)) i :=
  rfl

/-- Matrix-vector product `(jacobianMatrix h δ) *ᵥ v = fderiv ℝ h δ v` in coordinates. -/
theorem jacobianMatrix_mulVec {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ v : EuclideanSpace ℝ (Fin d)) :
    (jacobianMatrix h δ).mulVec v.ofLp = (fderiv ℝ h δ v).ofLp := by
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    have hrepr := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using hrepr.symm
  have hfv : fderiv ℝ h δ v = ∑ j : Fin d, v j • fderiv ℝ h δ (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul _ _ _
  ext i
  rw [Matrix.mulVec, dotProduct, hfv]
  simp [mul_comm]

/-- `Matrix.toEuclideanLin (jacobianMatrix h δ)` equals the linear map underlying `fderiv ℝ h δ`. -/
@[simp]
theorem toEuclideanLin_jacobianMatrix {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (jacobianMatrix h δ) = (fderiv ℝ h δ).toLinearMap := by
  ext v i
  exact congrFun (jacobianMatrix_mulVec h δ v) i

/-- Dot product identity `(x ᵥ* jacobianMatrix h δ) ⬝ᵥ v = ⟪x, fderiv ℝ h δ v⟫_ℝ`. -/
theorem vecMul_jacobianMatrix_dotProduct {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ x v : EuclideanSpace ℝ (Fin d)) :
    Matrix.vecMul x.ofLp (jacobianMatrix h δ) ⬝ᵥ v.ofLp = ⟪x, fderiv ℝ h δ v⟫_ℝ := by
  rw [← Matrix.dotProduct_mulVec, jacobianMatrix_mulVec]
  simp [dotProduct, PiLp.inner_apply, mul_comm]

/-- Equivalence between the radial Jacobian orthogonality condition `δᵀ ∇ h(δ) = 0` and
orthogonality `∀ v, ⟪δ, fderiv ℝ h δ v⟫_ℝ = 0`. -/
theorem vecMul_jacobianMatrix_eq_zero_iff {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) :
    Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0 ↔
      ∀ v : EuclideanSpace ℝ (Fin d), ⟪δ, fderiv ℝ h δ v⟫_ℝ = 0 := by
  constructor
  · intro hzero v
    rw [← vecMul_jacobianMatrix_dotProduct, hzero, zero_dotProduct]
  · intro horth
    ext j
    have hj := horth (EuclideanSpace.single j 1)
    rw [← vecMul_jacobianMatrix_dotProduct] at hj
    simpa [dotProduct_single_one] using hj

/-- Equivalence between `δᵀ ∇ h(δ) = 0` and `(fderiv ℝ h δ).adjoint δ = 0`. -/
theorem vecMul_jacobianMatrix_eq_zero_iff_adjoint {d : ℕ}
    (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (δ : EuclideanSpace ℝ (Fin d)) :
    Matrix.vecMul δ.ofLp (jacobianMatrix h δ) = 0 ↔
      ContinuousLinearMap.adjoint (fderiv ℝ h δ) δ = 0 := by
  rw [vecMul_jacobianMatrix_eq_zero_iff]
  constructor
  · intro horth
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, horth v]
  · intro hadj v
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, inner_zero_left]

/-- Fréchet derivative of the scalar shift map `x ↦ ⟪h x, x⟫_ℝ` at a differentiability point `δ`:
`D(x ↦ ⟪h x, x⟫_ℝ)(δ)(v) = ⟪h δ, v⟫_ℝ + (δᵀ ∇ h(δ)) v`. -/
theorem fderiv_inner_self_apply {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d)} (hh : DifferentiableAt ℝ h δ)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x ↦ ⟪h x, x⟫_ℝ) δ v =
      ⟪h δ, v⟫_ℝ + Matrix.vecMul δ.ofLp (jacobianMatrix h δ) ⬝ᵥ v.ofLp := by
  have hfderiv : HasFDerivAt (fun x ↦ ⟪h x, x⟫_ℝ)
      ((fderivInnerCLM ℝ (h δ, δ)).comp ((fderiv ℝ h δ).prod (ContinuousLinearMap.id ℝ _))) δ :=
    hh.hasFDerivAt.inner ℝ (hasFDerivAt_id δ)
  rw [hfderiv.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, vecMul_jacobianMatrix_dotProduct,
    real_inner_comm δ]

/-- Fréchet derivative of the state-dependent shifted difference `x ↦ shiftedDiff u (h x) x` at a
differentiability point `δ`. -/
theorem fderiv_shiftedDiff_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d)} (hh : DifferentiableAt ℝ h δ)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x ↦ shiftedDiff u (h x) x) δ v =
      shiftedDiff u (h δ) v +
        (Matrix.vecMul δ.ofLp (jacobianMatrix h δ) ⬝ᵥ v.ofLp) • u := by
  have hinner_diff : DifferentiableAt ℝ (fun x ↦ ⟪h x, x⟫_ℝ) δ :=
    hh.inner ℝ differentiableAt_id
  have hshift : HasFDerivAt (fun x ↦ shiftedDiff u (h x) x)
      (ContinuousLinearMap.id ℝ _ + (fderiv ℝ (fun x ↦ ⟪h x, x⟫_ℝ) δ).smulRight u) δ :=
    (hasFDerivAt_id δ).fun_add (hinner_diff.hasFDerivAt.smul_const u)
  rw [hshift.fderiv]
  simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    fderiv_inner_self_apply hh, add_smul, shiftedDiff_def, add_assoc]

/-- Exact Jacobian matrix of the state-dependent shifted difference `x ↦ shiftedDiff u (h x) x`:
`I_d + u h(δ)ᵀ + u (δᵀ ∇ h(δ))`. -/
theorem toEuclideanLin_symm_fderiv_shiftedDiff {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d)} (hh : DifferentiableAt ℝ h δ) :
    Matrix.toEuclideanLin.symm (fderiv ℝ (fun x ↦ shiftedDiff u (h x) x) δ).toLinearMap =
      shiftMatrix u (h δ) +
        Matrix.replicateCol Unit u.ofLp *
          Matrix.replicateRow Unit (Matrix.vecMul δ.ofLp (jacobianMatrix h δ)) := by
  apply Matrix.toEuclideanLin.injective
  rw [LinearEquiv.apply_symm_apply]
  refine LinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
  change (fderiv ℝ (fun x ↦ shiftedDiff u (h x) x) δ v) i = _
  rw [fderiv_shiftedDiff_apply u hh v, map_add, LinearMap.add_apply,
    toEuclideanLin_shiftMatrix_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
    Matrix.replicateCol_apply, Matrix.replicateRow_apply]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Jacobian matrix `jacobianMatrix (fun x ↦ shiftedDiff u (h x) x) δ` equals
`shiftMatrix u (h δ) + u (δᵀ ∇ h(δ))` whenever `h` is differentiable at `δ`. -/
theorem jacobianMatrix_shiftedDiff {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {δ : EuclideanSpace ℝ (Fin d)} (hh : DifferentiableAt ℝ h δ) :
    jacobianMatrix (fun x ↦ shiftedDiff u (h x) x) δ =
      shiftMatrix u (h δ) +
        Matrix.replicateCol Unit u.ofLp *
          Matrix.replicateRow Unit (Matrix.vecMul δ.ofLp (jacobianMatrix h δ)) := by
  rw [← toEuclideanLin_symm_fderiv_shiftedDiff u hh, ← toEuclideanLin_jacobianMatrix,
    LinearEquiv.symm_apply_apply]

end JacobianCarrier

end Papers.arxiv_2608_09328

end
