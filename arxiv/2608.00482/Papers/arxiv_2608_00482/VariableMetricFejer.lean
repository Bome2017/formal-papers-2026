module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Besançon, Tung Quoc Le, "On the
   Iterate Convergence of AdaGrad for Generalized Smooth Convex Optimization",
   arXiv:2608.00482 (v1), https://arxiv.org/abs/2608.00482v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.WeightedNorm
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.FormalizedPaper.FejerMonotone
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Variable-Metric Quasi-Fejér Monotonicity and Monotone Matrix Convergence

This module formalizes the variable-metric quasi-Fejér monotonicity framework of Combettes and Vũ
(2013) on finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)`, together with convergence
of monotone operator-norm-bounded sequences of symmetric matrices, the operator-Lipschitz bound for
the matrix square root on uniformly positive-definite matrices, and continuity of `CFC.sqrt` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_00482.IsUniformlyPosDef`: uniform spectral lower bound `0 < α` and
  `(W k - α • 1).PosSemidef` for a sequence `W : ℕ → Matrix (Fin n) (Fin n) ℝ` of symmetric
  matrices, with positive-definiteness, quadratic lower bounds, weighted-norm drift bounds, and
  stability under limits.
- `Papers.arxiv_2608_00482.IsVarMetricQuasiFejer`: variable-metric quasi-Fejér monotonicity of
  `x : ℕ → EuclideanSpace ℝ (Fin n)` with respect to `C` relative to `W`, together with the scalar
  metric specialization `isVarMetricQuasiFejer_smul_one_iff` and summable metric-drift criterion
  `IsUniformlyPosDef.isVarMetricQuasiFejer_of_summable_norm_sub`.
- `Papers.arxiv_2608_00482.IsVarMetricQuasiFejer.exists_tendsto_weightedNorm_sq`,
  `Papers.arxiv_2608_00482.IsVarMetricQuasiFejer.isBounded_range`: convergence of squared
  weighted anchor distances `Matrix.weightedNorm (W k) (x k - z) ^ 2` for `z ∈ C` and boundedness
  of the iterate sequence whenever `C` is nonempty.
- `Papers.arxiv_2608_00482.IsVarMetricQuasiFejer.exists_mem_and_tendsto_iff_mapClusterPt_mem`:
  variable-metric Opial sequential convergence theorem characterizing iterate convergence to a
  point of a nonempty set `C` by inclusion of all cluster points in `C`.
- `Papers.arxiv_2608_00482.tendsto_of_monotone_posSemidef_norm_le`,
  `Papers.arxiv_2608_00482.norm_cfcSqrt_sub_le`,
  `Papers.arxiv_2608_00482.tendsto_cfcSqrt_of_posSemidef`,
  `Papers.arxiv_2608_00482.isUniformlyPosDef_cfcSqrt`,
  `Papers.arxiv_2608_00482.tendsto_cfcSqrt_of_sub_smul_posSemidef`: convergence of Loewner
  monotone operator-norm-bounded symmetric matrix sequences, operator-Lipschitz bound
  `‖CFC.sqrt A - CFC.sqrt B‖ ≤ (1 / (2 * Real.sqrt m)) * ‖A - B‖` for `(A - m • 1).PosSemidef` and
  `(B - m • 1).PosSemidef`, and induced convergence and uniform positive-definiteness of `CFC.sqrt`.
- `Papers.arxiv_2608_00482.isVarMetricQuasiFejer_fin_two_witness`,
  `Papers.arxiv_2608_00482.tendsto_fin_two_witness_of_varMetricQuasiFejer`,
  `Papers.arxiv_2608_00482.tendsto_monotone_cfcSqrt_fin_two_witness`,
  `Papers.arxiv_2608_00482.not_exists_mem_and_tendsto_empty_fin_two`: concrete two-dimensional
  anisotropic benchmark witnesses and nonemptiness sharpness witness.

## Source correspondence

- `appendix.tex` (`arXiv:2608.00482v1`):
  - `\label{def:fejer}` (lines 6–31): `IsUniformlyPosDef`, `isUniformlyPosDef_def`,
    `isUniformlyPosDef_iff`, `IsVarMetricQuasiFejer`, `isVarMetricQuasiFejer_def`,
    `isVarMetricQuasiFejer_iff`, `isVarMetricQuasiFejer_smul_one_iff`.
  - `\label{prop:bounded}` (lines 33–37): `IsVarMetricQuasiFejer.exists_tendsto_weightedNorm_sq`,
    `IsVarMetricQuasiFejer.isBounded_range` (generalized from nonempty closed convex `C` to
    arbitrary nonempty `C`).
  - `\label{thm:CV}` (lines 39–48):
    `IsVarMetricQuasiFejer.exists_mem_and_tendsto_iff_mapClusterPt_mem` (with the standing
    nonemptiness assumption `C.Nonempty` from `\label{def:fejer}` made explicit, and generalized by
    omitting the unused closedness hypothesis `IsClosed C`), together with
    `not_exists_mem_and_tendsto_empty_fin_two`.
  - `\label{lem:sqrt-lip}` (lines 171–221): `norm_cfcSqrt_sub_le` (generalized by dropping the
    ordering hypothesis `(A - B).PosSemidef` between `A` and `B`).
  - Monotone bounded symmetric matrix limit and matrix square-root convergence (lines 111–162):
    `tendsto_of_monotone_posSemidef_norm_le`, `posSemidef_sub_of_monotone_tendsto`,
    `tendsto_cfcSqrt_of_posSemidef`, `isUniformlyPosDef_cfcSqrt`,
    `tendsto_cfcSqrt_of_sub_smul_posSemidef`, `IsUniformlyPosDef.weightedNorm_sq_succ_le`,
    `IsUniformlyPosDef.isVarMetricQuasiFejer_of_summable_norm_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter Finset Matrix Set Topology
open scoped InnerProductSpace RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2608_00482

/-! ### 1. Uniformly Positive-Definite Matrix Sequences -/

section UniformlyPosDef

/-- A sequence of real `n × n` matrices `W` is uniformly positive definite with spectral lower
bound `α` if `0 < α` and every `W k` is Hermitian with `W k - α • 1` positive semidefinite. -/
def IsUniformlyPosDef {n : ℕ} (α : ℝ) (W : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 < α ∧ ∀ k, (W k).IsHermitian ∧ (W k - α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef

/-- Definitional unfolding of `IsUniformlyPosDef`. -/
theorem isUniformlyPosDef_def {n : ℕ} (α : ℝ) (W : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsUniformlyPosDef α W =
      (0 < α ∧ ∀ k, (W k).IsHermitian ∧ (W k - α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :=
  rfl

/-- Equivalence characterization of `IsUniformlyPosDef`. -/
@[simp, grind =]
theorem isUniformlyPosDef_iff {n : ℕ} {α : ℝ} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} :
    IsUniformlyPosDef α W ↔
      0 < α ∧ ∀ k, (W k).IsHermitian ∧ (W k - α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  Iff.rfl

private lemma posDef_of_sub_smul_one_posSemidef {n : ℕ} {α : ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hα : 0 < α) (hM : (M - α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    M.PosDef :=
  sub_add_cancel M (α • (1 : Matrix (Fin n) (Fin n) ℝ)) ▸
    Matrix.PosDef.posSemidef_add hM (Matrix.PosDef.one.smul hα)

private lemma inner_toEuclideanLin_le_opNorm_mul_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ⟪u, M.toEuclideanLin u⟫_ℝ ≤ ‖M‖ * ‖u‖ ^ 2 := by
  have hmul : ‖M.toEuclideanLin u‖ ≤ ‖M‖ * ‖u‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
        LinearMap.toContinuousLinearMap M) u
  calc ⟪u, M.toEuclideanLin u⟫_ℝ
      ≤ ‖u‖ * ‖M.toEuclideanLin u‖ := real_inner_le_norm u _
    _ ≤ ‖u‖ * (‖M‖ * ‖u‖) := mul_le_mul_of_nonneg_left hmul (norm_nonneg u)
    _ = ‖M‖ * ‖u‖ ^ 2 := by ring

/-- Positivity of the lower spectral parameter `α` under `IsUniformlyPosDef α W`. -/
theorem IsUniformlyPosDef.pos {n : ℕ} {α : ℝ} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUniformlyPosDef α W) : 0 < α :=
  hW.1

/-- Every matrix `W k` in a uniformly positive-definite sequence is Hermitian. -/
theorem IsUniformlyPosDef.isHermitian {n : ℕ} {α : ℝ} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUniformlyPosDef α W) (k : ℕ) : (W k).IsHermitian :=
  (hW.2 k).1

/-- Every shifted matrix `W k - α • 1` in a uniformly positive-definite sequence is positive
semidefinite. -/
theorem IsUniformlyPosDef.sub_smul_posSemidef {n : ℕ} {α : ℝ} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUniformlyPosDef α W) (k : ℕ) :
    (W k - α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  (hW.2 k).2

/-- Every matrix `W k` in a uniformly positive-definite sequence is positive definite. -/
theorem IsUniformlyPosDef.posDef {n : ℕ} {α : ℝ} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUniformlyPosDef α W) (k : ℕ) : (W k).PosDef :=
  posDef_of_sub_smul_one_posSemidef hW.1 (hW.2 k).2

/-- Every matrix `W k` in a uniformly positive-definite sequence is positive semidefinite. -/
theorem IsUniformlyPosDef.posSemidef {n : ℕ} {α : ℝ} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUniformlyPosDef α W) (k : ℕ) : (W k).PosSemidef :=
  (hW.posDef k).posSemidef

/-- Uniform quadratic lower bound `α * ‖u‖ ^ 2 ≤ ⟪u, (W k).toEuclideanLin u⟫_ℝ`. -/
theorem IsUniformlyPosDef.mul_norm_sq_le_inner {n : ℕ} {α : ℝ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : IsUniformlyPosDef α W) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) :
    α * ‖u‖ ^ 2 ≤ ⟪u, (W k).toEuclideanLin u⟫_ℝ := by
  have hnonneg : 0 ≤ ⟪u, (W k - α • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin u⟫_ℝ := by
    rw [← Matrix.weightedNorm_sq_of_posSemidef (hW.2 k).2 u]
    exact sq_nonneg _
  have hexpand : ⟪u, (W k - α • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin u⟫_ℝ =
      ⟪u, (W k).toEuclideanLin u⟫_ℝ - α * ‖u‖ ^ 2 := by
    simp [Matrix.toEuclideanLin, map_sub, map_smul, inner_sub_right, inner_smul_right]
  linarith

/-- Uniform weighted-norm lower bound `α * ‖u‖ ^ 2 ≤ Matrix.weightedNorm (W k) u ^ 2`. -/
theorem IsUniformlyPosDef.mul_norm_sq_le_weightedNorm_sq {n : ℕ} {α : ℝ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : IsUniformlyPosDef α W) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) :
    α * ‖u‖ ^ 2 ≤ Matrix.weightedNorm (W k) u ^ 2 := by
  rw [Matrix.weightedNorm_sq_of_posSemidef (hW.posSemidef k) u]
  exact hW.mul_norm_sq_le_inner k u

/-- Stability of the lower spectral bound `(W_inf - α • 1).PosSemidef` under matrix convergence
`Tendsto W atTop (𝓝 W_inf)`. -/
theorem IsUniformlyPosDef.sub_smul_posSemidef_of_tendsto {n : ℕ} {α : ℝ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {W_inf : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUniformlyPosDef α W) (hlim : Tendsto W atTop (𝓝 W_inf)) :
    (W_inf - α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto
    (hlim.sub_const (α • (1 : Matrix (Fin n) (Fin n) ℝ)))
    (Eventually.of_forall fun k ↦ (hW.2 k).2)

/-- The limit matrix `W_inf` of a uniformly positive-definite sequence is positive definite. -/
theorem IsUniformlyPosDef.posDef_of_tendsto {n : ℕ} {α : ℝ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {W_inf : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUniformlyPosDef α W) (hlim : Tendsto W atTop (𝓝 W_inf)) :
    W_inf.PosDef :=
  posDef_of_sub_smul_one_posSemidef hW.1 (hW.sub_smul_posSemidef_of_tendsto hlim)

/-- The limit matrix `W_inf` of a uniformly positive-definite sequence is positive semidefinite. -/
theorem IsUniformlyPosDef.posSemidef_of_tendsto {n : ℕ} {α : ℝ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {W_inf : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUniformlyPosDef α W) (hlim : Tendsto W atTop (𝓝 W_inf)) :
    W_inf.PosSemidef :=
  (hW.posDef_of_tendsto hlim).posSemidef

/-- The limit matrix `W_inf` of a uniformly positive-definite sequence is Hermitian. -/
theorem IsUniformlyPosDef.isHermitian_of_tendsto {n : ℕ} {α : ℝ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {W_inf : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsUniformlyPosDef α W) (hlim : Tendsto W atTop (𝓝 W_inf)) :
    W_inf.IsHermitian :=
  (hW.posDef_of_tendsto hlim).isHermitian

/-- Multiplicative weighted-norm drift bound between consecutive metrics:
`Matrix.weightedNorm (W (k + 1)) u ^ 2 ≤
  (1 + ‖W (k + 1) - W k‖ / α) * Matrix.weightedNorm (W k) u ^ 2`. -/
theorem IsUniformlyPosDef.weightedNorm_sq_succ_le {n : ℕ} {α : ℝ}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hW : IsUniformlyPosDef α W) (k : ℕ)
    (u : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm (W (k + 1)) u ^ 2 ≤
      (1 + ‖W (k + 1) - W k‖ / α) * Matrix.weightedNorm (W k) u ^ 2 := by
  have h1 : Matrix.weightedNorm (W (k + 1)) u ^ 2 =
      Matrix.weightedNorm (W k) u ^ 2 + ⟪u, (W (k + 1) - W k).toEuclideanLin u⟫_ℝ := by
    rw [Matrix.weightedNorm_sq_of_posSemidef (hW.posSemidef (k + 1)) u,
      Matrix.weightedNorm_sq_of_posSemidef (hW.posSemidef k) u,
      map_sub, LinearMap.sub_apply, inner_sub_right]
    ring
  have h2 : ⟪u, (W (k + 1) - W k).toEuclideanLin u⟫_ℝ ≤ ‖W (k + 1) - W k‖ * ‖u‖ ^ 2 :=
    inner_toEuclideanLin_le_opNorm_mul_sq (W (k + 1) - W k) u
  have h3 : ‖u‖ ^ 2 ≤ Matrix.weightedNorm (W k) u ^ 2 / α :=
    (le_div_iff₀' hW.pos).mpr (hW.mul_norm_sq_le_weightedNorm_sq k u)
  have h4 : ‖W (k + 1) - W k‖ * ‖u‖ ^ 2 ≤
      (‖W (k + 1) - W k‖ / α) * Matrix.weightedNorm (W k) u ^ 2 := by
    calc ‖W (k + 1) - W k‖ * ‖u‖ ^ 2
        ≤ ‖W (k + 1) - W k‖ * (Matrix.weightedNorm (W k) u ^ 2 / α) :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = (‖W (k + 1) - W k‖ / α) * Matrix.weightedNorm (W k) u ^ 2 := by ring
  linarith

/-- Scalar multiples `w k • 1` of the identity matrix are uniformly positive definite whenever
`0 < α` and `α ≤ w k` for every `k`. -/
theorem isUniformlyPosDef_smul_one {n : ℕ} {α : ℝ} {w : ℕ → ℝ}
    (hα : 0 < α) (hw : ∀ k, α ≤ w k) :
    IsUniformlyPosDef α (fun k ↦ w k • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  refine ⟨hα, fun k ↦ ⟨?_, ?_⟩⟩
  · exact (Matrix.PosDef.one.posSemidef.smul (hα.le.trans (hw k))).isHermitian
  · rw [← sub_smul]
    exact Matrix.PosDef.one.posSemidef.smul (sub_nonneg.mpr (hw k))

end UniformlyPosDef

/-! ### 2. Variable-Metric Quasi-Fejér Monotonicity -/

section VarMetricQuasiFejer

/-- A sequence `x : ℕ → EuclideanSpace ℝ (Fin n)` is variable-metric quasi-Fejér monotone with
respect to a target set `C` relative to `W : ℕ → Matrix (Fin n) (Fin n) ℝ` if `W` is uniformly
positive definite and there exist a nonnegative summable sequence `ρ` and, for every `z ∈ C`, a
nonnegative summable sequence `ε` such that
`Matrix.weightedNorm (W (k + 1)) (x (k + 1) - z) ^ 2 ≤
  (1 + ρ k) * Matrix.weightedNorm (W k) (x k - z) ^ 2 + ε k`
for all `k : ℕ`. -/
def IsVarMetricQuasiFejer {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∃ α : ℝ, IsUniformlyPosDef α W) ∧
    ∃ ρ : ℕ → ℝ, (∀ k, 0 ≤ ρ k) ∧ Summable ρ ∧
      ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
        ∀ k, Matrix.weightedNorm (W (k + 1)) (x (k + 1) - z) ^ 2 ≤
          (1 + ρ k) * Matrix.weightedNorm (W k) (x k - z) ^ 2 + ε k

/-- Definitional unfolding of `IsVarMetricQuasiFejer`. -/
theorem isVarMetricQuasiFejer_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    IsVarMetricQuasiFejer C W x =
      ((∃ α : ℝ, IsUniformlyPosDef α W) ∧
        ∃ ρ : ℕ → ℝ, (∀ k, 0 ≤ ρ k) ∧ Summable ρ ∧
          ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
            ∀ k, Matrix.weightedNorm (W (k + 1)) (x (k + 1) - z) ^ 2 ≤
              (1 + ρ k) * Matrix.weightedNorm (W k) (x k - z) ^ 2 + ε k) :=
  rfl

/-- Equivalence characterization of `IsVarMetricQuasiFejer`. -/
@[simp, grind =]
theorem isVarMetricQuasiFejer_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)} :
    IsVarMetricQuasiFejer C W x ↔
      (∃ α : ℝ, IsUniformlyPosDef α W) ∧
        ∃ ρ : ℕ → ℝ, (∀ k, 0 ≤ ρ k) ∧ Summable ρ ∧
          ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
            ∀ k, Matrix.weightedNorm (W (k + 1)) (x (k + 1) - z) ^ 2 ≤
              (1 + ρ k) * Matrix.weightedNorm (W k) (x k - z) ^ 2 + ε k :=
  Iff.rfl

/-- Antitonicity of `IsVarMetricQuasiFejer` with respect to inclusion of the target set `C`. -/
theorem IsVarMetricQuasiFejer.mono {n : ℕ} {C C' : Set (EuclideanSpace ℝ (Fin n))}
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hsub : C' ⊆ C) (hF : IsVarMetricQuasiFejer C W x) :
    IsVarMetricQuasiFejer C' W x := by
  obtain ⟨hW, ρ, hρ_nn, hρ_sum, hrec⟩ := hF
  exact ⟨hW, ρ, hρ_nn, hρ_sum, fun z hz ↦ hrec z (hsub hz)⟩

private lemma weightedNorm_smul_one_sq {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (u : EuclideanSpace ℝ (Fin n)) :
    Matrix.weightedNorm (c • (1 : Matrix (Fin n) (Fin n) ℝ)) u ^ 2 = c * ‖u‖ ^ 2 := by
  have hpsd : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosDef.one.posSemidef.smul hc
  rw [Matrix.weightedNorm_sq_of_posSemidef hpsd u]
  simp [Matrix.toEuclideanLin, map_smul, inner_smul_right]

/-- Scalar-metric specialization of `IsVarMetricQuasiFejer`: when `W k = w k • 1` with
`0 < α` and `∀ k, α ≤ w k`, variable-metric quasi-Fejér monotonicity reduces to the scalar-weighted
recurrence `w (k + 1) * ‖x (k + 1) - z‖ ^ 2 ≤ (1 + ρ k) * (w k * ‖x k - z‖ ^ 2) + ε k`. -/
theorem isVarMetricQuasiFejer_smul_one_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ} {w : ℕ → ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hα : 0 < α) (hw : ∀ k, α ≤ w k) :
    IsVarMetricQuasiFejer C (fun k ↦ w k • (1 : Matrix (Fin n) (Fin n) ℝ)) x ↔
      ∃ ρ : ℕ → ℝ, (∀ k, 0 ≤ ρ k) ∧ Summable ρ ∧
        ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
          ∀ k, w (k + 1) * ‖x (k + 1) - z‖ ^ 2 ≤
            (1 + ρ k) * (w k * ‖x k - z‖ ^ 2) + ε k := by
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ hα.le.trans (hw k)
  constructor
  · rintro ⟨-, ρ, hρ_nn, hρ_sum, hrec⟩
    refine ⟨ρ, hρ_nn, hρ_sum, fun z hz ↦ ?_⟩
    obtain ⟨ε, hε_nn, hε_sum, hz_rec⟩ := hrec z hz
    refine ⟨ε, hε_nn, hε_sum, fun k ↦ ?_⟩
    simpa only [weightedNorm_smul_one_sq (hw_nn (k + 1)), weightedNorm_smul_one_sq (hw_nn k)] using
      hz_rec k
  · rintro ⟨ρ, hρ_nn, hρ_sum, hrec⟩
    refine ⟨⟨α, isUniformlyPosDef_smul_one hα hw⟩, ρ, hρ_nn, hρ_sum, fun z hz ↦ ?_⟩
    obtain ⟨ε, hε_nn, hε_sum, hz_rec⟩ := hrec z hz
    refine ⟨ε, hε_nn, hε_sum, fun k ↦ ?_⟩
    simpa only [weightedNorm_smul_one_sq (hw_nn (k + 1)), weightedNorm_smul_one_sq (hw_nn k)] using
      hz_rec k

/-- Sufficient criterion for `IsVarMetricQuasiFejer` from summable consecutive metric differences
`Summable (fun k ↦ ‖W (k + 1) - W k‖)` and same-step `W (k + 1)` quasi-Fejér descent. -/
theorem IsUniformlyPosDef.isVarMetricQuasiFejer_of_summable_norm_sub {n : ℕ} {α : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hW : IsUniformlyPosDef α W)
    (hsum : Summable (fun k ↦ ‖W (k + 1) - W k‖))
    (hstep : ∀ z ∈ C, ∃ ε : ℕ → ℝ, (∀ k, 0 ≤ ε k) ∧ Summable ε ∧
      ∀ k, Matrix.weightedNorm (W (k + 1)) (x (k + 1) - z) ^ 2 ≤
        Matrix.weightedNorm (W (k + 1)) (x k - z) ^ 2 + ε k) :
    IsVarMetricQuasiFejer C W x := by
  refine ⟨⟨α, hW⟩, fun k ↦ ‖W (k + 1) - W k‖ / α,
    fun k ↦ div_nonneg (norm_nonneg _) hW.pos.le, hsum.div_const α, fun z hz ↦ ?_⟩
  obtain ⟨ε, hε_nn, hε_sum, hz_step⟩ := hstep z hz
  refine ⟨ε, hε_nn, hε_sum, fun k ↦ ?_⟩
  exact (hz_step k).trans
    (add_le_add_left (hW.weightedNorm_sq_succ_le k (x k - z)) (ε k))

end VarMetricQuasiFejer

/-! ### 3. Anchor-Distance Convergence and Boundedness -/

section BoundednessAndAnchorLimit

/-- For every target point `z ∈ C` of a variable-metric quasi-Fejér monotone sequence, the squared
weighted anchor distance `Matrix.weightedNorm (W k) (x k - z) ^ 2` converges to a finite
nonnegative limit. -/
theorem IsVarMetricQuasiFejer.exists_tendsto_weightedNorm_sq {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hF : IsVarMetricQuasiFejer C W x)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ C) :
    ∃ ℓ ≥ 0, Tendsto (fun k ↦ Matrix.weightedNorm (W k) (x k - z) ^ 2) atTop (𝓝 ℓ) := by
  obtain ⟨-, ρ, hρ_nn, hρ_sum, hrec_all⟩ := hF
  obtain ⟨ε, hε_nn, hε_sum, hrec⟩ := hrec_all z hz
  exact robbins_siegmund_exists_tendsto (u := fun k ↦ Matrix.weightedNorm (W k) (x k - z) ^ 2)
    (b := fun _ ↦ 0) (fun _ ↦ sq_nonneg _) hρ_nn (fun _ ↦ le_rfl) hε_nn
    (fun k ↦ by simpa only [sub_zero] using hrec k) hρ_sum hε_sum

/-- Every variable-metric quasi-Fejér monotone sequence with respect to a nonempty set `C` is
bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem IsVarMetricQuasiFejer.isBounded_range {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hF : IsVarMetricQuasiFejer C W x) (hC : C.Nonempty) :
    Bornology.IsBounded (Set.range x) := by
  obtain ⟨z₀, hz₀⟩ := hC
  obtain ⟨⟨α, hW⟩, ρ, hρ_nn, hρ_sum, hrec_all⟩ := hF
  obtain ⟨ε, hε_nn, hε_sum, hrec⟩ := hrec_all z₀ hz₀
  obtain ⟨B, hB⟩ := robbins_siegmund_bddAbove
    (u := fun k ↦ Matrix.weightedNorm (W k) (x k - z₀) ^ 2) (b := fun _ ↦ 0)
    (sq_nonneg _) hρ_nn (fun _ ↦ le_rfl) hε_nn
    (fun k ↦ by simpa only [sub_zero] using hrec k) hρ_sum hε_sum
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (B / α) + ‖z₀‖, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk_sq : ‖x k - z₀‖ ^ 2 ≤ B / α :=
    (le_div_iff₀' hW.pos).mpr
      ((hW.mul_norm_sq_le_weightedNorm_sq k (x k - z₀)).trans (hB (mem_range_self k)))
  have hk_norm : ‖x k - z₀‖ ≤ Real.sqrt (B / α) := by
    rw [← Real.sqrt_sq (norm_nonneg (x k - z₀))]
    exact Real.sqrt_le_sqrt hk_sq
  calc ‖x k‖ = ‖(x k - z₀) + z₀‖ := by abel_nf
    _ ≤ ‖x k - z₀‖ + ‖z₀‖ := norm_add_le _ _
    _ ≤ Real.sqrt (B / α) + ‖z₀‖ := add_le_add_left hk_norm _

end BoundednessAndAnchorLimit

/-! ### 4. Variable-Metric Sequential Convergence Theorem -/

section SequentialConvergence

/-- Variable-metric Opial sequential convergence theorem: if `x` is variable-metric quasi-Fejér
monotone with respect to a nonempty set `C` relative to `W` and `W` converges to `W_inf`, then `x`
converges to a point in `C` if and only if every cluster point of `x` belongs to `C`. -/
theorem IsVarMetricQuasiFejer.exists_mem_and_tendsto_iff_mapClusterPt_mem {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {W_inf : Matrix (Fin n) (Fin n) ℝ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hF : IsVarMetricQuasiFejer C W x) (hlim : Tendsto W atTop (𝓝 W_inf)) (hC : C.Nonempty) :
    (∃ x_star ∈ C, Tendsto x atTop (𝓝 x_star)) ↔
      ∀ z, MapClusterPt z atTop x → z ∈ C := by
  constructor
  · rintro ⟨x_star, hx_mem, hx_lim⟩ z hz
    obtain ⟨φ, hφ, hz_sub⟩ := hz.tendsto_subseq
    have heq : z = x_star := tendsto_nhds_unique hz_sub (hx_lim.comp hφ.tendsto_atTop)
    exact heq ▸ hx_mem
  · intro hcl
    have hbdd : Bornology.IsBounded (Set.range x) := hF.isBounded_range hC
    obtain ⟨z₀, -, φ, hφ, hxφ⟩ :=
      hbdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
    have hz₀_cl : MapClusterPt z₀ atTop x := hxφ.mapClusterPt.of_comp hφ.tendsto_atTop
    have hz₀ : z₀ ∈ C := hcl z₀ hz₀_cl
    obtain ⟨ℓ, _, hℓ⟩ := hF.exists_tendsto_weightedNorm_sq hz₀
    obtain ⟨α, hW⟩ := hF.1
    have hquad_cont : Continuous
        (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
          ⟪p.2, Matrix.toEuclideanCLM (𝕜 := ℝ) p.1 p.2⟫_ℝ) :=
      continuous_snd.inner Matrix.continuous_uncurry_toEuclideanCLM
    have hsub_zero : Tendsto (fun k ↦ x (φ k) - z₀) atTop (𝓝 0) :=
      tendsto_sub_nhds_zero_iff.mpr hxφ
    have hsubseq_zero :
        Tendsto (fun k ↦ Matrix.weightedNorm (W (φ k)) (x (φ k) - z₀) ^ 2) atTop (𝓝 0) := by
      have hquad_zero :
          Tendsto ((fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
            ⟪p.2, Matrix.toEuclideanCLM (𝕜 := ℝ) p.1 p.2⟫_ℝ) ∘
              fun k ↦ (W (φ k), x (φ k) - z₀)) atTop (𝓝 0) := by
        simpa using (hquad_cont.tendsto (W_inf, 0)).comp
          ((hlim.comp hφ.tendsto_atTop).prodMk_nhds hsub_zero)
      refine hquad_zero.congr fun k ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Matrix.toEuclideanCLM_apply,
        ← Matrix.weightedNorm_sq_of_posSemidef (hW.posSemidef (φ k)) (x (φ k) - z₀)]
    have hℓ_zero : ℓ = 0 := tendsto_nhds_unique (hℓ.comp hφ.tendsto_atTop) hsubseq_zero
    have hsq_tendsto : Tendsto (fun k ↦ ‖x k - z₀‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun k ↦ Matrix.weightedNorm (W k) (x k - z₀) ^ 2 / α)
        (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) ?_
      · exact (le_div_iff₀' hW.pos).mpr (hW.mul_norm_sq_le_weightedNorm_sq k (x k - z₀))
      · simpa [hℓ_zero] using hℓ.div_const α
    have hnorm_tendsto : Tendsto (fun k ↦ ‖x k - z₀‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    exact ⟨z₀, hz₀, tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto⟩

end SequentialConvergence

/-! ### 5. Monotone Bounded Matrix Sequences and Matrix Square-Root Continuity -/

section MonotoneMatrixConvergence

private lemma inner_single_toEuclideanLin_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    ⟪EuclideanSpace.single i (1 : ℝ), A.toEuclideanLin (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      A i j := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  simp [EuclideanSpace.single]

/-- Every sequence `G : ℕ → Matrix (Fin n) (Fin n) ℝ` of Hermitian matrices that is monotone
nondecreasing in the Loewner order (`(G (k + 1) - G k).PosSemidef`) and uniformly bounded in
operator norm (`‖G k‖ ≤ M`) converges to a Hermitian matrix `G_inf` satisfying `‖G_inf‖ ≤ M`. -/
theorem tendsto_of_monotone_posSemidef_norm_le {n : ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {M : ℝ} (hherm : ∀ k, (G k).IsHermitian)
    (hmono : ∀ k, (G (k + 1) - G k).PosSemidef) (hnorm : ∀ k, ‖G k‖ ≤ M) :
    ∃ G_inf : Matrix (Fin n) (Fin n) ℝ,
      Tendsto G atTop (𝓝 G_inf) ∧ G_inf.IsHermitian ∧ ‖G_inf‖ ≤ M := by
  let q : EuclideanSpace ℝ (Fin n) → ℕ → ℝ := fun v k ↦ ⟪v, (G k).toEuclideanLin v⟫_ℝ
  have hq_mono : ∀ v, Monotone (q v) := fun v ↦ monotone_nat_of_le_succ fun k ↦ by
    have hdiff : 0 ≤ ⟪v, (G (k + 1) - G k).toEuclideanLin v⟫_ℝ := by
      rw [← Matrix.weightedNorm_sq_of_posSemidef (hmono k) v]
      exact sq_nonneg _
    have hexp : ⟪v, (G (k + 1) - G k).toEuclideanLin v⟫_ℝ = q v (k + 1) - q v k := by
      simp [q, map_sub, inner_sub_right]
    linarith
  have hq_bdd : ∀ v, BddAbove (Set.range (q v)) := fun v ↦ by
    refine ⟨M * ‖v‖ ^ 2, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (inner_toEuclideanLin_le_opNorm_mul_sq (G k) v).trans
      (mul_le_mul_of_nonneg_right (hnorm k) (sq_nonneg ‖v‖))
  let L : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ ⨆ k, q v k
  have hq_lim : ∀ v, Tendsto (q v) atTop (𝓝 (L v)) := fun v ↦
    tendsto_atTop_ciSup (hq_mono v) (hq_bdd v)
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have hpolar : ∀ k i j,
      G k i j = (1 / 2 : ℝ) * (q (e i + e j) k - q (e i) k - q (e j) k) := by
    intro k i j
    have hsymm : G k j i = G k i j := by simpa using (hherm k).apply i j
    have hexp : q (e i + e j) k =
        q (e i) k + G k i j + G k j i + q (e j) k := by
      dsimp only [q]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right,
        inner_single_toEuclideanLin_single (G k) i j,
        inner_single_toEuclideanLin_single (G k) j i]
      ring
    linarith
  let G_inf : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ (1 / 2 : ℝ) * (L (e i + e j) - L (e i) - L (e j))
  have hentry : ∀ i j, Tendsto (fun k ↦ G k i j) atTop (𝓝 (G_inf i j)) := by
    intro i j
    have hcomb := (((hq_lim (e i + e j)).sub (hq_lim (e i))).sub (hq_lim (e j))).const_mul
      (1 / 2 : ℝ)
    exact hcomb.congr fun k ↦ (hpolar k i j).symm
  have hG_lim : Tendsto G atTop (𝓝 G_inf) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentry i j
  have hG_herm : G_inf.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, G_inf, Matrix.of_apply, add_comm (e j)]
    ring
  have hG_norm : ‖G_inf‖ ≤ M :=
    le_of_tendsto' ((continuous_norm.tendsto G_inf).comp hG_lim) hnorm
  exact ⟨G_inf, hG_lim, hG_herm, hG_norm⟩

/-- Along any Loewner-monotone matrix sequence converging to `G_inf`, every iterate satisfies
`(G_inf - G k).PosSemidef`. -/
theorem posSemidef_sub_of_monotone_tendsto {n : ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {G_inf : Matrix (Fin n) (Fin n) ℝ} (hmono : ∀ k, (G (k + 1) - G k).PosSemidef)
    (hlim : Tendsto G atTop (𝓝 G_inf)) (k : ℕ) :
    (G_inf - G k).PosSemidef := by
  have hle : ∀ d : ℕ, (G (k + d) - G k).PosSemidef := by
    intro d
    induction d with
    | zero => simpa using Matrix.PosSemidef.zero
    | succ d ih =>
      have hsum : G (k + (d + 1)) - G k =
          (G (k + d + 1) - G (k + d)) + (G (k + d) - G k) := by
        rw [Nat.add_assoc]; abel
      rw [hsum]
      exact (hmono (k + d)).add ih
  have hshift : Tendsto (fun d ↦ G (k + d) - G k) atTop (𝓝 (G_inf - G k)) := by
    have hcomp : Tendsto (fun d ↦ G (d + k)) atTop (𝓝 G_inf) :=
      hlim.comp (tendsto_add_atTop_nat k)
    exact (hcomp.congr fun d ↦ congrArg G (Nat.add_comm d k)).sub_const (G k)
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto hshift (Eventually.of_forall hle)

/-- Continuity of `CFC.sqrt` along a convergent sequence of positive-semidefinite real matrices. -/
theorem tendsto_cfcSqrt_of_posSemidef {n : ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {G_inf : Matrix (Fin n) (Fin n) ℝ} (hG : ∀ k, (G k).PosSemidef)
    (hlim : Tendsto G atTop (𝓝 G_inf)) :
    G_inf.PosSemidef ∧ Tendsto (fun k ↦ CFC.sqrt (G k)) atTop (𝓝 (CFC.sqrt G_inf)) := by
  have hG_inf : G_inf.PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto hlim (Eventually.of_forall hG)
  have hcont : ContinuousWithinAt CFC.sqrt {A : Matrix (Fin n) (Fin n) ℝ | 0 ≤ A} G_inf :=
    CFC.continuousOn_sqrt G_inf hG_inf.nonneg
  have hwithin : Tendsto G atTop (𝓝[{A : Matrix (Fin n) (Fin n) ℝ | 0 ≤ A}] G_inf) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within G hlim
      (Eventually.of_forall fun k ↦ (hG k).nonneg)
  exact ⟨hG_inf, hcont.tendsto.comp hwithin⟩

private lemma posSemidef_cfcSqrt_sub_sqrt_smul_one {n : ℕ} {m : ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hm : 0 ≤ m)
    (hM : (M - m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    (CFC.sqrt M - Real.sqrt m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hle : m • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M := Matrix.le_iff.mpr hM
  have hM_psd : M.PosSemidef :=
    sub_add_cancel M (m • (1 : Matrix (Fin n) (Fin n) ℝ)) ▸
      hM.add (Matrix.PosDef.one.posSemidef.smul hm)
  have hM_sa : IsSelfAdjoint M := hM_psd.isHermitian
  have hspec : ∀ x ∈ spectrum ℝ M, m ≤ x := by
    rwa [← algebraMap_le_iff_le_spectrum (r := m) (a := M), Algebra.algebraMap_eq_smul_one]
  have hsqrt_le : algebraMap ℝ (Matrix (Fin n) (Fin n) ℝ) (Real.sqrt m) ≤ cfc Real.sqrt M := by
    refine algebraMap_le_cfc Real.sqrt (Real.sqrt m) M (fun x hx ↦ ?_)
      Real.continuous_sqrt.continuousOn hM_sa
    exact Real.sqrt_le_sqrt (hspec x hx)
  have hcfc_eq : cfc Real.sqrt M = CFC.sqrt M := by
    rw [CFC.sqrt_eq_real_sqrt M hM_psd.nonneg, cfcₙ_eq_cfc]
  rw [Algebra.algebraMap_eq_smul_one, hcfc_eq] at hsqrt_le
  exact Matrix.le_iff.mp hsqrt_le

/-- If `0 < m` and `(G k - m • 1).PosSemidef` for every `k`, then `fun k ↦ CFC.sqrt (G k)` is
uniformly positive definite with lower bound `Real.sqrt m`. -/
theorem isUniformlyPosDef_cfcSqrt {n : ℕ} {m : ℝ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hm : 0 < m) (hG : ∀ k, (G k - m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    IsUniformlyPosDef (Real.sqrt m) (fun k ↦ CFC.sqrt (G k)) :=
  ⟨Real.sqrt_pos.mpr hm, fun k ↦
    ⟨(CFC.sqrt_nonneg (G k)).posSemidef.isHermitian,
      posSemidef_cfcSqrt_sub_sqrt_smul_one hm.le (hG k)⟩⟩

/-- If `0 < m`, `(G k - m • 1).PosSemidef` for all `k`, and `G` converges to `G_inf`, then
`fun k ↦ CFC.sqrt (G k)` is uniformly positive definite with parameter `Real.sqrt m`, converges to
`CFC.sqrt G_inf`, and `(CFC.sqrt G_inf - Real.sqrt m • 1).PosSemidef`. -/
theorem tendsto_cfcSqrt_of_sub_smul_posSemidef {n : ℕ} {m : ℝ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ} {G_inf : Matrix (Fin n) (Fin n) ℝ}
    (hm : 0 < m) (hG : ∀ k, (G k - m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hlim : Tendsto G atTop (𝓝 G_inf)) :
    IsUniformlyPosDef (Real.sqrt m) (fun k ↦ CFC.sqrt (G k)) ∧
      (CFC.sqrt G_inf - Real.sqrt m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      Tendsto (fun k ↦ CFC.sqrt (G k)) atTop (𝓝 (CFC.sqrt G_inf)) := by
  have hW : IsUniformlyPosDef (Real.sqrt m) (fun k ↦ CFC.sqrt (G k)) :=
    isUniformlyPosDef_cfcSqrt hm hG
  have hG_psd : ∀ k, (G k).PosSemidef := fun k ↦
    (posDef_of_sub_smul_one_posSemidef hm (hG k)).posSemidef
  have hG_inf_sub : (G_inf - m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto
      (hlim.sub_const (m • (1 : Matrix (Fin n) (Fin n) ℝ))) (Eventually.of_forall hG)
  exact ⟨hW, posSemidef_cfcSqrt_sub_sqrt_smul_one hm.le hG_inf_sub,
    (tendsto_cfcSqrt_of_posSemidef hG_psd hlim).2⟩

/-- Operator-Lipschitz inequality for the matrix square root on uniformly positive-definite real
matrices: if `0 < m`, `(A - m • 1).PosSemidef`, and `(B - m • 1).PosSemidef`, then
`‖CFC.sqrt A - CFC.sqrt B‖ ≤ (1 / (2 * Real.sqrt m)) * ‖A - B‖`. -/
theorem norm_cfcSqrt_sub_le {n : ℕ} {m : ℝ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hm : 0 < m) (hA : (A - m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hB : (B - m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ (1 / (2 * Real.sqrt m)) * ‖A - B‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [Subsingleton.elim (CFC.sqrt A - CFC.sqrt B) 0, Subsingleton.elim (A - B) 0]
    simp
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  let X : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt A
  let Y : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt B
  have hA_psd : A.PosSemidef := (posDef_of_sub_smul_one_posSemidef hm hA).posSemidef
  have hB_psd : B.PosSemidef := (posDef_of_sub_smul_one_posSemidef hm hB).posSemidef
  have hX_sub : (X - Real.sqrt m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    posSemidef_cfcSqrt_sub_sqrt_smul_one hm.le hA
  have hY_sub : (Y - Real.sqrt m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    posSemidef_cfcSqrt_sub_sqrt_smul_one hm.le hB
  have hX_herm : X.IsHermitian := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hY_herm : Y.IsHermitian := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  have hXY_herm : (X - Y).IsHermitian := hX_herm.sub hY_herm
  have hsylv : X * (X - Y) + (X - Y) * Y = A - B := by
    calc X * (X - Y) + (X - Y) * Y
        = X * X - X * Y + (X * Y - Y * Y) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = X * X - Y * Y := by abel
      _ = A - B := by
          dsimp only [X, Y]
          rw [CFC.sqrt_mul_sqrt_self A hA_psd.nonneg, CFC.sqrt_mul_sqrt_self B hB_psd.nonneg]
  rw [show CFC.sqrt A - CFC.sqrt B = X - Y from rfl,
    hXY_herm.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  set v : EuclideanSpace ℝ (Fin n) := hXY_herm.eigenvectorBasis i
  set μ : ℝ := hXY_herm.eigenvalues i
  have hv_norm : ‖v‖ = 1 := hXY_herm.eigenvectorBasis.orthonormal.1 i
  have hv_eig : (X - Y).toEuclideanLin v = μ • v := by
    apply WithLp.ofLp_injective 2
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_smul] using hXY_herm.mulVec_eigenvectorBasis i
  have hv_X : ⟪v, (X * (X - Y)).toEuclideanLin v⟫_ℝ = μ * ⟪v, X.toEuclideanLin v⟫_ℝ := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      show Matrix.toLpLin 2 2 (X - Y) v = (X - Y).toEuclideanLin v from rfl, hv_eig,
      map_smul, inner_smul_right]
  have hv_Y : ⟪v, ((X - Y) * Y).toEuclideanLin v⟫_ℝ = μ * ⟪v, Y.toEuclideanLin v⟫_ℝ := by
    have hadj : ((X - Y).toEuclideanLin).adjoint = (X - Y).toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hXY_herm.eq]
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      show Matrix.toLpLin 2 2 (X - Y) = (X - Y).toEuclideanLin from rfl,
      show Matrix.toLpLin 2 2 Y = Y.toEuclideanLin from rfl,
      ← LinearMap.adjoint_inner_left, hadj, hv_eig, inner_smul_left, RCLike.conj_to_real]
  have hv_sum : μ * (⟪v, X.toEuclideanLin v⟫_ℝ + ⟪v, Y.toEuclideanLin v⟫_ℝ) =
      ⟪v, (A - B).toEuclideanLin v⟫_ℝ := by
    calc μ * (⟪v, X.toEuclideanLin v⟫_ℝ + ⟪v, Y.toEuclideanLin v⟫_ℝ)
        = ⟪v, (X * (X - Y)).toEuclideanLin v⟫_ℝ + ⟪v, ((X - Y) * Y).toEuclideanLin v⟫_ℝ := by
          rw [hv_X, hv_Y]; ring
      _ = ⟪v, (X * (X - Y) + (X - Y) * Y).toEuclideanLin v⟫_ℝ := by
          rw [map_add, LinearMap.add_apply, inner_add_right]
      _ = ⟪v, (A - B).toEuclideanLin v⟫_ℝ := by rw [hsylv]
  have hX_low : Real.sqrt m ≤ ⟪v, X.toEuclideanLin v⟫_ℝ := by
    have h1 := (IsUniformlyPosDef.mul_norm_sq_le_inner
      (W := fun _ ↦ X) ⟨Real.sqrt_pos.mpr hm, fun _ ↦ ⟨hX_herm, hX_sub⟩⟩ 0 v)
    simpa [hv_norm] using h1
  have hY_low : Real.sqrt m ≤ ⟪v, Y.toEuclideanLin v⟫_ℝ := by
    have h1 := (IsUniformlyPosDef.mul_norm_sq_le_inner
      (W := fun _ ↦ Y) ⟨Real.sqrt_pos.mpr hm, fun _ ↦ ⟨hY_herm, hY_sub⟩⟩ 0 v)
    simpa [hv_norm] using h1
  have hAB_up : |⟪v, (A - B).toEuclideanLin v⟫_ℝ| ≤ ‖A - B‖ := by
    have hmul : ‖(A - B).toEuclideanLin v‖ ≤ ‖A - B‖ * ‖v‖ := by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.le_opNorm
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin n)).trans
          LinearMap.toContinuousLinearMap (A - B)) v
    calc |⟪v, (A - B).toEuclideanLin v⟫_ℝ|
        ≤ ‖v‖ * ‖(A - B).toEuclideanLin v‖ := abs_real_inner_le_norm v _
      _ ≤ ‖v‖ * (‖A - B‖ * ‖v‖) := mul_le_mul_of_nonneg_left hmul (norm_nonneg v)
      _ = ‖A - B‖ := by simp [hv_norm]
  have hsum_pos : 0 < ⟪v, X.toEuclideanLin v⟫_ℝ + ⟪v, Y.toEuclideanLin v⟫_ℝ := by
    linarith [Real.sqrt_pos.mpr hm]
  have habs_eq : |μ| * (⟪v, X.toEuclideanLin v⟫_ℝ + ⟪v, Y.toEuclideanLin v⟫_ℝ) =
      |⟪v, (A - B).toEuclideanLin v⟫_ℝ| := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hv_sum]
  have h2m : 2 * Real.sqrt m ≤ ⟪v, X.toEuclideanLin v⟫_ℝ + ⟪v, Y.toEuclideanLin v⟫_ℝ := by
    linarith
  have h2m_pos : 0 < 2 * Real.sqrt m := by positivity
  rw [Real.norm_eq_abs, one_div_mul_eq_div, le_div_iff₀' h2m_pos]
  calc 2 * Real.sqrt m * |μ|
      ≤ (⟪v, X.toEuclideanLin v⟫_ℝ + ⟪v, Y.toEuclideanLin v⟫_ℝ) * |μ| :=
        mul_le_mul_of_nonneg_right h2m (abs_nonneg μ)
    _ = |⟪v, (A - B).toEuclideanLin v⟫_ℝ| := by linarith [habs_eq]
    _ ≤ ‖A - B‖ := hAB_up

end MonotoneMatrixConvergence

/-! ### 6. Two-Dimensional Benchmark and Sharpness Witnesses -/

section Benchmarks

/-- Two-dimensional anisotropic positive-definite metric sequence `diag(1 + 2⁻ᵏ, 2 + 2⁻ᵏ)`. -/
noncomputable def benchmarkMetric (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 + (1 / 2 : ℝ) ^ k, 2 + (1 / 2 : ℝ) ^ k]

/-- Asymptotic limit `diag(1, 2)` of `benchmarkMetric`. -/
noncomputable def benchmarkMetricInf : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1, 2]

/-- Two-dimensional benchmark iterate sequence `(2⁻ᵏ, -3⁻ᵏ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def benchmarkIterates (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k, -((1 / 3 : ℝ) ^ k)]

private lemma isUniformlyPosDef_benchmarkMetric : IsUniformlyPosDef 1 benchmarkMetric := by
  refine ⟨zero_lt_one, fun k ↦ ⟨?_, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [benchmarkMetric]
  · have hdiag : benchmarkMetric k - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![(1 / 2 : ℝ) ^ k, 1 + (1 / 2 : ℝ) ^ k] := by
      dsimp only [benchmarkMetric]
      rw [one_smul, ← Matrix.diagonal_one, Matrix.diagonal_sub]
      congr 1
      ext i
      fin_cases i
      · change (1 + (1 / 2 : ℝ) ^ k) - 1 = (1 / 2 : ℝ) ^ k
        ring
      · change (2 + (1 / 2 : ℝ) ^ k) - 1 = 1 + (1 / 2 : ℝ) ^ k
        ring
    rw [hdiag]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i
    · change 0 ≤ (1 / 2 : ℝ) ^ k
      positivity
    · change 0 ≤ 1 + (1 / 2 : ℝ) ^ k
      positivity

private lemma tendsto_benchmarkMetric :
    Tendsto benchmarkMetric atTop (𝓝 benchmarkMetricInf) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  fin_cases i <;> fin_cases j
  · simpa [benchmarkMetric, benchmarkMetricInf] using hpow.const_add 1
  · simp [benchmarkMetric, benchmarkMetricInf]
  · simp [benchmarkMetric, benchmarkMetricInf]
  · simpa [benchmarkMetric, benchmarkMetricInf] using hpow.const_add 2

/-- Concrete anisotropic two-dimensional witness satisfying `IsVarMetricQuasiFejer` with
genuinely varying positive-definite diagonal metrics on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isVarMetricQuasiFejer_fin_two_witness :
    IsVarMetricQuasiFejer ({0} : Set (EuclideanSpace ℝ (Fin 2)))
      benchmarkMetric benchmarkIterates := by
  refine ⟨⟨1, isUniformlyPosDef_benchmarkMetric⟩, fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, ?_⟩
  rintro z rfl
  refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, fun k ↦ ?_⟩
  have hpsd_k := isUniformlyPosDef_benchmarkMetric.posSemidef k
  have hpsd_succ := isUniformlyPosDef_benchmarkMetric.posSemidef (k + 1)
  dsimp only
  rw [sub_zero, sub_zero, add_zero, add_zero, one_mul,
    Matrix.weightedNorm_sq_of_posSemidef hpsd_succ, Matrix.weightedNorm_sq_of_posSemidef hpsd_k]
  have hquad : ∀ m : ℕ, ⟪benchmarkIterates m, (benchmarkMetric m).toEuclideanLin
      (benchmarkIterates m)⟫_ℝ =
      (1 + (1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) ^ m) ^ 2 +
        (2 + (1 / 2 : ℝ) ^ m) * ((1 / 3 : ℝ) ^ m) ^ 2 := by
    intro m
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simp only [benchmarkIterates, benchmarkMetric, Fin.sum_univ_two, Matrix.mulVec_diagonal,
      dotProduct, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  rw [hquad (k + 1), hquad k]
  have h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
  have h2 : ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (1 / 3 : ℝ) ^ (k + 1) ≤ (1 / 3 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
  have h4 : ((1 / 3 : ℝ) ^ (k + 1)) ^ 2 ≤ ((1 / 3 : ℝ) ^ k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  nlinarith [(by positivity : 0 ≤ (1 / 2 : ℝ) ^ (k + 1)),
    (by positivity : 0 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2),
    (by positivity : 0 ≤ ((1 / 3 : ℝ) ^ (k + 1)) ^ 2)]

/-- Instantiation of `IsVarMetricQuasiFejer.exists_mem_and_tendsto_iff_mapClusterPt_mem` on the
anisotropic two-dimensional benchmark sequence. -/
theorem tendsto_fin_two_witness_of_varMetricQuasiFejer :
    ∃ x_star ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))),
      Tendsto benchmarkIterates atTop (𝓝 x_star) := by
  have hconv : Tendsto benchmarkIterates atTop (𝓝 0) := by
    have hpi : Tendsto (fun k : ℕ ↦ ![(1 / 2 : ℝ) ^ k, -((1 / 3 : ℝ) ^ k)]) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.mpr fun i ↦ ?_
      have h2 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have h3 : Tendsto (fun k : ℕ ↦ (1 / 3 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      fin_cases i
      · simpa using h2
      · simpa using h3.neg
    have hcont : Continuous (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
      PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ
    exact ((hcont.tendsto 0).comp hpi).congr fun _ ↦ rfl
  refine (isVarMetricQuasiFejer_fin_two_witness.exists_mem_and_tendsto_iff_mapClusterPt_mem
    tendsto_benchmarkMetric (singleton_nonempty 0)).mpr fun z hz ↦ ?_
  obtain ⟨φ, hφ, hz_sub⟩ := hz.tendsto_subseq
  simpa using tendsto_nhds_unique hz_sub (hconv.comp hφ.tendsto_atTop)

/-- Concrete two-dimensional monotone bounded positive-definite matrix sequence instantiating
`tendsto_of_monotone_posSemidef_norm_le` and `tendsto_cfcSqrt_of_sub_smul_posSemidef`. -/
theorem tendsto_monotone_cfcSqrt_fin_two_witness :
    ∃ G_inf : Matrix (Fin 2) (Fin 2) ℝ,
      let G : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
        fun k ↦ Matrix.diagonal ![2 - (1 / 2 : ℝ) ^ k, 4 - (1 / 2 : ℝ) ^ k]
      Tendsto G atTop (𝓝 G_inf) ∧ G_inf.IsHermitian ∧ ‖G_inf‖ ≤ 4 ∧
        IsUniformlyPosDef 1 (fun k ↦ CFC.sqrt (G k)) ∧
        Tendsto (fun k ↦ CFC.sqrt (G k)) atTop (𝓝 (CFC.sqrt G_inf)) := by
  let G : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ Matrix.diagonal ![2 - (1 / 2 : ℝ) ^ k, 4 - (1 / 2 : ℝ) ^ k]
  have hherm : ∀ k, (G k).IsHermitian := fun k ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G]
  have hmono : ∀ k, (G (k + 1) - G k).PosSemidef := fun k ↦ by
    have hdiag : G (k + 1) - G k =
        Matrix.diagonal ![(1 / 2 : ℝ) ^ (k + 1), (1 / 2 : ℝ) ^ (k + 1)] := by
      dsimp only [G]
      rw [Matrix.diagonal_sub]
      congr 1
      ext i
      fin_cases i
      · change (2 - (1 / 2 : ℝ) ^ (k + 1)) - (2 - (1 / 2 : ℝ) ^ k) = (1 / 2 : ℝ) ^ (k + 1)
        rw [pow_succ]
        ring
      · change (4 - (1 / 2 : ℝ) ^ (k + 1)) - (4 - (1 / 2 : ℝ) ^ k) = (1 / 2 : ℝ) ^ (k + 1)
        rw [pow_succ]
        ring
    rw [hdiag]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i
    · change 0 ≤ (1 / 2 : ℝ) ^ (k + 1)
      positivity
    · change 0 ≤ (1 / 2 : ℝ) ^ (k + 1)
      positivity
  have hnorm : ∀ k, ‖G k‖ ≤ 4 := fun k ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
    change ‖(G k).toEuclideanLin u‖ ≤ 4 * ‖u‖
    have hsq : ‖(G k).toEuclideanLin u‖ ^ 2 ≤ (4 * ‖u‖) ^ 2 := by
      have hp1 : 0 ≤ 2 - (1 / 2 : ℝ) ^ k := by
        linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := k)]
      have hp2 : 2 - (1 / 2 : ℝ) ^ k ≤ 4 := by linarith [(by positivity : 0 ≤ (1 / 2 : ℝ) ^ k)]
      have hp3 : 0 ≤ 4 - (1 / 2 : ℝ) ^ k := by
        linarith [pow_le_one₀ (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := k)]
      have hp4 : 4 - (1 / 2 : ℝ) ^ k ≤ 4 := by linarith [(by positivity : 0 ≤ (1 / 2 : ℝ) ^ k)]
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, G, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hsq0 : ((2 - (1 / 2 : ℝ) ^ k) * u.ofLp 0) ^ 2 ≤ 16 * (u.ofLp 0) ^ 2 := by
        have hb : (2 - (1 / 2 : ℝ) ^ k) ^ 2 ≤ 16 := by nlinarith
        nlinarith [sq_nonneg (u.ofLp 0)]
      have hsq1 : ((4 - (1 / 2 : ℝ) ^ k) * u.ofLp 1) ^ 2 ≤ 16 * (u.ofLp 1) ^ 2 := by
        have hb : (4 - (1 / 2 : ℝ) ^ k) ^ 2 ≤ 16 := by nlinarith
        nlinarith [sq_nonneg (u.ofLp 1)]
      nlinarith
    have hnn : 0 ≤ 4 * ‖u‖ := by positivity
    nlinarith [norm_nonneg ((G k).toEuclideanLin u)]
  have hsub : ∀ k, (G k - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := fun k ↦ by
    have hdiag : G k - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![1 - (1 / 2 : ℝ) ^ k, 3 - (1 / 2 : ℝ) ^ k] := by
      dsimp only [G]
      rw [one_smul, ← Matrix.diagonal_one, Matrix.diagonal_sub]
      congr 1
      ext i
      fin_cases i
      · change (2 - (1 / 2 : ℝ) ^ k) - 1 = 1 - (1 / 2 : ℝ) ^ k
        ring
      · change (4 - (1 / 2 : ℝ) ^ k) - 1 = 3 - (1 / 2 : ℝ) ^ k
        ring
    rw [hdiag]
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    have hle1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    fin_cases i
    · change 0 ≤ 1 - (1 / 2 : ℝ) ^ k
      linarith
    · change 0 ≤ 3 - (1 / 2 : ℝ) ^ k
      linarith
  obtain ⟨G_inf, hlim, hG_herm, hG_norm⟩ :=
    tendsto_of_monotone_posSemidef_norm_le hherm hmono hnorm
  obtain ⟨hW_sqrt, -, hlim_sqrt⟩ := tendsto_cfcSqrt_of_sub_smul_posSemidef zero_lt_one hsub hlim
  rw [Real.sqrt_one] at hW_sqrt
  exact ⟨G_inf, hlim, hG_herm, hG_norm, hW_sqrt, hlim_sqrt⟩

/-- Sharpness of `C.Nonempty` in the variable-metric sequential convergence characterization: for
`C = ∅` on `EuclideanSpace ℝ (Fin 2)` and `x k = (k, 0)`, the set `C` is closed, `x` is
variable-metric quasi-Fejér monotone relative to `W k = 1`, and every cluster point of `x` belongs
vacuously to `C`, yet `x` does not converge to any point of `C`. -/
theorem not_exists_mem_and_tendsto_empty_fin_two :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := ∅
    let W : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![(k : ℝ), 0]
    IsClosed C ∧
      IsVarMetricQuasiFejer C W x ∧
      Tendsto W atTop (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (∀ z, MapClusterPt z atTop x → z ∈ C) ∧
      ¬ (∃ x_star ∈ C, Tendsto x atTop (𝓝 x_star)) := by
  dsimp only
  refine ⟨isClosed_empty, ?_, tendsto_const_nhds, ?_, ?_⟩
  · have hW1 : IsUniformlyPosDef 1 (fun _ : ℕ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      simpa only [one_smul] using
        isUniformlyPosDef_smul_one (n := 2) zero_lt_one (w := fun _ ↦ 1) (fun _ ↦ le_rfl)
    exact ⟨⟨1, hW1⟩, fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, fun _ hz ↦ hz.elim⟩
  · intro z hz
    have hfreq : ∃ᶠ k : ℕ in atTop,
        WithLp.toLp 2 ![(k : ℝ), (0 : ℝ)] ∈ Metric.ball z 1 :=
      mapClusterPt_iff_frequently.mp hz (Metric.ball z 1) (Metric.ball_mem_nhds z zero_lt_one)
    obtain ⟨k, hk_ge, hk_ball⟩ :=
      (frequently_atTop.mp hfreq) (Nat.ceil (‖z‖ + 1) + 1)
    have hnorm_lt : ‖WithLp.toLp 2 ![(k : ℝ), (0 : ℝ)] - z‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hk_ball
    have hnorm_k : (k : ℝ) ≤ ‖WithLp.toLp 2 ![(k : ℝ), (0 : ℝ)]‖ := by
      have h0 := PiLp.norm_apply_le (WithLp.toLp 2 ![(k : ℝ), (0 : ℝ)]) 0
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      simpa [Real.norm_eq_abs, abs_of_nonneg hk0] using h0
    have htri : ‖WithLp.toLp 2 ![(k : ℝ), (0 : ℝ)]‖ ≤
        ‖z‖ + ‖WithLp.toLp 2 ![(k : ℝ), (0 : ℝ)] - z‖ :=
      norm_le_insert' (WithLp.toLp 2 ![(k : ℝ), (0 : ℝ)]) z
    have hceil : ‖z‖ + 1 < (k : ℝ) := by
      have h1 : ‖z‖ + 1 ≤ (Nat.ceil (‖z‖ + 1) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (‖z‖ + 1) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk_ge
      linarith
    linarith
  · rintro ⟨_, hx_mem, -⟩
    exact hx_mem

end Benchmarks

end Papers.arxiv_2608_00482
