module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raquel Bosch-Romeu, Antonio Falcó,
   osé-Antonio Rodríguez-Gallego, "Density-Matrix Spectral Embeddings for Categorical Data:
   Operator Structure and Stability", arXiv:2603.01975 (v1), https://arxiv.org/abs/2603.01975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01975.HellingerGeometry
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle
public import TauCeti.Analysis.InnerProductSpace.Projection.SinTheta
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.OrthogonalProcrustes

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Population Operator Stability, Orthogonal Alignment, and Operator Comparison

This module formalizes Subsections 5.3 and 5.6 of `arXiv:2603.01975v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): Davis–Kahan `sin Θ` subspace stability under both
two-sided (factor `1`) and one-sided population spectral gaps (repaired factor `2`), explicit
orthogonal alignment of latent spectral coordinates (`C = √2`), the exact relation between the
count-based density operator `ρ_D` and the class-normalized operator `ρ_CN` via class-mass weights,
and a joint non-vacuity witness on nontrivial `d = 2, k = 2, r = 1` simplex profiles.

## Source correspondence

- `\label{subsec:davis_kahan_stability}` (`DMM_paper_v1.tex:663-736`, `968-1011`):
  - `\label{thm:davis_kahan_general}` -> `davis_kahan_two_sided_gap`, `davis_kahan_general_repaired`
  - `\label{ass:population_and_gap}` -> `populationDensityOp`, `PopulationGapAssumption`
  - `\label{not:eigenspaces}` -> `sinThetaNorm`, `IsTopSpectralSubspace`
  - `\label{thm:davis_kahan_stability}` -> `davis_kahan_stability_two_sided_gap`,
    `davis_kahan_stability_repaired`
  - `\label{cor:latent_coordinate_stability}` -> `latent_coordinate_stability`,
    `latent_coordinate_stability_inf`
- `\label{subsec:relation_two_operators}` (`DMM_paper_v1.tex:1038-1200`):
  - `\label{not:class_masses_profiles}` -> `classWeights`
  - `\label{prop:exact_relation_rho_hat_rho}` -> `exact_relation_rho_hat_rho`
  - `\label{prop:balanced_equivalence}` -> `balanced_equivalence`
  - `\label{prop:operator_deviation_bound}` -> `classImbalance`, `operator_deviation_bound`
  - `\label{cor:rho_hat_rho_embedding_equivalence}` ->
    `rho_hat_rho_embedding_equivalence_two_sided_gap`, `rho_hat_rho_embedding_equivalence_repaired`

## Formalization Notes

In `DMM_paper_v1.tex` (`\label{thm:davis_kahan_general}`,
and `\label{cor:rho_hat_rho_embedding_equivalence}`), factor `1` is claimed under only a one-sided
population spectral gap `δ = λ_r(A) - λ_{r+1}(A) > 0` without a two-sided gap or small-perturbation
condition. Without restricting `‖E‖₂`, factor `1` fails (for instance on `A = diag(1/2, -1/2)`
perturbed to `Ã = diag(-1/10, 1/10)`, where `δ = 1`, `‖E‖₂ = 3/5`, and `‖sin Θ‖₂ = 1 > 3/5`); the
repaired theorems replace factor `1` by the sharp universal factor `2` (while also providing factor
`1` under the two-sided/cross-gap condition `λ_{r+1}(Ã) + g ≤ λ_r(A)`).
-/

public section

namespace Papers.arxiv_2603_01975

section SubspaceStabilitySection

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace

/-! ### Private Euclidean Helpers -/

private theorem mulVec_toEuclideanLin {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := rfl

private theorem mul_toEuclideanLin {d m n : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec v.ofLp A B) i).symm

private theorem isSymmetric_toEuclideanLin {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : A.toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr hA

private theorem norm_sub_toEuclideanCLM {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    ‖LinearMap.toContinuousLinearMap B.toEuclideanLin -
        LinearMap.toContinuousLinearMap A.toEuclideanLin‖ = ‖B - A‖ := by
  have hclm (M : Matrix (Fin d) (Fin d) ℝ) :
      (LinearMap.toContinuousLinearMap M.toEuclideanLin :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) M := by
    ext v i; change (M.toEuclideanLin v).ofLp i = (Matrix.toEuclideanCLM (𝕜 := ℝ) M v).ofLp i
    rw [Matrix.toEuclideanCLM_apply]
  rw [hclm, hclm, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM]

private theorem finrank_range_of_isOrthonormalCols {d r : ℕ} {U : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) : Module.finrank ℝ (LinearMap.range U.toEuclideanLin) = r := by
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hU.rank_eq]

private theorem euclidean_single_expansion {r : ℕ} (y : EuclideanSpace ℝ (Fin r)) :
    y = ∑ j : Fin r, y.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

/-! ### Section 5.3: Principal-Angle `sin Θ` Norm and Top-`r` Spectral Subspaces -/

/-- Spectral norm `‖sin Θ(U, Utilde)‖₂` of the principal-angle sine matrix between the column
subspaces of `U` and `Utilde`, defined via `Submodule.projectionGap`. -/
noncomputable def sinThetaNorm {d r : ℕ} (U Utilde : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  Submodule.projectionGap (LinearMap.range U.toEuclideanLin)
    (LinearMap.range Utilde.toEuclideanLin)

/-- Unfolding lemma for `sinThetaNorm`. -/
theorem sinThetaNorm_def {d r : ℕ} (U Utilde : Matrix (Fin d) (Fin r) ℝ) :
    sinThetaNorm U Utilde =
      Submodule.projectionGap (LinearMap.range U.toEuclideanLin)
        (LinearMap.range Utilde.toEuclideanLin) := by rfl

/-- Nonnegativity of `sinThetaNorm`. -/
theorem sinThetaNorm_nonneg {d r : ℕ} (U Utilde : Matrix (Fin d) (Fin r) ℝ) :
    0 ≤ sinThetaNorm U Utilde := Submodule.projectionGap_nonneg _ _

/-- Symmetry of `sinThetaNorm`. -/
theorem sinThetaNorm_comm {d r : ℕ} (U Utilde : Matrix (Fin d) (Fin r) ℝ) :
    sinThetaNorm U Utilde = sinThetaNorm Utilde U := Submodule.projectionGap_comm _ _

/-- Self-distance vanishes: `sinThetaNorm U U = 0`. -/
@[simp]
theorem sinThetaNorm_self {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) : sinThetaNorm U U = 0 :=
  Submodule.projectionGap_self _

/-- Universal upper bound `sinThetaNorm U Utilde ≤ 1`. -/
theorem sinThetaNorm_le_one {d r : ℕ} (U Utilde : Matrix (Fin d) (Fin r) ℝ) :
    sinThetaNorm U Utilde ≤ 1 := Submodule.projectionGap_le_one _ _

/-- Equal-rank orthonormal-column matrices have `sinThetaNorm` equal to the directed projection
gap `‖P_{(range Utilde)ᗮ} P_{range U}‖`. -/
theorem sinThetaNorm_eq_directedProjectionGap {d r : ℕ} {U Utilde : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUt : Utilde.IsOrthonormalCols) :
    sinThetaNorm U Utilde =
      Submodule.directedProjectionGap (LinearMap.range U.toEuclideanLin)
        (LinearMap.range Utilde.toEuclideanLin) := by
  rw [sinThetaNorm_def]
  exact Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _
    ((finrank_range_of_isOrthonormalCols hU).trans (finrank_range_of_isOrthonormalCols hUt).symm)

/-- Agreement of `sinThetaNorm U Utilde` with the largest principal sine
`Submodule.principalSines (range U) (range Utilde) 0`. -/
theorem sinThetaNorm_eq_principalSines_zero {d r : ℕ} {U Utilde : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUt : Utilde.IsOrthonormalCols) :
    sinThetaNorm U Utilde =
      (LinearMap.range U.toEuclideanLin).principalSines
        (LinearMap.range Utilde.toEuclideanLin) 0 := by
  rw [sinThetaNorm_eq_directedProjectionGap hU hUt, Submodule.principalSines_zero]

/-- Characterization `sinThetaNorm U Utilde = Matrix.spectralNorm (U * Uᵀ - Utilde * Utildeᵀ)`. -/
theorem sinThetaNorm_eq_spectralNorm_proj_sub {d r : ℕ} {U Utilde : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUt : Utilde.IsOrthonormalCols) :
    sinThetaNorm U Utilde = Matrix.spectralNorm (U * Uᵀ - Utilde * Utildeᵀ) := by
  rw [sinThetaNorm_def, Matrix.spectralNorm_def, map_sub, map_sub,
    hU.toEuclideanLin_mul_transpose_eq_starProjection,
    hUt.toEuclideanLin_mul_transpose_eq_starProjection, Submodule.projectionGap_def]

/-- Characterization `sinThetaNorm U Utilde = ‖U * Uᵀ - Utilde * Utildeᵀ‖` in `L2Operator`. -/
theorem sinThetaNorm_eq_l2_opNorm_proj_sub {d r : ℕ} {U Utilde : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUt : Utilde.IsOrthonormalCols) :
    sinThetaNorm U Utilde = ‖U * Uᵀ - Utilde * Utildeᵀ‖ := by
  rw [← Matrix.spectralNorm_eq_l2OpNorm]; exact sinThetaNorm_eq_spectralNorm_proj_sub hU hUt

/-- Characterization `sinThetaNorm U Utilde = Matrix.spectralNorm (Utilde_perpᵀ * U)` via any
orthonormal complement `Utilde_perp` of `Utilde`. -/
theorem sinThetaNorm_eq_spectralNorm_compl_transpose_mul {d r s : ℕ}
    {U Utilde : Matrix (Fin d) (Fin r) ℝ} {Utilde_perp : Matrix (Fin d) (Fin s) ℝ}
    (hU : U.IsOrthonormalCols) (hUt : Utilde.IsOrthonormalCols)
    (hUp : Utilde_perp.IsOrthonormalCols)
    (hsum : Utilde * Utildeᵀ + Utilde_perp * Utilde_perpᵀ = 1) :
    sinThetaNorm U Utilde = Matrix.spectralNorm (Utilde_perpᵀ * U) := by
  rw [sinThetaNorm_eq_spectralNorm_proj_sub hU hUt]
  exact Matrix.spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hU hUt hUp hsum

/-- Spectral gap `δ_r(A) := λ_r(A) - λ_{r+1}(A)` (in 1-based indexing) for `1 ≤ r < d`, and `0`
otherwise. -/
noncomputable def spectralGap {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (r : ℕ) : ℝ :=
  if h : 1 ≤ r ∧ r < d then
    hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩ -
      hA.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq h.2 (Fintype.card_fin d).symm⟩
  else 0

/-- Unfolding lemma for `spectralGap`. -/
theorem spectralGap_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (r : ℕ) :
    spectralGap hA r =
      if h : 1 ≤ r ∧ r < d then
        hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩ -
          hA.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq h.2 (Fintype.card_fin d).symm⟩
      else 0 := by rfl

/-- Simplification of `spectralGap` when `1 ≤ r` and `r < d`. -/
@[simp]
theorem spectralGap_eq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    {r : ℕ} (hr₁ : 1 ≤ r) (hr₂ : r < d) :
    spectralGap hA r =
      hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩ -
        hA.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩ := by
  rw [spectralGap_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hr₁, hr₂⟩)

/-- `spectralGap` is always nonnegative by monotonicity of `eigenvalues₀`. -/
theorem spectralGap_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (r : ℕ) :
    0 ≤ spectralGap hA r := by
  rw [spectralGap_def]; split_ifs with h
  · exact sub_nonneg.mpr (hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega)))
  · exact le_rfl

/-- Characterization of strictly positive spectral gap `0 < spectralGap hA r`. -/
theorem spectralGap_pos_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) (r : ℕ) :
    0 < spectralGap hA r ↔
      ∃ (hr₁ : 1 ≤ r) (hr₂ : r < d),
        hA.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩ <
          hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩ := by
  rw [spectralGap_def]; split_ifs with h
  · exact ⟨fun hp ↦ ⟨h.1, h.2, sub_pos.mp hp⟩, fun ⟨_, _, hlt⟩ ↦ sub_pos.mpr hlt⟩
  · exact ⟨fun h0 ↦ False.elim (lt_irrefl 0 h0), fun ⟨h1, h2, _⟩ ↦ False.elim (h ⟨h1, h2⟩)⟩

/-- Predicate stating that `U : Matrix (Fin d) (Fin r) ℝ` spans a top-`r` spectral subspace of
the real Hermitian matrix `A`: orthonormal columns, `A`-invariance, Rayleigh quotient at least
`λ_{r-1}(A)` on `range U`, and at most `λ_r(A)` on `(range U)ᗮ`. -/
def IsTopSpectralSubspace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    (r : ℕ) (U : Matrix (Fin d) (Fin r) ℝ) : Prop :=
  U.IsOrthonormalCols ∧
    (∀ x ∈ LinearMap.range U.toEuclideanLin,
      A.toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin) ∧
    (∀ (hr₁ : 1 ≤ r) (hr₂ : r ≤ d), ∀ x ∈ LinearMap.range U.toEuclideanLin,
      hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩ *
        ‖x‖ ^ 2 ≤ ⟪A.toEuclideanLin x, x⟫_ℝ) ∧
    (∀ (hr : r < d), ∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
      ⟪A.toEuclideanLin y, y⟫_ℝ ≤
        hA.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr (Fintype.card_fin d).symm⟩ * ‖y‖ ^ 2)

/-- Unfolding lemma for `IsTopSpectralSubspace`. -/
theorem isTopSpectralSubspace_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    (r : ℕ) (U : Matrix (Fin d) (Fin r) ℝ) :
    IsTopSpectralSubspace A hA r U ↔
      U.IsOrthonormalCols ∧
      (∀ x ∈ LinearMap.range U.toEuclideanLin,
        A.toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin) ∧
      (∀ (hr₁ : 1 ≤ r) (hr₂ : r ≤ d), ∀ x ∈ LinearMap.range U.toEuclideanLin,
        hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩ *
          ‖x‖ ^ 2 ≤ ⟪A.toEuclideanLin x, x⟫_ℝ) ∧
      (∀ (hr : r < d), ∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
        ⟪A.toEuclideanLin y, y⟫_ℝ ≤
          hA.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr (Fintype.card_fin d).symm⟩ * ‖y‖ ^ 2) := by
  rfl

/-- Every real Hermitian `d × d` matrix `A` admits a top-`r` spectral subspace basis `U` whenever
`r ≤ d`. -/
theorem exists_isTopSpectralSubspace {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsHermitian)
    {r : ℕ} (hr : r ≤ d) :
    ∃ U : Matrix (Fin d) (Fin r) ℝ, IsTopSpectralSubspace A hA r U := by
  let hT := isSymmetric_toEuclideanLin hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let idx : Fin r → Fin (Fintype.card (Fin d)) :=
    fun j ↦ ⟨j.1, Nat.lt_of_lt_of_eq (lt_of_lt_of_le j.2 hr) (Fintype.card_fin d).symm⟩
  let U : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i j ↦ (b (idx j)).ofLp i
  have hUcol (j : Fin r) : U.toEuclideanLin (EuclideanSpace.single j 1) = b (idx j) := by
    ext i; change (U *ᵥ Pi.single j 1) i = (b (idx j)).ofLp i; simp [U]
  have hUorth : U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext j k; rw [Matrix.one_apply]
    have hinner : (Uᵀ * U) j k = ⟪b (idx j), b (idx k)⟫_ℝ := by
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal]; simp [idx, Fin.ext_iff]
  let S : Set (Fin (Fintype.card (Fin d))) := {i | (i : ℕ) < r}
  have hrange : LinearMap.range U.toEuclideanLin = b.spanIndices S := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rw [euclidean_single_expansion y, map_sum]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [map_smul, hUcol j]; exact Submodule.smul_mem _ _ (b.mem_spanIndices_of_mem j.2)
    · rw [b.spanIndices_eq_span, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨EuclideanSpace.single ⟨i.1, hi⟩ 1, hUcol ⟨i.1, hi⟩⟩
  refine ⟨U, hUorth, fun x hx ↦ hrange ▸ hT.map_mem_spanIndices finrank_euclideanSpace S
    (hrange ▸ hx), fun hr₁ _ x hx ↦ ?_, fun hr' y hy ↦ ?_⟩
  · exact hT.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace (s := S)
      (c := hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩)
      (fun i (hi : (i : ℕ) < r) ↦ hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega)))
      (hrange ▸ hx)
  · rw [hrange, b.orthogonal_spanIndices] at hy
    exact hT.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace (s := Sᶜ)
      (c := hA.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr' (Fintype.card_fin d).symm⟩)
      (fun i hi ↦ hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hi))) hy

/-- Under a strictly positive spectral gap `0 < spectralGap hA r`, any matrix `U` with
orthonormal columns consisting of eigenvectors of `A` with eigenvalues `μ j ≥ λ_{r-1}(A)`
automatically satisfies `IsTopSpectralSubspace A hA r U`. -/
theorem isTopSpectralSubspace_of_eigenvectors_of_gap {d r : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hr₁ : 1 ≤ r) (hr₂ : r < d) (hgap : 0 < spectralGap hA r)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : U.IsOrthonormalCols) {μ : Fin r → ℝ}
    (hμ : ∀ j : Fin r,
      hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩ ≤ μ j)
    (heig : ∀ j : Fin r, A *ᵥ (fun i ↦ U i j) = μ j • (fun i ↦ U i j)) :
    IsTopSpectralSubspace A hA r U := by
  let hT := isSymmetric_toEuclideanLin hA
  let c := hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩
  have hgap_lt : hA.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩ < c := by
    rwa [spectralGap_eq hA hr₁ hr₂, sub_pos] at hgap
  let e : Fin r → EuclideanSpace ℝ (Fin r) := fun j ↦ EuclideanSpace.single j 1
  let u : Fin r → EuclideanSpace ℝ (Fin d) := fun j ↦ U.toEuclideanLin (e j)
  have hcol (j : Fin r) (i : Fin d) : (u j).ofLp i = U i j := by
    change (U *ᵥ Pi.single j 1) i = U i j; simp
  have hu_orth : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro j k
    have hjk : (Uᵀ * U) j k = if j = k then 1 else 0 := by
      rw [Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_apply]
    rw [← hjk, Matrix.mul_apply]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hcol j i, hcol k i, Matrix.transpose_apply, mul_comm]
  have hTu (j : Fin r) : A.toEuclideanLin (u j) = μ j • u j := by
    ext i; change (A *ᵥ (u j).ofLp) i = μ j * (u j).ofLp i
    rw [show (u j).ofLp = fun l ↦ U l j from funext (hcol j)]; exact congrFun (heig j) i
  have hu_rep (y : EuclideanSpace ℝ (Fin r)) : U.toEuclideanLin y = ∑ j, y.ofLp j • u j := by
    conv_lhs => rw [euclidean_single_expansion y]
    simp [map_sum, map_smul, u, e]
  have hinv : ∀ x ∈ LinearMap.range U.toEuclideanLin,
      A.toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin := by
    rintro _ ⟨y, rfl⟩; rw [hu_rep y, map_sum]; simp_rw [map_smul, hTu, smul_smul]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ⟨e j, rfl⟩
  have hlow : ∀ (hr₁' : 1 ≤ r) (hr₂' : r ≤ d), ∀ x ∈ LinearMap.range U.toEuclideanLin,
      hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩ *
        ‖x‖ ^ 2 ≤ ⟪A.toEuclideanLin x, x⟫_ℝ := by
    rintro _ _ _ ⟨y, rfl⟩
    rw [hu_rep y, map_sum]; simp_rw [map_smul, hTu, smul_smul]; rw [hu_orth.inner_sum]
    have hnorm_sq : ‖∑ j, y.ofLp j • u j‖ ^ 2 = ∑ j, (y.ofLp j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hu_orth.inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]
    rw [hnorm_sq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      simp only [starRingEnd_apply, star_trivial]; nlinarith [hμ j, sq_nonneg (y.ofLp j)]
  have hup : ∀ (hr' : r < d), ∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
      ⟪A.toEuclideanLin y, y⟫_ℝ ≤
        hA.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr' (Fintype.card_fin d).symm⟩ * ‖y‖ ^ 2 := by
    intro _ y hy
    let P := Module.End.pointSpectralSubspace (A.toEuclideanLin : Module.End ℝ _) (Set.Ici c)
    have hle_P : LinearMap.range U.toEuclideanLin ≤ P := by
      rintro _ ⟨z, rfl⟩; rw [hu_rep z]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Module.End.eigenspace_le_pointSpectralSubspace (hμ j)
          (Module.End.mem_eigenspace_iff.mpr (hTu j)))
    have hset : {i : Fin (Fintype.card (Fin d)) |
          hT.eigenvalues finrank_euclideanSpace i ∈ Set.Ici c} =
        {i : Fin (Fintype.card (Fin d)) | (i : ℕ) < r} := by
      ext i; change c ≤ hA.eigenvalues₀ i ↔ (i : ℕ) < r
      refine ⟨fun hci ↦ by_contra fun hge ↦ ?_, fun hi ↦
        hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))⟩
      linarith [hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_of_not_lt hge) :
        ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩ ≤ i)]
    have hfin_P : Module.finrank ℝ P = r := by
      rw [hT.finrank_pointSpectralSubspace finrank_euclideanSpace (Set.Ici c), hset]
      let f : Fin r → Fin (Fintype.card (Fin d)) := fun j ↦
        ⟨j.1, Nat.lt_of_lt_of_eq (lt_trans j.2 hr₂) (Fintype.card_fin d).symm⟩
      have hcard : {i : Fin (Fintype.card (Fin d)) | (i : ℕ) < r} =
          ((Finset.univ.image f : Finset _) : Set (Fin (Fintype.card (Fin d)))) := by
        ext i; change (i : ℕ) < r ↔ i ∈ ((Finset.univ.image f : Finset _) : Set _)
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
      rw [hcard, Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun a b h ↦ by
        ext; exact Fin.mk.inj h), Finset.card_univ, Fintype.card_fin]
    have heq_P : LinearMap.range U.toEuclideanLin = P :=
      Submodule.eq_of_le_of_finrank_eq hle_P
        ((finrank_range_of_isOrthonormalCols hU).trans hfin_P.symm)
    rw [heq_P, hT.orthogonal_pointSpectralSubspace,
      hT.pointSpectralSubspace_eq_eigenvectorSpan finrank_euclideanSpace,
      hT.eigenvectorSpan_eq_spanIndices finrank_euclideanSpace] at hy
    have hset_c : {i : Fin (Fintype.card (Fin d)) |
          hT.eigenvalues finrank_euclideanSpace i ∈ (Set.Ici c)ᶜ} =
        {i : Fin (Fintype.card (Fin d)) | r ≤ (i : ℕ)} := by
      ext i; change ¬ c ≤ hA.eigenvalues₀ i ↔ r ≤ (i : ℕ)
      refine ⟨fun hnc ↦ by_contra fun hlt ↦ hnc
        (hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))),
        fun hir hci ↦ by linarith [hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hir :
          ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩ ≤ i)]⟩
    rw [hset_c] at hy
    exact hT.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace
      (s := {i | r ≤ (i : ℕ)})
      (c := hA.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩)
      (fun i hi ↦ hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hi)) hy
  exact ⟨hU, hinv, hlow, hup⟩

/-- Specialization of `isTopSpectralSubspace_of_eigenvectors_of_gap` for columns having exact
top-`r` sorted eigenvalues `hA.eigenvalues₀ ⟨j.1, _⟩`. -/
theorem isTopSpectralSubspace_of_top_eigenvectors {d r : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hr₁ : 1 ≤ r) (hr₂ : r < d) (hgap : 0 < spectralGap hA r)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (heig : ∀ j : Fin r,
      A *ᵥ (fun i ↦ U i j) =
        hA.eigenvalues₀ ⟨j.1, Nat.lt_of_lt_of_eq (lt_trans j.2 hr₂) (Fintype.card_fin d).symm⟩ •
          (fun i ↦ U i j)) :
    IsTopSpectralSubspace A hA r U :=
  isTopSpectralSubspace_of_eigenvectors_of_gap hA hr₁ hr₂ hgap hU
    (fun j ↦ hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))) heig

/-! ### Section 5.3: Davis–Kahan `sin Θ` Theorems (Two-Sided and Repaired One-Sided) -/

/-- **Sharp cross-gap Davis–Kahan `sin Θ` theorem (factor `1`)**: if `U` and `Utilde` span top-`r`
spectral subspaces of `A` and `Atilde` with `1 ≤ r < d`, and `λ_{r+1}(Atilde) + g ≤ λ_r(A)` for
`g > 0`, then `sinThetaNorm U Utilde ≤ ‖Atilde - A‖ / g`. -/
theorem davis_kahan_cross_gap {d r : ℕ} {A Atilde : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hAtilde : Atilde.IsHermitian) (hr₁ : 1 ≤ r) (hr₂ : r < d)
    {U Utilde : Matrix (Fin d) (Fin r) ℝ}
    (hU : IsTopSpectralSubspace A hA r U) (hUt : IsTopSpectralSubspace Atilde hAtilde r Utilde)
    {g : ℝ} (hg : 0 < g)
    (hsep :
      hAtilde.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩ + g ≤
        hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩) :
    sinThetaNorm U Utilde ≤ ‖Atilde - A‖ / g := by
  rw [sinThetaNorm_eq_directedProjectionGap hU.1 hUt.1, ← norm_sub_toEuclideanCLM A Atilde]
  refine Submodule.directedProjectionGap_le_norm_sub_div
    (A := LinearMap.toContinuousLinearMap A.toEuclideanLin)
    (B := LinearMap.toContinuousLinearMap Atilde.toEuclideanLin)
    (LinearMap.range U.toEuclideanLin) (LinearMap.range Utilde.toEuclideanLin)
    (isSymmetric_toEuclideanLin hAtilde) hU.2.1 hUt.2.1
    (c := hAtilde.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩)
    (g := g) hg (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · exact (mul_le_mul_of_nonneg_right hsep (sq_nonneg _)).trans
      (by simpa [RCLike.re_to_real] using hU.2.2.1 hr₁ hr₂.le x hx)
  · simpa [RCLike.re_to_real] using hUt.2.2.2 hr₂ y hy

/-- **Two-sided gap Davis–Kahan `sin Θ` theorem (factor `1`)**: under symmetric separation
`λ_{r+1}(Atilde) + g ≤ λ_r(A)` and `λ_{r+1}(A) + g ≤ λ_r(Atilde)` with `g > 0`,
`sinThetaNorm U Utilde ≤ ‖Atilde - A‖ / g`. -/
theorem davis_kahan_two_sided_gap {d r : ℕ} {A Atilde : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hAtilde : Atilde.IsHermitian) (hr₁ : 1 ≤ r) (hr₂ : r < d)
    {U Utilde : Matrix (Fin d) (Fin r) ℝ}
    (hU : IsTopSpectralSubspace A hA r U) (hUt : IsTopSpectralSubspace Atilde hAtilde r Utilde)
    {g : ℝ} (hg : 0 < g)
    (hsep₁ :
      hAtilde.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩ + g ≤
        hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩)
    (hsep₂ :
      hA.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩ + g ≤
        hAtilde.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩) :
    sinThetaNorm U Utilde ≤ ‖Atilde - A‖ / g := by
  rw [sinThetaNorm_def, ← norm_sub_toEuclideanCLM A Atilde]
  refine Submodule.projectionGap_le_norm_sub_div
    (A := LinearMap.toContinuousLinearMap A.toEuclideanLin)
    (B := LinearMap.toContinuousLinearMap Atilde.toEuclideanLin)
    (LinearMap.range U.toEuclideanLin) (LinearMap.range Utilde.toEuclideanLin)
    (isSymmetric_toEuclideanLin hA) (isSymmetric_toEuclideanLin hAtilde) hU.2.1 hUt.2.1
    (c := hAtilde.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩)
    (c' := hA.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩)
    (g := g) hg (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · exact (mul_le_mul_of_nonneg_right hsep₁ (sq_nonneg _)).trans
      (by simpa [RCLike.re_to_real] using hU.2.2.1 hr₁ hr₂.le x hx)
  · simpa [RCLike.re_to_real] using hUt.2.2.2 hr₂ y hy
  · exact (mul_le_mul_of_nonneg_right hsep₂ (sq_nonneg _)).trans
      (by simpa [RCLike.re_to_real] using hUt.2.2.1 hr₁ hr₂.le x hx)
  · simpa [RCLike.re_to_real] using hU.2.2.2 hr₂ y hy

/-- **Shifted-gap Davis–Kahan bound (factor `1`)**: whenever `‖Atilde - A‖ < δ` where
`δ = spectralGap hA r`, Weyl's inequality gives
`sinThetaNorm U Utilde ≤ ‖Atilde - A‖ / (δ - ‖Atilde - A‖)`. -/
theorem davis_kahan_perturbed_gap {d r : ℕ} {A Atilde : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hAtilde : Atilde.IsHermitian) (hr₁ : 1 ≤ r) (hr₂ : r < d)
    {U Utilde : Matrix (Fin d) (Fin r) ℝ}
    (hU : IsTopSpectralSubspace A hA r U) (hUt : IsTopSpectralSubspace Atilde hAtilde r Utilde)
    (hsmall : ‖Atilde - A‖ < spectralGap hA r) :
    sinThetaNorm U Utilde ≤ ‖Atilde - A‖ / (spectralGap hA r - ‖Atilde - A‖) := by
  have hg : 0 < spectralGap hA r - ‖Atilde - A‖ := sub_pos.mpr hsmall
  have hsub := (abs_le.mp (hAtilde.abs_eigenvalues₀_sub_le_norm hA
    ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩)).2
  have hsep :
      hAtilde.eigenvalues₀ ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩ +
          (spectralGap hA r - ‖Atilde - A‖) ≤
        hA.eigenvalues₀ ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩ := by
    rw [spectralGap_eq hA hr₁ hr₂]; linarith
  exact davis_kahan_cross_gap hA hAtilde hr₁ hr₂ hU hUt hg hsep

/-- **Repaired Davis–Kahan `sin Θ` theorem (factor `2`)** under a one-sided population spectral
gap `δ = spectralGap hA r > 0`: for any real Hermitian `Atilde`,
`sinThetaNorm U Utilde ≤ 2 * ‖Atilde - A‖ / δ`. -/
theorem davis_kahan_general_repaired {d r : ℕ} {A Atilde : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hAtilde : Atilde.IsHermitian) (hr₁ : 1 ≤ r) (hr₂ : r < d)
    (hgap : 0 < spectralGap hA r) {U Utilde : Matrix (Fin d) (Fin r) ℝ}
    (hU : IsTopSpectralSubspace A hA r U) (hUt : IsTopSpectralSubspace Atilde hAtilde r Utilde) :
    sinThetaNorm U Utilde ≤ 2 * ‖Atilde - A‖ / spectralGap hA r := by
  set δ := spectralGap hA r
  by_cases hlarge : δ ≤ 2 * ‖Atilde - A‖
  · exact (sinThetaNorm_le_one U Utilde).trans ((one_le_div hgap).mpr hlarge)
  · push Not at hlarge
    have hpert := davis_kahan_perturbed_gap hA hAtilde hr₁ hr₂ hU hUt
      (by linarith [norm_nonneg (Atilde - A)])
    calc sinThetaNorm U Utilde ≤ ‖Atilde - A‖ / (δ - ‖Atilde - A‖) := hpert
      _ ≤ ‖Atilde - A‖ / (δ / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hgap) (by linarith)
      _ = 2 * ‖Atilde - A‖ / δ := by ring

/-- Population density operator `ρ_★(p) := simplexDensityOp p = (1/k) Ψ Ψᵀ` for population
class-conditional profiles `p : Fin k → Convexity.StdSimplex ℝ (Fin d)`. -/
noncomputable def populationDensityOp {d k : ℕ}
    (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  simplexDensityOp p

/-- Unfolding lemma for `populationDensityOp`. -/
theorem populationDensityOp_def {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    populationDensityOp p = simplexDensityOp p := by rfl

/-- `populationDensityOp p` is positive semidefinite. -/
theorem populationDensityOp_posSemidef {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    (populationDensityOp p).PosSemidef := by
  rw [populationDensityOp_def, simplexDensityOp_eq_densityMatrix]; exact densityMatrix_posSemidef _

/-- `populationDensityOp p` is Hermitian (symmetric). -/
theorem populationDensityOp_isHermitian {d k : ℕ} (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    (populationDensityOp p).IsHermitian :=
  (populationDensityOp_posSemidef p).isHermitian

/-- For `0 < k`, `populationDensityOp p` is a density matrix. -/
theorem populationDensityOp_isDensityMatrix {d k : ℕ} (hk : 0 < k)
    (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) :
    (populationDensityOp p).IsDensityMatrix :=
  simplexDensityOp_isDensityMatrix hk p

/-- Population spectral-gap assumption (`ass:population_and_gap`): positive number of classes
`0 < k`, embedding dimension `1 ≤ r`, `r < d`, `r ≤ k`, and strictly positive spectral gap
`0 < spectralGap (populationDensityOp_isHermitian p) r`. -/
def PopulationGapAssumption {d k : ℕ}
    (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) (r : ℕ) : Prop :=
  0 < k ∧ 1 ≤ r ∧ r < d ∧ r ≤ k ∧ 0 < spectralGap (populationDensityOp_isHermitian p) r

/-- Unfolding lemma for `PopulationGapAssumption`. -/
theorem populationGapAssumption_def {d k : ℕ}
    (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) (r : ℕ) :
    PopulationGapAssumption p r ↔
      0 < k ∧ 1 ≤ r ∧ r < d ∧ r ≤ k ∧ 0 < spectralGap (populationDensityOp_isHermitian p) r := by
  rfl

/-- Characterization lemma for `PopulationGapAssumption`. -/
@[simp, grind =]
theorem populationGapAssumption_iff {d k : ℕ}
    (p : Fin k → Convexity.StdSimplex ℝ (Fin d)) (r : ℕ) :
    PopulationGapAssumption p r ↔
      0 < k ∧ 1 ≤ r ∧ r < d ∧ r ≤ k ∧ 0 < spectralGap (populationDensityOp_isHermitian p) r := by
  rfl

/-- Two-sided / cross-gap spectral subspace stability (`thm:davis_kahan_stability`, factor `1`). -/
theorem davis_kahan_stability_two_sided_gap {d k r : ℕ}
    {p : Fin k → Convexity.StdSimplex ℝ (Fin d)} (hgap : PopulationGapAssumption p r)
    {ρhat : Matrix (Fin d) (Fin d) ℝ} (hρhat : ρhat.IsHermitian)
    {Ustar Uhat : Matrix (Fin d) (Fin r) ℝ}
    (hUstar : IsTopSpectralSubspace (populationDensityOp p) (populationDensityOp_isHermitian p) r
      Ustar)
    (hUhat : IsTopSpectralSubspace ρhat hρhat r Uhat) {g : ℝ} (hg : 0 < g)
    (hsep₁ :
      hρhat.eigenvalues₀
          ⟨r, Nat.lt_of_lt_of_eq ((populationGapAssumption_iff p r).mp hgap).2.2.1
            (Fintype.card_fin d).symm⟩ + g ≤
        (populationDensityOp_isHermitian p).eigenvalues₀
          ⟨r - 1, Nat.lt_of_lt_of_eq (by
            have h := (populationGapAssumption_iff p r).mp hgap; omega)
            (Fintype.card_fin d).symm⟩)
    (hsep₂ :
      (populationDensityOp_isHermitian p).eigenvalues₀
          ⟨r, Nat.lt_of_lt_of_eq ((populationGapAssumption_iff p r).mp hgap).2.2.1
            (Fintype.card_fin d).symm⟩ + g ≤
        hρhat.eigenvalues₀
          ⟨r - 1, Nat.lt_of_lt_of_eq (by
            have h := (populationGapAssumption_iff p r).mp hgap; omega)
            (Fintype.card_fin d).symm⟩) :
    sinThetaNorm Ustar Uhat ≤ ‖ρhat - populationDensityOp p‖ / g :=
  let h := (populationGapAssumption_iff p r).mp hgap
  davis_kahan_two_sided_gap (populationDensityOp_isHermitian p) hρhat h.2.1 h.2.2.1
    hUstar hUhat hg hsep₁ hsep₂

/-- **Repaired spectral subspace stability (`thm:davis_kahan_stability`, factor `2`)**: under
`PopulationGapAssumption p r`, `sinThetaNorm Ustar Uhat ≤ 2 * ‖ρhat - ρ_★(p)‖ / δ_r`. -/
theorem davis_kahan_stability_repaired {d k r : ℕ}
    {p : Fin k → Convexity.StdSimplex ℝ (Fin d)} (hgap : PopulationGapAssumption p r)
    {ρhat : Matrix (Fin d) (Fin d) ℝ} (hρhat : ρhat.IsHermitian)
    {Ustar Uhat : Matrix (Fin d) (Fin r) ℝ}
    (hUstar : IsTopSpectralSubspace (populationDensityOp p) (populationDensityOp_isHermitian p) r
      Ustar)
    (hUhat : IsTopSpectralSubspace ρhat hρhat r Uhat) :
    sinThetaNorm Ustar Uhat ≤
      2 * ‖ρhat - populationDensityOp p‖ / spectralGap (populationDensityOp_isHermitian p) r :=
  let h := (populationGapAssumption_iff p r).mp hgap
  davis_kahan_general_repaired (populationDensityOp_isHermitian p) hρhat h.2.1 h.2.2.1
    h.2.2.2.2 hUstar hUhat

/-! ### Section 5.3: Orthogonal Alignment and Latent Coordinate Stability -/

/-- **Explicit orthogonal Procrustes alignment with constant `√2`**: for any two matrices
`U, Uhat : Matrix (Fin d) (Fin r) ℝ` with orthonormal columns, there exists an orthogonal matrix
`R ∈ O(r)` (`Rᵀ * R = 1`) such that `Matrix.spectralNorm (Uhat - U * R) ≤ √2 * sinThetaNorm U Uhat`.
-/
theorem exists_orthogonal_sub_le_sqrt_two_mul_sinTheta {d r : ℕ}
    {U Uhat : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUt : Uhat.IsOrthonormalCols) :
    ∃ R : Matrix (Fin r) (Fin r) ℝ,
      Rᵀ * R = 1 ∧ Matrix.spectralNorm (Uhat - U * R) ≤ Real.sqrt 2 * sinThetaNorm U Uhat := by
  let M : Matrix (Fin r) (Fin r) ℝ := Uᵀ * Uhat
  obtain ⟨W, Z, σ, hW, hZ, hσ, hM⟩ := Matrix.exists_real_svd M
  let R : Matrix (Fin r) (Fin r) ℝ := W * Zᵀ
  have hW_orth : W.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hW
  have hZ_orth : Z.IsOrthonormalCols := Matrix.isOrthonormalCols_iff.mpr hZ
  have hR_orth : Rᵀ * R = 1 := by
    calc Rᵀ * R = Z * (Wᵀ * W) * Zᵀ := by
          simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hW, Matrix.mul_one, mul_eq_one_comm.mp hZ]
  have hM_spec : Matrix.spectralNorm M ≤ 1 := by
    rw [Matrix.spectralNorm_eq_l2OpNorm]
    have hU1 : ‖U‖ ≤ 1 := by
      simpa [← Matrix.spectralNorm_eq_l2OpNorm] using hU.spectralNorm_le_one
    have hUt1 : ‖Uhat‖ ≤ 1 := by
      simpa [← Matrix.spectralNorm_eq_l2OpNorm] using hUt.spectralNorm_le_one
    have hUtp : ‖Uᵀ‖ = ‖U‖ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial U, Matrix.l2_opNorm_conjTranspose]
    exact (Matrix.l2_opNorm_mul Uᵀ Uhat).trans (by nlinarith [norm_nonneg Uhat])
  have hdiag_spec : Matrix.spectralNorm (Matrix.diagonal σ) ≤ 1 := by
    simpa [hM, hZ_orth.spectralNorm_mul_transpose_right, hW_orth.spectralNorm_mul_left]
      using hM_spec
  have hσ_le (i : Fin r) : σ i ≤ 1 := by
    have hi : |σ i| ≤ ‖Matrix.diagonal σ‖ := by
      simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm (Matrix.diagonal σ) i i
    rw [← Matrix.spectralNorm_eq_l2OpNorm] at hi
    exact (le_abs_self (σ i)).trans (hi.trans hdiag_spec)
  let L := LinearMap.range U.toEuclideanLin
  let Lhat := LinearMap.range Uhat.toEuclideanLin
  have hdir_bound (x : EuclideanSpace ℝ (Fin r)) :
      ‖Lᗮ.starProjection (Uhat.toEuclideanLin x)‖ ≤ sinThetaNorm U Uhat * ‖x‖ := by
    have hgap_le := (Submodule.directedProjectionGap_le_iff Lhat L
      (Submodule.directedProjectionGap_nonneg Lhat L)).mp le_rfl (Uhat.toEuclideanLin x) ⟨x, rfl⟩
    rw [sinThetaNorm_comm, sinThetaNorm_eq_directedProjectionGap hUt hU]
    simpa [hUt.norm_toEuclideanLin x] using hgap_le
  have hσ_sin (i : Fin r) : 1 - σ i ^ 2 ≤ sinThetaNorm U Uhat ^ 2 := by
    let e_i : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single i 1
    let z_i : EuclideanSpace ℝ (Fin r) := Z.toEuclideanLin e_i
    let x_i : EuclideanSpace ℝ (Fin d) := Uhat.toEuclideanLin z_i
    have hz_norm : ‖z_i‖ = 1 := by rw [hZ_orth.norm_toEuclideanLin]; simp [e_i]
    have hx_norm : ‖x_i‖ = 1 := by rw [hUt.norm_toEuclideanLin, hz_norm]
    have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection x_i L
    have hproj : L.starProjection x_i = U.toEuclideanLin (M.toEuclideanLin z_i) := by
      have hP := ContinuousLinearMap.ext_iff.mp
        hU.toEuclideanLin_mul_transpose_eq_starProjection x_i
      rw [← hP]; change (U * Uᵀ).toEuclideanLin (Uhat.toEuclideanLin z_i) = _
      rw [mul_toEuclideanLin, ← mul_toEuclideanLin Uᵀ Uhat]
    have hMz : M.toEuclideanLin z_i = σ i • W.toEuclideanLin e_i := by
      dsimp only [z_i]; rw [← mul_toEuclideanLin, show M * Z = W * Matrix.diagonal σ by
        rw [hM, Matrix.mul_assoc, Matrix.mul_assoc, hZ, Matrix.mul_one], mul_toEuclideanLin]
      have hdiag_e : (Matrix.diagonal σ).toEuclideanLin e_i = σ i • e_i := by
        ext j; simp only [mulVec_toEuclideanLin, Matrix.mulVec_diagonal, PiLp.smul_apply,
          smul_eq_mul, e_i, PiLp.ofLp_single, Pi.single_apply]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hdiag_e, map_smul]
    have hproj_norm : ‖L.starProjection x_i‖ = σ i := by
      rw [hproj, hMz, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hσ i),
        hU.norm_toEuclideanLin, hW_orth.norm_toEuclideanLin]; simp [e_i]
    have horth_sq : ‖Lᗮ.starProjection x_i‖ ^ 2 ≤ sinThetaNorm U Uhat ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by simpa [x_i, hz_norm] using hdir_bound z_i) 2
    rw [hx_norm, one_pow, hproj_norm] at hpyth; linarith
  have hM_R_norm : ‖M - R‖ ≤ sinThetaNorm U Uhat := by
    have hdiag_sub : Matrix.diagonal σ - (1 : Matrix (Fin r) (Fin r) ℝ) =
        Matrix.diagonal (fun i ↦ σ i - 1) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hfact : M - R = W * Matrix.diagonal (fun i ↦ σ i - 1) * Zᵀ := by
      calc M - R = W * Matrix.diagonal σ * Zᵀ - W * Zᵀ := by rw [hM]
        _ = W * (Matrix.diagonal σ - 1) * Zᵀ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
        _ = W * Matrix.diagonal (fun i ↦ σ i - 1) * Zᵀ := by rw [hdiag_sub]
    rw [← Matrix.spectralNorm_eq_l2OpNorm, hfact, hZ_orth.spectralNorm_mul_transpose_right,
      hW_orth.spectralNorm_mul_left, Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_diagonal,
      pi_norm_le_iff_of_nonneg (sinThetaNorm_nonneg U Uhat)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hσ_le i)), neg_sub]
    have h1 : 1 - σ i ≤ 1 - σ i ^ 2 := by nlinarith [hσ i, hσ_le i]
    have h2 : sinThetaNorm U Uhat ^ 2 ≤ sinThetaNorm U Uhat := by
      nlinarith [sinThetaNorm_nonneg U Uhat, sinThetaNorm_le_one U Uhat]
    exact (h1.trans (hσ_sin i)).trans h2
  refine ⟨R, hR_orth, ?_⟩
  rw [Matrix.spectralNorm_le_iff (mul_nonneg (Real.sqrt_nonneg 2) (sinThetaNorm_nonneg U Uhat))]
  intro v
  let a : EuclideanSpace ℝ (Fin d) := Lᗮ.starProjection (Uhat.toEuclideanLin v)
  let b : EuclideanSpace ℝ (Fin d) := U.toEuclideanLin ((M - R).toEuclideanLin v)
  have hsplit : (Uhat - U * R).toEuclideanLin v = a + b := by
    have ha : (1 - U * Uᵀ).toEuclideanLin (Uhat.toEuclideanLin v) = a :=
      ContinuousLinearMap.ext_iff.mp
        hU.toEuclideanLin_one_sub_mul_transpose_eq_starProjection (Uhat.toEuclideanLin v)
    have hmat : (1 - U * Uᵀ) * Uhat + U * (M - R) = Uhat - U * R := by
      dsimp only [M]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [← hmat, map_add, LinearMap.add_apply, mul_toEuclideanLin, mul_toEuclideanLin, ha]
  have horth : ⟪a, b⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (K := L) ⟨(M - R).toEuclideanLin v, rfl⟩
      (Lᗮ.starProjection_apply_mem _)
  have ha2 : ‖a‖ ^ 2 ≤ (sinThetaNorm U Uhat * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hdir_bound v) 2
  have hb2 : ‖b‖ ^ 2 ≤ (sinThetaNorm U Uhat * ‖v‖) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [show b = U.toEuclideanLin ((M - R).toEuclideanLin v) from rfl, hU.norm_toEuclideanLin]
    exact (Matrix.l2_opNorm_mulVec (M - R) v).trans
      (mul_le_mul_of_nonneg_right hM_R_norm (norm_nonneg v))
  have hsq : ‖(Uhat - U * R).toEuclideanLin v‖ ^ 2 ≤
      (Real.sqrt 2 * sinThetaNorm U Uhat * ‖v‖) ^ 2 := by
    rw [hsplit, sq ‖a + b‖, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a b horth,
      ← sq, ← sq]
    calc ‖a‖ ^ 2 + ‖b‖ ^ 2
        ≤ (sinThetaNorm U Uhat * ‖v‖) ^ 2 + (sinThetaNorm U Uhat * ‖v‖) ^ 2 := add_le_add ha2 hb2
      _ = (Real.sqrt 2 * sinThetaNorm U Uhat * ‖v‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (sinThetaNorm_nonneg U Uhat))
      (norm_nonneg v)) two_ne_zero).mp hsq

/-- `L2Operator` norm version of `exists_orthogonal_sub_le_sqrt_two_mul_sinTheta`. -/
theorem exists_orthogonal_l2_opNorm_sub_le_sqrt_two_mul_sinTheta {d r : ℕ}
    {U Uhat : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUt : Uhat.IsOrthonormalCols) :
    ∃ R : Matrix (Fin r) (Fin r) ℝ,
      Rᵀ * R = 1 ∧ ‖Uhat - U * R‖ ≤ Real.sqrt 2 * sinThetaNorm U Uhat := by
  simpa only [← Matrix.spectralNorm_eq_l2OpNorm] using
    exists_orthogonal_sub_le_sqrt_two_mul_sinTheta hU hUt

/-- Normalized survey vector `x̃ := x / √q` in `ℝ^d` parameterized by block count `q`. -/
noncomputable def scaledSurveyVec {d : ℕ} (q : ℕ) (x : Fin d → ℝ) : Fin d → ℝ :=
  (Real.sqrt (q : ℝ))⁻¹ • x

/-- Unfolding lemma for `scaledSurveyVec`. -/
theorem scaledSurveyVec_def {d : ℕ} (q : ℕ) (x : Fin d → ℝ) :
    scaledSurveyVec q x = (Real.sqrt (q : ℝ))⁻¹ • x := by rfl

/-- Entrywise evaluation of `scaledSurveyVec`. -/
@[simp, grind =]
theorem scaledSurveyVec_apply {d : ℕ} (q : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    scaledSurveyVec q x i = (Real.sqrt (q : ℝ))⁻¹ * x i := by rfl

/-- Any admissible survey vector `x ∈ surveyConcatSpace m` with `0 < q` normalizes to unit
Euclidean norm `‖WithLp.toLp 2 (scaledSurveyVec q x)‖ = 1`. -/
theorem norm_scaledSurveyVec {q : ℕ} (hq : 0 < q) {m : Fin q → ℕ}
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) :
    ‖WithLp.toLp 2 (scaledSurveyVec q x)‖ = 1 := by
  rw [scaledSurveyVec_def, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), norm_surveyConcatSpace hx]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hq))

/-- Spectral embedding coordinates `π_r(v) := Uᵀ *ᵥ v ∈ ℝ^r` associated with basis `U`. -/
def latentCoords {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (v : Fin d → ℝ) : Fin r → ℝ :=
  Uᵀ *ᵥ v

/-- Unfolding lemma for `latentCoords`. -/
theorem latentCoords_def {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (v : Fin d → ℝ) :
    latentCoords U v = Uᵀ *ᵥ v := by rfl

/-- Entrywise evaluation of `latentCoords`. -/
@[simp, grind =]
theorem latentCoords_apply {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (v : Fin d → ℝ) (j : Fin r) :
    latentCoords U v j = ∑ i : Fin d, U i j * v i := by rfl

/-- Uniform latent-coordinate stability over all vectors `v` with `‖v‖₂ ≤ 1`: there exists a
single orthogonal alignment `R ∈ O(r)` uniformly bounding `‖Uhatᵀ v - Rᵀ Uᵀ v‖₂ ≤ √2 ‖sin Θ‖₂`.
-/
theorem latent_coordinate_stability_uniform {d r : ℕ}
    {U Uhat : Matrix (Fin d) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (hUt : Uhat.IsOrthonormalCols) :
    ∃ R : Matrix (Fin r) (Fin r) ℝ, Rᵀ * R = 1 ∧
      ∀ v : Fin d → ℝ, ‖WithLp.toLp 2 v‖ ≤ 1 →
        ‖WithLp.toLp 2 (latentCoords Uhat v - Rᵀ *ᵥ latentCoords U v)‖ ≤
          Real.sqrt 2 * sinThetaNorm U Uhat := by
  obtain ⟨R, hR, hnorm⟩ := exists_orthogonal_sub_le_sqrt_two_mul_sinTheta hU hUt
  refine ⟨R, hR, fun v hv ↦ ?_⟩
  have hvec : latentCoords Uhat v - Rᵀ *ᵥ latentCoords U v = (Uhat - U * R)ᵀ *ᵥ v := by
    rw [latentCoords_def, latentCoords_def, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      Matrix.transpose_sub, Matrix.sub_mulVec]
  rw [hvec]
  have hT_eq : ‖(Uhat - U * R)ᵀ‖ = Matrix.spectralNorm (Uhat - U * R) := by
    rw [show (Uhat - U * R)ᵀ = (Uhat - U * R)ᴴ from
      (Matrix.conjTranspose_eq_transpose_of_trivial _).symm,
      Matrix.l2_opNorm_conjTranspose, Matrix.spectralNorm_eq_l2OpNorm]
  calc ‖WithLp.toLp 2 ((Uhat - U * R)ᵀ *ᵥ v)‖
      ≤ ‖(Uhat - U * R)ᵀ‖ * ‖WithLp.toLp 2 v‖ := Matrix.l2_opNorm_mulVec (Uhat - U * R)ᵀ _
    _ ≤ Matrix.spectralNorm (Uhat - U * R) * 1 := by
        rw [hT_eq]; exact mul_le_mul_of_nonneg_left hv (Matrix.spectralNorm_nonneg _)
    _ = Matrix.spectralNorm (Uhat - U * R) := mul_one _
    _ ≤ Real.sqrt 2 * sinThetaNorm U Uhat := hnorm

/-- **Stability of latent coordinates (`cor:latent_coordinate_stability`)**: there exists `R ∈ O(r)`
such that for every normalized survey vector `x̃ = x / √q` (`x ∈ surveyConcatSpace m`, `0 < q`),
`‖π_hat(x̃) - Rᵀ π_★(x̃)‖₂ ≤ √2 ‖sin Θ(U_★, U_hat)‖₂`. -/
theorem latent_coordinate_stability {q r : ℕ} (hq : 0 < q) {m : Fin q → ℕ}
    {Ustar Uhat : Matrix (Fin (surveyDim m)) (Fin r) ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hUhat : Uhat.IsOrthonormalCols) :
    ∃ R : Matrix (Fin r) (Fin r) ℝ, Rᵀ * R = 1 ∧
      ∀ x ∈ surveyConcatSpace m,
        ‖WithLp.toLp 2 (latentCoords Uhat (scaledSurveyVec q x) -
            Rᵀ *ᵥ latentCoords Ustar (scaledSurveyVec q x))‖ ≤
          Real.sqrt 2 * sinThetaNorm Ustar Uhat := by
  obtain ⟨R, hR, hunif⟩ := latent_coordinate_stability_uniform hUstar hUhat
  exact ⟨R, hR, fun x hx ↦ hunif _ (norm_scaledSurveyVec hq hx).le⟩

/-- Infimum formulation of `cor:latent_coordinate_stability` matching
`inf_{R ∈ O(r)} ‖π_hat(x̃) - Rᵀ π_★(x̃)‖₂ ≤ √2 ‖sin Θ(U_★, U_hat)‖₂`. -/
theorem latent_coordinate_stability_inf {q r : ℕ} (hq : 0 < q) {m : Fin q → ℕ}
    {Ustar Uhat : Matrix (Fin (surveyDim m)) (Fin r) ℝ}
    (hUstar : Ustar.IsOrthonormalCols) (hUhat : Uhat.IsOrthonormalCols)
    {x : Fin (surveyDim m) → ℝ} (hx : x ∈ surveyConcatSpace m) :
    sInf ((fun R : Matrix (Fin r) (Fin r) ℝ ↦
        ‖WithLp.toLp 2 (latentCoords Uhat (scaledSurveyVec q x) -
            Rᵀ *ᵥ latentCoords Ustar (scaledSurveyVec q x))‖) ''
        {R : Matrix (Fin r) (Fin r) ℝ | Rᵀ * R = 1}) ≤
      Real.sqrt 2 * sinThetaNorm Ustar Uhat := by
  obtain ⟨R, hR, hbound⟩ := latent_coordinate_stability hq hUstar hUhat
  have hle :
      sInf ((fun R : Matrix (Fin r) (Fin r) ℝ ↦
          ‖WithLp.toLp 2 (latentCoords Uhat (scaledSurveyVec q x) -
              Rᵀ *ᵥ latentCoords Ustar (scaledSurveyVec q x))‖) ''
          {R : Matrix (Fin r) (Fin r) ℝ | Rᵀ * R = 1}) ≤
        ‖WithLp.toLp 2 (latentCoords Uhat (scaledSurveyVec q x) -
            Rᵀ *ᵥ latentCoords Ustar (scaledSurveyVec q x))‖ :=
    csInf_le ⟨0, fun _ h ↦ by rcases h with ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨R, hR, rfl⟩
  exact hle.trans (hbound x hx)

/-- Combined population-to-coordinate stability under `PopulationGapAssumption`: there exists
`R ∈ O(r)` uniformly bounding `‖π_hat(x̃) - Rᵀ π_★(x̃)‖₂ ≤ 2 √2 ‖ρhat - ρ_★(p)‖₂ / δ_r` over all
`x ∈ surveyConcatSpace m`. -/
theorem latent_coordinate_stability_of_gap {q k r : ℕ} (hq : 0 < q) {m : Fin q → ℕ}
    {p : Fin k → Convexity.StdSimplex ℝ (Fin (surveyDim m))}
    (hgap : PopulationGapAssumption p r)
    {ρhat : Matrix (Fin (surveyDim m)) (Fin (surveyDim m)) ℝ} (hρhat : ρhat.IsHermitian)
    {Ustar Uhat : Matrix (Fin (surveyDim m)) (Fin r) ℝ}
    (hUstar : IsTopSpectralSubspace (populationDensityOp p) (populationDensityOp_isHermitian p) r
      Ustar)
    (hUhat : IsTopSpectralSubspace ρhat hρhat r Uhat) :
    ∃ R : Matrix (Fin r) (Fin r) ℝ, Rᵀ * R = 1 ∧
      ∀ x ∈ surveyConcatSpace m,
        ‖WithLp.toLp 2 (latentCoords Uhat (scaledSurveyVec q x) -
            Rᵀ *ᵥ latentCoords Ustar (scaledSurveyVec q x))‖ ≤
          2 * Real.sqrt 2 * ‖ρhat - populationDensityOp p‖ /
            spectralGap (populationDensityOp_isHermitian p) r := by
  obtain ⟨R, hR, hcoord⟩ := latent_coordinate_stability hq hUstar.1 hUhat.1
  have hdk := davis_kahan_stability_repaired hgap hρhat hUstar hUhat
  refine ⟨R, hR, fun x hx ↦ (hcoord x hx).trans ?_⟩
  calc Real.sqrt 2 * sinThetaNorm Ustar Uhat
      ≤ Real.sqrt 2 * (2 * ‖ρhat - populationDensityOp p‖ /
          spectralGap (populationDensityOp_isHermitian p) r) :=
        mul_le_mul_of_nonneg_left hdk (Real.sqrt_nonneg 2)
    _ = 2 * Real.sqrt 2 * ‖ρhat - populationDensityOp p‖ /
          spectralGap (populationDensityOp_isHermitian p) r := by ring

/-! ### Section 5.6: Exact Relation Between `ρ_D` and `ρ_CN` -/

/-- Empirical class-mass weights `w_y := s_y / S` (`classMass F y / totalMass F`). -/
noncomputable def classWeights {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) : Fin k → ℝ :=
  fun y ↦ classMass F y / totalMass F

/-- Unfolding lemma for `classWeights`. -/
theorem classWeights_def {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) :
    classWeights F = fun y ↦ classMass F y / totalMass F := by rfl

/-- Evaluation lemma for `classWeights`. -/
@[simp, grind =]
theorem classWeights_apply {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) (y : Fin k) :
    classWeights F y = classMass F y / totalMass F := by rfl

/-- Nonnegativity of `classMass` for nonnegative frequency matrices. -/
theorem classMass_nonneg {d k : ℕ} {F : Matrix (Fin d) (Fin k) ℝ} (hF : ∀ i y, 0 ≤ F i y)
    (y : Fin k) : 0 ≤ classMass F y := Finset.sum_nonneg fun i _ ↦ hF i y

/-- Strict positivity of `totalMass F` when `0 < k` and every class has positive mass. -/
theorem totalMass_pos {d k : ℕ} (hk : 0 < k) {F : Matrix (Fin d) (Fin k) ℝ}
    (hy_pos : ∀ y : Fin k, 0 < classMass F y) : 0 < totalMass F := by
  rw [totalMass_def]
  exact Finset.sum_pos (fun y _ ↦ hy_pos y) ⟨⟨0, hk⟩, Finset.mem_univ _⟩

/-- Nonnegativity of `classWeights F y` when `0 ≤ F`. -/
theorem classWeights_nonneg {d k : ℕ} {F : Matrix (Fin d) (Fin k) ℝ} (hF : ∀ i y, 0 ≤ F i y)
    (y : Fin k) : 0 ≤ classWeights F y :=
  div_nonneg (classMass_nonneg hF y) (Finset.sum_nonneg fun z _ ↦ classMass_nonneg hF z)

/-- Normalization `∑ y, classWeights F y = 1` when `0 < totalMass F`. -/
theorem sum_classWeights {d k : ℕ} {F : Matrix (Fin d) (Fin k) ℝ} (hS : 0 < totalMass F) :
    ∑ y : Fin k, classWeights F y = 1 := by
  simp_rw [classWeights_apply, ← Finset.sum_div, ← totalMass_def]; exact div_self hS.ne'

/-- `classNormDensityOp F` is Hermitian (symmetric). -/
theorem classNormDensityOp_isHermitian {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) :
    (classNormDensityOp F).IsHermitian := densityMatrix_isHermitian _

/-- Factorization `X = Ψ̂ diag(√s_1, ..., √s_k)` between `amplitudeMatrix F` and
`amplitudeProfileMatrix F`. -/
theorem amplitudeMatrix_eq_amplitudeProfileMatrix_mul_diagonal {d k : ℕ}
    {F : Matrix (Fin d) (Fin k) ℝ} (hF : ∀ i y, 0 ≤ F i y)
    (hy_pos : ∀ y : Fin k, 0 < classMass F y) :
    amplitudeMatrix F =
      amplitudeProfileMatrix F * Matrix.diagonal (fun y ↦ Real.sqrt (classMass F y)) := by
  ext i y
  rw [amplitudeMatrix_apply, Matrix.mul_diagonal, amplitudeProfileMatrix_apply, classProfile_apply,
    ← Real.sqrt_mul (div_nonneg (hF i y) (hy_pos y).le), div_mul_cancel₀ _ (hy_pos y).ne']

/-- Trace identity `tr(X Xᵀ) = S = totalMass F` for nonnegative `F`. -/
theorem trace_amplitudeMatrix_mul_transpose_eq_totalMass {d k : ℕ}
    {F : Matrix (Fin d) (Fin k) ℝ} (hF : ∀ i y, 0 ≤ F i y) :
    (amplitudeMatrix F * (amplitudeMatrix F)ᵀ).trace = totalMass F := by
  rw [trace_amplitudeMatrix_mul_transpose hF, Finset.sum_comm (f := fun i y ↦ F i y)]
  simp_rw [← classMass_def, totalMass_def]

/-- Diagonal-weight representation `ρ_D = Ψ̂ diag(w) Ψ̂ᵀ`. -/
theorem densityMatrix_amplitudeMatrix_eq_mul_diagonal_weights {d k : ℕ}
    {F : Matrix (Fin d) (Fin k) ℝ} (hF : ∀ i y, 0 ≤ F i y)
    (hy_pos : ∀ y : Fin k, 0 < classMass F y) :
    densityMatrix (amplitudeMatrix F) =
      amplitudeProfileMatrix F * Matrix.diagonal (classWeights F) *
        (amplitudeProfileMatrix F)ᵀ := by
  have hdiag : Matrix.diagonal (fun y ↦ Real.sqrt (classMass F y)) *
      Matrix.diagonal (fun y ↦ Real.sqrt (classMass F y)) = Matrix.diagonal (classMass F) := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext y; exact Real.mul_self_sqrt (hy_pos y).le
  have hXXt : amplitudeMatrix F * (amplitudeMatrix F)ᵀ =
      amplitudeProfileMatrix F * Matrix.diagonal (classMass F) * (amplitudeProfileMatrix F)ᵀ := by
    rw [amplitudeMatrix_eq_amplitudeProfileMatrix_mul_diagonal hF hy_pos, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), hdiag,
      ← Matrix.mul_assoc]
  have hw_diag :
      (totalMass F)⁻¹ • Matrix.diagonal (classMass F) = Matrix.diagonal (classWeights F) := by
    ext a b; simp [Matrix.diagonal_apply, classWeights_apply, div_eq_inv_mul]
  rw [densityMatrix_def, trace_amplitudeMatrix_mul_transpose_eq_totalMass hF, hXXt,
    ← Matrix.smul_mul, ← Matrix.mul_smul, hw_diag]

/-- **Exact relation between `ρ_D` and `ρ_CN` (`prop:exact_relation_rho_hat_rho`)**:
`tr(X Xᵀ) = S`, `ρ_D = (1/S) Ψ̂ diag(s) Ψ̂ᵀ = ∑ y, w_y (ψ̂_y ψ̂_yᵀ)`, and
`ρ_CN = (1/k) ∑ y, ψ̂_y ψ̂_yᵀ`. -/
theorem exact_relation_rho_hat_rho {d k : ℕ} {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : ∀ i y, 0 ≤ F i y) (hy_pos : ∀ y : Fin k, 0 < classMass F y) :
    (amplitudeMatrix F * (amplitudeMatrix F)ᵀ).trace = totalMass F ∧
    densityMatrix (amplitudeMatrix F) =
      (totalMass F)⁻¹ •
        (amplitudeProfileMatrix F * Matrix.diagonal (classMass F) *
          (amplitudeProfileMatrix F)ᵀ) ∧
    densityMatrix (amplitudeMatrix F) =
      ∑ y : Fin k,
        classWeights F y • Matrix.vecMulVec (amplitudeProfile F y) (amplitudeProfile F y) ∧
    classNormDensityOp F =
      ((k : ℝ)⁻¹) •
        ∑ y : Fin k, Matrix.vecMulVec (amplitudeProfile F y) (amplitudeProfile F y) := by
  have hw_diag :
      Matrix.diagonal (classWeights F) = (totalMass F)⁻¹ • Matrix.diagonal (classMass F) := by
    ext a b; simp [Matrix.diagonal_apply, classWeights_apply, div_eq_inv_mul]
  have h1 : densityMatrix (amplitudeMatrix F) =
      (totalMass F)⁻¹ •
        (amplitudeProfileMatrix F * Matrix.diagonal (classMass F) *
          (amplitudeProfileMatrix F)ᵀ) := by
    rw [densityMatrix_amplitudeMatrix_eq_mul_diagonal_weights hF hy_pos, hw_diag]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  have h2 : densityMatrix (amplitudeMatrix F) =
      ∑ y : Fin k,
        classWeights F y • Matrix.vecMulVec (amplitudeProfile F y) (amplitudeProfile F y) := by
    rw [densityMatrix_amplitudeMatrix_eq_mul_diagonal_weights hF hy_pos]; ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, amplitudeProfileMatrix_apply,
      amplitudeProfile_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  exact ⟨trace_amplitudeMatrix_mul_transpose_eq_totalMass hF, h1, h2,
    by rw [classNormDensityOp_eq_secondMomentOp hF hy_pos, secondMomentOp_def]⟩

/-- **Balanced classes imply equivalence (`prop:balanced_equivalence`)**: if `s_y = S / k` for all
`y`, then `ρ_D = ρ_CN`. -/
theorem balanced_equivalence {d k : ℕ} (hk : 0 < k) {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : ∀ i y, 0 ≤ F i y) (hy_pos : ∀ y : Fin k, 0 < classMass F y)
    (hbal : ∀ y : Fin k, classMass F y = totalMass F / (k : ℝ)) :
    densityMatrix (amplitudeMatrix F) = classNormDensityOp F := by
  have hS : 0 < totalMass F := totalMass_pos hk hy_pos
  have hw : ∀ y : Fin k, classWeights F y = (k : ℝ)⁻¹ := fun y ↦ by
    rw [classWeights_apply, hbal y, div_div, mul_comm (k : ℝ) _, ← div_div, div_self hS.ne',
      one_div]
  obtain ⟨_, _, h2, h3⟩ := exact_relation_rho_hat_rho hF hy_pos
  rw [h2, h3, Finset.smul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [hw y]

/-- Class-mass imbalance level `δ_w := max_y |w_y - 1/k|`, defined as the sup norm on `Fin k → ℝ`.
-/
noncomputable def classImbalance {k : ℕ} (w : Fin k → ℝ) : ℝ :=
  ‖fun y ↦ w y - (k : ℝ)⁻¹‖

/-- Unfolding lemma for `classImbalance`. -/
theorem classImbalance_def {k : ℕ} (w : Fin k → ℝ) :
    classImbalance w = ‖fun y ↦ w y - (k : ℝ)⁻¹‖ := by rfl

/-- Nonnegativity of `classImbalance`. -/
theorem classImbalance_nonneg {k : ℕ} (w : Fin k → ℝ) : 0 ≤ classImbalance w := norm_nonneg _

/-- Entrywise bound `|w y - 1/k| ≤ classImbalance w`. -/
theorem abs_sub_inv_le_classImbalance {k : ℕ} (w : Fin k → ℝ) (y : Fin k) :
    |w y - (k : ℝ)⁻¹| ≤ classImbalance w := by
  simpa [classImbalance_def, Real.norm_eq_abs] using norm_le_pi_norm (fun z ↦ w z - (k : ℝ)⁻¹) y

/-- Explicit supremum characterization `classImbalance w = sup'_y |w y - 1/k|` for `0 < k`. -/
theorem classImbalance_eq_sup' {k : ℕ} (hk : 0 < k) (w : Fin k → ℝ) :
    classImbalance w =
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun y ↦ |w y - (k : ℝ)⁻¹|) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun y _ ↦ abs_sub_inv_le_classImbalance w y)
  have hnn : 0 ≤ Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun y ↦ |w y - (k : ℝ)⁻¹|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun y ↦ |w y - (k : ℝ)⁻¹|) (Finset.mem_univ ⟨0, hk⟩))
  rw [classImbalance_def, pi_norm_le_iff_of_nonneg hnn]
  intro y
  simpa [Real.norm_eq_abs] using Finset.le_sup' (fun z ↦ |w z - (k : ℝ)⁻¹|) (Finset.mem_univ y)

/-- **Operator deviation bound (`prop:operator_deviation_bound`)**:
`‖ρ_D - ρ_CN‖₂ ≤ ‖Ψ̂‖₂² * δ_w`, where `δ_w = classImbalance (classWeights F)`. -/
theorem operator_deviation_bound {d k : ℕ} {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : ∀ i y, 0 ≤ F i y) (hy_pos : ∀ y : Fin k, 0 < classMass F y) :
    ‖densityMatrix (amplitudeMatrix F) - classNormDensityOp F‖ ≤
      ‖amplitudeProfileMatrix F‖ ^ 2 * classImbalance (classWeights F) := by
  have hdiag1 : Matrix.diagonal (fun _ : Fin k ↦ (k : ℝ)⁻¹) =
      (k : ℝ)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hdiff : densityMatrix (amplitudeMatrix F) - classNormDensityOp F =
      amplitudeProfileMatrix F * Matrix.diagonal (fun y ↦ classWeights F y - (k : ℝ)⁻¹) *
        (amplitudeProfileMatrix F)ᵀ := by
    rw [densityMatrix_amplitudeMatrix_eq_mul_diagonal_weights hF hy_pos,
      classNormDensityOp_eq_inv_card_smul hF hy_pos,
      show ((k : ℝ)⁻¹) • (amplitudeProfileMatrix F * (amplitudeProfileMatrix F)ᵀ) =
        amplitudeProfileMatrix F * Matrix.diagonal (fun _ ↦ (k : ℝ)⁻¹) *
          (amplitudeProfileMatrix F)ᵀ by
        rw [hdiag1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one],
      ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [hdiff]
  have htr : ‖(amplitudeProfileMatrix F)ᵀ‖ = ‖amplitudeProfileMatrix F‖ := by
    rw [show (amplitudeProfileMatrix F)ᵀ = (amplitudeProfileMatrix F)ᴴ from
      (Matrix.conjTranspose_eq_transpose_of_trivial _).symm, Matrix.l2_opNorm_conjTranspose]
  calc ‖amplitudeProfileMatrix F * Matrix.diagonal (fun y ↦ classWeights F y - (k : ℝ)⁻¹) *
          (amplitudeProfileMatrix F)ᵀ‖
      ≤ ‖amplitudeProfileMatrix F *
          Matrix.diagonal (fun y ↦ classWeights F y - (k : ℝ)⁻¹)‖ *
          ‖(amplitudeProfileMatrix F)ᵀ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖amplitudeProfileMatrix F‖ *
          ‖Matrix.diagonal (fun y ↦ classWeights F y - (k : ℝ)⁻¹)‖) *
          ‖amplitudeProfileMatrix F‖ := by
        rw [htr]; exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖amplitudeProfileMatrix F‖ ^ 2 * classImbalance (classWeights F) := by
        rw [Matrix.l2_opNorm_diagonal, classImbalance_def]; ring

/-- Spectral-scale identity `‖Ψ̂‖₂² = λ_max(Ψ̂ᵀ Ψ̂) = λ_max(hellingerGram p̂)`. -/
theorem l2_opNorm_sq_amplitudeProfileMatrix_eq_eigenvalues₀ {d k : ℕ} (hk : 0 < k)
    {F : Matrix (Fin d) (Fin k) ℝ} (hF : ∀ i y, 0 ≤ F i y)
    (hy_pos : ∀ y : Fin k, 0 < classMass F y) :
    ‖amplitudeProfileMatrix F‖ ^ 2 =
      (hellingerGram_posSemidef (classProfileSimplex F hF hy_pos)).isHermitian.eigenvalues₀
        ⟨0, Nat.lt_of_lt_of_eq hk (Fintype.card_fin k).symm⟩ := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hgram : hellingerGram (classProfileSimplex F hF hy_pos) =
      (amplitudeProfileMatrix F)ᴴ * amplitudeProfileMatrix F := by
    rw [hellingerGram_def, ← amplitudeProfileMatrix_eq_simplexAmplitudeMatrix hF hy_pos,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  simpa only [hgram] using
    Matrix.l2_opNorm_sq_eq_eigenvalues₀_conjTranspose_mul_self (amplitudeProfileMatrix F)

/-- Two-sided / cross-gap factor-`1` embedding equivalence between `ρ_D` and `ρ_CN`. -/
theorem rho_hat_rho_embedding_equivalence_two_sided_gap {d k r : ℕ}
    (hr₁ : 1 ≤ r) (hr₂ : r < d) {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : ∀ i y, 0 ≤ F i y) (hy_pos : ∀ y : Fin k, 0 < classMass F y)
    {U_CN U_D : Matrix (Fin d) (Fin r) ℝ}
    (hU_CN : IsTopSpectralSubspace (classNormDensityOp F) (classNormDensityOp_isHermitian F) r U_CN)
    (hU_D : IsTopSpectralSubspace (densityMatrix (amplitudeMatrix F))
      (densityMatrix_isHermitian _) r U_D)
    {g : ℝ} (hg : 0 < g)
    (hsep₁ :
      (densityMatrix_isHermitian (amplitudeMatrix F)).eigenvalues₀
          ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩ + g ≤
        (classNormDensityOp_isHermitian F).eigenvalues₀
          ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩)
    (hsep₂ :
      (classNormDensityOp_isHermitian F).eigenvalues₀
          ⟨r, Nat.lt_of_lt_of_eq hr₂ (Fintype.card_fin d).symm⟩ + g ≤
        (densityMatrix_isHermitian (amplitudeMatrix F)).eigenvalues₀
          ⟨r - 1, Nat.lt_of_lt_of_eq (by omega) (Fintype.card_fin d).symm⟩) :
    sinThetaNorm U_CN U_D ≤ ‖densityMatrix (amplitudeMatrix F) - classNormDensityOp F‖ / g ∧
    sinThetaNorm U_CN U_D ≤
      (‖amplitudeProfileMatrix F‖ ^ 2 * classImbalance (classWeights F)) / g := by
  have hdk := davis_kahan_two_sided_gap (classNormDensityOp_isHermitian F)
    (densityMatrix_isHermitian _) hr₁ hr₂ hU_CN hU_D hg hsep₁ hsep₂
  exact ⟨hdk, hdk.trans (div_le_div_of_nonneg_right (operator_deviation_bound hF hy_pos) hg.le)⟩

/-- **Repaired embedding equivalence under mild imbalance
(`cor:rho_hat_rho_embedding_equivalence`, factor `2`)**: under `0 < spectralGap (ρ_CN) r`,
`sinThetaNorm U_CN U_D ≤ 2 * ‖ρ_D - ρ_CN‖₂ / δ ≤ 2 * (‖Ψ̂‖₂² * δ_w) / δ`. -/
theorem rho_hat_rho_embedding_equivalence_repaired {d k r : ℕ}
    (hr₁ : 1 ≤ r) (hr₂ : r < d) {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : ∀ i y, 0 ≤ F i y) (hy_pos : ∀ y : Fin k, 0 < classMass F y)
    (hgap : 0 < spectralGap (classNormDensityOp_isHermitian F) r)
    {U_CN U_D : Matrix (Fin d) (Fin r) ℝ}
    (hU_CN : IsTopSpectralSubspace (classNormDensityOp F) (classNormDensityOp_isHermitian F) r U_CN)
    (hU_D : IsTopSpectralSubspace (densityMatrix (amplitudeMatrix F))
      (densityMatrix_isHermitian _) r U_D) :
    sinThetaNorm U_CN U_D ≤
      2 * ‖densityMatrix (amplitudeMatrix F) - classNormDensityOp F‖ /
        spectralGap (classNormDensityOp_isHermitian F) r ∧
    sinThetaNorm U_CN U_D ≤
      2 * (‖amplitudeProfileMatrix F‖ ^ 2 * classImbalance (classWeights F)) /
        spectralGap (classNormDensityOp_isHermitian F) r := by
  have hdk := davis_kahan_general_repaired (classNormDensityOp_isHermitian F)
    (densityMatrix_isHermitian _) hr₁ hr₂ hgap hU_CN hU_D
  exact ⟨hdk, hdk.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (operator_deviation_bound hF hy_pos) zero_le_two) hgap.le)⟩

/-! ### Joint Intended-Domain Non-Vacuity Witness (`d = 2, k = 2, r = 1`) -/

/-- Non-degenerate 2-class simplex profiles on `Fin 2`:
`p₀ = (4/5, 1/5)` and `p₁ = (1/5, 4/5)`. -/
noncomputable def witnessProfiles : Fin 2 → Convexity.StdSimplex ℝ (Fin 2)
  | ⟨0, _⟩ => ⟨Finsupp.equivFunOnFinite.symm ![4 / 5, 1 / 5],
      fun i ↦ by fin_cases i <;> norm_num,
      by rw [Finsupp.sum_fintype _ _ (by simp)]; norm_num [Fin.sum_univ_two]⟩
  | ⟨1, _⟩ => ⟨Finsupp.equivFunOnFinite.symm ![1 / 5, 4 / 5],
      fun i ↦ by fin_cases i <;> norm_num,
      by rw [Finsupp.sum_fintype _ _ (by simp)]; norm_num [Fin.sum_univ_two]⟩

/-- Evaluation of `witnessProfiles` weights. -/
@[simp]
theorem witnessProfiles_weights (y i : Fin 2) :
    (witnessProfiles y).weights i = if y = i then 4 / 5 else 1 / 5 := by
  fin_cases y <;> fin_cases i <;> simp [witnessProfiles]

/-- Unbalanced `2 × 2` positive count frequency matrix `F = [[8, 1], [2, 4]]` whose
class-normalized profiles equal `witnessProfiles`. -/
def witnessFreqMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i y ↦
    if i = 0 then (if y = 0 then 8 else 1) else (if y = 0 then 2 else 4)

/-- Dominant unit eigenvector `U_★ = [1/√2; 1/√2] ∈ ℝ^{2 × 1}` of
`populationDensityOp witnessProfiles`. -/
noncomputable def witnessTopEigenvector : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (Real.sqrt 2)⁻¹

/-- Explicit matrix entries of `populationDensityOp witnessProfiles = [[1/2, 2/5], [2/5, 1/2]]`. -/
theorem witnessProfiles_densityOp_eq :
    populationDensityOp witnessProfiles =
      Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else 2 / 5) := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h4 : Real.sqrt (4 / 5 : ℝ) = 2 / Real.sqrt 5 := by
    rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : Real.sqrt (5 : ℝ)⁻¹ = (Real.sqrt 5)⁻¹ := Real.sqrt_inv 5
  ext i j; rw [populationDensityOp_def, simplexDensityOp_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, h4, h1] <;>
    · field_simp; rw [hsq5]; norm_num

/-- Sorted eigenvalues `9/10` and `1/10` and positive spectral gap `4/5` of
`populationDensityOp witnessProfiles`. -/
theorem witnessProfiles_eigenvalues :
    (populationDensityOp_isHermitian witnessProfiles).eigenvalues₀ 0 = 9 / 10 ∧
    (populationDensityOp_isHermitian witnessProfiles).eigenvalues₀ 1 = 1 / 10 ∧
    spectralGap (populationDensityOp_isHermitian witnessProfiles) 1 = 4 / 5 := by
  let hA := populationDensityOp_isHermitian witnessProfiles
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else 2 / 5)
  have hchar : (populationDensityOp witnessProfiles).charpoly =
      (Polynomial.X - Polynomial.C (9 / 10 : ℝ)) *
        (Polynomial.X - Polynomial.C (1 / 10 : ℝ)) := by
    have htr : M.trace = 1 := by
      simp [M, Matrix.trace]
    have hdet : M.det = 9 / 100 := by
      rw [Matrix.det_fin_two]; simp [M]; norm_num
    have hlhs : (populationDensityOp witnessProfiles).charpoly =
        Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (9 / 100 : ℝ) := by
      rw [witnessProfiles_densityOp_eq, show (Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 / 2 : ℝ) else 2 / 5) = M from rfl, Matrix.charpoly_fin_two, htr, hdet]
      simp only [map_one]; ring
    have hrhs : (Polynomial.X - Polynomial.C (9 / 10 : ℝ)) *
          (Polynomial.X - Polynomial.C (1 / 10 : ℝ)) =
        Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (9 / 100 : ℝ) := by
      calc _ = Polynomial.X ^ 2 - (Polynomial.C (9 / 10 : ℝ) + Polynomial.C (1 / 10 : ℝ)) *
              Polynomial.X + Polynomial.C (9 / 10 : ℝ) * Polynomial.C (1 / 10 : ℝ) := by ring
        _ = Polynomial.X ^ 2 - Polynomial.C (9 / 10 + 1 / 10 : ℝ) * Polynomial.X +
              Polynomial.C ((9 / 10 : ℝ) * (1 / 10)) := by
            rw [← Polynomial.C_add, ← Polynomial.C_mul]
        _ = Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (9 / 100 : ℝ) := by norm_num
    exact hlhs.trans hrhs.symm
  have hroots : ({(9 / 10 : ℝ), 1 / 10} : Multiset ℝ) =
      Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    have h1 := hA.roots_charpoly_eq_eigenvalues₀
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C] at h1
    simpa [Function.comp_def] using h1
  rcases Multiset.mem_map.mp (hroots ▸ show (9 / 10 : ℝ) ∈ ({(9 / 10 : ℝ), 1 / 10} : Multiset ℝ)
    by simp) with ⟨i₁, -, hi₁⟩
  rcases Multiset.mem_map.mp (hroots ▸ show (1 / 10 : ℝ) ∈ ({(9 / 10 : ℝ), 1 / 10} : Multiset ℝ)
    by simp) with ⟨i₂, -, hi₂⟩
  have hanti : hA.eigenvalues₀ ⟨1, by decide⟩ ≤ hA.eigenvalues₀ ⟨0, by decide⟩ :=
    hA.eigenvalues₀_antitone (by decide)
  have h0' : hA.eigenvalues₀ ⟨0, by decide⟩ = 9 / 10 := by
    fin_cases i₁ <;> fin_cases i₂ <;> linarith
  have h1' : hA.eigenvalues₀ ⟨1, by decide⟩ = 1 / 10 := by
    fin_cases i₁ <;> fin_cases i₂ <;> linarith
  refine ⟨h0', h1', ?_⟩
  rw [spectralGap_eq hA (by decide) (by decide)]
  exact sub_eq_iff_eq_add.mpr (by linarith)

/-- `witnessProfiles` satisfies `PopulationGapAssumption witnessProfiles 1`, and
`witnessTopEigenvector` satisfies `IsTopSpectralSubspace`. -/
theorem witnessProfiles_gap_and_top :
    PopulationGapAssumption witnessProfiles 1 ∧
    IsTopSpectralSubspace (populationDensityOp witnessProfiles)
      (populationDensityOp_isHermitian witnessProfiles) 1 witnessTopEigenvector := by
  obtain ⟨h0, _, hgap_eq⟩ := witnessProfiles_eigenvalues
  have hgap : PopulationGapAssumption witnessProfiles 1 :=
    ⟨by decide, by decide, by decide, by decide, by rw [hgap_eq]; norm_num⟩
  have hU : witnessTopEigenvector.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, witnessTopEigenvector, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.one_apply_eq]
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have heig : ∀ j : Fin 1,
      populationDensityOp witnessProfiles *ᵥ (fun i ↦ witnessTopEigenvector i j) =
        (populationDensityOp_isHermitian witnessProfiles).eigenvalues₀
            ⟨j.1, Nat.lt_of_lt_of_eq (lt_trans j.2 (by decide)) (Fintype.card_fin 2).symm⟩ •
          (fun i ↦ witnessTopEigenvector i j) := fun j ↦ by
    fin_cases j
    change populationDensityOp witnessProfiles *ᵥ (fun i ↦ witnessTopEigenvector i 0) =
      (populationDensityOp_isHermitian witnessProfiles).eigenvalues₀ 0 •
        (fun i ↦ witnessTopEigenvector i 0)
    rw [h0, witnessProfiles_densityOp_eq]; ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessTopEigenvector] <;> ring
  exact ⟨hgap, isTopSpectralSubspace_of_top_eigenvectors
    (populationDensityOp_isHermitian witnessProfiles) (by decide) (by decide)
    ((populationGapAssumption_iff _ _).mp hgap).2.2.2.2 hU heig⟩

/-- **Joint non-vacuity witness (`d = 2, k = 2, r = 1`)**: `witnessFreqMatrix = [[8, 1], [2, 4]]`
and `witnessProfiles` jointly witness `PopulationGapAssumption`, `classNormDensityOp = ρ_★`,
`‖ρ_D - ρ_CN‖₂ = 1/10`, `classImbalance = 1/6`, nontrivial `davis_kahan_stability_repaired` and
`rho_hat_rho_embedding_equivalence_repaired` (`0 < sinThetaNorm ≤ 1/4`), and orthogonal alignment
in `latent_coordinate_stability` on normalized `q = 1, m = ![2]` survey vectors. -/
theorem witness_joint_nonvacuity :
    PopulationGapAssumption witnessProfiles 1 ∧
    classNormDensityOp witnessFreqMatrix = populationDensityOp witnessProfiles ∧
    densityMatrix (amplitudeMatrix witnessFreqMatrix) =
      Matrix.of (fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (3 / 5 : ℝ) else 2 / 5) ∧
    classImbalance (classWeights witnessFreqMatrix) = 1 / 6 ∧
    ‖densityMatrix (amplitudeMatrix witnessFreqMatrix) - classNormDensityOp witnessFreqMatrix‖ =
      1 / 10 ∧
    ∃ U_D : Matrix (Fin 2) (Fin 1) ℝ,
      IsTopSpectralSubspace (densityMatrix (amplitudeMatrix witnessFreqMatrix))
        (densityMatrix_isHermitian _) 1 U_D ∧
      0 < sinThetaNorm witnessTopEigenvector U_D ∧
      sinThetaNorm witnessTopEigenvector U_D ≤ 1 / 4 ∧
      ∃ R : Matrix (Fin 1) (Fin 1) ℝ, Rᵀ * R = 1 ∧
        ∀ x ∈ surveyConcatSpace (fun _ : Fin 1 ↦ 2),
          ‖WithLp.toLp 2 (latentCoords U_D (scaledSurveyVec 1 x) -
              Rᵀ *ᵥ latentCoords witnessTopEigenvector (scaledSurveyVec 1 x))‖ ≤
            Real.sqrt 2 * (1 / 4) := by
  have hF : ∀ i y, 0 ≤ witnessFreqMatrix i y := fun i y ↦ by
    fin_cases i <;> fin_cases y <;> norm_num [witnessFreqMatrix]
  have hy_pos : ∀ y : Fin 2, 0 < classMass witnessFreqMatrix y := fun y ↦ by
    fin_cases y <;> norm_num [classMass_def, witnessFreqMatrix, Fin.sum_univ_two]
  have hS : totalMass witnessFreqMatrix = 15 := by
    norm_num [totalMass_def, classMass_def, witnessFreqMatrix, Fin.sum_univ_two]
  have hprof : classProfileSimplex witnessFreqMatrix hF hy_pos = witnessProfiles := by
    ext y i; fin_cases y <;> fin_cases i <;>
      norm_num [classProfileSimplex_apply, classProfile_apply, classMass_def, witnessFreqMatrix,
        Fin.sum_univ_two]
  have hCN : classNormDensityOp witnessFreqMatrix = populationDensityOp witnessProfiles := by
    rw [classNormDensityOp_def, amplitudeProfileMatrix_eq_simplexAmplitudeMatrix hF hy_pos,
      hprof, ← simplexDensityOp_eq_densityMatrix, populationDensityOp_def]
  have hw0 : classWeights witnessFreqMatrix 0 = 2 / 3 := by
    rw [classWeights_apply, hS]; norm_num [classMass_def, witnessFreqMatrix, Fin.sum_univ_two]
  have hw1 : classWeights witnessFreqMatrix 1 = 1 / 3 := by
    rw [classWeights_apply, hS]; norm_num [classMass_def, witnessFreqMatrix, Fin.sum_univ_two]
  have hD : densityMatrix (amplitudeMatrix witnessFreqMatrix) =
      Matrix.of (fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (3 / 5 : ℝ) else 2 / 5) := by
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h4 : Real.sqrt (4 / 5 : ℝ) = 2 / Real.sqrt 5 := by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1 : Real.sqrt (1 / 5 : ℝ) = (Real.sqrt 5)⁻¹ := by
      rw [one_div, Real.sqrt_inv]
    rw [densityMatrix_amplitudeMatrix_eq_mul_diagonal_weights hF hy_pos,
      amplitudeProfileMatrix_eq_simplexAmplitudeMatrix hF hy_pos, hprof]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        simplexAmplitudeMatrix_apply, witnessProfiles_weights, ↓reduceIte, zero_ne_one,
        one_ne_zero, mul_ite, mul_zero, and_self, and_false, false_and] <;>
      rw [hw0, hw1, h4, h1] <;>
      · field_simp; rw [hsq5]; norm_num
  have himb : classImbalance (classWeights witnessFreqMatrix) = 1 / 6 := by
    rw [classImbalance_eq_sup' (by decide)]
    refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) ?_
    · fin_cases y <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [hw0]; norm_num
      · rw [hw1]; norm_num
    · have hle : |classWeights witnessFreqMatrix 0 - (2 : ℝ)⁻¹| ≤
          Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
            (fun y ↦ |classWeights witnessFreqMatrix y - (2 : ℝ)⁻¹|) :=
        Finset.le_sup' (fun y ↦ |classWeights witnessFreqMatrix y - (2 : ℝ)⁻¹|)
          (Finset.mem_univ (0 : Fin 2))
      rw [hw0] at hle; linarith [le_abs_self ((2 / 3 : ℝ) - (2 : ℝ)⁻¹)]
  have hnorm_diff :
      ‖densityMatrix (amplitudeMatrix witnessFreqMatrix) - classNormDensityOp witnessFreqMatrix‖ =
        1 / 10 := by
    have hdiff_eq : densityMatrix (amplitudeMatrix witnessFreqMatrix) -
        classNormDensityOp witnessFreqMatrix = Matrix.diagonal ![1 / 10, -(1 / 10 : ℝ)] := by
      rw [hD, hCN, witnessProfiles_densityOp_eq]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]
    rw [hdiff_eq, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> norm_num) ?_
    calc (1 / 10 : ℝ) = ‖(![1 / 10, -(1 / 10 : ℝ)] : Fin 2 → ℝ) 0‖ := by norm_num
      _ ≤ ‖(![1 / 10, -(1 / 10 : ℝ)] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 0
  obtain ⟨hgap, hUstar⟩ := witnessProfiles_gap_and_top
  obtain ⟨U_D, hU_D⟩ :=
    exists_isTopSpectralSubspace (densityMatrix (amplitudeMatrix witnessFreqMatrix))
      (densityMatrix_isHermitian _) (r := 1) (by decide)
  have hstab := davis_kahan_stability_repaired hgap (densityMatrix_isHermitian _) hUstar hU_D
  have hnorm_pop :
      ‖densityMatrix (amplitudeMatrix witnessFreqMatrix) - populationDensityOp witnessProfiles‖ =
        1 / 10 := by rw [← hCN, hnorm_diff]
  rw [hnorm_pop, witnessProfiles_eigenvalues.2.2] at hstab
  have hbound : sinThetaNorm witnessTopEigenvector U_D ≤ 1 / 4 := by linarith
  have hpos : 0 < sinThetaNorm witnessTopEigenvector U_D := by
    by_contra hle
    have h0 : sinThetaNorm witnessTopEigenvector U_D = 0 :=
      le_antisymm (not_lt.mp hle) (sinThetaNorm_nonneg _ _)
    rw [sinThetaNorm_def, Submodule.projectionGap_eq_zero_iff] at h0
    let u0 : EuclideanSpace ℝ (Fin 2) :=
      witnessTopEigenvector.toEuclideanLin (EuclideanSpace.single 0 1)
    rcases (h0.symm ▸ hU_D.2.1 u0 (h0 ▸ ⟨EuclideanSpace.single 0 1, rfl⟩)) with ⟨c, hc⟩
    have hdiff01 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0 - z.ofLp 1) hc
    have hlhs :
        ((densityMatrix (amplitudeMatrix witnessFreqMatrix)).toEuclideanLin u0).ofLp 0 -
          ((densityMatrix (amplitudeMatrix witnessFreqMatrix)).toEuclideanLin u0).ofLp 1 =
        (1 / 5 : ℝ) * (Real.sqrt 2)⁻¹ := by
      rw [mulVec_toEuclideanLin, mulVec_toEuclideanLin, hD]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, witnessTopEigenvector]; ring
    have hrhs : (witnessTopEigenvector.toEuclideanLin c).ofLp 0 -
        (witnessTopEigenvector.toEuclideanLin c).ofLp 1 = 0 := by
      simp [Matrix.mulVec, dotProduct, witnessTopEigenvector]
    rw [hlhs, hrhs] at hdiff01
    have hne1 : (1 / 5 : ℝ) ≠ 0 := by norm_num
    have hne2 : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
    exact mul_ne_zero hne1 hne2 hdiff01.symm
  obtain ⟨R, hR, hcoord⟩ := latent_coordinate_stability (q := 1) (m := fun _ : Fin 1 ↦ 2)
    (by decide) hUstar.1 hU_D.1
  exact ⟨hgap, hCN, hD, himb, hnorm_diff, U_D, hU_D, hpos, hbound, R, hR, fun x hx ↦
    (hcoord x hx).trans (mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg 2))⟩

end SubspaceStabilitySection

end Papers.arxiv_2603_01975
