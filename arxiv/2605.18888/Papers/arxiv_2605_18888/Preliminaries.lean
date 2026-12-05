/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Airat Bikchentaev, Trung Hoa Dinh, Anh Vu
   Le, Mohammad Sal Moslehian, "Spectral geometric mean and trace characterizations",
   arXiv:2605.18888 (v1), https://arxiv.org/abs/2605.18888. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_18888/README.md.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.GeometricMean

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Spectral Geometric Mean, Positive Linear Functionals, and Tracial Equivalences

This module formalizes the definitions and preliminary results from Sections 1 and 2 of
Bikchentaev, Dinh, Le, and Moslehian, *Spectral geometric mean and trace characterizations*
(`arXiv:2605.18888v1`):

1. The Fiedler–Pták spectral geometric mean
   $A \natural B = (A^{-1} \# B)^{1/2} A (A^{-1} \# B)^{1/2}$ (`spectralGeometricMean`),
   its characterization via $X = A^{-1} \# B \iff X A X = B$, positive definiteness on
   $\mathbb{P}_n$, positive homogeneity of degree $1$, Loewner monotonicity under positive linear
   functionals, and commutativity equivalence $A \natural B = A \# B \iff AB = BA$.
2. Positive linear functionals (`IsPositiveLinearFunctional`), tracial functionals
   (`IsTracialFunctional`), unitarily invariant functionals (`IsUnitarilyInvariantFunctional`),
   orthogonal projections (`IsProjection`), rank-one projections (`IsRankOneProjection`), and
   rank-one outer products $|u\rangle\langle u|$ (`ketBra`).
3. Riesz representation of linear and positive linear functionals on $\mathbb{M}_n(\mathbb{C})$
   via $\varphi(X) = \mathrm{Tr}(SX)$ with unique $S \ge 0$, and the equivalence of
   traciality, unitary invariance, and constancy on rank-one projections.

## Main declarations

- `Papers.arxiv_2605_18888.spectralGeometricMean`: the spectral geometric mean $A \natural B$.
- `Papers.arxiv_2605_18888.spectralGeometricMean_eq_of_mul_mul_eq`,
  `Papers.arxiv_2605_18888.PosDef.spectralGeometricMean_posDef`,
  `Papers.arxiv_2605_18888.PosDef.spectralGeometricMean_smul`,
  `Papers.arxiv_2605_18888.PosDef.spectralGeometricMean_eq_geometricMean_iff_commute`.
- `Papers.arxiv_2605_18888.IsPositiveLinearFunctional`,
  `Papers.arxiv_2605_18888.IsTracialFunctional`,
  `Papers.arxiv_2605_18888.IsUnitarilyInvariantFunctional`,
  `Papers.arxiv_2605_18888.IsProjection`,
  `Papers.arxiv_2605_18888.IsRankOneProjection`,
  `Papers.arxiv_2605_18888.ketBra`.
- `Papers.arxiv_2605_18888.existsUnique_trace_mul_eq`,
  `Papers.arxiv_2605_18888.isPositiveLinearFunctional_iff_exists_posSemidef`.
- `Papers.arxiv_2605_18888.tracial_tfae`,
  `Papers.arxiv_2605_18888.tracial_eq_smul_trace`: Proposition 2.1.

## Source correspondence

- `arXiv:2605.18888v1`, Section 1 (`Dinh-Le-Moslehian-Bikchentaev_POS-revision1-final__1_.tex`,
  lines 118–130): `IsPositiveLinearFunctional`, `IsTracialFunctional`,
  `isPositiveLinearFunctional_iff_exists_posSemidef`.
- `arXiv:2605.18888v1`, Section 2 (`\label{eq:sgm-def}`, lines 133–149):
  `spectralGeometricMean`, `PosDef.spectralGeometricMean_posDef`,
  `PosDef.spectralGeometricMean_smul`,
  `PosDef.spectralGeometricMean_eq_geometricMean_iff_commute`,
  `IsPositiveLinearFunctional.le_of_le`.
- `arXiv:2605.18888v1`, Section 2, Proposition 2.1 (`\label{pro1}`, lines 154–166):
  `tracial_tfae`, `tracial_eq_smul_trace`.
-/

@[expose] public section

noncomputable section

open Ring
open scoped ComplexOrder Matrix MatrixOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2605_18888

/-! ### Spectral Geometric Mean -/

section SpectralGeometricMean

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The Fiedler–Pták spectral geometric mean
$A \natural B = (A^{-1} \# B)^{1/2} A (A^{-1} \# B)^{1/2}$ of two square matrices, defined via
the Kubo–Ando metric geometric mean `TauCeti.geometricMean A⁻¹ʳ B` and `CFC.sqrt`. -/
def spectralGeometricMean (A B : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  let X := TauCeti.geometricMean A⁻¹ʳ B
  CFC.sqrt X * A * CFC.sqrt X

/-- Definitional expansion of `spectralGeometricMean`. -/
lemma spectralGeometricMean_def (A B : Matrix n n 𝕜) :
    spectralGeometricMean A B =
      CFC.sqrt (TauCeti.geometricMean A⁻¹ʳ B) * A * CFC.sqrt (TauCeti.geometricMean A⁻¹ʳ B) :=
  rfl

/-- If `A` is positive definite and `X` is positive semidefinite with `X * A * X = B`, then
`A ♮ B = √X * A * √X`. -/
theorem spectralGeometricMean_eq_of_mul_mul_eq {A B X : Matrix n n 𝕜}
    (hA : A.PosDef) (hX : X.PosSemidef) (hXAX : X * A * X = B) :
    spectralGeometricMean A B = CFC.sqrt X * A * CFC.sqrt X := by
  have hB : B.PosSemidef := by
    rw [← hXAX]
    have h1 := hA.posSemidef.conjTranspose_mul_mul_same X
    rwa [hX.isHermitian.eq] at h1
  obtain ⟨_, _, huniq⟩ := hA.existsUnique_posSemidef_mul_mul hB
  have h1 := huniq (TauCeti.geometricMean A⁻¹ʳ B)
    ⟨Matrix.nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg _ _),
      TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
        hA.isStrictlyPositive hB.nonneg⟩
  have h2 := huniq X ⟨hX, hXAX⟩
  rw [spectralGeometricMean_def, h1.trans h2.symm]

/-- When `A` is Hermitian, `spectralGeometricMean A B` is Hermitian. -/
theorem isHermitian_spectralGeometricMean {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (B : Matrix n n 𝕜) : (spectralGeometricMean A B).IsHermitian := by
  rw [spectralGeometricMean_def]
  exact Matrix.isHermitian_sqrt_mul_mul_sqrt _ hA

/-- When `A` and `B` are positive definite, `spectralGeometricMean A B` is positive definite. -/
theorem PosDef.spectralGeometricMean_posDef {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) : (spectralGeometricMean A B).PosDef := by
  rw [spectralGeometricMean_def]
  have hX : (TauCeti.geometricMean A⁻¹ʳ B).PosDef := hA.posDef_geometricMean_ringInverse hB
  have hunit : IsUnit (CFC.sqrt (TauCeti.geometricMean A⁻¹ʳ B)) :=
    hX.isStrictlyPositive.isUnit_cfcSqrt _
  have hstar : star (CFC.sqrt (TauCeti.geometricMean A⁻¹ʳ B)) =
      CFC.sqrt (TauCeti.geometricMean A⁻¹ʳ B) :=
    (CFC.sqrt_nonneg _).star_eq
  have hconj := (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit (x := A)).mpr hA
  rwa [hstar] at hconj

/-- The spectral geometric mean of a positive definite matrix with itself is itself. -/
theorem PosDef.spectralGeometricMean_self {A : Matrix n n 𝕜} (hA : A.PosDef) :
    spectralGeometricMean A A = A := by
  rw [spectralGeometricMean_eq_of_mul_mul_eq hA Matrix.PosSemidef.one (by simp),
    CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]

/-- Positive homogeneity of degree 1: `(t • A) ♮ (t • B) = t • (A ♮ B)` for `t > 0`. -/
theorem PosDef.spectralGeometricMean_smul {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht : 0 < t) :
    spectralGeometricMean (t • A) (t • B) = t • spectralGeometricMean A B := by
  set X := TauCeti.geometricMean A⁻¹ʳ B
  have hX : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg _ _)
  have hXAX : X * A * X = B :=
    TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
      hA.isStrictlyPositive hB.posSemidef.nonneg
  have hXtAX : X * (t • A) * X = t • B := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hXAX]
  rw [spectralGeometricMean_eq_of_mul_mul_eq (hA.smul ht) hX hXtAX,
    spectralGeometricMean_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Unitary conjugation equivariance of `spectralGeometricMean` on positive definite matrices. -/
theorem PosDef.spectralGeometricMean_unitary_conj {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (U : Matrix.unitaryGroup n 𝕜) :
    spectralGeometricMean (star (U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜))
        (star (U : Matrix n n 𝕜) * B * (U : Matrix n n 𝕜)) =
      star (U : Matrix n n 𝕜) * spectralGeometricMean A B * (U : Matrix n n 𝕜) := by
  set X := TauCeti.geometricMean A⁻¹ʳ B
  have hX : X.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (TauCeti.geometricMean_nonneg _ _)
  have hXAX : X * A * X = B :=
    TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
      hA.isStrictlyPositive hB.posSemidef.nonneg
  have hUstar : (U : Matrix n n 𝕜) * star (U : Matrix n n 𝕜) = 1 := Unitary.coe_mul_star_self U
  have hstarU : star (U : Matrix n n 𝕜) * (U : Matrix n n 𝕜) = 1 := Unitary.coe_star_mul_self U
  have hUunit : IsUnit (U : Matrix n n 𝕜) := ⟨⟨U, star U, hUstar, hstarU⟩, rfl⟩
  have hAU : (star (U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)).PosDef :=
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hUunit).mpr hA
  set XU := star (U : Matrix n n 𝕜) * X * (U : Matrix n n 𝕜)
  have hXU : XU.PosSemidef := hX.conjTranspose_mul_mul_same _
  have hXUAXU : XU * (star (U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)) * XU =
      star (U : Matrix n n 𝕜) * B * (U : Matrix n n 𝕜) := by
    calc XU * (star (U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)) * XU
        = star (U : Matrix n n 𝕜) * X * ((U : Matrix n n 𝕜) * star (U : Matrix n n 𝕜)) * A *
            ((U : Matrix n n 𝕜) * star (U : Matrix n n 𝕜)) * X * (U : Matrix n n 𝕜) := by
          simp only [XU, Matrix.mul_assoc]
      _ = star (U : Matrix n n 𝕜) * (X * A * X) * (U : Matrix n n 𝕜) := by
          simp only [hUstar, Matrix.mul_one, Matrix.mul_assoc]
      _ = star (U : Matrix n n 𝕜) * B * (U : Matrix n n 𝕜) := by rw [hXAX]
  have hsqrtXU : CFC.sqrt XU = star (U : Matrix n n 𝕜) * CFC.sqrt X * (U : Matrix n n 𝕜) := by
    refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X)).conjTranspose_mul_mul_same _))
    calc (star (U : Matrix n n 𝕜) * CFC.sqrt X * (U : Matrix n n 𝕜)) *
            (star (U : Matrix n n 𝕜) * CFC.sqrt X * (U : Matrix n n 𝕜))
        = star (U : Matrix n n 𝕜) * CFC.sqrt X *
            ((U : Matrix n n 𝕜) * star (U : Matrix n n 𝕜)) * CFC.sqrt X * (U : Matrix n n 𝕜) := by
          simp only [Matrix.mul_assoc]
      _ = star (U : Matrix n n 𝕜) * (CFC.sqrt X * CFC.sqrt X) * (U : Matrix n n 𝕜) := by
          simp only [hUstar, Matrix.mul_one, Matrix.mul_assoc]
      _ = XU := by rw [CFC.sqrt_mul_sqrt_self X hX.nonneg]
  rw [spectralGeometricMean_eq_of_mul_mul_eq hAU hXU hXUAXU, hsqrtXU, spectralGeometricMean_def]
  calc (star (U : Matrix n n 𝕜) * CFC.sqrt X * (U : Matrix n n 𝕜)) *
          (star (U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)) *
          (star (U : Matrix n n 𝕜) * CFC.sqrt X * (U : Matrix n n 𝕜))
      = star (U : Matrix n n 𝕜) * CFC.sqrt X *
          ((U : Matrix n n 𝕜) * star (U : Matrix n n 𝕜)) * A *
          ((U : Matrix n n 𝕜) * star (U : Matrix n n 𝕜)) * CFC.sqrt X * (U : Matrix n n 𝕜) := by
        simp only [Matrix.mul_assoc]
    _ = star (U : Matrix n n 𝕜) * (CFC.sqrt X * A * CFC.sqrt X) * (U : Matrix n n 𝕜) := by
        simp only [hUstar, Matrix.mul_one, Matrix.mul_assoc]

end SpectralGeometricMean

/-! ### Positive Linear Functionals, Projections, and Riesz Representation -/

section Functionals

/-- A linear functional `φ : Matrix n n 𝕜 →ₗ[𝕜] 𝕜` is positive if `0 ≤ φ A` whenever
`A.PosSemidef`. -/
def IsPositiveLinearFunctional {n 𝕜 : Type*} [RCLike 𝕜]
    (φ : Matrix n n 𝕜 →ₗ[𝕜] 𝕜) : Prop :=
  ∀ A : Matrix n n 𝕜, A.PosSemidef → 0 ≤ φ A

/-- A linear functional `φ : Matrix n n 𝕜 →ₗ[𝕜] 𝕜` is tracial if `φ (A * B) = φ (B * A)` for all
`A, B : Matrix n n 𝕜`. -/
def IsTracialFunctional {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (φ : Matrix n n 𝕜 →ₗ[𝕜] 𝕜) : Prop :=
  ∀ A B : Matrix n n 𝕜, φ (A * B) = φ (B * A)

/-- A linear functional `φ : Matrix n n 𝕜 →ₗ[𝕜] 𝕜` is unitarily invariant if
`φ (star U * A * U) = φ A` for every unitary `U : Matrix.unitaryGroup n 𝕜` and `A`. -/
def IsUnitarilyInvariantFunctional {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (φ : Matrix n n 𝕜 →ₗ[𝕜] 𝕜) : Prop :=
  ∀ (U : Matrix.unitaryGroup n 𝕜) (A : Matrix n n 𝕜),
    φ (star (U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)) = φ A

/-- A matrix `P : Matrix n n 𝕜` is an orthogonal projection if it is Hermitian and idempotent. -/
def IsProjection {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] (P : Matrix n n 𝕜) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- A matrix `P : Matrix n n 𝕜` is a rank-one projection if it is an orthogonal projection of rank
`1`. -/
def IsRankOneProjection {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] (P : Matrix n n 𝕜) : Prop :=
  IsProjection P ∧ P.rank = 1

/-- The rank-one outer product $|u\rangle\langle u| = u u^*$ of a vector `u : n → 𝕜`. -/
def ketBra {n 𝕜 : Type*} [Star 𝕜] [Mul 𝕜] (u : n → 𝕜) : Matrix n n 𝕜 :=
  Matrix.vecMulVec u (star u)

/-- Entrywise evaluation of `ketBra u`. -/
@[simp]
lemma ketBra_apply {n 𝕜 : Type*} [Star 𝕜] [Mul 𝕜] (u : n → 𝕜) (i j : n) :
    ketBra u i j = u i * star (u j) :=
  rfl

/-- `ketBra u` is always Hermitian. -/
lemma isHermitian_ketBra {n 𝕜 : Type*} [RCLike 𝕜] (u : n → 𝕜) :
    (ketBra u).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- `ketBra u` is always positive semidefinite. -/
lemma posSemidef_ketBra {n 𝕜 : Type*} [RCLike 𝕜] [Finite n] (u : n → 𝕜) :
    (ketBra u).PosSemidef := by
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_ketBra u, fun x ↦ ?_⟩
  have hdot : star x ⬝ᵥ (ketBra u *ᵥ x) = star (u ⬝ᵥ star x) * (u ⬝ᵥ star x) := by
    simp only [dotProduct, Matrix.mulVec, ketBra_apply, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdot]
  exact star_mul_self_nonneg _

/-- Multiplication of two rank-one outer products:
`|u⟩⟨u| * |v⟩⟨v| = ⟨u, v⟩ • |u⟩⟨v|`. -/
lemma ketBra_mul_ketBra {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] (u v : n → 𝕜) :
    ketBra u * ketBra v = (star u ⬝ᵥ v) • Matrix.vecMulVec u (star v) := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    dotProduct, Pi.star_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- For a unit vector `u` (`star u ⬝ᵥ u = 1`), `ketBra u` is idempotent. -/
lemma ketBra_mul_self_of_dotProduct_eq_one {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    {u : n → 𝕜} (hu : star u ⬝ᵥ u = 1) :
    ketBra u * ketBra u = ketBra u := by
  rw [ketBra_mul_ketBra, hu, one_smul, ketBra]

/-- Trace of `S * ketBra u` equals the quadratic form `star u ⬝ᵥ (S *ᵥ u)`. -/
lemma trace_mul_ketBra {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (S : Matrix n n 𝕜) (u : n → 𝕜) :
    (S * ketBra u).trace = star u ⬝ᵥ (S *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketBra_apply, dotProduct,
    Pi.star_apply, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A positive linear functional is monotone with respect to the Loewner order. -/
theorem IsPositiveLinearFunctional.le_of_le {n 𝕜 : Type*} [RCLike 𝕜]
    {φ : Matrix n n 𝕜 →ₗ[𝕜] 𝕜}
    (hφ : IsPositiveLinearFunctional φ) {A B : Matrix n n 𝕜} (hAB : A ≤ B) :
    φ A ≤ φ B := by
  have hsub : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hnonneg : 0 ≤ φ (B - A) := hφ (B - A) hsub
  rw [map_sub, sub_nonneg] at hnonneg
  exact hnonneg

/-- The density matrix `S` representing a linear functional `φ(X) = Tr(S * X)`. -/
def densityOfFunctional {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (φ : Matrix n n 𝕜 →ₗ[𝕜] 𝕜) : Matrix n n 𝕜 :=
  Matrix.of fun i j ↦ φ (Matrix.single j i 1)

/-- Entrywise evaluation of `densityOfFunctional φ`. -/
@[simp]
lemma densityOfFunctional_apply {n 𝕜 : Type*} [RCLike 𝕜] [DecidableEq n]
    (φ : Matrix n n 𝕜 →ₗ[𝕜] 𝕜) (i j : n) :
    densityOfFunctional φ i j = φ (Matrix.single j i 1) :=
  rfl

/-- Every linear functional `φ` on `Matrix n n 𝕜` is represented by `densityOfFunctional φ`. -/
theorem trace_densityOfFunctional_mul {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (φ : Matrix n n 𝕜 →ₗ[𝕜] 𝕜) (X : Matrix n n 𝕜) :
    (densityOfFunctional φ * X).trace = φ X := by
  have hX : X = ∑ i, ∑ j, X j i • Matrix.single j i (1 : 𝕜) := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    densityOfFunctional_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Existence and uniqueness of the Riesz density matrix `S` representing a linear functional
`φ(X) = Tr(S * X)`. -/
theorem existsUnique_trace_mul_eq {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    (φ : Matrix n n 𝕜 →ₗ[𝕜] 𝕜) :
    ∃! S : Matrix n n 𝕜, ∀ X : Matrix n n 𝕜, (S * X).trace = φ X := by
  classical
  refine ⟨densityOfFunctional φ, trace_densityOfFunctional_mul φ, fun T hT ↦ ?_⟩
  ext i j
  have h1 := hT (Matrix.single j i 1)
  have h2 := trace_densityOfFunctional_mul φ (Matrix.single j i 1)
  have htrace (M : Matrix n n 𝕜) : (M * Matrix.single j i (1 : 𝕜)).trace = M i j := by
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]
  rw [htrace] at h1 h2
  exact h1.trans h2.symm

/-- A complex linear functional `φ : Matrix n n ℂ →ₗ[ℂ] ℂ` is positive if and only if its
Riesz density matrix `densityOfFunctional φ` is positive semidefinite. -/
theorem isPositiveLinearFunctional_iff_densityOfFunctional_posSemidef
    {n : Type*} [Finite n] [DecidableEq n] (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) :
    IsPositiveLinearFunctional φ ↔ (densityOfFunctional φ).PosSemidef := by
  cases nonempty_fintype n
  set S := densityOfFunctional φ
  constructor
  · intro hφ
    have hquad : ∀ x : n → ℂ, 0 ≤ star x ⬝ᵥ (S *ᵥ x) := fun x ↦ by
      rw [← trace_mul_ketBra S x, trace_densityOfFunctional_mul]
      exact hφ _ (posSemidef_ketBra x)
    have hHerm : S.IsHermitian := by
      ext i j
      have hre_ij : (star (Pi.single i (1 : ℂ) + Pi.single j 1) ⬝ᵥ
          (S *ᵥ (Pi.single i 1 + Pi.single j 1))).im = 0 :=
        (Complex.nonneg_iff.mp (hquad _)).2.symm
      have him_ij : (star (Pi.single i (1 : ℂ) + Pi.single j Complex.I) ⬝ᵥ
          (S *ᵥ (Pi.single i 1 + Pi.single j Complex.I))).im = 0 :=
        (Complex.nonneg_iff.mp (hquad _)).2.symm
      have hii : (star (Pi.single i (1 : ℂ)) ⬝ᵥ (S *ᵥ Pi.single i 1)).im = 0 :=
        (Complex.nonneg_iff.mp (hquad _)).2.symm
      have hjj : (star (Pi.single j (1 : ℂ)) ⬝ᵥ (S *ᵥ Pi.single j 1)).im = 0 :=
        (Complex.nonneg_iff.mp (hquad _)).2.symm
      have hjjI : (star (Pi.single j Complex.I) ⬝ᵥ (S *ᵥ Pi.single j Complex.I)).im = 0 :=
        (Complex.nonneg_iff.mp (hquad _)).2.symm
      have hquad_entry : ∀ (a b : n) (α β : ℂ),
          star (Pi.single a α) ⬝ᵥ (S *ᵥ Pi.single b β) = star α * S a b * β := fun a b α β ↦ by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [mul_assoc]
          · intro y _ hy; simp [hy]
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        · intro x _ hx; simp [hx]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      simp only [star_add, dotProduct_add, add_dotProduct, Matrix.mulVec_add,
        Complex.add_im, hquad_entry] at hre_ij him_ij hii hjj hjjI
      simp only [Matrix.conjTranspose_apply, RCLike.star_def]
      apply Complex.ext
      · have h1 : (star (1 : ℂ) * S i j * Complex.I).im +
            (star Complex.I * S j i * 1).im = 0 := by linarith
        simp only [star_one, one_mul, mul_one, Complex.mul_im, Complex.I_re, mul_zero,
          Complex.I_im, mul_one, zero_add, RCLike.star_def, Complex.conj_I,
          Complex.neg_im, zero_mul, neg_mul] at h1
        simpa [Complex.conj_re] using by linarith
      · have h2 : (star (1 : ℂ) * S i j * 1).im +
            (star (1 : ℂ) * S j i * 1).im = 0 := by linarith
        simp only [star_one, one_mul, mul_one] at h2
        simpa [Complex.conj_im] using by linarith
    exact Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x ↦ hquad x⟩
  · intro hS A hA
    rw [← trace_densityOfFunctional_mul φ A, Matrix.trace_mul_comm S A,
      ← hS.trace_sqrt_mul_mul_sqrt A]
    have hsqrtH : (CFC.sqrt S).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
    have hsand : (CFC.sqrt S * A * CFC.sqrt S).PosSemidef := by
      nth_rw 1 [← hsqrtH.eq]
      exact hA.conjTranspose_mul_mul_same (CFC.sqrt S)
    exact hsand.trace_nonneg

/-- Characterization of positive linear functionals on `Matrix n n ℂ` via `φ(X) = Tr(S * X)`
with `S ≥ 0`. -/
theorem isPositiveLinearFunctional_iff_exists_posSemidef {n : Type*} [Fintype n]
    (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) :
    IsPositiveLinearFunctional φ ↔
      ∃ S : Matrix n n ℂ, S.PosSemidef ∧ ∀ X : Matrix n n ℂ, φ X = (S * X).trace := by
  classical
  rw [isPositiveLinearFunctional_iff_densityOfFunctional_posSemidef]
  refine ⟨fun hS ↦ ⟨densityOfFunctional φ, hS, fun X ↦ (trace_densityOfFunctional_mul φ X).symm⟩,
    fun ⟨S, hS, hrep⟩ ↦ ?_⟩
  have heq : densityOfFunctional φ = S := by
    obtain ⟨_, _, huniq⟩ := existsUnique_trace_mul_eq φ
    exact (huniq _ (trace_densityOfFunctional_mul φ)).trans
      (huniq _ fun X ↦ (hrep X).symm).symm
  rwa [heq]

end Functionals

/-! ### Commutativity Equivalence and Proposition 2.1 -/

section Prop21

/-- Fiedler–Pták characterization: for positive definite `A, B : Matrix n n ℂ`, the spectral and
metric geometric means coincide if and only if `A` and `B` commute. -/
theorem PosDef.spectralGeometricMean_eq_geometricMean_iff_commute
    {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    spectralGeometricMean A B = TauCeti.geometricMean A B ↔ Commute A B := by
  constructor
  · intro heq
    set X := TauCeti.geometricMean A⁻¹ʳ B
    set Y := CFC.sqrt X
    set R := CFC.sqrt A
    have hX : X.PosDef := hA.posDef_geometricMean_ringInverse hB
    have hY : Y.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
      ⟨CFC.sqrt_nonneg X, hX.isStrictlyPositive.isUnit_cfcSqrt⟩
    have hR : R.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp
      ⟨CFC.sqrt_nonneg A, hA.isStrictlyPositive.isUnit_cfcSqrt⟩
    have hYY : Y * Y = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
    have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    have hYherm : Y.IsHermitian := hY.isHermitian
    have hRherm : R.IsHermitian := hR.isHermitian
    have hXAX : X * A * X = B :=
      TauCeti.geometricMean_ringInverse_mul_mul_geometricMean_ringInverse
        hA.isStrictlyPositive hB.posSemidef.nonneg
    have hgm_pos : (TauCeti.geometricMean A B).PosDef :=
      Matrix.isStrictlyPositive_iff_posDef.mp
        ((TauCeti.isStrictlyPositive_geometricMean_iff hA.isStrictlyPositive).mpr
          hB.isStrictlyPositive)
    have hMAinvM : (Y * A * Y) * A⁻¹ * (Y * A * Y) = B := by
      have hM_eq : Y * A * Y = TauCeti.geometricMean A B := by
        simpa only [spectralGeometricMean_def] using heq
      rw [hM_eq, Matrix.nonsing_inv_eq_ringInverse]
      exact (TauCeti.geometricMean_eq_iff hA.isStrictlyPositive hB.posSemidef.nonneg
        (hx := Matrix.nonneg_iff_posSemidef.mpr hgm_pos.posSemidef)).mp rfl
    let _ : Invertible R := hR.isUnit.invertible
    let _ : Invertible Y := hY.isUnit.invertible
    let _ : Invertible A := hA.isUnit.invertible
    set W : Matrix n n ℂ := R⁻¹ * Y * R
    have hWstar : Wᴴ = R * Y * R⁻¹ := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hRherm.eq,
        hYherm.eq, Matrix.mul_assoc]
    have hWunit : IsUnit W := (hR.inv.isUnit.mul hY.isUnit).mul hR.isUnit
    let _ : Invertible W := hWunit.invertible
    have hAinv : A⁻¹ = R⁻¹ * R⁻¹ := by
      rw [← hRR, Matrix.mul_inv_rev]
    have hW4 : W * Wᴴ * W * Wᴴ = W * W * Wᴴ * Wᴴ := by
      have h1 : R * (W * Wᴴ * W * Wᴴ) * R = (Y * A * Y) * A⁻¹ * (Y * A * Y) := by
        rw [hWstar, hAinv, ← hRR]
        calc R * (R⁻¹ * Y * R * (R * Y * R⁻¹) * (R⁻¹ * Y * R) * (R * Y * R⁻¹)) * R
            = (R * R⁻¹) * Y * (R * R) * Y * (R⁻¹ * R⁻¹) * Y * (R * R) * Y * (R⁻¹ * R) := by
              simp only [Matrix.mul_assoc]
          _ = Y * (R * R) * Y * (R⁻¹ * R⁻¹) * (Y * (R * R) * Y) := by
              rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible]
              simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      have h2 : R * (W * W * Wᴴ * Wᴴ) * R = X * A * X := by
        rw [hWstar, ← hYY, ← hRR]
        calc R * (R⁻¹ * Y * R * (R⁻¹ * Y * R) * (R * Y * R⁻¹) * (R * Y * R⁻¹)) * R
            = (R * R⁻¹) * Y * (R * R⁻¹) * Y * (R * R) * Y * (R⁻¹ * R) * Y * (R⁻¹ * R) := by
              simp only [Matrix.mul_assoc]
          _ = (Y * Y) * (R * R) * (Y * Y) := by
              rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible]
              simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      have h3 : R * (W * Wᴴ * W * Wᴴ) * R = R * (W * W * Wᴴ * Wᴴ) * R :=
        h1.trans (hMAinvM.trans (hXAX.symm.trans h2.symm))
      calc W * Wᴴ * W * Wᴴ
          = (R⁻¹ * R) * (W * Wᴴ * W * Wᴴ) * (R * R⁻¹) := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul,
              Matrix.mul_one]
        _ = R⁻¹ * (R * (W * Wᴴ * W * Wᴴ) * R) * R⁻¹ := by simp only [Matrix.mul_assoc]
        _ = R⁻¹ * (R * (W * W * Wᴴ * Wᴴ) * R) * R⁻¹ := by rw [h3]
        _ = (R⁻¹ * R) * (W * W * Wᴴ * Wᴴ) * (R * R⁻¹) := by simp only [Matrix.mul_assoc]
        _ = W * W * Wᴴ * Wᴴ := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul,
              Matrix.mul_one]
    have hWnorm : IsStarNormal W := by
      refine ⟨?_⟩
      rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose]
      obtain ⟨uW, huW⟩ := hWunit
      have hWstarUnit : IsUnit Wᴴ := by
        rw [← huW]
        exact ⟨⟨(uW : Matrix n n ℂ)ᴴ, ((uW⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)ᴴ,
          by rw [← Matrix.conjTranspose_mul, Units.inv_mul]; exact Matrix.conjTranspose_one,
          by rw [← Matrix.conjTranspose_mul, Units.mul_inv]; exact Matrix.conjTranspose_one⟩, rfl⟩
      let _ : Invertible Wᴴ := hWstarUnit.invertible
      calc Wᴴ * W
          = (W⁻¹ * W) * (Wᴴ * W) * (Wᴴ * (Wᴴ)⁻¹) := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul,
              Matrix.mul_one]
        _ = W⁻¹ * (W * Wᴴ * W * Wᴴ) * (Wᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = W⁻¹ * (W * W * Wᴴ * Wᴴ) * (Wᴴ)⁻¹ := by rw [hW4]
        _ = (W⁻¹ * W) * (W * Wᴴ) * (Wᴴ * (Wᴴ)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = W * Wᴴ := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.one_mul,
              Matrix.mul_one]
    obtain ⟨U, hU, d, hd⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal W
    have hchar : (Matrix.diagonal d).charpoly = Y.charpoly := by
      rw [← hd, Matrix.star_eq_conjTranspose]
      have hUstar : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self ⟨U, hU⟩
      calc ((U : Matrix n n ℂ)ᴴ * W * (U : Matrix n n ℂ)).charpoly
          = ((U : Matrix n n ℂ) * ((U : Matrix n n ℂ)ᴴ * W)).charpoly := by
            rw [← Matrix.mul_assoc, Matrix.charpoly_mul_comm]
        _ = W.charpoly := by rw [← Matrix.mul_assoc, hUstar, Matrix.one_mul]
        _ = (R⁻¹ * (Y * R)).charpoly := by simp only [W, Matrix.mul_assoc]
        _ = ((Y * R) * R⁻¹).charpoly := Matrix.charpoly_mul_comm _ _
        _ = Y.charpoly := by rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    have hdreal : ∀ i : n, star (d i) = d i := fun i ↦ by
      have hroot : d i ∈ (Matrix.diagonal d).charpoly.roots := by
        rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
        · simp
        · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
      rw [hchar, hYherm.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at hroot
      obtain ⟨j, _, hj⟩ := hroot
      rw [← hj]
      simp
    have hWherm : Wᴴ = W := by
      have hUstar : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 :=
        Unitary.coe_mul_star_self ⟨U, hU⟩
      have hstarU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
        Unitary.coe_star_mul_self ⟨U, hU⟩
      have hW_eq : W = (U : Matrix n n ℂ) * Matrix.diagonal d * star (U : Matrix n n ℂ) := by
        calc W = ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) * W *
              ((U : Matrix n n ℂ) * star (U : Matrix n n ℂ)) := by
              rw [hUstar, Matrix.one_mul, Matrix.mul_one]
          _ = (U : Matrix n n ℂ) * (star (U : Matrix n n ℂ) * W * (U : Matrix n n ℂ)) *
              star (U : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
          _ = (U : Matrix n n ℂ) * Matrix.diagonal d * star (U : Matrix n n ℂ) := by rw [hd]
      have hdiagH : (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [Matrix.conjTranspose_apply, hdreal]
        · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]
      rw [hW_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        ← Matrix.star_eq_conjTranspose, star_star, hdiagH, ← Matrix.star_eq_conjTranspose,
        Matrix.mul_assoc]
    have hAY : A * Y = Y * A := by
      have h1 : R * Wᴴ * R = R * W * R := by rw [hWherm]
      rw [hWstar] at h1
      simp only [W, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one] at h1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hRR, Matrix.mul_inv_of_invertible,
        Matrix.one_mul] at h1
      exact h1
    have hAX : A * X = X * A := by
      calc A * X = A * (Y * Y) := by rw [hYY]
        _ = (A * Y) * Y := by rw [Matrix.mul_assoc]
        _ = (Y * A) * Y := by rw [hAY]
        _ = Y * (A * Y) := by rw [Matrix.mul_assoc]
        _ = Y * (Y * A) := by rw [hAY]
        _ = X * A := by rw [← Matrix.mul_assoc, hYY]
    rw [Commute, SemiconjBy]
    calc A * B = A * (X * A * X) := by rw [hXAX]
      _ = (A * X) * A * X := by simp only [Matrix.mul_assoc]
      _ = (X * A) * A * X := by rw [hAX]
      _ = X * (A * (A * X)) := by simp only [Matrix.mul_assoc]
      _ = X * (A * (X * A)) := by rw [hAX]
      _ = B * A := by rw [← hXAX]; simp only [Matrix.mul_assoc]
  · intro hcomm
    have hAnorm : IsStarNormal A := ⟨by
      rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose, hA.isHermitian.eq]⟩
    have hBnorm : IsStarNormal B := ⟨by
      rw [Commute, SemiconjBy, Matrix.star_eq_conjTranspose, hB.isHermitian.eq]⟩
    let fam : Fin 2 → Matrix n n ℂ := ![A, B]
    have hfamN : ∀ i, IsStarNormal (fam i) := fun i ↦ by fin_cases i <;> assumption
    have hfamC : Pairwise (fun i j ↦ Commute (fam i) (fam j)) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hcomm
      · exact hcomm.symm
      · exact (hij rfl).elim
    obtain ⟨U, hU, d, hd⟩ :=
      TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal fam hfamN hfamC
    let U' : Matrix.unitaryGroup n ℂ := ⟨U, hU⟩
    have hd0 : star (U' : Matrix n n ℂ) * A * (U' : Matrix n n ℂ) = Matrix.diagonal (d 0) := hd 0
    have hd1 : star (U' : Matrix n n ℂ) * B * (U' : Matrix n n ℂ) = Matrix.diagonal (d 1) := hd 1
    have hUstar : (U' : Matrix n n ℂ) * star (U' : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U'
    have hUunit : IsUnit (U' : Matrix n n ℂ) :=
      ⟨⟨(U' : Matrix n n ℂ), star (U' : Matrix n n ℂ), hUstar, Unitary.coe_star_mul_self U'⟩, rfl⟩
    have hDA : (Matrix.diagonal (d 0)).PosDef := by
      rw [← hd0]
      exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hUunit).mpr hA
    have hDB : (Matrix.diagonal (d 1)).PosDef := by
      rw [← hd1]
      exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hUunit).mpr hB
    have hda_pos : ∀ i, 0 < d 0 i := Matrix.posDef_diagonal_iff.mp hDA
    have hdb_pos : ∀ i, 0 < d 1 i := Matrix.posDef_diagonal_iff.mp hDB
    have hda_real : ∀ i, ∃ a : ℝ, 0 < a ∧ d 0 i = a := fun i ↦
      ⟨(d 0 i).re, (Complex.pos_iff.mp (hda_pos i)).1,
        Complex.ext rfl (Complex.pos_iff.mp (hda_pos i)).2.symm⟩
    have hdb_real : ∀ i, ∃ b : ℝ, 0 < b ∧ d 1 i = b := fun i ↦
      ⟨(d 1 i).re, (Complex.pos_iff.mp (hdb_pos i)).1,
        Complex.ext rfl (Complex.pos_iff.mp (hdb_pos i)).2.symm⟩
    have hdiag_eq : spectralGeometricMean (Matrix.diagonal (d 0)) (Matrix.diagonal (d 1)) =
        TauCeti.geometricMean (Matrix.diagonal (d 0)) (Matrix.diagonal (d 1)) := by
      let x : n → ℂ := fun i ↦
        (Real.sqrt ((d 1 i).re / (d 0 i).re) : ℂ)
      have hx_psd : (Matrix.diagonal x).PosSemidef :=
        Matrix.PosSemidef.diagonal fun i ↦ by simp [x, Real.sqrt_nonneg]
      have hx_mul : Matrix.diagonal x * Matrix.diagonal (d 0) * Matrix.diagonal x =
          Matrix.diagonal (d 1) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          obtain ⟨a, ha0, ha⟩ := hda_real i
          obtain ⟨b, hb0, hb⟩ := hdb_real i
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, ↓reduceIte, x]
          rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            rw [ha, hb]
            norm_cast
            calc Real.sqrt (b / a) * a * Real.sqrt (b / a)
                = (Real.sqrt (b / a) * Real.sqrt (b / a)) * a := by ring
              _ = (b / a) * a := by rw [Real.mul_self_sqrt (div_nonneg hb0.le ha0.le)]
              _ = b := div_mul_cancel₀ b ha0.ne'
          · intro k _ hk; simp [hk]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
          · intro k _ hk; simp [hk]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · simp [Matrix.mul_apply, Matrix.diagonal_apply, hij]
      rw [spectralGeometricMean_eq_of_mul_mul_eq hDA hx_psd hx_mul]
      let g : n → ℂ := fun i ↦ (Real.sqrt ((d 0 i).re * (d 1 i).re) : ℂ)
      have hg_psd : (Matrix.diagonal g).PosSemidef :=
        Matrix.PosSemidef.diagonal fun i ↦ by simp [g, Real.sqrt_nonneg]
      have hgm : TauCeti.geometricMean (Matrix.diagonal (d 0)) (Matrix.diagonal (d 1)) =
          Matrix.diagonal g := by
        refine (TauCeti.geometricMean_eq_iff hDA.isStrictlyPositive hDB.posSemidef.nonneg
          (hx := Matrix.nonneg_iff_posSemidef.mpr hg_psd)).mpr ?_
        let _ : Invertible (Matrix.diagonal (d 0)) := hDA.isStrictlyPositive.isUnit.invertible
        have hinvD : (Matrix.diagonal (d 0))⁻¹ =
            Matrix.diagonal (fun i ↦ (((d 0 i).re)⁻¹ : ℂ)) := by
          refine Matrix.inv_eq_left_inv ?_
          ext i j
          by_cases hij : i = j
          · subst hij
            obtain ⟨a, ha0, ha⟩ := hda_real i
            simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte]
            rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, ha]
              norm_cast
              exact inv_mul_cancel₀ ha0.ne'
            · intro k _ hk; simp [hk]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          · simp [Matrix.mul_apply, Matrix.diagonal_apply, hij]
        rw [← Matrix.nonsing_inv_eq_ringInverse, hinvD]
        ext i j
        by_cases hij : i = j
        · subst hij
          obtain ⟨a, ha0, ha⟩ := hda_real i
          obtain ⟨b, hb0, hb⟩ := hdb_real i
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, ↓reduceIte, g]
          rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            rw [ha, hb]
            norm_cast
            calc Real.sqrt (a * b) * a⁻¹ * Real.sqrt (a * b)
                = (Real.sqrt (a * b) * Real.sqrt (a * b)) * a⁻¹ := by ring
              _ = (a * b) * a⁻¹ := by rw [Real.mul_self_sqrt (mul_nonneg ha0.le hb0.le)]
              _ = b := by field_simp [ha0.ne']
          · intro k _ hk; simp [hk]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
          · intro k _ hk; simp [hk]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · simp [Matrix.mul_apply, Matrix.diagonal_apply, hij]
      rw [hgm]
      have hsqrtx : CFC.sqrt (Matrix.diagonal x) =
          Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt ((d 1 i).re / (d 0 i).re)) : ℂ)) := by
        refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.mpr
          (Matrix.PosSemidef.diagonal fun i ↦ by simp [Real.sqrt_nonneg]))
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, ↓reduceIte, x]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            norm_cast
            exact Real.mul_self_sqrt (Real.sqrt_nonneg _)
          · intro k _ hk; simp [hk]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · simp [Matrix.mul_apply, Matrix.diagonal_apply, hij]
      rw [hsqrtx]
      ext i j
      by_cases hij : i = j
      · subst hij
        obtain ⟨a, ha0, ha⟩ := hda_real i
        obtain ⟨b, hb0, hb⟩ := hdb_real i
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, ↓reduceIte, g]
        rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          rw [ha, hb]
          norm_cast
          calc Real.sqrt (Real.sqrt (b / a)) * a * Real.sqrt (Real.sqrt (b / a))
              = (Real.sqrt (Real.sqrt (b / a)) * Real.sqrt (Real.sqrt (b / a))) * a := by ring
            _ = Real.sqrt (b / a) * a := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]
            _ = Real.sqrt (b / a) * Real.sqrt (a * a) := by rw [Real.sqrt_mul_self ha0.le]
            _ = Real.sqrt ((b / a) * (a * a)) := by
                rw [← Real.sqrt_mul (div_nonneg hb0.le ha0.le)]
            _ = Real.sqrt (a * b) := by
                congr 1
                field_simp [ha0.ne']
        · intro k _ hk; simp [hk]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
        · intro k _ hk; simp [hk]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, hij]
    have hconj_gm :
        TauCeti.geometricMean (star (U' : Matrix n n ℂ) * A * (U' : Matrix n n ℂ))
          (star (U' : Matrix n n ℂ) * B * (U' : Matrix n n ℂ)) =
        star (U' : Matrix n n ℂ) * TauCeti.geometricMean A B * (U' : Matrix n n ℂ) := by
      have hgm_pos : (TauCeti.geometricMean A B).PosDef :=
        Matrix.isStrictlyPositive_iff_posDef.mp
          ((TauCeti.isStrictlyPositive_geometricMean_iff hA.isStrictlyPositive).mpr
            hB.isStrictlyPositive)
      have hAU : (star (U' : Matrix n n ℂ) * A * (U' : Matrix n n ℂ)).PosDef :=
        (Matrix.IsUnit.posDef_star_left_conjugate_iff hUunit).mpr hA
      have hBU : (star (U' : Matrix n n ℂ) * B * (U' : Matrix n n ℂ)).PosDef :=
        (Matrix.IsUnit.posDef_star_left_conjugate_iff hUunit).mpr hB
      have hgmU_pos : (star (U' : Matrix n n ℂ) * TauCeti.geometricMean A B *
          (U' : Matrix n n ℂ)).PosDef :=
        (Matrix.IsUnit.posDef_star_left_conjugate_iff hUunit).mpr hgm_pos
      refine (TauCeti.geometricMean_eq_iff hAU.isStrictlyPositive hBU.posSemidef.nonneg
        (hx := Matrix.nonneg_iff_posSemidef.mpr hgmU_pos.posSemidef)).mpr ?_
      have hmul : TauCeti.geometricMean A B * A⁻¹ * TauCeti.geometricMean A B = B := by
        rw [Matrix.nonsing_inv_eq_ringInverse]
        exact (TauCeti.geometricMean_eq_iff hA.isStrictlyPositive hB.posSemidef.nonneg
          (hx := Matrix.nonneg_iff_posSemidef.mpr hgm_pos.posSemidef)).mp rfl
      have hinvU : (star (U' : Matrix n n ℂ) * A * (U' : Matrix n n ℂ))⁻¹ʳ =
          star (U' : Matrix n n ℂ) * A⁻¹ * (U' : Matrix n n ℂ) := by
        rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
        have hUinv : (U' : Matrix n n ℂ)⁻¹ = star (U' : Matrix n n ℂ) :=
          Matrix.inv_eq_right_inv hUstar
        have hstarInv : (star (U' : Matrix n n ℂ))⁻¹ = (U' : Matrix n n ℂ) :=
          Matrix.inv_eq_left_inv hUstar
        rw [hUinv, hstarInv, Matrix.mul_assoc]
      rw [hinvU]
      calc (star (U' : Matrix n n ℂ) * TauCeti.geometricMean A B * (U' : Matrix n n ℂ)) *
            (star (U' : Matrix n n ℂ) * A⁻¹ * (U' : Matrix n n ℂ)) *
            (star (U' : Matrix n n ℂ) * TauCeti.geometricMean A B * (U' : Matrix n n ℂ))
          = star (U' : Matrix n n ℂ) * TauCeti.geometricMean A B *
              ((U' : Matrix n n ℂ) * star (U' : Matrix n n ℂ)) * A⁻¹ *
              ((U' : Matrix n n ℂ) * star (U' : Matrix n n ℂ)) *
              TauCeti.geometricMean A B * (U' : Matrix n n ℂ) := by
            simp only [Matrix.mul_assoc]
        _ = star (U' : Matrix n n ℂ) * (TauCeti.geometricMean A B * A⁻¹ *
              TauCeti.geometricMean A B) * (U' : Matrix n n ℂ) := by
            simp only [hUstar, Matrix.mul_one, Matrix.mul_assoc]
        _ = star (U' : Matrix n n ℂ) * B * (U' : Matrix n n ℂ) := by rw [hmul]
    have hconj_eq :
        star (U' : Matrix n n ℂ) * spectralGeometricMean A B * (U' : Matrix n n ℂ) =
        star (U' : Matrix n n ℂ) * TauCeti.geometricMean A B * (U' : Matrix n n ℂ) := by
      rw [← PosDef.spectralGeometricMean_unitary_conj hA hB U', ← hconj_gm, hd0, hd1, hdiag_eq]
    calc spectralGeometricMean A B
        = ((U' : Matrix n n ℂ) * star (U' : Matrix n n ℂ)) * spectralGeometricMean A B *
            ((U' : Matrix n n ℂ) * star (U' : Matrix n n ℂ)) := by
          rw [hUstar, Matrix.one_mul, Matrix.mul_one]
      _ = (U' : Matrix n n ℂ) * (star (U' : Matrix n n ℂ) * spectralGeometricMean A B *
            (U' : Matrix n n ℂ)) * star (U' : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
      _ = (U' : Matrix n n ℂ) * (star (U' : Matrix n n ℂ) * TauCeti.geometricMean A B *
            (U' : Matrix n n ℂ)) * star (U' : Matrix n n ℂ) := by rw [hconj_eq]
      _ = TauCeti.geometricMean A B := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUstar, Matrix.one_mul,
            Matrix.mul_assoc, hUstar, Matrix.mul_one]

/-- Helper: every rank-one projection on `Matrix n n ℂ` is unitarily conjugate to
`ketBra (Pi.single i₀ 1)`. -/
private lemma exists_unitary_conj_eq_ketBra_single {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsRankOneProjection P) (i₀ : n) :
    ∃ U : Matrix.unitaryGroup n ℂ,
      star (U : Matrix n n ℂ) * P * (U : Matrix n n ℂ) = ketBra (Pi.single i₀ 1) := by
  obtain ⟨⟨hHerm, hidem⟩, hrank⟩ := hP
  have heig_idem : ∀ j : n, hHerm.eigenvalues j = 0 ∨ hHerm.eigenvalues j = 1 := fun j ↦ by
    have hsq : hHerm.eigenvalues j * hHerm.eigenvalues j = hHerm.eigenvalues j := by
      have hmul : (Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) : Matrix n n ℂ) *
          (Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) : Matrix n n ℂ) =
          (Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) : Matrix n n ℂ) := by
        have hdiag := hHerm.conjStarAlgAut_star_eigenvectorUnitary
        rw [← hdiag, Unitary.conjStarAlgAut_star_apply hHerm.eigenvectorUnitary P]
        have hUstar : (hHerm.eigenvectorUnitary : Matrix n n ℂ) *
            star (hHerm.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
          Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
        calc star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * P *
              (hHerm.eigenvectorUnitary : Matrix n n ℂ) *
              (star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * P *
                (hHerm.eigenvectorUnitary : Matrix n n ℂ))
            = star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * P *
                ((hHerm.eigenvectorUnitary : Matrix n n ℂ) *
                  star (hHerm.eigenvectorUnitary : Matrix n n ℂ)) * P *
                (hHerm.eigenvectorUnitary : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
          _ = star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * (P * P) *
                (hHerm.eigenvectorUnitary : Matrix n n ℂ) := by
              simp only [hUstar, Matrix.mul_one, Matrix.mul_assoc]
          _ = star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * P *
                (hHerm.eigenvectorUnitary : Matrix n n ℂ) := by rw [hidem]
      have hentry := congrFun (congrFun hmul j) j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, ↓reduceIte, Function.comp_apply] at hentry
      rw [Finset.sum_eq_single j] at hentry
      · simp only [↓reduceIte] at hentry
        exact Complex.ofReal_injective (by simpa using hentry)
      · intro k _ hk; simp [hk]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rcases mul_eq_zero.mp (by linear_combination hsq :
      hHerm.eigenvalues j * (hHerm.eigenvalues j - 1) = 0) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hcard : Fintype.card {j : n // hHerm.eigenvalues j ≠ 0} = 1 := by
    rw [← hHerm.rank_eq_card_non_zero_eigs, hrank]
  obtain ⟨⟨j₁, hj₁⟩, hunique⟩ := Fintype.card_eq_one_iff.mp hcard
  have hj₁_val : hHerm.eigenvalues j₁ = 1 := (heig_idem j₁).resolve_left hj₁
  have hother_val : ∀ j : n, j ≠ j₁ → hHerm.eigenvalues j = 0 := fun j hne ↦ by
    by_contra hnz
    exact hne (congrArg Subtype.val (hunique ⟨j, hnz⟩))
  let σ : Equiv.Perm n := Equiv.swap i₀ j₁
  let Vmat : Matrix n n ℂ := Matrix.of fun a b ↦ if σ a = b then 1 else 0
  have hVmem : Vmat ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Vmat, Matrix.of_apply]
    rw [Finset.sum_eq_single (σ a)]
    · by_cases hab : a = b <;> simp [hab, Ne.symm]
    · intro x _ hx; simp [Ne.symm hx]
    · intro hj; exact (hj (Finset.mem_univ _)).elim
  let V : Matrix.unitaryGroup n ℂ := ⟨Vmat, hVmem⟩
  refine ⟨hHerm.eigenvectorUnitary * V, ?_⟩
  have hUdiag : star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * P *
      (hHerm.eigenvectorUnitary : Matrix n n ℂ) = Matrix.single j₁ j₁ 1 := by
    have hdiag := hHerm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply hHerm.eigenvectorUnitary P] at hdiag
    rw [hdiag]
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases haj : a = j₁
      · subst haj
        simp [hj₁_val]
      · simp [hother_val a haj, Ne.symm haj]
    · rw [Matrix.diagonal_apply_ne _ hab]
      by_cases haj : j₁ = a
      · subst haj
        simp [hab]
      · simp [haj]
  have hVconj : star (V : Matrix n n ℂ) * Matrix.single j₁ j₁ (1 : ℂ) * (V : Matrix n n ℂ) =
      ketBra (Pi.single i₀ 1) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.single_apply, ketBra_apply,
      Pi.single_apply, V, Vmat, Matrix.of_apply]
    rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single j₁]
      · simp only [↓reduceIte, σ, Equiv.swap_apply_def]
        by_cases ha : a = i₀ <;> by_cases hb : b = i₀ <;> by_cases hj1 : j₁ = i₀ <;>
          simp [ha, hb, hj1, Ne.symm]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hj; exact (hj (Finset.mem_univ j₁)).elim
    · intro x _ hx
      rw [Finset.sum_eq_zero, zero_mul]
      intro k _
      simp [Ne.symm hx]
    · intro hj; exact (hj (Finset.mem_univ j₁)).elim
  calc star ((hHerm.eigenvectorUnitary * V : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * P *
        ((hHerm.eigenvectorUnitary * V : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)
      = star (V : Matrix n n ℂ) * (star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * P *
          (hHerm.eigenvectorUnitary : Matrix n n ℂ)) * (V : Matrix n n ℂ) := by
        simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]
    _ = star (V : Matrix n n ℂ) * Matrix.single j₁ j₁ 1 * (V : Matrix n n ℂ) := by rw [hUdiag]
    _ = ketBra (Pi.single i₀ 1) := hVconj

/-- Helper: `ketBra u` for a unit vector `u` (`star u ⬝ᵥ u = 1`) is a rank-one projection. -/
private lemma isRankOneProjection_ketBra {n : Type*} [Fintype n]
    {u : n → ℂ} (hu : star u ⬝ᵥ u = 1) :
    IsRankOneProjection (ketBra u) := by
  classical
  refine ⟨⟨isHermitian_ketBra u, ketBra_mul_self_of_dotProduct_eq_one hu⟩, ?_⟩
  have hne : ketBra u ≠ 0 := fun hzero ↦ by
    have htr : (ketBra u).trace = 0 := by rw [hzero, Matrix.trace_zero]
    have htr1 : (ketBra u).trace = 1 := by
      rw [← Matrix.one_mul (ketBra u), trace_mul_ketBra, Matrix.one_mulVec, hu]
    rw [htr] at htr1
    exact zero_ne_one htr1
  have hle : (ketBra u).rank ≤ 1 := by
    have hrange : LinearMap.range (ketBra u).mulVecLin ≤ Submodule.span ℂ {u} := by
      rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨star u ⬝ᵥ x, ?_⟩
      ext i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, ketBra_apply, dotProduct, Pi.star_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    calc (ketBra u).rank = Module.finrank ℂ (LinearMap.range (ketBra u).mulVecLin) := rfl
      _ ≤ Module.finrank ℂ (Submodule.span ℂ ({u} : Set (n → ℂ))) :=
          Submodule.finrank_mono hrange
      _ ≤ 1 := by
          by_cases hu0 : u = 0
          · subst hu0
            simp [dotProduct] at hu
          · simp [finrank_span_singleton hu0]
  have hpos : 0 < (ketBra u).rank := by
    have ⟨i, j, hij⟩ : ∃ i j, ketBra u i j ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hne (Matrix.ext fun i j ↦ h0 i j)
    have hvec : (ketBra u).mulVecLin (Pi.single j 1) ≠ 0 := fun h0 ↦ by
      have hi := congrFun h0 i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hi
      exact hij hi
    have : Nontrivial (LinearMap.range (ketBra u).mulVecLin) :=
      ⟨⟨_, ⟨Pi.single j 1, rfl⟩⟩, 0, Subtype.coe_ne_coe.mp hvec⟩
    exact Module.finrank_pos
  omega

/-- Proposition 2.1 (`\label{pro1}`, lines 154–160): For a linear functional
`φ : Matrix n n ℂ →ₗ[ℂ] ℂ`, traciality, unitary invariance, and constancy on rank-one projections
are equivalent. -/
theorem tracial_tfae {n : Type*} [Fintype n] [DecidableEq n]
    (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) :
    List.TFAE [
      IsTracialFunctional φ,
      IsUnitarilyInvariantFunctional φ,
      ∃ c : ℂ, ∀ P : Matrix n n ℂ, IsRankOneProjection P → φ P = c
    ] := by
  tfae_have 1 → 2 := by
    intro htr U A
    rw [htr, ← Matrix.mul_assoc, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mul]
  tfae_have 2 → 3 := by
    intro hunit
    by_cases hn : Nonempty n
    · obtain ⟨i₀⟩ := hn
      refine ⟨φ (ketBra (Pi.single i₀ 1)), fun P hP ↦ ?_⟩
      obtain ⟨U, hU⟩ := exists_unitary_conj_eq_ketBra_single hP i₀
      rw [← hU, hunit U P]
    · refine ⟨0, fun P hP ↦ ?_⟩
      have : IsEmpty n := not_nonempty_iff.mp hn
      have hP0 : P = 0 := Subsingleton.elim P 0
      have hr : P.rank = 0 := by rw [hP0, Matrix.rank_zero]
      exact absurd (hr.symm.trans hP.2) zero_ne_one
  tfae_have 3 → 1 := by
    rintro ⟨c, hc⟩
    have hket : ∀ u : n → ℂ, φ (ketBra u) = c * (star u ⬝ᵥ u) := fun u ↦ by
      by_cases hu0 : u = 0
      · subst hu0
        have hk0 : ketBra (0 : n → ℂ) = 0 := by ext i j; simp
        simp [hk0]
      · have hnorm_pos : 0 < (star u ⬝ᵥ u).re := by
          simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hu0
          refine Finset.sum_pos' (fun j _ ↦ by
            simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add,
              ← sq]
            positivity) ⟨i, Finset.mem_univ i, ?_⟩
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
            sub_neg_eq_add, ← sq]
          by_cases hre : (u i).re = 0
          · have him : (u i).im ≠ 0 := fun him ↦ hi (Complex.ext hre him)
            positivity
          · positivity
        set r : ℝ := Real.sqrt (star u ⬝ᵥ u).re
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hnorm_pos
        have him : (star u ⬝ᵥ u).im = 0 := by
          simp [dotProduct, Complex.mul_im, mul_comm]
        have hdot_eq : star u ⬝ᵥ u = ((r ^ 2 : ℝ) : ℂ) := by
          apply Complex.ext
          · simp [r, Real.sq_sqrt hnorm_pos.le]
          · norm_cast
        set v : n → ℂ := ((r : ℂ)⁻¹) • u
        have hv_unit : star v ⬝ᵥ v = 1 := by
          simp only [v, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hdot_eq,
            RCLike.star_def, map_inv₀, Complex.conj_ofReal]
          push_cast
          field_simp [hr_pos.ne']
        have hket_scale : ketBra u = ((r ^ 2 : ℝ) : ℂ) • ketBra v := by
          ext i j
          simp only [ketBra_apply, v, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
            star_mul, RCLike.star_def, map_inv₀, Complex.conj_ofReal]
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']
        rw [hket_scale, map_smul, smul_eq_mul, hc _ (isRankOneProjection_ketBra hv_unit),
          hdot_eq, mul_comm]
    have houter : ∀ x y : n → ℂ, φ (Matrix.vecMulVec x (star y)) = c * (star y ⬝ᵥ x) := by
      intro x y
      have hpol_mat :
          (4 : ℂ) • Matrix.vecMulVec x (star y) =
            ketBra (x + y) - ketBra (x - y) +
              Complex.I • ketBra (x + Complex.I • y) -
              Complex.I • ketBra (x - Complex.I • y) := by
        ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
          ketBra_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_add,
          star_sub, RCLike.star_def, map_mul, Complex.conj_I]
        ring_nf
        simp only [Complex.I_sq]
        change x i * starRingEnd ℂ (y j) * 4 = _
        ring
      have hpol_dot :
          (4 : ℂ) * (star y ⬝ᵥ x) =
            (star (x + y) ⬝ᵥ (x + y)) - (star (x - y) ⬝ᵥ (x - y)) +
              Complex.I * (star (x + Complex.I • y) ⬝ᵥ (x + Complex.I • y)) -
              Complex.I * (star (x - Complex.I • y) ⬝ᵥ (x - Complex.I • y)) := by
        simp only [star_add, star_sub, star_smul, dotProduct_add, add_dotProduct, dotProduct_sub,
          sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, RCLike.star_def,
          Complex.conj_I]
        ring_nf
        simp only [Complex.I_sq]
        ring
      have h4 : (4 : ℂ) * φ (Matrix.vecMulVec x (star y)) = (4 : ℂ) * (c * (star y ⬝ᵥ x)) := by
        calc (4 : ℂ) * φ (Matrix.vecMulVec x (star y))
            = φ ((4 : ℂ) • Matrix.vecMulVec x (star y)) := by rw [map_smul, smul_eq_mul]
          _ = φ (ketBra (x + y)) - φ (ketBra (x - y)) +
                Complex.I * φ (ketBra (x + Complex.I • y)) -
                Complex.I * φ (ketBra (x - Complex.I • y)) := by
              rw [hpol_mat, map_sub, map_add, map_sub, map_smul, map_smul, smul_eq_mul,
                smul_eq_mul]
          _ = c * (star (x + y) ⬝ᵥ (x + y)) - c * (star (x - y) ⬝ᵥ (x - y)) +
                Complex.I * (c * (star (x + Complex.I • y) ⬝ᵥ (x + Complex.I • y))) -
                Complex.I * (c * (star (x - Complex.I • y) ⬝ᵥ (x - Complex.I • y))) := by
              rw [hket, hket, hket, hket]
          _ = c * ((4 : ℂ) * (star y ⬝ᵥ x)) := by rw [hpol_dot]; ring
          _ = (4 : ℂ) * (c * (star y ⬝ᵥ x)) := by ring
      exact mul_left_cancel₀ (by norm_num) h4
    have htrace_eq : ∀ X : Matrix n n ℂ, φ X = c * X.trace := fun X ↦ by
      rw [← trace_densityOfFunctional_mul φ X]
      have hd : densityOfFunctional φ = c • (1 : Matrix n n ℂ) := by
        ext i j
        have hsingle : Matrix.single j i (1 : ℂ) =
            Matrix.vecMulVec (Pi.single j 1) (star (Pi.single i (1 : ℂ))) := by
          ext a b
          by_cases ha : a = j <;> by_cases hb : b = i <;>
            simp [Matrix.vecMulVec_apply, ha, hb, Ne.symm]
        rw [densityOfFunctional_apply, hsingle, houter]
        by_cases hij : i = j <;> simp [dotProduct, Pi.single_apply, hij, Ne.symm]
      rw [hd, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    intro A B
    rw [htrace_eq, htrace_eq, Matrix.trace_mul_comm]
  tfae_finish

/-- Proposition 2.1 (`\label{pro1}`, lines 161–165): If `φ : Matrix n n ℂ →ₗ[ℂ] ℂ` is tracial,
then `φ = α • Tr` for some `α : ℂ`, for any projection `P` of rank `k`,
`Fintype.card n • φ P = k • φ 1` (so `φ P = (k / Fintype.card n) * φ 1` when `0 < Fintype.card n`),
and if in addition `φ` is positive, then `0 ≤ α` (with `α = φ 1 / Fintype.card n` when
`0 < Fintype.card n`). -/
theorem tracial_eq_smul_trace {n : Type*} [Fintype n] [DecidableEq n]
    {φ : Matrix n n ℂ →ₗ[ℂ] ℂ} (htr : IsTracialFunctional φ) :
    ∃ α : ℂ,
      (∀ X : Matrix n n ℂ, φ X = α * X.trace) ∧
      (∀ P : Matrix n n ℂ, IsProjection P →
        (Fintype.card n : ℂ) * φ P = (P.rank : ℂ) * φ 1) ∧
      (IsPositiveLinearFunctional φ → 0 ≤ α) := by
  classical
  obtain ⟨c, hc⟩ := ((tracial_tfae φ).out 1 3).mp htr
  let α : ℂ := if Nonempty n then c else 0
  have htrace_eq : ∀ X : Matrix n n ℂ, φ X = α * X.trace := fun X ↦ by
    by_cases hn : Nonempty n
    · simp only [α, hn, ↓reduceIte]
      have hdiag : ∀ i : n, φ (Matrix.single i i 1) = c := fun i ↦ by
        have hsingle : Matrix.single i i (1 : ℂ) = ketBra (Pi.single i 1) := by
          ext a b
          by_cases ha : a = i <;> by_cases hb : b = i <;>
            simp [ketBra_apply, ha, hb, Ne.symm]
        rw [hsingle]
        refine hc _ (isRankOneProjection_ketBra ?_)
        simp [dotProduct, Pi.single_apply]
      have hoff : ∀ i j : n, i ≠ j → φ (Matrix.single j i 1) = 0 := fun i j hij ↦ by
        have hmul1 :
            Matrix.single j j (1 : ℂ) * Matrix.single j i (1 : ℂ) = Matrix.single j i (1 : ℂ) := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.single_apply, ite_and]
          rw [Finset.sum_eq_single j]
          · by_cases ha : j = a <;> by_cases hb : i = b <;> simp [ha, hb, ↓reduceIte]
          · intro k _ hk; simp [Ne.symm hk]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        have hmul2 : Matrix.single j i (1 : ℂ) * Matrix.single j j (1 : ℂ) = 0 := by
          ext a b
          simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply, ite_and]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hkj : i = k
          · subst hkj
            simp [hij.symm]
          · simp [hkj]
        rw [← hmul1, htr, hmul2, map_zero]
      rw [← trace_densityOfFunctional_mul φ X]
      have hd : densityOfFunctional φ = c • (1 : Matrix n n ℂ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [densityOfFunctional_apply, hdiag]
        · simp [densityOfFunctional_apply, hoff i j hij, hij]
      rw [hd, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    · have : IsEmpty n := not_nonempty_iff.mp hn
      have hX0 : X = 0 := Subsingleton.elim X 0
      simp [α, hn, hX0]
  refine ⟨α, htrace_eq, ?_, ?_⟩
  · intro P ⟨hHerm, hidem⟩
    have htrP : P.trace = (P.rank : ℂ) := by
      have heig_idem : ∀ j : n, hHerm.eigenvalues j = 0 ∨ hHerm.eigenvalues j = 1 := fun j ↦ by
        have hsq : hHerm.eigenvalues j * hHerm.eigenvalues j = hHerm.eigenvalues j := by
          have hmul : (Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) : Matrix n n ℂ) *
              (Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) : Matrix n n ℂ) =
              (Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) : Matrix n n ℂ) := by
            have hdiag := hHerm.conjStarAlgAut_star_eigenvectorUnitary
            rw [← hdiag, Unitary.conjStarAlgAut_star_apply hHerm.eigenvectorUnitary P]
            have hUstar : (hHerm.eigenvectorUnitary : Matrix n n ℂ) *
                star (hHerm.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
              Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
            calc star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * P *
                  (hHerm.eigenvectorUnitary : Matrix n n ℂ) *
                  (star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * P *
                    (hHerm.eigenvectorUnitary : Matrix n n ℂ))
                = star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * P *
                    ((hHerm.eigenvectorUnitary : Matrix n n ℂ) *
                      star (hHerm.eigenvectorUnitary : Matrix n n ℂ)) * P *
                    (hHerm.eigenvectorUnitary : Matrix n n ℂ) := by simp only [Matrix.mul_assoc]
              _ = star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * (P * P) *
                    (hHerm.eigenvectorUnitary : Matrix n n ℂ) := by
                  simp only [hUstar, Matrix.mul_one, Matrix.mul_assoc]
              _ = star (hHerm.eigenvectorUnitary : Matrix n n ℂ) * P *
                    (hHerm.eigenvectorUnitary : Matrix n n ℂ) := by rw [hidem]
          have hentry := congrFun (congrFun hmul j) j
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, ↓reduceIte,
            Function.comp_apply] at hentry
          rw [Finset.sum_eq_single j] at hentry
          · simp only [↓reduceIte] at hentry
            exact Complex.ofReal_injective (by simpa using hentry)
          · intro k _ hk; simp [hk]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
        rcases mul_eq_zero.mp (by linear_combination hsq :
          hHerm.eigenvalues j * (hHerm.eigenvalues j - 1) = 0) with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      rw [hHerm.trace_eq_sum_eigenvalues, hHerm.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
        Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases heig_idem j with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [htrace_eq P, htrace_eq 1, htrP, Matrix.trace_one]
    ring
  · intro hpos
    by_cases hn : Nonempty n
    · obtain ⟨i₀⟩ := hn
      have h1 : 0 ≤ φ (Matrix.single i₀ i₀ 1) := by
        have hsingle : Matrix.single i₀ i₀ (1 : ℂ) = ketBra (Pi.single i₀ 1) := by
          ext a b
          by_cases ha : a = i₀ <;> by_cases hb : b = i₀ <;>
            simp [ketBra_apply, ha, hb, Ne.symm]
        rw [hsingle]
        exact hpos _ (posSemidef_ketBra _)
      rw [htrace_eq] at h1
      simpa [Matrix.trace, Matrix.single_apply] using h1
    · simp [α, hn]

end Prop21

end Papers.arxiv_2605_18888
