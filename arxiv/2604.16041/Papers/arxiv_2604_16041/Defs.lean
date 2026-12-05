module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Bottazzi, Alejandro Varela, "Best
   approximants relative to a C$^*$-subalgebra, joint numerical range and subdifferentials",
   arXiv:2604.16041, https://arxiv.org/abs/2604.16041. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.JointNumericalRange
public import Mathlib.Algebra.Star.NonUnitalSubalgebra
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2604_16041.Eigenvalues

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Foundational Definitions for $\mathcal{B}$-Minimality, Density Matrices, Bases, and Moments

Foundational definitions and structural APIs for *Best approximants relative to a $C^*$-subalgebra,
joint numerical range and subdifferentials* (`arXiv:2604.16041`) by Tamara Bottazzi and Alejandro
Varela, together with re-exports of the spectral/pairing definitions from
`Papers.arxiv_2604_16041.Eigenvalues`.

## Main declarations

- **$\mathcal{B}$-minimality and Hermitian reduction**: `IsMinimal`, `hermitianPart`,
  `l2_opNorm_add_hermitianPart_le`, `isMinimal_iff_forall_isHermitian`.
- **Trace-orthogonal complement**: `traceOrth`, `mem_traceOrth_iff`,
  `conjTranspose_mem_traceOrth`, `finrank_traceOrth`.
- **Density matrices and rank-one states**: `densityMatrices`, `subspaceDensityMatrices`,
  `convex_densityMatrices`, `isCompact_densityMatrices`, `convex_subspaceDensityMatrices`,
  `isCompact_subspaceDensityMatrices`, `rankOneDensity`,
  `exists_orthonormalBasis_spectral_subspaceDensityMatrices`.
- **Orthogonal projection matrices**: `projMatrix`, `projMatrix_isHermitian`,
  `projMatrix_posSemidef`, `projMatrix_mul_self`, `projMatrix_trace_eq_finrank`,
  `mem_subspaceDensityMatrices_iff_projMatrix_mul`.
- **Orthonormal Hermitian bases of a $C^*$-subalgebra**: `IsOrthonormalHermitianBasis`,
  `exists_orthonormalHermitianBasis`, `exists_orthonormalHermitianBasis_one`,
  `eq_sum_re_trace_mul_of_isOrthonormalHermitianBasis`.
- **Joint numerical range, moments, and basis change**: `jointNumericalRangeDensity`,
  `convex_jointNumericalRangeDensity`, `isCompact_jointNumericalRangeDensity`,
  `jointNumericalRangeDensity_eq_convexHull_hermitianJointNumericalRange`, `coordProjMap`,
  `coordProjLinearMap`, `coordProjCLM`, `subspaceMoment`, `basisChangeMatrix`,
  `basisChangeMatrix_mem_orthogonalGroup`, `coordProjMap_eq_mulVec_basisChangeMatrix`.

## Source correspondence

Corresponds to `JNR_general_10_unificado.tex`, Sections 1--2
(`IsMinimal`, `traceOrth`, `densityMatrices`, `subspaceDensityMatrices`, `rankOneDensity`,
`projMatrix`, `IsOrthonormalHermitianBasis`, Remark on identity-containing bases,
`jointNumericalRangeDensity`, Definition 1 `subspaceMoment`, and Remark on change of basis).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2604_16041

/-! ### 1. $\mathcal{B}$-Minimality and Hermitian Parts -/

section MinimalityAndHermitianPart

open scoped Matrix.Norms.L2Operator

/-- A matrix `A` is `ℬ`-minimal (best approximated by `0` in `ℬ`) if `‖A‖ ≤ ‖A + B‖` for all
`B ∈ ℬ` in the spectral (`L2Operator`) norm. -/
def IsMinimal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) : Prop :=
  ∀ B ∈ ℬ, ‖A‖ ≤ ‖A + B‖

/-- Definitional unfolding of `IsMinimal`. -/
theorem IsMinimal_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    IsMinimal ℬ A ↔ ∀ B ∈ ℬ, ‖A‖ ≤ ‖A + B‖ := by rfl

/-- The Hermitian (real) part `(1 / 2 : ℂ) • (B + Bᴴ)` of a complex square matrix `B`. -/
def hermitianPart {ι : Type*} (B : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 / 2 : ℂ) • (B + Bᴴ)

/-- Definitional unfolding of `hermitianPart`. -/
theorem hermitianPart_def {ι : Type*} (B : Matrix ι ι ℂ) :
    hermitianPart B = (1 / 2 : ℂ) • (B + Bᴴ) := by rfl

@[simp, grind =]
theorem hermitianPart_apply {ι : Type*} (B : Matrix ι ι ℂ) (i j : ι) :
    hermitianPart B i j = (1 / 2 : ℂ) * (B i j + star (B j i)) := by rfl

/-- The Hermitian part of any complex square matrix is Hermitian. -/
theorem isHermitian_hermitianPart {ι : Type*} (B : Matrix ι ι ℂ) :
    (hermitianPart B).IsHermitian :=
  isHermitian_half_smul_add_conjTranspose B

/-- Every `NonUnitalStarSubalgebra` is closed under `hermitianPart`. -/
theorem hermitianPart_mem {ι : Type*} [Fintype ι]
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {B : Matrix ι ι ℂ} (hB : B ∈ ℬ) :
    hermitianPart B ∈ ℬ :=
  SMulMemClass.smul_mem (1 / 2 : ℂ) (add_mem hB (star_mem hB))

/-- A Hermitian matrix equals its own Hermitian part. -/
theorem isHermitian_hermitianPart_eq {ι : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    hermitianPart A = A := by
  ext i j
  have hij : star (A j i) = A i j := by
    simpa [conjTranspose_apply] using congrFun (congrFun hA.eq i) j
  rw [hermitianPart_apply, hij]
  ring

/-- `hermitianPart` is additive. -/
theorem hermitianPart_add {ι : Type*} (A B : Matrix ι ι ℂ) :
    hermitianPart (A + B) = hermitianPart A + hermitianPart B := by
  simp only [hermitianPart_def, conjTranspose_add, smul_add]
  abel

/-- Taking the Hermitian part does not increase the spectral (`L2Operator`) norm. -/
theorem l2_opNorm_hermitianPart_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : ‖hermitianPart M‖ ≤ ‖M‖ := by
  rw [hermitianPart_def, norm_smul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have htri : ‖M + Mᴴ‖ ≤ ‖M‖ + ‖M‖ :=
    (norm_add_le M Mᴴ).trans_eq (by rw [l2_opNorm_conjTranspose])
  rw [hhalf]
  linarith

/-- For Hermitian `A`, replacing `B` by `hermitianPart B` does not increase `‖A + B‖`. -/
theorem l2_opNorm_add_hermitianPart_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (B : Matrix ι ι ℂ) :
    ‖A + hermitianPart B‖ ≤ ‖A + B‖ := by
  have heq : A + hermitianPart B = hermitianPart (A + B) := by
    rw [hermitianPart_add, isHermitian_hermitianPart_eq hA]
  rw [heq]
  exact l2_opNorm_hermitianPart_le (A + B)

/-- A Hermitian matrix `A` is `ℬ`-minimal iff `‖A‖ ≤ ‖A + B‖` holds for all Hermitian `B ∈ ℬ`. -/
theorem isMinimal_iff_forall_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    IsMinimal ℬ A ↔ ∀ B ∈ ℬ, B.IsHermitian → ‖A‖ ≤ ‖A + B‖ := by
  refine ⟨fun h B hB _ ↦ h B hB, fun h B hB ↦ ?_⟩
  exact (h (hermitianPart B) (hermitianPart_mem hB) (isHermitian_hermitianPart B)).trans
    (l2_opNorm_add_hermitianPart_le hA B)

end MinimalityAndHermitianPart

/-! ### 2. Trace-Orthogonal Complement and Dimension -/

section TraceOrth

variable {ι : Type*} [Fintype ι]

/-- The trace-orthogonal complement `{X | ∀ B ∈ ℬ, (X * B).trace = 0}` of `ℬ`. -/
def traceOrth (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) :
    Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {X | ∀ B ∈ ℬ, (X * B).trace = 0}
  zero_mem' B _ := by simp
  add_mem' {X Y} hX hY B hB := by rw [add_mul, trace_add, hX B hB, hY B hB, add_zero]
  smul_mem' c {X} hX B hB := by rw [smul_mul_assoc, trace_smul, hX B hB, smul_zero]

@[simp, grind =]
theorem mem_traceOrth_iff {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {X : Matrix ι ι ℂ} :
    X ∈ traceOrth ℬ ↔ ∀ B ∈ ℬ, (X * B).trace = 0 := by rfl

/-- `traceOrth ℬ` is closed under conjugate transposition. -/
theorem conjTranspose_mem_traceOrth {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)}
    {X : Matrix ι ι ℂ} (hX : X ∈ traceOrth ℬ) : Xᴴ ∈ traceOrth ℬ := by
  intro B hB
  have hB' : Bᴴ ∈ ℬ := star_mem hB
  have h0 : (X * Bᴴ).trace = 0 := hX Bᴴ hB'
  have hconj : (Xᴴ * B).trace = star ((X * Bᴴ).trace) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, trace_mul_comm]
  rw [hconj, h0, star_zero]

/-- `traceOrth ℬ` is closed under `hermitianPart`. -/
theorem hermitianPart_mem_traceOrth {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)}
    {X : Matrix ι ι ℂ} (hX : X ∈ traceOrth ℬ) :
    hermitianPart X ∈ traceOrth ℬ :=
  (traceOrth ℬ).smul_mem (1 / 2 : ℂ)
    ((traceOrth ℬ).add_mem hX (conjTranspose_mem_traceOrth hX))

private lemma finrank_toSubmodule_eq (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) :
    Module.finrank ℂ ℬ.toNonUnitalSubalgebra.toSubmodule = Module.finrank ℂ ℬ :=
  LinearEquiv.finrank_eq ℬ.toNonUnitalSubalgebra.toSubmoduleEquiv

/-- Dimension formula for the trace-orthogonal complement:
`finrank ℂ (traceOrth ℬ) = card ι ^ 2 - finrank ℂ ℬ`. -/
theorem finrank_traceOrth (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) :
    Module.finrank ℂ (traceOrth ℬ) = Fintype.card ι ^ 2 - Module.finrank ℂ ℬ := by
  classical
  let S := ℬ.toNonUnitalSubalgebra.toSubmodule
  let Φ : Matrix ι ι ℂ →ₗ[ℂ] Module.Dual ℂ S :=
    { toFun := fun X ↦
        { toFun := fun B ↦ (X * (B : Matrix ι ι ℂ)).trace
          map_add' := fun B₁ B₂ ↦ by simp [mul_add, trace_add]
          map_smul' := fun c B ↦ by simp [trace_smul] }
      map_add' := fun X Y ↦ by ext B; simp [add_mul, trace_add]
      map_smul' := fun c X ↦ by ext B; simp [trace_smul] }
  have hker : LinearMap.ker Φ = traceOrth ℬ := by
    ext X
    simp only [LinearMap.mem_ker, mem_traceOrth_iff, LinearMap.ext_iff, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.zero_apply, Subtype.forall, Φ]
    exact Iff.rfl
  have hsurj : Function.Surjective Φ := by
    intro ℓ
    obtain ⟨g, hg⟩ := ℓ.exists_extend
    let X : Matrix ι ι ℂ := Matrix.of fun i j ↦ g (Matrix.single j i (1 : ℂ))
    refine ⟨X, LinearMap.ext fun B ↦ ?_⟩
    let M : Matrix ι ι ℂ := B
    have hB_exp : M = ∑ j, ∑ i, M j i • Matrix.single j i (1 : ℂ) := by
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
        mul_ite, mul_one, mul_zero]
      have hsingle (x : ι) :
          (∑ c_1, if x = r ∧ c_1 = c then M x c_1 else 0) = if x = r then M x c else 0 := by
        by_cases hx : x = r <;> simp [hx]
      simp_rw [hsingle]
      simp
    have htr : (X * M).trace = ∑ j, ∑ i, M j i * X i j := by
      simp only [trace, diag_apply, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hgB : g M = ℓ B := congrArg (fun f ↦ f B) hg
    change (X * M).trace = ℓ B
    rw [htr, ← hgB]
    conv_rhs => rw [hB_exp, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    rfl
  have hdim := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hdim
  have hmat : Module.finrank ℂ (Matrix ι ι ℂ) = Fintype.card ι ^ 2 := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  rw [hmat, finrank_toSubmodule_eq ℬ] at hdim
  omega

/-- Submodule-form dimension formula for `traceOrth ℬ`. -/
theorem finrank_traceOrth_toSubmodule (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) :
    Module.finrank ℂ (traceOrth ℬ) =
      Fintype.card ι ^ 2 - Module.finrank ℂ ℬ.toNonUnitalSubalgebra.toSubmodule := by
  rw [finrank_toSubmodule_eq, finrank_traceOrth]

end TraceOrth

/-! ### 3. Density Matrices and Subspace Density Matrices -/

section DensityMatrices

open scoped Matrix.Norms.L2Operator

/-- The set of `ι × ι` complex density matrices `{ρ | ρ.PosSemidef ∧ ρ.trace = 1}`. -/
def densityMatrices (ι : Type*) [Fintype ι] : Set (Matrix ι ι ℂ) :=
  {ρ | ρ.PosSemidef ∧ ρ.trace = 1}

/-- Definitional unfolding of `densityMatrices`. -/
theorem densityMatrices_def (ι : Type*) [Fintype ι] :
    densityMatrices ι = {ρ | ρ.PosSemidef ∧ ρ.trace = 1} := by rfl

@[simp, grind =]
theorem mem_densityMatrices_iff {ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ} :
    ρ ∈ densityMatrices ι ↔ ρ.PosSemidef ∧ ρ.trace = 1 := by rfl

/-- The set of density matrices is convex over `ℝ`. -/
theorem convex_densityMatrices (ι : Type*) [Fintype ι] :
    Convex ℝ (densityMatrices ι) := by
  rintro ρ₁ ⟨h1, ht1⟩ ρ₂ ⟨h2, ht2⟩ a b ha hb hab
  have haC : (0 : ℂ) ≤ (a : ℂ) := by exact_mod_cast ha
  have hbC : (0 : ℂ) ≤ (b : ℂ) := by exact_mod_cast hb
  refine ⟨?_, ?_⟩
  · rw [← IsScalarTower.algebraMap_smul ℂ a ρ₁, ← IsScalarTower.algebraMap_smul ℂ b ρ₂]
    exact (h1.smul haC).add (h2.smul hbC)
  · rw [← IsScalarTower.algebraMap_smul ℂ a ρ₁, ← IsScalarTower.algebraMap_smul ℂ b ρ₂]
    simp only [trace_add, trace_smul, smul_eq_mul, ht1, ht2, mul_one,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul]
    norm_cast

/-- The set of density matrices is closed in `Matrix ι ι ℂ`. -/
theorem isClosed_densityMatrices (ι : Type*) [Fintype ι] :
    IsClosed (densityMatrices ι) := by
  have h1 : IsClosed {ρ : Matrix ι ι ℂ | ρ.PosSemidef} := isClosed_setOfPred_posSemidef
  have h2 : IsClosed {ρ : Matrix ι ι ℂ | ρ.trace = 1} :=
    isClosed_singleton.preimage continuous_id.matrix_trace
  exact h1.inter h2

/-- Every density matrix has Euclidean operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_mem_densityMatrices {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ ∈ densityMatrices ι) : ‖ρ‖ ≤ 1 := by
  by_cases hn : IsEmpty ι
  · rw [Subsingleton.elim ρ 0, norm_zero]
    exact zero_le_one
  · have : Nonempty ι := not_isEmpty_iff.mp hn
    have hpsd : ρ.PosSemidef := hρ.1
    have htr1 : ρ.trace = 1 := hρ.2
    have heig : ∀ i, ‖hpsd.isHermitian.eigenvalues i‖ ≤ 1 := fun i ↦ by
      rw [Real.norm_of_nonneg (hpsd.eigenvalues_nonneg i)]
      have hsum : ∑ j, hpsd.isHermitian.eigenvalues j = 1 := by
        have htr := hpsd.isHermitian.trace_eq_sum_eigenvalues
        rw [htr1] at htr
        simpa using congrArg Complex.re htr.symm
      calc hpsd.isHermitian.eigenvalues i
          ≤ ∑ j, hpsd.isHermitian.eigenvalues j :=
            Finset.single_le_sum (fun j _ ↦ hpsd.eigenvalues_nonneg j) (Finset.mem_univ i)
        _ = 1 := hsum
    rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hpsd.isHermitian]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr heig

/-- The set of density matrices is compact. -/
theorem isCompact_densityMatrices (ι : Type*) [Fintype ι] :
    IsCompact (densityMatrices ι) := by
  classical
  have hsub : densityMatrices ι ⊆ Metric.closedBall (0 : Matrix ι ι ℂ) 1 := fun ρ hρ ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using l2_opNorm_le_one_of_mem_densityMatrices hρ
  exact (isCompact_closedBall (0 : Matrix ι ι ℂ) 1).of_isClosed_subset
    (isClosed_densityMatrices ι) hsub

/-- The set of density matrices whose range is contained in `S`. -/
def subspaceDensityMatrices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) : Set (Matrix ι ι ℂ) :=
  {ρ ∈ densityMatrices ι | LinearMap.range ρ.toEuclideanLin ≤ S}

/-- Definitional unfolding of `subspaceDensityMatrices`. -/
theorem subspaceDensityMatrices_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    subspaceDensityMatrices S =
      {ρ ∈ densityMatrices ι | LinearMap.range ρ.toEuclideanLin ≤ S} := by rfl

@[simp, grind =]
theorem mem_subspaceDensityMatrices_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {ρ : Matrix ι ι ℂ} :
    ρ ∈ subspaceDensityMatrices S ↔
      ρ ∈ densityMatrices ι ∧ LinearMap.range ρ.toEuclideanLin ≤ S := by rfl

theorem subspaceDensityMatrices_subset_densityMatrices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    subspaceDensityMatrices S ⊆ densityMatrices ι := fun _ h ↦ h.1

/-- `subspaceDensityMatrices S` is convex over `ℝ`. -/
theorem convex_subspaceDensityMatrices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    Convex ℝ (subspaceDensityMatrices S) := by
  rintro ρ₁ ⟨h1, hr1⟩ ρ₂ ⟨h2, hr2⟩ a b ha hb hab
  refine ⟨convex_densityMatrices ι h1 h2 ha hb hab, ?_⟩
  rintro _ ⟨v, rfl⟩
  rw [← IsScalarTower.algebraMap_smul ℂ a ρ₁, ← IsScalarTower.algebraMap_smul ℂ b ρ₂,
    map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply]
  exact S.add_mem (S.smul_mem _ (hr1 ⟨v, rfl⟩)) (S.smul_mem _ (hr2 ⟨v, rfl⟩))

/-- `subspaceDensityMatrices S` is closed in `Matrix ι ι ℂ`. -/
theorem isClosed_subspaceDensityMatrices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    IsClosed (subspaceDensityMatrices S) := by
  have hr : {ρ : Matrix ι ι ℂ | LinearMap.range ρ.toEuclideanLin ≤ S} =
      ⋂ v : EuclideanSpace ℂ ι, {ρ : Matrix ι ι ℂ | ρ.toEuclideanLin v ∈ S} := by
    ext ρ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h v ↦ h ⟨v, rfl⟩, fun h _ ⟨v, hv⟩ ↦ hv ▸ h v⟩
  change IsClosed (densityMatrices ι ∩ {ρ : Matrix ι ι ℂ | LinearMap.range ρ.toEuclideanLin ≤ S})
  refine (isClosed_densityMatrices ι).inter ?_
  rw [hr]
  refine isClosed_iInter fun v ↦ S.isClosed_of_finiteDimensional.preimage ?_
  exact (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) v).continuous.comp
    Matrix.continuous_toEuclideanCLM

/-- `subspaceDensityMatrices S` is compact. -/
theorem isCompact_subspaceDensityMatrices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    IsCompact (subspaceDensityMatrices S) :=
  (isCompact_densityMatrices ι).of_isClosed_subset
    (isClosed_subspaceDensityMatrices S) (subspaceDensityMatrices_subset_densityMatrices S)

end DensityMatrices

/-! ### 4. Rank-One Matrices `v v^*` and Spectral Expansion on Subspaces -/

section RankOneDensity

/-- The rank-one matrix `v v^*` associated with `v : EuclideanSpace ℂ ι`. -/
def rankOneDensity {ι : Type*} (v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ v.ofLp i * star (v.ofLp j)

/-- Definitional unfolding of `rankOneDensity`. -/
theorem rankOneDensity_def {ι : Type*} (v : EuclideanSpace ℂ ι) :
    rankOneDensity v = Matrix.of fun i j ↦ v.ofLp i * star (v.ofLp j) := by rfl

@[simp, grind =]
theorem rankOneDensity_apply {ι : Type*} (v : EuclideanSpace ℂ ι) (i j : ι) :
    rankOneDensity v i j = v.ofLp i * star (v.ofLp j) := by rfl

/-- `rankOneDensity v` is Hermitian for every `v`. -/
theorem rankOneDensity_isHermitian {ι : Type*} (v : EuclideanSpace ℂ ι) :
    (rankOneDensity v).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, mul_comm]

/-- `rankOneDensity v` is positive semidefinite for every `v`. -/
theorem rankOneDensity_posSemidef {ι : Type*} [Finite ι] (v : EuclideanSpace ℂ ι) :
    (rankOneDensity v).PosSemidef := by
  have := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg (rankOneDensity_isHermitian v) fun x ↦ ?_
  have hval : star x ⬝ᵥ (rankOneDensity v) *ᵥ x =
      star (∑ j, star (v.ofLp j) * x j) * (∑ j, star (v.ofLp j) * x j) := by
    simp only [dotProduct, mulVec, rankOneDensity_apply, Finset.mul_sum, Pi.star_apply,
      star_sum, star_mul, star_star]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hval]
  exact star_mul_self_nonneg _

/-- The trace of `rankOneDensity v` equals `‖v‖ ^ 2`. -/
@[simp, grind =]
theorem rankOneDensity_trace {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    (rankOneDensity v).trace = (‖v‖ ^ 2 : ℂ) := by
  have hnorm : (‖v‖ ^ 2 : ℂ) = ∑ i, v.ofLp i * star (v.ofLp i) := by
    calc (‖v‖ ^ 2 : ℂ)
        = ⟪v, v⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v).symm
      _ = ∑ i, v.ofLp i * star (v.ofLp i) := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.inner_apply, Complex.star_def, mul_comm]
  simpa [trace, diag_apply] using hnorm.symm

/-- Action of `(rankOneDensity v).toEuclideanLin` on a vector `x`: `⟪v, x⟫_ℂ • v`. -/
@[simp, grind =]
theorem toEuclideanLin_rankOneDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v x : EuclideanSpace ℂ ι) :
    (rankOneDensity v).toEuclideanLin x = ⟪v, x⟫_ℂ • v := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [toLpLin_apply, mulVec, dotProduct, rankOneDensity_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For a unit vector `v`, `rankOneDensity v` belongs to `densityMatrices ι`. -/
theorem rankOneDensity_mem_densityMatrices {ι : Type*} [Fintype ι] {v : EuclideanSpace ℂ ι}
    (hv : ‖v‖ = 1) : rankOneDensity v ∈ densityMatrices ι :=
  ⟨rankOneDensity_posSemidef v, by simp [rankOneDensity_trace, hv]⟩

/-- For a unit vector `v ∈ S`, `rankOneDensity v` belongs to `subspaceDensityMatrices S`. -/
theorem rankOneDensity_mem_subspaceDensityMatrices {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {v : EuclideanSpace ℂ ι}
    (hvS : v ∈ S) (hv : ‖v‖ = 1) :
    rankOneDensity v ∈ subspaceDensityMatrices S := by
  refine ⟨rankOneDensity_mem_densityMatrices hv, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [toEuclideanLin_rankOneDensity]
  exact S.smul_mem _ hvS

/-- Exact trace pairing identity: `(rankOneDensity v * B).trace = ⟪v, B.toEuclideanLin v⟫_ℂ`. -/
@[simp, grind =]
theorem trace_rankOneDensity_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) (B : Matrix ι ι ℂ) :
    (rankOneDensity v * B).trace = ⟪v, B.toEuclideanLin v⟫_ℂ := by
  simp only [trace, diag_apply, Matrix.mul_apply, rankOneDensity_apply,
    PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, RCLike.inner_apply,
    Complex.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Real-part trace pairing identity for `rankOneDensity v` and any matrix `B`. -/
theorem re_trace_rankOneDensity_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) (B : Matrix ι ι ℂ) :
    ((rankOneDensity v * B).trace).re = (⟪v, B.toEuclideanLin v⟫_ℂ).re :=
  congrArg Complex.re (trace_rankOneDensity_mul v B)

/-- Spectral rank-one decomposition for any `ρ ∈ subspaceDensityMatrices S`: there exists an
orthonormal basis `b` of `S` and nonnegative weights `w` summing to `1` such that
`ρ = ∑ i, (w i : ℂ) • rankOneDensity (b i : EuclideanSpace ℂ ι)`. -/
theorem exists_orthonormalBasis_spectral_subspaceDensityMatrices {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Submodule ℂ (EuclideanSpace ℂ ι)} {ρ : Matrix ι ι ℂ}
    (hρ : ρ ∈ subspaceDensityMatrices S) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S)
      (w : Fin (Module.finrank ℂ S) → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ρ = ∑ i, (w i : ℂ) • rankOneDensity (b i : EuclideanSpace ℂ ι) := by
  have hinv : ∀ x ∈ S, ρ.toEuclideanLin x ∈ S := fun x _ ↦ hρ.2 ⟨x, rfl⟩
  have hTsym := (isSymmetric_toEuclideanLin_iff.mpr hρ.1.1.isHermitian).restrict_invariant hinv
  let b : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S := hTsym.eigenvectorBasis rfl
  let w : Fin (Module.finrank ℂ S) → ℝ := hTsym.eigenvalues rfl
  have hw_eig (i : Fin (Module.finrank ℂ S)) :
      ρ.toEuclideanLin (b i : EuclideanSpace ℂ ι) = (w i : ℂ) • (b i : EuclideanSpace ℂ ι) := by
    have h1 := congrArg Subtype.val (hTsym.apply_eigenvectorBasis rfl i)
    change ρ.toEuclideanLin (b i : EuclideanSpace ℂ ι) = w i • (b i : EuclideanSpace ℂ ι) at h1
    rw [← IsScalarTower.algebraMap_smul ℂ]
    exact h1
  have hw_nonneg (i : Fin (Module.finrank ℂ S)) : 0 ≤ w i := by
    have hinner : (⟪(b i : EuclideanSpace ℂ ι),
        ρ.toEuclideanLin (b i : EuclideanSpace ℂ ι)⟫_ℂ).re = w i := by
      have hnb : ‖(b i : EuclideanSpace ℂ ι)‖ = 1 := b.norm_eq_one i
      rw [hw_eig i, inner_smul_right, inner_self_eq_norm_sq_to_K, hnb]
      simp
    have hpsd : 0 ≤ (⟪(b i : EuclideanSpace ℂ ι),
        ρ.toEuclideanLin (b i : EuclideanSpace ℂ ι)⟫_ℂ).re := by
      have hq := hρ.1.1.re_dotProduct_nonneg (b i : EuclideanSpace ℂ ι).ofLp
      have heq : (⟪(b i : EuclideanSpace ℂ ι),
          ρ.toEuclideanLin (b i : EuclideanSpace ℂ ι)⟫_ℂ).re =
          (star (b i : EuclideanSpace ℂ ι).ofLp ⬝ᵥ ρ *ᵥ (b i : EuclideanSpace ℂ ι).ofLp).re := by
        simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, dotProduct]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [heq]
      exact hq
    linarith
  have horth_zero : ∀ u ∈ Sᗮ, ρ.toEuclideanLin u = 0 := fun u hu ↦ by
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [inner_zero_left, isSymmetric_toEuclideanLin_iff.mpr hρ.1.1.isHermitian u y,
      inner_eq_zero_symm]
    exact (Submodule.mem_orthogonal S u).mp hu (ρ.toEuclideanLin y) (hρ.2 ⟨y, rfl⟩)
  have hlin : ρ.toEuclideanLin =
      (∑ i, (w i : ℂ) • rankOneDensity (b i : EuclideanSpace ℂ ι)).toEuclideanLin := by
    ext x
    have hx_split : x = (S.starProjection x : EuclideanSpace ℂ ι) + (x - S.starProjection x) :=
      (add_sub_cancel _ _).symm
    have hproj_sum : S.starProjection x =
        ∑ i, ⟪(b i : EuclideanSpace ℂ ι), x⟫_ℂ • (b i : EuclideanSpace ℂ ι) := by
      rw [b.starProjection_eq_sum_rankOne]
      simp [InnerProductSpace.rankOne_apply]
    conv_lhs => rw [hx_split]
    rw [map_add, horth_zero (x - S.starProjection x) (S.sub_starProjection_mem_orthogonal x),
      add_zero, hproj_sum, map_sum]
    simp_rw [map_smul, hw_eig, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      toEuclideanLin_rankOneDensity, smul_comm (w _ : ℂ)]
  have hmat : ρ = ∑ i, (w i : ℂ) • rankOneDensity (b i : EuclideanSpace ℂ ι) :=
    toEuclideanLin.injective hlin
  have htr : ∑ i, w i = 1 := by
    have h1 := congrArg Matrix.trace hmat
    rw [hρ.1.2, trace_sum] at h1
    have hnorm1 : ∀ i, ‖(b i : EuclideanSpace ℂ ι)‖ = 1 := fun i ↦ b.norm_eq_one i
    simp only [trace_smul, rankOneDensity_trace, hnorm1, one_pow, Complex.ofReal_one, smul_eq_mul,
      mul_one] at h1
    rw [← Complex.ofReal_sum] at h1
    exact Complex.ofReal_injective h1.symm
  exact ⟨b, w, hw_nonneg, htr, hmat⟩

end RankOneDensity

/-! ### 5. Orthogonal Projection Matrices -/

section ProjMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix representing the orthogonal projection `S.starProjection` on `EuclideanSpace ℂ ι`. -/
def projMatrix (S : Submodule ℂ (EuclideanSpace ℂ ι)) : Matrix ι ι ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).symm S.starProjection

/-- Definitional unfolding of `projMatrix`. -/
theorem projMatrix_def (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    projMatrix S = (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).symm S.starProjection := by rfl

@[simp, grind =]
theorem toEuclideanCLM_projMatrix (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (projMatrix S) = S.starProjection :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).apply_symm_apply S.starProjection

@[simp, grind =]
theorem toEuclideanLin_projMatrix (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (projMatrix S).toEuclideanLin = S.starProjection.toLinearMap := by
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_projMatrix]

/-- `projMatrix S` is Hermitian. -/
theorem projMatrix_isHermitian (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (projMatrix S).IsHermitian := by
  rw [IsHermitian, ← star_eq_conjTranspose, projMatrix_def, ← map_star,
    (isSelfAdjoint_starProjection S).star_eq]

/-- `projMatrix S` is idempotent: `projMatrix S * projMatrix S = projMatrix S`. -/
@[simp, grind =]
theorem projMatrix_mul_self (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    projMatrix S * projMatrix S = projMatrix S := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).injective
  rw [map_mul]
  change Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (projMatrix S) *
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (projMatrix S) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) (projMatrix S)
  rw [toEuclideanCLM_projMatrix]
  exact ContinuousLinearMap.ext fun x ↦
    S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem x)

/-- `projMatrix S` is positive semidefinite. -/
theorem projMatrix_posSemidef (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (projMatrix S).PosSemidef := by
  have heq : projMatrix S = (projMatrix S)ᴴ * projMatrix S := by
    rw [(projMatrix_isHermitian S).eq, projMatrix_mul_self]
  rw [heq]
  exact posSemidef_conjTranspose_mul_self _

/-- In any orthonormal basis `b` of `S`, `projMatrix S = ∑ i, rankOneDensity (b i)`. -/
theorem projMatrix_eq_sum_rankOneDensity {S : Submodule ℂ (EuclideanSpace ℂ ι)} {κ : Type*}
    [Fintype κ] (b : OrthonormalBasis κ ℂ S) :
    projMatrix S = ∑ i, rankOneDensity (b i : EuclideanSpace ℂ ι) := by
  apply toEuclideanLin.injective
  ext x
  rw [toEuclideanLin_projMatrix, b.starProjection_eq_sum_rankOne]
  simp [InnerProductSpace.rankOne_apply]

/-- The trace of `projMatrix S` equals `Module.finrank ℂ S`. -/
@[simp, grind =]
theorem projMatrix_trace_eq_finrank (S : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (projMatrix S).trace = (Module.finrank ℂ S : ℂ) := by
  let b := stdOrthonormalBasis ℂ S
  rw [projMatrix_eq_sum_rankOneDensity b, trace_sum]
  have hnorm1 : ∀ i, ‖(b i : EuclideanSpace ℂ ι)‖ = 1 := fun i ↦ b.norm_eq_one i
  simp [rankOneDensity_trace, hnorm1]

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]
  simp [coe_toEuclideanCLM_eq_toEuclideanLin]

/-- Characterization of `subspaceDensityMatrices S` via left multiplication by `projMatrix S`. -/
theorem mem_subspaceDensityMatrices_iff_projMatrix_mul
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {ρ : Matrix ι ι ℂ} :
    ρ ∈ subspaceDensityMatrices S ↔ ρ ∈ densityMatrices ι ∧ projMatrix S * ρ = ρ := by
  rw [mem_subspaceDensityMatrices_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hrange
    apply toEuclideanLin.injective
    refine LinearMap.ext fun x ↦ ?_
    rw [toEuclideanLin_mul_apply, toEuclideanLin_projMatrix]
    exact S.starProjection_eq_self_iff.mpr (hrange ⟨x, rfl⟩)
  · rintro hmul _ ⟨x, rfl⟩
    have hmul' := congrArg (fun M : Matrix ι ι ℂ ↦ M.toEuclideanLin x) hmul
    rw [toEuclideanLin_mul_apply, toEuclideanLin_projMatrix] at hmul'
    rw [← hmul']
    exact S.starProjection_apply_mem _

/-- If `ρ ∈ subspaceDensityMatrices S`, then `projMatrix S * ρ = ρ`. -/
theorem projMatrix_mul_of_mem_subspaceDensityMatrices
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {ρ : Matrix ι ι ℂ}
    (hρ : ρ ∈ subspaceDensityMatrices S) : projMatrix S * ρ = ρ :=
  (mem_subspaceDensityMatrices_iff_projMatrix_mul.mp hρ).2

/-- If `ρ ∈ subspaceDensityMatrices S`, then `ρ * projMatrix S = ρ`. -/
theorem mul_projMatrix_of_mem_subspaceDensityMatrices
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {ρ : Matrix ι ι ℂ}
    (hρ : ρ ∈ subspaceDensityMatrices S) : ρ * projMatrix S = ρ := by
  have h1 := projMatrix_mul_of_mem_subspaceDensityMatrices hρ
  have h2 := congrArg conjTranspose h1
  rwa [conjTranspose_mul, (projMatrix_isHermitian S).eq, hρ.1.1.isHermitian.eq] at h2

/-- If `ρ ∈ subspaceDensityMatrices S`, then `projMatrix S * ρ * projMatrix S = ρ`. -/
theorem projMatrix_mul_mul_projMatrix_of_mem_subspaceDensityMatrices
    {S : Submodule ℂ (EuclideanSpace ℂ ι)} {ρ : Matrix ι ι ℂ}
    (hρ : ρ ∈ subspaceDensityMatrices S) : projMatrix S * ρ * projMatrix S = ρ := by
  rw [projMatrix_mul_of_mem_subspaceDensityMatrices hρ,
    mul_projMatrix_of_mem_subspaceDensityMatrices hρ]

end ProjMatrix

/-! ### 6. Orthonormal Hermitian Bases of a $C^*$-Subalgebra -/

section OrthonormalHermitianBasis

variable {ι : Type*} [Fintype ι]

/-- `B : Fin t → Matrix ι ι ℂ` is an orthonormal Hermitian basis of `ℬ` if every `B k` is
Hermitian and belongs to `ℬ`, `(B j * B k).trace = δ_{jk}`, and `B` spans `ℬ` over `ℂ`. -/
def IsOrthonormalHermitianBasis (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ))
    {t : ℕ} (B : Fin t → Matrix ι ι ℂ) : Prop :=
  (∀ k, (B k).IsHermitian) ∧
  (∀ j k, (B j * B k).trace = if j = k then 1 else 0) ∧
  (∀ k, B k ∈ ℬ) ∧
  (∀ X ∈ ℬ, X ∈ Submodule.span ℂ (Set.range B))

/-- Definitional unfolding of `IsOrthonormalHermitianBasis`. -/
theorem IsOrthonormalHermitianBasis_def (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ))
    {t : ℕ} (B : Fin t → Matrix ι ι ℂ) :
    IsOrthonormalHermitianBasis ℬ B ↔
      (∀ k, (B k).IsHermitian) ∧
      (∀ j k, (B j * B k).trace = if j = k then 1 else 0) ∧
      (∀ k, B k ∈ ℬ) ∧
      (∀ X ∈ ℬ, X ∈ Submodule.span ℂ (Set.range B)) := by rfl

theorem IsOrthonormalHermitianBasis.isHermitian
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) (k : Fin t) : (B k).IsHermitian := hB.1 k

theorem IsOrthonormalHermitianBasis.trace_mul
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) (j k : Fin t) :
    (B j * B k).trace = if j = k then 1 else 0 := hB.2.1 j k

theorem IsOrthonormalHermitianBasis.mem
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) (k : Fin t) : B k ∈ ℬ := hB.2.2.1 k

theorem IsOrthonormalHermitianBasis.mem_span
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) {X : Matrix ι ι ℂ} (hX : X ∈ ℬ) :
    X ∈ Submodule.span ℂ (Set.range B) := hB.2.2.2 X hX

/-- An orthonormal Hermitian basis of `ℬ` is `ℂ`-linearly independent. -/
theorem IsOrthonormalHermitianBasis.linearIndependent
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) : LinearIndependent ℂ B := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have htr : ((∑ k, c k • B k) * B j).trace = 0 := by rw [hc, zero_mul, trace_zero]
  rw [Finset.sum_mul, trace_sum] at htr
  simp only [smul_mul_assoc, trace_smul, smul_eq_mul, hB.trace_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
  exact htr

/-- Any orthonormal Hermitian basis of `ℬ` has length equal to `Module.finrank ℂ ℬ`. -/
theorem IsOrthonormalHermitianBasis.card_eq_finrank
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) : t = Module.finrank ℂ ℬ := by
  have hspan : ℬ.toNonUnitalSubalgebra.toSubmodule = Submodule.span ℂ (Set.range B) := by
    apply le_antisymm
    · intro X hX; exact hB.mem_span hX
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hB.mem k
  have hcard := finrank_span_eq_card hB.linearIndependent
  rw [← hspan, finrank_toSubmodule_eq ℬ, Fintype.card_fin] at hcard
  exact hcard.symm

/-- `X ∈ traceOrth ℬ` iff `(X * B k).trace = 0` for every basis element `B k`. -/
theorem mem_traceOrth_iff_forall_trace_mul_eq_zero
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) {X : Matrix ι ι ℂ} :
    X ∈ traceOrth ℬ ↔ ∀ k, (X * B k).trace = 0 := by
  refine ⟨fun hX k ↦ hX (B k) (hB.mem k), fun hX Y hY ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hB.mem_span hY)
  rw [Finset.mul_sum, trace_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [mul_smul_comm, trace_smul, hX k, smul_zero]

/-- Expansion of any `X ∈ ℬ` in an orthonormal Hermitian basis `B` of `ℬ`. -/
theorem eq_sum_trace_mul_of_isOrthonormalHermitianBasis
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) {X : Matrix ι ι ℂ} (hX : X ∈ ℬ) :
    X = ∑ k, (X * B k).trace • B k := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hB.mem_span hX)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Finset.sum_mul, trace_sum]
  simp only [smul_mul_assoc, trace_smul, smul_eq_mul, hB.trace_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Coordinate expansion of a Hermitian matrix `X ∈ ℬ` in an orthonormal Hermitian basis `B`,
with real coefficients `((X * B k).trace).re`. -/
theorem eq_sum_re_trace_mul_of_isOrthonormalHermitianBasis
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {t : ℕ} {B : Fin t → Matrix ι ι ℂ}
    (hB : IsOrthonormalHermitianBasis ℬ B) {X : Matrix ι ι ℂ} (hX : X ∈ ℬ)
    (hXherm : X.IsHermitian) :
    X = ∑ k, (((X * B k).trace).re : ℂ) • B k := by
  have hexp := eq_sum_trace_mul_of_isOrthonormalHermitianBasis hB hX
  refine hexp.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hreal : star ((X * B k).trace) = (X * B k).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, (hB.isHermitian k).eq, hXherm.eq,
      trace_mul_comm]
  have him : ((X * B k).trace).im = 0 := Complex.conj_eq_iff_im.mp hreal
  congr 1
  exact Complex.ext rfl him

end OrthonormalHermitianBasis

section OrthonormalHermitianBasisExistence

variable {ι : Type*} [Fintype ι]

private structure HermVec (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) where
  val : Matrix ι ι ℂ
  prop : val ∈ ℬ ∧ val.IsHermitian

private lemma HermVec.ext {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {x y : HermVec ℬ}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) : Zero (HermVec ℬ) :=
  ⟨⟨0, zero_mem ℬ, isHermitian_zero⟩⟩

private instance (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) : Add (HermVec ℬ) :=
  ⟨fun x y ↦ ⟨x.val + y.val, add_mem x.prop.1 y.prop.1, x.prop.2.add y.prop.2⟩⟩

private instance (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) : Neg (HermVec ℬ) :=
  ⟨fun x ↦ ⟨-x.val, neg_mem x.prop.1, x.prop.2.neg⟩⟩

private instance (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) :
    AddCommGroup (HermVec ℬ) where
  add x y := x + y
  zero := 0
  neg x := -x
  sub x y := ⟨x.val - y.val, sub_mem x.prop.1 y.prop.1, x.prop.2.sub y.prop.2⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := HermVec.ext (add_assoc x.val y.val z.val)
  zero_add x := HermVec.ext (zero_add x.val)
  add_zero x := HermVec.ext (add_zero x.val)
  neg_add_cancel x := HermVec.ext (neg_add_cancel x.val)
  add_comm x y := HermVec.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := HermVec.ext (sub_eq_add_neg x.val y.val)

private instance (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) :
    Module ℝ (HermVec ℬ) where
  smul r x := ⟨r • x.val, by
    rw [← IsScalarTower.algebraMap_smul ℂ r x.val]
    exact SMulMemClass.smul_mem (r : ℂ) x.prop.1, by
    rw [IsHermitian, ← IsScalarTower.algebraMap_smul ℂ r x.val, conjTranspose_smul,
      x.prop.2.eq, Complex.star_def, Complex.coe_algebraMap, Complex.conj_ofReal]⟩
  one_smul x := HermVec.ext (one_smul ℝ x.val)
  mul_smul r s x := HermVec.ext (mul_smul r s x.val)
  smul_zero r := HermVec.ext (smul_zero r)
  smul_add r x y := HermVec.ext (smul_add r x.val y.val)
  add_smul r s x := HermVec.ext (add_smul r s x.val)
  zero_smul x := HermVec.ext (zero_smul ℝ x.val)

private lemma HermVec.val_sum {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} {κ : Type*}
    (s : Finset κ) (f : κ → HermVec ℬ) :
    (∑ k ∈ s, f k).val = ∑ k ∈ s, (f k).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg₂ (· + ·) rfl ih

private lemma hermVec_finite (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) :
    FiniteDimensional ℝ (HermVec ℬ) := by
  let f : HermVec ℬ →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := HermVec.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : Function.Injective f := fun _ _ h ↦ HermVec.ext h
  exact Module.Finite.of_injective f hf

@[instance_reducible]
private def hermVecCore (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) :
    InnerProductSpace.Core ℝ (HermVec ℬ) where
  inner x y := (x.val * y.val).trace.re
  conj_inner_symm x y := by simp only [starRingEnd_apply, star_trivial]; rw [trace_mul_comm]
  re_inner_nonneg x := by
    have htr : (x.val * x.val).trace.re = ∑ i, ∑ j, Complex.normSq (x.val i j) := by
      conv_lhs => arg 1; arg 1; arg 1; rw [← x.prop.2.eq]
      simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
        Complex.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [htr]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _
  definite x hx := by
    have htr : (x.val * x.val).trace.re = ∑ i, ∑ j, Complex.normSq (x.val i j) := by
      conv_lhs => arg 1; arg 1; arg 1; rw [← x.prop.2.eq]
      simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
        Complex.star_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [htr] at hx
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _).mp hx
    refine HermVec.ext ?_
    ext i j
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      Complex.normSq_nonneg _).mp (hzero i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  add_left x y z := by
    change ((x.val + y.val) * z.val).trace.re = (x.val * z.val).trace.re + (y.val * z.val).trace.re
    simp [add_mul, trace_add]
  smul_left x y r := by
    change ((r • x.val) * y.val).trace.re = r * (x.val * y.val).trace.re
    rw [← IsScalarTower.algebraMap_smul ℂ r x.val, smul_mul_assoc, trace_smul]
    simp

private lemma hermVec_inner_eq (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ))
    (x y : HermVec ℬ) :
    let : NormedAddCommGroup (HermVec ℬ) := (hermVecCore ℬ).toNormedAddCommGroup
    let : InnerProductSpace ℝ (HermVec ℬ) := InnerProductSpace.ofCore (hermVecCore ℬ).toCore
    ⟪x, y⟫_ℝ = (x.val * y.val).trace.re := rfl

private lemma finrank_hermVec (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) :
    Module.finrank ℝ (HermVec ℬ) = Module.finrank ℂ ℬ := by
  have : Module.Finite ℝ (HermVec ℬ) := hermVec_finite ℬ
  let S_C := ℬ.toNonUnitalSubalgebra.toSubmodule
  let e : (HermVec ℬ × HermVec ℬ) ≃ₗ[ℝ] S_C :=
    { toFun := fun p ↦ ⟨p.1.val + Complex.I • p.2.val,
        S_C.add_mem p.1.prop.1 (S_C.smul_mem Complex.I p.2.prop.1)⟩
      invFun := fun X ↦
        (⟨hermitianPart (X : Matrix ι ι ℂ), hermitianPart_mem X.2, isHermitian_hermitianPart _⟩,
         ⟨hermitianPart ((-Complex.I) • (X : Matrix ι ι ℂ)),
          hermitianPart_mem (S_C.smul_mem (-Complex.I) X.2), isHermitian_hermitianPart _⟩)
      map_add' := fun p q ↦ Subtype.ext (by
        change (p.1.val + q.1.val) + Complex.I • (p.2.val + q.2.val) =
          (p.1.val + Complex.I • p.2.val) + (q.1.val + Complex.I • q.2.val)
        rw [smul_add]
        abel)
      map_smul' := fun r p ↦ Subtype.ext (by
        change (r • p.1.val) + Complex.I • (r • p.2.val) =
          r • (p.1.val + Complex.I • p.2.val)
        rw [← IsScalarTower.algebraMap_smul ℂ r p.1.val,
          ← IsScalarTower.algebraMap_smul ℂ r p.2.val,
          ← IsScalarTower.algebraMap_smul ℂ r (p.1.val + Complex.I • p.2.val),
          smul_add, smul_comm])
      left_inv := fun p ↦ Prod.ext (HermVec.ext (by
        ext i j
        have h1 : (p.1.val + Complex.I • p.2.val)ᴴ =
            p.1.val - Complex.I • p.2.val := by
          rw [conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_I,
            p.1.prop.2.eq, p.2.prop.2.eq, neg_smul, sub_eq_add_neg]
        change hermitianPart (p.1.val + Complex.I • p.2.val) i j = p.1.val i j
        rw [hermitianPart_def, h1]
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
        ring)) (HermVec.ext (by
        ext i j
        have h2 : ((-Complex.I) • (p.1.val + Complex.I • p.2.val))ᴴ =
            Complex.I • p.1.val + p.2.val := by
          rw [conjTranspose_smul, conjTranspose_add, conjTranspose_smul, p.1.prop.2.eq,
            p.2.prop.2.eq, smul_add, smul_smul, Complex.star_def, map_neg, Complex.conj_I,
            neg_neg]
          have hI : (Complex.I * -Complex.I) • p.2.val = p.2.val := by
            rw [mul_neg, Complex.I_mul_I, neg_neg, one_smul]
          rw [hI]
        change hermitianPart ((-Complex.I) • (p.1.val + Complex.I • p.2.val)) i j = p.2.val i j
        rw [hermitianPart_def, h2]
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        calc (1 / 2 : ℂ) * (-Complex.I * (p.1.val i j + Complex.I * p.2.val i j) +
              (Complex.I * p.1.val i j + p.2.val i j))
            = (1 / 2 : ℂ) * (-(Complex.I ^ 2) * p.2.val i j + p.2.val i j) := by ring
          _ = p.2.val i j := by rw [Complex.I_sq]; ring))
      right_inv := fun X ↦ Subtype.ext (by
        ext i j
        simp only [hermitianPart_def, conjTranspose_smul, Complex.star_def, map_neg,
          Complex.conj_I, neg_neg, Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply,
          smul_eq_mul]
        calc (1 / 2 : ℂ) * ((X : Matrix ι ι ℂ) i j + star ((X : Matrix ι ι ℂ) j i)) +
              Complex.I * ((1 / 2 : ℂ) * (-Complex.I * (X : Matrix ι ι ℂ) i j +
                Complex.I * star ((X : Matrix ι ι ℂ) j i)))
            = (1 / 2 : ℂ) * ((X : Matrix ι ι ℂ) i j + star ((X : Matrix ι ι ℂ) j i)) +
              (1 / 2 : ℂ) * (-(Complex.I ^ 2) * (X : Matrix ι ι ℂ) i j +
                Complex.I ^ 2 * star ((X : Matrix ι ι ℂ) j i)) := by ring
          _ = (X : Matrix ι ι ℂ) i j := by rw [Complex.I_sq]; ring) }
  have hfin := LinearEquiv.finrank_eq e
  rw [Module.finrank_prod] at hfin
  have hC : Module.finrank ℝ S_C = 2 * Module.finrank ℂ S_C := by
    rw [← Module.finrank_mul_finrank ℝ ℂ S_C, Complex.finrank_real_complex]
  rw [hC, finrank_toSubmodule_eq ℬ] at hfin
  omega

private lemma basis_from_orthonormalBasis_hermVec
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) {t : ℕ}
    (b : let : NormedAddCommGroup (HermVec ℬ) := (hermVecCore ℬ).toNormedAddCommGroup
         let : InnerProductSpace ℝ (HermVec ℬ) := InnerProductSpace.ofCore (hermVecCore ℬ).toCore
         OrthonormalBasis (Fin t) ℝ (HermVec ℬ)) :
    IsOrthonormalHermitianBasis ℬ (fun k ↦ (b k).val) := by
  classical
  let : NormedAddCommGroup (HermVec ℬ) := (hermVecCore ℬ).toNormedAddCommGroup
  let : InnerProductSpace ℝ (HermVec ℬ) := InnerProductSpace.ofCore (hermVecCore ℬ).toCore
  refine ⟨fun k ↦ (b k).prop.2, fun j k ↦ ?_, fun k ↦ (b k).prop.1, fun X hX ↦ ?_⟩
  · have him : ((b j).val * (b k).val).trace.im = 0 := by
      have hconj : star ((b j).val * (b k).val).trace = ((b j).val * (b k).val).trace := by
        rw [← trace_conjTranspose, conjTranspose_mul, (b j).prop.2.eq, (b k).prop.2.eq,
          trace_mul_comm]
      exact Complex.conj_eq_iff_im.mp hconj
    have hre : ((b j).val * (b k).val).trace.re = if j = k then 1 else 0 := by
      have hinner := orthonormal_iff_ite.mp b.orthonormal j k
      simpa [hermVec_inner_eq] using hinner
    apply Complex.ext
    · rw [hre]; split_ifs <;> simp
    · rw [him]; split_ifs <;> simp
  · have hexp : X = hermitianPart X + Complex.I • hermitianPart ((-Complex.I) • X) := by
      ext i j
      simp only [hermitianPart_def, conjTranspose_smul, Complex.star_def, map_neg,
        Complex.conj_I, neg_neg, Matrix.add_apply, Matrix.smul_apply, conjTranspose_apply,
        smul_eq_mul]
      calc X i j
          = (1 / 2 : ℂ) * (X i j + star (X j i)) +
              (1 / 2 : ℂ) * (-(Complex.I ^ 2) * X i j + Complex.I ^ 2 * star (X j i)) := by
                rw [Complex.I_sq]; ring
        _ = (1 / 2 : ℂ) * (X i j + star (X j i)) +
              Complex.I * ((1 / 2 : ℂ) * (-Complex.I * X i j + Complex.I * star (X j i))) := by
                ring
    have hmem_span {Y : Matrix ι ι ℂ} (hY : Y ∈ ℬ ∧ Y.IsHermitian) :
        Y ∈ Submodule.span ℂ (Set.range fun k ↦ (b k).val) := by
      have hrepr := b.sum_repr ⟨Y, hY⟩
      have hval := congrArg HermVec.val hrepr.symm
      change Y = (∑ k, b.repr ⟨Y, hY⟩ k • b k).val at hval
      rw [HermVec.val_sum] at hval
      have hYeq : Y = ∑ k, (b.repr ⟨Y, hY⟩ k : ℂ) • (b k).val := by
        conv_lhs => rw [hval]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (IsScalarTower.algebraMap_smul ℂ (b.repr ⟨Y, hY⟩ k) (b k).val).symm
      rw [hYeq]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [hexp]
    exact Submodule.add_mem _ (hmem_span ⟨hermitianPart_mem hX, isHermitian_hermitianPart X⟩)
      (Submodule.smul_mem _ Complex.I
        (hmem_span ⟨hermitianPart_mem (SMulMemClass.smul_mem (-Complex.I) hX),
          isHermitian_hermitianPart _⟩))

/-- Every `NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)` admits an orthonormal Hermitian basis of
cardinality `Module.finrank ℂ ℬ`. -/
theorem exists_orthonormalHermitianBasis (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) :
    ∃ B : Fin (Module.finrank ℂ ℬ) → Matrix ι ι ℂ, IsOrthonormalHermitianBasis ℬ B := by
  let : NormedAddCommGroup (HermVec ℬ) := (hermVecCore ℬ).toNormedAddCommGroup
  let : InnerProductSpace ℝ (HermVec ℬ) := InnerProductSpace.ofCore (hermVecCore ℬ).toCore
  have : FiniteDimensional ℝ (HermVec ℬ) := hermVec_finite ℬ
  let b := stdOrthonormalBasis ℝ (HermVec ℬ)
  let b' := b.reindex (finCongr (finrank_hermVec ℬ))
  exact ⟨fun k ↦ (b' k).val, basis_from_orthonormalBasis_hermVec ℬ b'⟩

/-- If `[Nonempty ι]` and `1 ∈ ℬ`, then `0 < Module.finrank ℂ ℬ`. -/
theorem finrank_pos_of_one_mem [DecidableEq ι] [Nonempty ι]
    {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)} (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ) :
    0 < Module.finrank ℂ ℬ := by
  rw [← finrank_toSubmodule_eq ℬ]
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨1, h1⟩, fun h ↦ by
    have := congrArg Subtype.val h
    exact one_ne_zero this⟩

/-- If `[Nonempty ι]` and `1 ∈ ℬ`, there is an orthonormal Hermitian basis of `ℬ` whose first
element is `(√|ι|)⁻¹ • 1`, and all remaining basis elements are traceless. -/
theorem exists_orthonormalHermitianBasis_one [DecidableEq ι] [Nonempty ι]
    (ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)) (h1 : (1 : Matrix ι ι ℂ) ∈ ℬ) :
    ∃ (B : Fin (Module.finrank ℂ ℬ) → Matrix ι ι ℂ)
      (hpos : 0 < Module.finrank ℂ ℬ),
      IsOrthonormalHermitianBasis ℬ B ∧
      B ⟨0, hpos⟩ = ((Real.sqrt (Fintype.card ι))⁻¹ : ℂ) • 1 ∧
      ∀ k : Fin (Module.finrank ℂ ℬ), k ≠ ⟨0, hpos⟩ → (B k).trace = 0 := by
  let : NormedAddCommGroup (HermVec ℬ) := (hermVecCore ℬ).toNormedAddCommGroup
  let : InnerProductSpace ℝ (HermVec ℬ) := InnerProductSpace.ofCore (hermVecCore ℬ).toCore
  have : FiniteDimensional ℝ (HermVec ℬ) := hermVec_finite ℬ
  have hpos : 0 < Module.finrank ℂ ℬ := finrank_pos_of_one_mem h1
  let c : ℝ := (Real.sqrt (Fintype.card ι))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  let u₀ : Matrix ι ι ℂ := (c : ℂ) • 1
  have hu₀_mem : u₀ ∈ ℬ ∧ u₀.IsHermitian := by
    refine ⟨SMulMemClass.smul_mem (c : ℂ) h1, ?_⟩
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  let e₀ : HermVec ℬ := ⟨u₀, hu₀_mem⟩
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [real_inner_self_eq_norm_sq e₀ |>.symm, hermVec_inner_eq]
      have htr : (u₀ * u₀).trace = 1 := by
        have hu : u₀ * u₀ = ((c * c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
          rw [show u₀ = (c : ℂ) • 1 from rfl, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
            smul_smul, Complex.ofReal_mul]
        rw [hu, trace_smul, trace_one, smul_eq_mul, ← Complex.ofReal_natCast,
          ← Complex.ofReal_mul]
        have hpos_card : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
        have hreal : (c * c) * (Fintype.card ι : ℝ) = 1 := by
          simp only [c]
          field_simp
          rw [Real.sq_sqrt hpos_card.le]
        rw [hreal, Complex.ofReal_one]
      rw [htr, Complex.one_re]
    nlinarith [norm_nonneg e₀]
  let idx0 : Fin (Module.finrank ℂ ℬ) := ⟨0, hpos⟩
  have horth : Orthonormal ℝ (({idx0} : Set (Fin (Module.finrank ℂ ℬ))).domRestrict
      (fun _ ↦ e₀)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = idx0 := by simpa using hi
    have hj0 : j = idx0 := by simpa using hj
    have hij : (⟨i, hi⟩ : ({idx0} : Set (Fin (Module.finrank ℂ ℬ)))) = ⟨j, hj⟩ :=
      Subtype.ext (hi0.trans hj0.symm)
    simp [hij, he₀_norm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_hermVec ℬ, Fintype.card_fin]) horth
  let B : Fin (Module.finrank ℂ ℬ) → Matrix ι ι ℂ := fun k ↦ (b k).val
  have hB : IsOrthonormalHermitianBasis ℬ B := basis_from_orthonormalBasis_hermVec ℬ b
  have hB0 : B ⟨0, hpos⟩ = ((Real.sqrt (Fintype.card ι))⁻¹ : ℂ) • 1 := by
    have h1 : B ⟨0, hpos⟩ = (c : ℂ) • 1 := congrArg HermVec.val (hb idx0 (Set.mem_singleton idx0))
    simpa [c, Complex.ofReal_inv, Complex.ofReal_natCast] using h1
  refine ⟨B, hpos, hB, hB0, fun k hk ↦ ?_⟩
  have h0 := hB.trace_mul idx0 k
  have hne : idx0 ≠ k := hk.symm
  simp only [hne, ↓reduceIte] at h0
  change (B ⟨0, hpos⟩ * B k).trace = 0 at h0
  rw [hB0, smul_mul_assoc, Matrix.one_mul, trace_smul, smul_eq_mul] at h0
  have hc0 : ((Real.sqrt (Fintype.card ι) : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne')
  exact (mul_eq_zero.mp h0).resolve_left hc0

end OrthonormalHermitianBasisExistence

/-! ### 7. Joint Numerical Range via Density Matrices -/

section JointNumericalRangeDensity

open scoped Matrix.Norms.L2Operator

/-- Real coordinate projection `ρ ↦ fun k ↦ ((ρ * B k).trace).re` on `Matrix ι ι ℂ`. -/
def coordProjMap {ι : Type*} [Fintype ι] {t : ℕ} (B : Fin t → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) : Fin t → ℝ :=
  fun k ↦ ((ρ * B k).trace).re

/-- Definitional unfolding of `coordProjMap`. -/
theorem coordProjMap_def {ι : Type*} [Fintype ι] {t : ℕ} (B : Fin t → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) :
    coordProjMap B ρ = fun k ↦ ((ρ * B k).trace).re := by rfl

@[simp, grind =]
theorem coordProjMap_apply {ι : Type*} [Fintype ι] {t : ℕ} (B : Fin t → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) (k : Fin t) :
    coordProjMap B ρ k = ((ρ * B k).trace).re := by rfl

/-- `coordProjMap B` as an `ℝ`-linear map `Matrix ι ι ℂ →ₗ[ℝ] (Fin t → ℝ)`. -/
def coordProjLinearMap {ι : Type*} [Fintype ι] {t : ℕ} (B : Fin t → Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℝ] (Fin t → ℝ) where
  toFun := coordProjMap B
  map_add' ρ₁ ρ₂ := by ext k; simp [add_mul, trace_add]
  map_smul' r ρ := by
    ext k
    change (((r • ρ) * B k).trace).re = r * ((ρ * B k).trace).re
    rw [← IsScalarTower.algebraMap_smul ℂ r ρ, smul_mul_assoc, trace_smul, smul_eq_mul,
      Complex.coe_algebraMap, ← Complex.real_smul, Complex.smul_re]
    rfl

@[simp, grind =]
theorem coordProjLinearMap_apply {ι : Type*} [Fintype ι] {t : ℕ} (B : Fin t → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) :
    coordProjLinearMap B ρ = coordProjMap B ρ := by rfl

/-- `coordProjMap B` as a continuous `ℝ`-linear map `Matrix ι ι ℂ →L[ℝ] (Fin t → ℝ)`. -/
def coordProjCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (B : Fin t → Matrix ι ι ℂ) : Matrix ι ι ℂ →L[ℝ] (Fin t → ℝ) :=
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  (coordProjLinearMap B).toContinuousLinearMap

@[simp, grind =]
theorem coordProjCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (B : Fin t → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :
    coordProjCLM B ρ = coordProjMap B ρ := by rfl

/-- The algebraic joint numerical range via density matrices:
`{w : Fin t → ℝ | ∃ ρ ∈ densityMatrices ι, ∀ k, ((ρ * A k).trace).re = w k}`. -/
def jointNumericalRangeDensity {ι : Type*} [Fintype ι] {t : ℕ}
    (A : Fin t → Matrix ι ι ℂ) : Set (Fin t → ℝ) :=
  {w | ∃ ρ ∈ densityMatrices ι, ∀ k, ((ρ * A k).trace).re = w k}

/-- Definitional unfolding of `jointNumericalRangeDensity`. -/
theorem jointNumericalRangeDensity_def {ι : Type*} [Fintype ι] {t : ℕ}
    (A : Fin t → Matrix ι ι ℂ) :
    jointNumericalRangeDensity A =
      {w | ∃ ρ ∈ densityMatrices ι, ∀ k, ((ρ * A k).trace).re = w k} := by rfl

@[simp, grind =]
theorem mem_jointNumericalRangeDensity_iff {ι : Type*} [Fintype ι] {t : ℕ}
    {A : Fin t → Matrix ι ι ℂ} {w : Fin t → ℝ} :
    w ∈ jointNumericalRangeDensity A ↔
      ∃ ρ ∈ densityMatrices ι, ∀ k, ((ρ * A k).trace).re = w k := by rfl

theorem jointNumericalRangeDensity_eq_image {ι : Type*} [Fintype ι] {t : ℕ}
    (A : Fin t → Matrix ι ι ℂ) :
    jointNumericalRangeDensity A = coordProjLinearMap A '' densityMatrices ι := by
  ext w
  simp [mem_jointNumericalRangeDensity_iff, funext_iff]

/-- `jointNumericalRangeDensity A` is convex. -/
theorem convex_jointNumericalRangeDensity {ι : Type*} [Fintype ι] {t : ℕ}
    (A : Fin t → Matrix ι ι ℂ) :
    Convex ℝ (jointNumericalRangeDensity A) := by
  rw [jointNumericalRangeDensity_eq_image]
  exact (convex_densityMatrices ι).linear_image (coordProjLinearMap A)

/-- `jointNumericalRangeDensity A` is compact. -/
theorem isCompact_jointNumericalRangeDensity {ι : Type*} [Fintype ι] {t : ℕ}
    (A : Fin t → Matrix ι ι ℂ) :
    IsCompact (jointNumericalRangeDensity A) := by
  classical
  have heq : jointNumericalRangeDensity A = coordProjCLM A '' densityMatrices ι := by
    ext w
    simp [mem_jointNumericalRangeDensity_iff, funext_iff]
  rw [heq]
  exact (isCompact_densityMatrices ι).image (coordProjCLM A).continuous

/-- The density-matrix joint numerical range equals the convex hull of the Hermitian joint
numerical range `Matrix.hermitianJointNumericalRange`. -/
theorem jointNumericalRangeDensity_eq_convexHull_hermitianJointNumericalRange
    {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ} (A : Fin t → Matrix ι ι ℂ) :
    jointNumericalRangeDensity A = convexHull ℝ (hermitianJointNumericalRange A) := by
  apply le_antisymm
  · rintro w ⟨ρ, hρ, hw⟩
    have hρS : ρ ∈ subspaceDensityMatrices (⊤ : Submodule ℂ (EuclideanSpace ℂ ι)) := ⟨hρ, le_top⟩
    obtain ⟨b, lam, hlam_nonneg, hlam_sum, hdecomp⟩ :=
      exists_orthonormalBasis_spectral_subspaceDensityMatrices hρS
    have hw_eq : w = ∑ i, lam i • coordProjMap A (rankOneDensity (b i : EuclideanSpace ℂ ι)) := by
      ext k
      rw [← hw k, hdecomp, Finset.sum_mul, trace_sum, Complex.re_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordProjMap_apply, smul_mul_assoc,
        trace_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.real_smul, Complex.smul_re, smul_eq_mul]
    rw [hw_eq]
    refine (convex_convexHull ℝ (hermitianJointNumericalRange A)).sum_mem
      (fun i _ ↦ hlam_nonneg i) hlam_sum fun i _ ↦ subset_convexHull ℝ _ ?_
    rw [mem_hermitianJointNumericalRange_iff]
    refine ⟨(b i : EuclideanSpace ℂ ι), b.norm_eq_one i, fun k ↦ ?_⟩
    exact (re_trace_rankOneDensity_mul (b i : EuclideanSpace ℂ ι) (A k)).symm
  · refine convexHull_min ?_ (convex_jointNumericalRangeDensity A)
    intro w hw
    rw [mem_hermitianJointNumericalRange_iff] at hw
    obtain ⟨v, hv, hw⟩ := hw
    refine ⟨rankOneDensity v, rankOneDensity_mem_densityMatrices hv, fun k ↦ ?_⟩
    exact (re_trace_rankOneDensity_mul v (A k)).trans (hw k)

end JointNumericalRangeDensity

/-! ### 8. Moment of a Subspace and Change of Basis -/

section SubspaceMomentAndBasisChange

variable {ι : Type*} [Fintype ι] {t : ℕ}

/-- The moment `m_{S, 𝔹}` of a subspace `S` with respect to `B : Fin t → Matrix ι ι ℂ`
(Definition 1): the union over all orthonormal bases `{v_i}` of `S` of the convex hulls of
`{coordProjMap B (rankOneDensity v_i)}`. -/
def subspaceMoment (S : Submodule ℂ (EuclideanSpace ℂ ι))
    (B : Fin t → Matrix ι ι ℂ) : Set (Fin t → ℝ) :=
  ⋃ (b : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S),
    convexHull ℝ (Set.range fun i ↦ coordProjMap B (rankOneDensity (b i : EuclideanSpace ℂ ι)))

/-- Definitional unfolding of `subspaceMoment`. -/
theorem subspaceMoment_def (S : Submodule ℂ (EuclideanSpace ℂ ι)) (B : Fin t → Matrix ι ι ℂ) :
    subspaceMoment S B = ⋃ (b : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S),
      convexHull ℝ (Set.range fun i ↦
        coordProjMap B (rankOneDensity (b i : EuclideanSpace ℂ ι))) := by rfl

@[simp, grind =]
theorem mem_subspaceMoment_iff {S : Submodule ℂ (EuclideanSpace ℂ ι)}
    {B : Fin t → Matrix ι ι ℂ} {w : Fin t → ℝ} :
    w ∈ subspaceMoment S B ↔
      ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ S)) ℂ S),
        w ∈ convexHull ℝ (Set.range fun i ↦
          coordProjMap B (rankOneDensity (b i : EuclideanSpace ℂ ι))) :=
  Set.mem_iUnion

/-- Change-of-basis matrix `C_{𝔼, 𝔹}` with `(k, i)`-entry `Re tr(B k * E i)`. -/
def basisChangeMatrix (E B : Fin t → Matrix ι ι ℂ) : Matrix (Fin t) (Fin t) ℝ :=
  Matrix.of fun k i ↦ ((B k * E i).trace).re

/-- Definitional unfolding of `basisChangeMatrix`. -/
theorem basisChangeMatrix_def (E B : Fin t → Matrix ι ι ℂ) :
    basisChangeMatrix E B = Matrix.of fun k i ↦ ((B k * E i).trace).re := by rfl

@[simp, grind =]
theorem basisChangeMatrix_apply (E B : Fin t → Matrix ι ι ℂ) (k i : Fin t) :
    basisChangeMatrix E B k i = ((B k * E i).trace).re := by rfl

/-- The change-of-basis matrix between two orthonormal Hermitian bases of `ℬ` is orthogonal. -/
theorem basisChangeMatrix_mem_orthogonalGroup {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)}
    {E B : Fin t → Matrix ι ι ℂ}
    (hE : IsOrthonormalHermitianBasis ℬ E) (hB : IsOrthonormalHermitianBasis ℬ B) :
    basisChangeMatrix E B ∈ Matrix.orthogonalGroup (Fin t) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext j k
  have hBj : B j = ∑ i, (basisChangeMatrix E B j i : ℂ) • E i :=
    eq_sum_re_trace_mul_of_isOrthonormalHermitianBasis hE (hB.mem j) (hB.isHermitian j)
  have hBk : B k = ∑ l, (basisChangeMatrix E B k l : ℂ) • E l :=
    eq_sum_re_trace_mul_of_isOrthonormalHermitianBasis hE (hB.mem k) (hB.isHermitian k)
  have htr : (B j * B k).trace =
      ((∑ i, basisChangeMatrix E B j i * basisChangeMatrix E B k i : ℝ) : ℂ) := by
    conv_lhs => rw [hBj, hBk]
    simp only [Finset.sum_mul, Finset.mul_sum, trace_sum, smul_mul_assoc, mul_smul_comm,
      trace_smul, smul_eq_mul, hE.trace_mul, mul_ite, mul_one, mul_zero, Complex.ofReal_sum,
      Complex.ofReal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hB.trace_mul j k] at htr
  have hre := congrArg Complex.re htr
  simp only [Complex.ofReal_re, apply_ite Complex.re, Complex.one_re, Complex.zero_re] at hre
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  exact hre.symm

/-- Change of basis for the coordinate projection map `coordProjMap`. -/
theorem coordProjMap_eq_mulVec_basisChangeMatrix {ℬ : NonUnitalStarSubalgebra ℂ (Matrix ι ι ℂ)}
    {E B : Fin t → Matrix ι ι ℂ}
    (hE : IsOrthonormalHermitianBasis ℬ E) (hB : IsOrthonormalHermitianBasis ℬ B)
    (ρ : Matrix ι ι ℂ) :
    coordProjMap B ρ = basisChangeMatrix E B *ᵥ coordProjMap E ρ := by
  ext k
  have hBk : B k = ∑ i, (basisChangeMatrix E B k i : ℂ) • E i :=
    eq_sum_re_trace_mul_of_isOrthonormalHermitianBasis hE (hB.mem k) (hB.isHermitian k)
  rw [coordProjMap_apply, hBk, Finset.mul_sum, trace_sum, Complex.re_sum]
  simp only [mul_smul_comm, trace_smul, smul_eq_mul, mulVec, dotProduct, basisChangeMatrix_apply,
    coordProjMap_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end SubspaceMomentAndBasisChange

end Papers.arxiv_2604_16041

end
