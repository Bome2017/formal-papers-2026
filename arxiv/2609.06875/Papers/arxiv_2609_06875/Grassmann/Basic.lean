module

/-
Source paper attribution (adapted work):
This Lean 4 module is an AI-generated formalization adapted from
Sarang Sutavani and Umesh Vaidya,
"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems",
arXiv:2609.06875 (v1, 2026), https://arxiv.org/abs/2609.06875v1.
Copyright © 2026 Sarang Sutavani, Umesh Vaidya; licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranties (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2609_06875/README.md.
-/

public import PaperLib.Topology.Grassmannian.PrincipalOrbit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Papers.arxiv_2609_06875.Defs
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
public import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine
public import TauCeti.Analysis.InnerProductSpace.Projection.PrincipalAngle

/-!
# Grassmannian Distances Between Subspaces — Core Definitions and Invariance

This module formalizes Section III (`\label{sec:grassmann}`, Eqs.
`\label{eq:svd_principal_angles}`–`\label{eq:procrustes_distance}`) of Sutavani and Vaidya,
*"A Data-Driven Koopman-Behavioral Distance for Nonlinear Dynamical Systems"*
(`arXiv:2609.06875v1`).

Given subspaces `U, V` of a finite-dimensional real inner product space `F` with dimensions
`k = finrank ℝ U`, `ℓ = finrank ℝ V`, and `p = min(k, ℓ)`, we define the principal cosines
`σ_i = cos θ_i` (`principalAngleCos`), the principal angles `θ_i = arccos σ_i ∈ [0, π / 2]`
(`principalAngle`), and the three Grassmannian distances incorporating the dimension discrepancy
`|k - ℓ|`:

* `chordalDistance` (Eq. `\label{eq:chordal_distance}`),
* `geodesicDistance` (Eq. `\label{eq:geodesic_distance}`),
* `procrustesDistance` (Eq. `\label{eq:procrustes_distance}`),

unified by `grassmannDistance`. We prove the overlap-SVD characterization, reversed-index
principal-sine identities (reusing `PaperLib.Topology.Grassmannian.PrincipalOrbit`), spectral
`sin Θ` identification `‖U.sinThetaMap V‖ = sin θ_{r-1}`, mutual comparisons, monotonicity in
principal angles on equal-dimension subspaces, identity of indiscernibles (`d_⋆(U, V) = 0 ↔
U = V`), and invariance under linear isometries and orthogonal coordinate changes.

All declarations reside in `namespace Papers.arxiv_2609_06875`.
-/

public section

namespace Papers.arxiv_2609_06875

open Module
open scoped InnerProductSpace Matrix

/-! ### 1. Dimension Parameters and Orthonormal Spanning Frames -/

section DimensionParams

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F']

/-- The overlap rank `p = min(k, ℓ)` of two subspaces `U, V ⊆ F` with `k = finrank ℝ U` and
`ℓ = finrank ℝ V` (Section III, line 202). -/
noncomputable def minSubspaceDim (U V : Submodule ℝ F) : ℕ :=
  min (Module.finrank ℝ U) (Module.finrank ℝ V)

/-- Definitional expansion of `minSubspaceDim`. -/
theorem minSubspaceDim_def (U V : Submodule ℝ F) :
    minSubspaceDim U V = min (Module.finrank ℝ U) (Module.finrank ℝ V) :=
  (rfl)

/-- `minSubspaceDim` of a subspace with itself is its dimension. -/
@[simp, grind =]
theorem minSubspaceDim_self (U : Submodule ℝ F) :
    minSubspaceDim U U = Module.finrank ℝ U :=
  min_self _

/-- `minSubspaceDim` is symmetric in the two subspaces. -/
theorem minSubspaceDim_comm (U V : Submodule ℝ F) :
    minSubspaceDim U V = minSubspaceDim V U :=
  min_comm _ _

/-- When `finrank ℝ U = finrank ℝ V`, `minSubspaceDim U V = finrank ℝ U`. -/
theorem minSubspaceDim_eq_left_of_finrank_eq {U V : Submodule ℝ F}
    (h : Module.finrank ℝ U = Module.finrank ℝ V) :
    minSubspaceDim U V = Module.finrank ℝ U := by
  rw [minSubspaceDim_def, h, min_self]

/-- The dimension discrepancy `|k - ℓ|` between subspaces `U, V ⊆ F` of dimensions
`k = finrank ℝ U` and `ℓ = finrank ℝ V`
(Eqs. `\label{eq:chordal_distance}`–`\label{eq:procrustes_distance}`). -/
noncomputable def dimDiscrepancy (U V : Submodule ℝ F) : ℝ :=
  |(Module.finrank ℝ U : ℝ) - (Module.finrank ℝ V : ℝ)|

/-- Definitional expansion of `dimDiscrepancy`. -/
theorem dimDiscrepancy_def (U V : Submodule ℝ F) :
    dimDiscrepancy U V = |(Module.finrank ℝ U : ℝ) - (Module.finrank ℝ V : ℝ)| :=
  (rfl)

/-- The dimension discrepancy `|k - ℓ|` is nonnegative. -/
theorem dimDiscrepancy_nonneg (U V : Submodule ℝ F) : 0 ≤ dimDiscrepancy U V :=
  abs_nonneg _

/-- The dimension discrepancy of a subspace with itself is zero. -/
@[simp, grind =]
theorem dimDiscrepancy_self (U : Submodule ℝ F) : dimDiscrepancy U U = 0 := by
  simp [dimDiscrepancy]

/-- The dimension discrepancy is symmetric in `U` and `V`. -/
theorem dimDiscrepancy_comm (U V : Submodule ℝ F) :
    dimDiscrepancy U V = dimDiscrepancy V U :=
  abs_sub_comm _ _

/-- The dimension discrepancy vanishes if and only if `U` and `V` have equal dimension. -/
@[simp, grind =]
theorem dimDiscrepancy_eq_zero_iff {U V : Submodule ℝ F} :
    dimDiscrepancy U V = 0 ↔ Module.finrank ℝ U = Module.finrank ℝ V := by
  rw [dimDiscrepancy_def, abs_eq_zero, sub_eq_zero, Nat.cast_inj]

/-- When `finrank ℝ U = finrank ℝ V`, `dimDiscrepancy U V = 0`. -/
theorem dimDiscrepancy_eq_zero_of_finrank_eq {U V : Submodule ℝ F}
    (h : Module.finrank ℝ U = Module.finrank ℝ V) :
    dimDiscrepancy U V = 0 :=
  dimDiscrepancy_eq_zero_iff.mpr h

/-- Mapping subspaces along a linear isometry `Φ : F →ₗᵢ[ℝ] F'` preserves their dimensions. -/
theorem finrank_map_linearIsometry (Φ : F →ₗᵢ[ℝ] F') (U : Submodule ℝ F) :
    Module.finrank ℝ (U.map Φ.toLinearMap) = Module.finrank ℝ U :=
  (U.equivMapOfInjective Φ.toLinearMap Φ.injective).finrank_eq.symm

/-- Mapping subspaces along a linear isometry `Φ : F →ₗᵢ[ℝ] F'` preserves `minSubspaceDim`. -/
@[simp, grind =]
theorem minSubspaceDim_map_linearIsometry (Φ : F →ₗᵢ[ℝ] F') (U V : Submodule ℝ F) :
    minSubspaceDim (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) = minSubspaceDim U V := by
  simp [minSubspaceDim_def, finrank_map_linearIsometry]

/-- Mapping subspaces along a linear isometry `Φ : F →ₗᵢ[ℝ] F'` preserves `dimDiscrepancy`. -/
@[simp, grind =]
theorem dimDiscrepancy_map_linearIsometry (Φ : F →ₗᵢ[ℝ] F') (U V : Submodule ℝ F) :
    dimDiscrepancy (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) = dimDiscrepancy U V := by
  simp [dimDiscrepancy_def, finrank_map_linearIsometry]

end DimensionParams

section FiniteDimensional

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every subspace `U ⊆ F` of dimension `r` admits an orthonormal spanning family
`u : Fin r → F`. -/
theorem exists_orthonormal_span_eq (U : Submodule ℝ F) {r : ℕ}
    (hU : Module.finrank ℝ U = r) :
    ∃ u : Fin r → F, Orthonormal ℝ u ∧ Submodule.span ℝ (Set.range u) = U := by
  let b := (stdOrthonormalBasis ℝ U).reindex (finCongr hU)
  refine ⟨fun i ↦ U.subtype (b i), b.orthonormal.comp_linearIsometry U.subtypeₗᵢ, ?_⟩
  have hrange : Set.range (fun i : Fin r ↦ U.subtype (b i)) = U.subtype '' Set.range b :=
    Set.range_comp U.subtype b
  rw [hrange, ← Submodule.map_span, ← b.coe_toBasis, b.toBasis.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-! ### 2. Principal Cosines and Principal Angles -/

/-- The `i`-th principal cosine `σ_i = cos θ_i` between subspaces `U, V ⊆ F`
(Eq. `\label{eq:svd_principal_angles}`), indexed `0`-based and padded with zeros beyond
`minSubspaceDim U V`. -/
noncomputable def principalAngleCos (U V : Submodule ℝ F) (i : ℕ) : ℝ :=
  U.principalCosines V i

/-- Definitional expansion of `principalAngleCos`. -/
theorem principalAngleCos_def (U V : Submodule ℝ F) (i : ℕ) :
    principalAngleCos U V i = U.principalCosines V i :=
  (rfl)

/-- The `i`-th principal angle `θ_i = arccos σ_i ∈ [0, π / 2]` between subspaces `U, V ⊆ F`
(Eq. `\label{eq:principal_angles}`). -/
noncomputable def principalAngle (U V : Submodule ℝ F) (i : ℕ) : ℝ :=
  Real.arccos (U.principalCosines V i)

/-- Definitional expansion of `principalAngle`. -/
theorem principalAngle_def (U V : Submodule ℝ F) (i : ℕ) :
    principalAngle U V i = Real.arccos (U.principalCosines V i) :=
  (rfl)

/-- **Eq.: Overlap-SVD characterization of principal cosines.**
For any finite orthonormal families `u : ι → F` spanning `U` and `v : κ → F` spanning `V`, the
principal cosines `principalAngleCos U V` are the singular values of the overlap operator
`Uᵀ V = TauCeti.overlapOperator ℝ u v`. -/
theorem principalAngleCos_eq_singularValues_overlap {ι κ : Type*} [Fintype ι] [Fintype κ]
    {U V : Submodule ℝ F} {u : ι → F} {v : κ → F}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hU : Submodule.span ℝ (Set.range u) = U) (hV : Submodule.span ℝ (Set.range v) = V) :
    principalAngleCos U V = (TauCeti.overlapOperator ℝ u v).singularValues := by
  ext i
  rw [principalAngleCos_def, hu.principalCosines_eq_cosPrincipalAngles hv hU hV,
    TauCeti.cosPrincipalAngles_def]

/-- Pointwise overlap-SVD formula for `principalAngleCos U V i`
(Eq. `\label{eq:svd_principal_angles}`). -/
theorem principalAngleCos_apply_eq_singularValues_overlap {ι κ : Type*} [Fintype ι] [Fintype κ]
    {U V : Submodule ℝ F} {u : ι → F} {v : κ → F}
    (hu : Orthonormal ℝ u) (hv : Orthonormal ℝ v)
    (hU : Submodule.span ℝ (Set.range u) = U) (hV : Submodule.span ℝ (Set.range v) = V) (i : ℕ) :
    principalAngleCos U V i = (TauCeti.overlapOperator ℝ u v).singularValues i :=
  congrFun (principalAngleCos_eq_singularValues_overlap hu hv hU hV) i

/-- **Eq.: Matrix overlap-SVD characterization.**
For orthonormal column matrices `U ∈ ℝ^{d × k}` (`Uᵀ U = I_k`) and `V ∈ ℝ^{d × ℓ}` (`Vᵀ V = I_ℓ`),
the principal cosines between `col(U)` and `col(V)` equal the singular values of `Uᵀ V`. -/
theorem principalAngleCos_eq_singularValues_transpose_mul {d k ℓ : ℕ}
    {U : Matrix (Fin d) (Fin k) ℝ} {V : Matrix (Fin d) (Fin ℓ) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    principalAngleCos
      (Submodule.span ℝ
        (Set.range fun j : Fin k ↦ (WithLp.toLp 2 (U.col j) : EuclideanSpace ℝ (Fin d))))
      (Submodule.span ℝ
        (Set.range fun j : Fin ℓ ↦ (WithLp.toLp 2 (V.col j) : EuclideanSpace ℝ (Fin d)))) =
      (Uᵀ * V).toEuclideanLin.singularValues := by
  let u : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦ WithLp.toLp 2 (U.col j)
  let v : Fin ℓ → EuclideanSpace ℝ (Fin d) := fun j ↦ WithLp.toLp 2 (V.col j)
  have hu : Orthonormal ℝ u :=
    TauCeti.finiteGrassmannian.orthonormal_col_of_conjTranspose_mul_self (by simpa using hU)
  have hv : Orthonormal ℝ v :=
    TauCeti.finiteGrassmannian.orthonormal_col_of_conjTranspose_mul_self (by simpa using hV)
  rw [principalAngleCos_eq_singularValues_overlap hu hv rfl rfl]
  have hop : TauCeti.overlapOperator ℝ u v = (Uᵀ * V).toEuclideanLin := by
    ext w i
    change TauCeti.overlapOperator ℝ u v w i = ((Uᵀ * V) *ᵥ w.ofLp) i
    rw [TauCeti.overlapOperator_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [u, v, Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  rw [hop]

/-- Every principal cosine is nonnegative: `0 ≤ σ_i` (Eq. `\label{eq:svd_principal_angles}`). -/
theorem principalAngleCos_nonneg (U V : Submodule ℝ F) (i : ℕ) :
    0 ≤ principalAngleCos U V i :=
  U.principalCosines_nonneg V i

/-- Every principal cosine is at most `1`: `σ_i ≤ 1` (Eq. `\label{eq:svd_principal_angles}`). -/
theorem principalAngleCos_le_one (U V : Submodule ℝ F) (i : ℕ) :
    principalAngleCos U V i ≤ 1 :=
  U.principalCosines_le_one V i

/-- Every squared principal cosine is at most `1`: `σ_i² ≤ 1`. -/
theorem sq_principalAngleCos_le_one (U V : Submodule ℝ F) (i : ℕ) :
    principalAngleCos U V i ^ 2 ≤ 1 :=
  pow_le_one₀ (principalAngleCos_nonneg U V i) (principalAngleCos_le_one U V i)

/-- The principal cosines are listed in nonincreasing order:
`1 ≥ σ_0 ≥ σ_1 ≥ ⋯ ≥ 0` (Eq. `\label{eq:svd_principal_angles}`). -/
theorem principalAngleCos_antitone (U V : Submodule ℝ F) :
    Antitone (principalAngleCos U V) :=
  U.principalCosines_antitone V

/-- The principal cosines are symmetric in `U` and `V`. -/
theorem principalAngleCos_comm (U V : Submodule ℝ F) (i : ℕ) :
    principalAngleCos U V i = principalAngleCos V U i := by
  rw [principalAngleCos_def, principalAngleCos_def, U.principalCosines_comm V]

/-- The principal cosines vanish at indices `i ≥ min(dim U, dim V)`. -/
theorem principalAngleCos_of_minSubspaceDim_le {U V : Submodule ℝ F} {i : ℕ}
    (hi : minSubspaceDim U V ≤ i) :
    principalAngleCos U V i = 0 := by
  rw [minSubspaceDim_def, min_le_iff] at hi
  rcases hi with hU | hV
  · exact U.principalCosines_of_finrank_le V hU
  · rw [principalAngleCos_comm]
    exact V.principalCosines_of_finrank_le U hV

/-- For `i < dim U`, the `i`-th principal cosine of `U` with itself is `1`. -/
theorem principalAngleCos_self_of_lt {U : Submodule ℝ F} {i : ℕ}
    (hi : i < Module.finrank ℝ U) :
    principalAngleCos U U i = 1 := by
  obtain ⟨u, hu, hU⟩ := exists_orthonormal_span_eq U rfl
  rw [principalAngleCos_apply_eq_singularValues_overlap hu hu hU hU,
    ← TauCeti.cosPrincipalAngles_def hu hu]
  exact TauCeti.cosPrincipalAngles_self_of_lt hu (by simpa using hi)

/-- **Eq.:** `cos θ_i = σ_i`. -/
@[simp, grind =]
theorem cos_principalAngle (U V : Submodule ℝ F) (i : ℕ) :
    Real.cos (principalAngle U V i) = principalAngleCos U V i :=
  Real.cos_arccos (by linarith [U.principalCosines_nonneg V i]) (U.principalCosines_le_one V i)

/-- Every principal angle is nonnegative: `0 ≤ θ_i`. -/
theorem principalAngle_nonneg (U V : Submodule ℝ F) (i : ℕ) :
    0 ≤ principalAngle U V i :=
  Real.arccos_nonneg _

/-- Every principal angle is at most `π / 2`: `θ_i ≤ π / 2`. -/
theorem principalAngle_le_pi_div_two (U V : Submodule ℝ F) (i : ℕ) :
    principalAngle U V i ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (principalAngleCos_nonneg U V i)

/-- The principal angles form a nondecreasing sequence `0 ≤ θ_0 ≤ θ_1 ≤ ⋯ ≤ π / 2`. -/
theorem principalAngle_monotone (U V : Submodule ℝ F) :
    Monotone (principalAngle U V) :=
  fun _ _ hij ↦ Real.arccos_le_arccos (principalAngleCos_antitone U V hij)

/-- The principal angles are symmetric in `U` and `V`. -/
theorem principalAngle_comm (U V : Submodule ℝ F) (i : ℕ) :
    principalAngle U V i = principalAngle V U i := by
  rw [principalAngle_def, principalAngle_def, U.principalCosines_comm V]

/-- For `i < dim U`, the `i`-th principal angle of `U` with itself is `0`. -/
@[simp, grind =]
theorem principalAngle_self_of_lt {U : Submodule ℝ F} {i : ℕ}
    (hi : i < Module.finrank ℝ U) :
    principalAngle U U i = 0 := by
  rw [principalAngle_def, ← principalAngleCos_def, principalAngleCos_self_of_lt hi,
    Real.arccos_one]

/-- Explicit radical formula `sin θ_i = √(1 - σ_i²)`. -/
theorem sin_principalAngle (U V : Submodule ℝ F) (i : ℕ) :
    Real.sin (principalAngle U V i) = √(1 - principalAngleCos U V i ^ 2) :=
  Real.sin_arccos _

/-- The sine of every principal angle is nonnegative: `0 ≤ sin θ_i`. -/
theorem sin_principalAngle_nonneg (U V : Submodule ℝ F) (i : ℕ) :
    0 ≤ Real.sin (principalAngle U V i) := by
  rw [sin_principalAngle]
  exact Real.sqrt_nonneg _

/-- Pythagorean identity `sin² θ_i = 1 - σ_i²` for the `i`-th principal angle. -/
theorem sin_principalAngle_sq (U V : Submodule ℝ F) (i : ℕ) :
    Real.sin (principalAngle U V i) ^ 2 = 1 - principalAngleCos U V i ^ 2 := by
  rw [sin_principalAngle,
    Real.sq_sqrt (sub_nonneg.mpr (sq_principalAngleCos_le_one U V i))]

/-- Half-angle identity `2 sin²(θ_i / 2) = 1 - σ_i` connecting the Procrustes summand in
Eq. to the principal cosine `σ_i = cos θ_i`. -/
theorem two_mul_sin_half_principalAngle_sq (U V : Submodule ℝ F) (i : ℕ) :
    2 * Real.sin (principalAngle U V i / 2) ^ 2 = 1 - principalAngleCos U V i := by
  have hcos : Real.cos (principalAngle U V i) =
      1 - 2 * Real.sin (principalAngle U V i / 2) ^ 2 := by
    have h2 : principalAngle U V i = 2 * (principalAngle U V i / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    have hsq := Real.sin_sq_add_cos_sq (principalAngle U V i / 2)
    linarith
  linarith [cos_principalAngle U V i]

/-- Half-angle sine nonnegativity `0 ≤ sin(θ_i / 2)`. -/
theorem sin_half_principalAngle_nonneg (U V : Submodule ℝ F) (i : ℕ) :
    0 ≤ Real.sin (principalAngle U V i / 2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [principalAngle_nonneg U V i])
    (by linarith [principalAngle_le_pi_div_two U V i, Real.pi_pos])

/-! ### 3. Reversed-Index Bridge Between Principal Cosines and Principal Sines -/

/-- For any subspaces `U, V ⊆ F` and any index `i < finrank ℝ U`, the squared principal cosine
`σ_i²` and the reversed-index squared principal sine `(U.principalSines V (finrank ℝ U - 1 - i))²`
sum to `1`. -/
theorem sq_principalSines_rev_eq_one_sub_sq_principalAngleCos (U V : Submodule ℝ F) {i : ℕ}
    (hi : i < Module.finrank ℝ U) :
    U.principalSines V (Module.finrank ℝ U - 1 - i) ^ 2 =
      1 - principalAngleCos U V i ^ 2 := by
  have h := U.sq_principalCosines_add_sq_principalSines_sub V hi
  rw [principalAngleCos_def]
  linarith

/-- For `i < finrank ℝ U`, `sin θ_i = U.principalSines V (finrank ℝ U - 1 - i)`. -/
theorem sin_principalAngle_eq_principalSines_rev (U V : Submodule ℝ F) {i : ℕ}
    (hi : i < Module.finrank ℝ U) :
    Real.sin (principalAngle U V i) = U.principalSines V (Module.finrank ℝ U - 1 - i) :=
  U.sin_arccos_principalCosines V hi

/-- For `i < finrank ℝ U`, `principalAngle U V i = U.principalAngles V (finrank ℝ U - 1 - i)`. -/
theorem principalAngle_eq_principalAngles_rev (U V : Submodule ℝ F) {i : ℕ}
    (hi : i < Module.finrank ℝ U) :
    principalAngle U V i = U.principalAngles V (Module.finrank ℝ U - 1 - i) :=
  (U.principalAngles_sub_eq_arccos_principalCosines V hi).symm

/-- For `i < finrank ℝ U`, `sin θ_i` is bounded by the spectral sine-theta operator norm
`‖U.sinThetaMap V‖`. -/
theorem sin_principalAngle_le_norm_sinThetaMap (U V : Submodule ℝ F) {i : ℕ}
    (hi : i < Module.finrank ℝ U) :
    Real.sin (principalAngle U V i) ≤ ‖U.sinThetaMap V‖ := by
  rw [sin_principalAngle_eq_principalSines_rev U V hi, U.norm_sinThetaMap V,
    ← U.principalSines_zero V]
  exact U.principalSines_antitone V (Nat.zero_le _)

/-- When `U` has positive dimension `r > 0`, the spectral norm `‖U.sinThetaMap V‖` coincides with
the largest principal sine `sin θ_{r-1}` (identifying `‖sin Θ(U, V)‖₂` in Eq.
`\label{eq:sin_theta_robustness}`). -/
theorem norm_sinThetaMap_eq_sin_principalAngle_last (U V : Submodule ℝ F) {r : ℕ}
    (hU : Module.finrank ℝ U = r) (hr : 0 < r) :
    ‖U.sinThetaMap V‖ = Real.sin (principalAngle U V (r - 1)) := by
  have hlt : r - 1 < Module.finrank ℝ U := by omega
  rw [sin_principalAngle_eq_principalSines_rev U V hlt, hU, Nat.sub_self,
    U.principalSines_zero V, U.norm_sinThetaMap V]

/-- **Eq.: Spectral norm of `diag(sin θ_0, …, sin θ_{r-1})`.**
For a positive-dimensional subspace `U` of dimension `r > 0`, the Euclidean operator norm of
`diag(sin θ_0, …, sin θ_{r-1})` coincides with `‖U.sinThetaMap V‖`. -/
theorem opNorm_diagonal_sin_principalAngle_eq_norm_sinThetaMap (U V : Submodule ℝ F) {r : ℕ}
    (hU : Module.finrank ℝ U = r) (hr : 0 < r) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal (fun i : Fin r ↦ Real.sin (principalAngle U V i)))‖ =
      ‖U.sinThetaMap V‖ := by
  rw [norm_sinThetaMap_eq_sin_principalAngle_last U V hU hr]
  set D : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.diagonal (fun i : Fin r ↦ Real.sin (principalAngle U V i))
  set T : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) D
  set s : ℝ := Real.sin (principalAngle U V (r - 1))
  have hs_nonneg : 0 ≤ s := sin_principalAngle_nonneg U V (r - 1)
  have hdiag_apply : ∀ (x : EuclideanSpace ℝ (Fin r)) (i : Fin r),
      T x i = Real.sin (principalAngle U V i) * x i := by
    intro x i
    simp [T, D, Matrix.mulVec_diagonal]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound T hs_nonneg fun x ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg hs_nonneg (norm_nonneg x))
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hdiag_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.norm_eq_abs, sq_abs]
    have hsin_le : Real.sin (principalAngle U V i) ≤ s :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [principalAngle_nonneg U V i, Real.pi_pos])
        (principalAngle_le_pi_div_two U V (r - 1))
        (principalAngle_monotone U V (Nat.le_pred_of_lt i.2))
    have hsq_le : Real.sin (principalAngle U V i) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (sin_principalAngle_nonneg U V i) hsin_le 2
    exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
  · let i₀ : Fin r := ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
    let e : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single i₀ (1 : ℝ)
    have he_norm : ‖e‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin r)).1 i₀
    have hTe_i₀ : T e i₀ = s := by
      simp [hdiag_apply, e, i₀, s]
    calc
      s = |T e i₀| := by rw [hTe_i₀, abs_of_nonneg hs_nonneg]
      _ = ‖T e i₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖T e‖ := PiLp.norm_apply_le (T e) i₀
      _ ≤ ‖T‖ * ‖e‖ := T.le_opNorm e
      _ = ‖T‖ := by rw [he_norm, mul_one]

/-! ### 4. Chordal, Geodesic, and Procrustes Distances -/

/-- **Chordal Grassmannian distance** (Eq. `\label{eq:chordal_distance}`):
`d_ch(U, V) = (|k - ℓ| + ∑_{i < p} sin² θ_i)^(1/2)`. -/
noncomputable def chordalDistance (U V : Submodule ℝ F) : ℝ :=
  √(dimDiscrepancy U V +
    ∑ i ∈ Finset.range (minSubspaceDim U V), Real.sin (principalAngle U V i) ^ 2)

/-- Definitional formula for `chordalDistance` (Eq. `\label{eq:chordal_distance}`). -/
theorem chordalDistance_def (U V : Submodule ℝ F) :
    chordalDistance U V =
      √(dimDiscrepancy U V +
        ∑ i ∈ Finset.range (minSubspaceDim U V), Real.sin (principalAngle U V i) ^ 2) :=
  (rfl)

/-- **Geodesic Grassmannian distance** (Eq. `\label{eq:geodesic_distance}`):
`d_geo(U, V) = ((π / 2)² |k - ℓ| + ∑_{i < p} θ_i²)^(1/2)`. -/
noncomputable def geodesicDistance (U V : Submodule ℝ F) : ℝ :=
  √((Real.pi / 2) ^ 2 * dimDiscrepancy U V +
    ∑ i ∈ Finset.range (minSubspaceDim U V), principalAngle U V i ^ 2)

/-- Definitional formula for `geodesicDistance` (Eq. `\label{eq:geodesic_distance}`). -/
theorem geodesicDistance_def (U V : Submodule ℝ F) :
    geodesicDistance U V =
      √((Real.pi / 2) ^ 2 * dimDiscrepancy U V +
        ∑ i ∈ Finset.range (minSubspaceDim U V), principalAngle U V i ^ 2) :=
  (rfl)

/-- **Procrustes Grassmannian distance** (Eq. `\label{eq:procrustes_distance}`):
`d_proc(U, V) = (|k - ℓ| + 2 ∑_{i < p} sin²(θ_i / 2))^(1/2)`. -/
noncomputable def procrustesDistance (U V : Submodule ℝ F) : ℝ :=
  √(dimDiscrepancy U V +
    2 * ∑ i ∈ Finset.range (minSubspaceDim U V), Real.sin (principalAngle U V i / 2) ^ 2)

/-- Definitional formula for `procrustesDistance` (Eq. `\label{eq:procrustes_distance}`). -/
theorem procrustesDistance_def (U V : Submodule ℝ F) :
    procrustesDistance U V =
      √(dimDiscrepancy U V +
        2 * ∑ i ∈ Finset.range (minSubspaceDim U V), Real.sin (principalAngle U V i / 2) ^ 2) :=
  (rfl)

/-- Unified Grassmannian distance `d_⋆(U, V)` dispatching on `kind : GrassmannDistanceKind` to
`chordalDistance`, `geodesicDistance`, or `procrustesDistance`
(Eqs. `\label{eq:chordal_distance}`–`\label{eq:procrustes_distance}`). -/
noncomputable def grassmannDistance (kind : GrassmannDistanceKind) (U V : Submodule ℝ F) : ℝ :=
  match kind with
  | .chordal => chordalDistance U V
  | .geodesic => geodesicDistance U V
  | .procrustes => procrustesDistance U V

/-- Definitional expansion of `grassmannDistance`. -/
theorem grassmannDistance_def (kind : GrassmannDistanceKind) (U V : Submodule ℝ F) :
    grassmannDistance kind U V =
      match kind with
      | .chordal => chordalDistance U V
      | .geodesic => geodesicDistance U V
      | .procrustes => procrustesDistance U V :=
  (rfl)

@[simp, grind =]
theorem grassmannDistance_chordal (U V : Submodule ℝ F) :
    grassmannDistance .chordal U V = chordalDistance U V :=
  (rfl)

@[simp, grind =]
theorem grassmannDistance_geodesic (U V : Submodule ℝ F) :
    grassmannDistance .geodesic U V = geodesicDistance U V :=
  (rfl)

@[simp, grind =]
theorem grassmannDistance_procrustes (U V : Submodule ℝ F) :
    grassmannDistance .procrustes U V = procrustesDistance U V :=
  (rfl)

/-! ### 5. Nonnegativity, Squared Formulas, Symmetry, and Principal-Angle Monotonicity -/

/-- The chordal distance is nonnegative. -/
theorem chordalDistance_nonneg (U V : Submodule ℝ F) : 0 ≤ chordalDistance U V :=
  Real.sqrt_nonneg _

/-- The geodesic distance is nonnegative. -/
theorem geodesicDistance_nonneg (U V : Submodule ℝ F) : 0 ≤ geodesicDistance U V :=
  Real.sqrt_nonneg _

/-- The Procrustes distance is nonnegative. -/
theorem procrustesDistance_nonneg (U V : Submodule ℝ F) : 0 ≤ procrustesDistance U V :=
  Real.sqrt_nonneg _

/-- Every Grassmannian distance `d_⋆(U, V)` is nonnegative. -/
theorem grassmannDistance_nonneg (kind : GrassmannDistanceKind) (U V : Submodule ℝ F) :
    0 ≤ grassmannDistance kind U V := by
  cases kind
  · exact chordalDistance_nonneg U V
  · exact geodesicDistance_nonneg U V
  · exact procrustesDistance_nonneg U V

/-- Squared chordal distance formula:
`d_ch(U, V)² = |k - ℓ| + ∑_{i < p} sin² θ_i`. -/
theorem sq_chordalDistance (U V : Submodule ℝ F) :
    chordalDistance U V ^ 2 =
      dimDiscrepancy U V +
        ∑ i ∈ Finset.range (minSubspaceDim U V), Real.sin (principalAngle U V i) ^ 2 :=
  Real.sq_sqrt (add_nonneg (dimDiscrepancy_nonneg U V)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Squared geodesic distance formula:
`d_geo(U, V)² = (π / 2)² |k - ℓ| + ∑_{i < p} θ_i²`. -/
theorem sq_geodesicDistance (U V : Submodule ℝ F) :
    geodesicDistance U V ^ 2 =
      (Real.pi / 2) ^ 2 * dimDiscrepancy U V +
        ∑ i ∈ Finset.range (minSubspaceDim U V), principalAngle U V i ^ 2 :=
  Real.sq_sqrt (add_nonneg (mul_nonneg (sq_nonneg _) (dimDiscrepancy_nonneg U V))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Squared Procrustes distance formula:
`d_proc(U, V)² = |k - ℓ| + 2 ∑_{i < p} sin²(θ_i / 2)`. -/
theorem sq_procrustesDistance (U V : Submodule ℝ F) :
    procrustesDistance U V ^ 2 =
      dimDiscrepancy U V +
        2 * ∑ i ∈ Finset.range (minSubspaceDim U V), Real.sin (principalAngle U V i / 2) ^ 2 :=
  Real.sq_sqrt (add_nonneg (dimDiscrepancy_nonneg U V)
    (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Squared Procrustes distance expressed directly in terms of the principal cosines `σ_i`:
`d_proc(U, V)² = |k - ℓ| + ∑_{i < p} (1 - σ_i)`. -/
theorem sq_procrustesDistance_eq_add_sum_one_sub_principalAngleCos (U V : Submodule ℝ F) :
    procrustesDistance U V ^ 2 =
      dimDiscrepancy U V +
        ∑ i ∈ Finset.range (minSubspaceDim U V), (1 - principalAngleCos U V i) := by
  rw [sq_procrustesDistance, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ two_mul_sin_half_principalAngle_sq U V i

/-- The chordal distance is symmetric in `U` and `V`. -/
theorem chordalDistance_comm (U V : Submodule ℝ F) :
    chordalDistance U V = chordalDistance V U := by
  simp only [chordalDistance_def, dimDiscrepancy_comm U V, minSubspaceDim_comm U V,
    principalAngle_comm U V]

/-- The geodesic distance is symmetric in `U` and `V`. -/
theorem geodesicDistance_comm (U V : Submodule ℝ F) :
    geodesicDistance U V = geodesicDistance V U := by
  simp only [geodesicDistance_def, dimDiscrepancy_comm U V, minSubspaceDim_comm U V,
    principalAngle_comm U V]

/-- The Procrustes distance is symmetric in `U` and `V`. -/
theorem procrustesDistance_comm (U V : Submodule ℝ F) :
    procrustesDistance U V = procrustesDistance V U := by
  simp only [procrustesDistance_def, dimDiscrepancy_comm U V, minSubspaceDim_comm U V,
    principalAngle_comm U V]

/-- Every Grassmannian distance `d_⋆(U, V)` is symmetric in `U` and `V`. -/
theorem grassmannDistance_comm (kind : GrassmannDistanceKind) (U V : Submodule ℝ F) :
    grassmannDistance kind U V = grassmannDistance kind V U := by
  cases kind
  · exact chordalDistance_comm U V
  · exact geodesicDistance_comm U V
  · exact procrustesDistance_comm U V

/-- **Monotonicity in principal angles (Section III, line 247):** on equal-dimension pairs of
subspaces, every Grassmannian distance `d_⋆ ∈ {d_ch, d_geo, d_proc}` increases monotonically with
the principal angles `θ_i`. -/
theorem grassmannDistance_le_of_principalAngle_le (kind : GrassmannDistanceKind)
    {U₁ V₁ U₂ V₂ : Submodule ℝ F} {r : ℕ}
    (hU₁ : Module.finrank ℝ U₁ = r) (hV₁ : Module.finrank ℝ V₁ = r)
    (hU₂ : Module.finrank ℝ U₂ = r) (hV₂ : Module.finrank ℝ V₂ = r)
    (hle : ∀ i < r, principalAngle U₁ V₁ i ≤ principalAngle U₂ V₂ i) :
    grassmannDistance kind U₁ V₁ ≤ grassmannDistance kind U₂ V₂ := by
  have hd₁ : dimDiscrepancy U₁ V₁ = 0 := dimDiscrepancy_eq_zero_of_finrank_eq (hU₁.trans hV₁.symm)
  have hd₂ : dimDiscrepancy U₂ V₂ = 0 := dimDiscrepancy_eq_zero_of_finrank_eq (hU₂.trans hV₂.symm)
  have hm₁ : minSubspaceDim U₁ V₁ = r := by
    rw [minSubspaceDim_eq_left_of_finrank_eq (hU₁.trans hV₁.symm), hU₁]
  have hm₂ : minSubspaceDim U₂ V₂ = r := by
    rw [minSubspaceDim_eq_left_of_finrank_eq (hU₂.trans hV₂.symm), hU₂]
  cases kind
  · simp only [grassmannDistance_chordal, chordalDistance_def, hd₁, hd₂, hm₁, hm₂, zero_add]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi ↦ ?_)
    have hir : i < r := Finset.mem_range.mp hi
    exact pow_le_pow_left₀ (sin_principalAngle_nonneg U₁ V₁ i)
      (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [principalAngle_nonneg U₁ V₁ i, Real.pi_pos])
        (principalAngle_le_pi_div_two U₂ V₂ i) (hle i hir)) 2
  · simp only [grassmannDistance_geodesic, geodesicDistance_def, hd₁, hd₂, hm₁, hm₂, mul_zero,
      zero_add]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi ↦ ?_)
    exact pow_le_pow_left₀ (principalAngle_nonneg U₁ V₁ i) (hle i (Finset.mem_range.mp hi)) 2
  · simp only [grassmannDistance_procrustes, procrustesDistance_def, hd₁, hd₂, hm₁, hm₂, zero_add]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_)
      zero_le_two)
    have hir : i < r := Finset.mem_range.mp hi
    have hhalf_le : principalAngle U₁ V₁ i / 2 ≤ principalAngle U₂ V₂ i / 2 :=
      div_le_div_of_nonneg_right (hle i hir) zero_le_two
    exact pow_le_pow_left₀ (sin_half_principalAngle_nonneg U₁ V₁ i)
      (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [principalAngle_nonneg U₁ V₁ i, Real.pi_pos])
        (by linarith [principalAngle_le_pi_div_two U₂ V₂ i, Real.pi_pos]) hhalf_le) 2

/-- **Strict monotonicity in principal angles (Section III, line 247):** on equal-dimension pairs
of subspaces, every Grassmannian distance `d_⋆ ∈ {d_ch, d_geo, d_proc}` strictly increases
whenever the principal angles satisfy `θ_i^{(1)} ≤ θ_i^{(2)}` for all `i < r` with strict
inequality for at least one index. -/
theorem grassmannDistance_lt_of_principalAngle_le_of_lt (kind : GrassmannDistanceKind)
    {U₁ V₁ U₂ V₂ : Submodule ℝ F} {r : ℕ}
    (hU₁ : Module.finrank ℝ U₁ = r) (hV₁ : Module.finrank ℝ V₁ = r)
    (hU₂ : Module.finrank ℝ U₂ = r) (hV₂ : Module.finrank ℝ V₂ = r)
    (hle : ∀ i < r, principalAngle U₁ V₁ i ≤ principalAngle U₂ V₂ i)
    (hlt : ∃ i < r, principalAngle U₁ V₁ i < principalAngle U₂ V₂ i) :
    grassmannDistance kind U₁ V₁ < grassmannDistance kind U₂ V₂ := by
  have hd₁ : dimDiscrepancy U₁ V₁ = 0 := dimDiscrepancy_eq_zero_of_finrank_eq (hU₁.trans hV₁.symm)
  have hd₂ : dimDiscrepancy U₂ V₂ = 0 := dimDiscrepancy_eq_zero_of_finrank_eq (hU₂.trans hV₂.symm)
  have hm₁ : minSubspaceDim U₁ V₁ = r := by
    rw [minSubspaceDim_eq_left_of_finrank_eq (hU₁.trans hV₁.symm), hU₁]
  have hm₂ : minSubspaceDim U₂ V₂ = r := by
    rw [minSubspaceDim_eq_left_of_finrank_eq (hU₂.trans hV₂.symm), hU₂]
  obtain ⟨i₀, hi₀r, hi₀⟩ := hlt
  have hi₀_mem : i₀ ∈ Finset.range r := Finset.mem_range.mpr hi₀r
  cases kind
  · simp only [grassmannDistance_chordal, chordalDistance_def, hd₁, hd₂, hm₁, hm₂, zero_add]
    refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀_mem, ?_⟩)
    · have hir : i < r := Finset.mem_range.mp hi
      exact pow_le_pow_left₀ (sin_principalAngle_nonneg U₁ V₁ i)
        (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [principalAngle_nonneg U₁ V₁ i, Real.pi_pos])
          (principalAngle_le_pi_div_two U₂ V₂ i) (hle i hir)) 2
    · exact pow_lt_pow_left₀
        (Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [principalAngle_nonneg U₁ V₁ i₀, Real.pi_pos])
          (principalAngle_le_pi_div_two U₂ V₂ i₀) hi₀)
        (sin_principalAngle_nonneg U₁ V₁ i₀) two_ne_zero
  · simp only [grassmannDistance_geodesic, geodesicDistance_def, hd₁, hd₂, hm₁, hm₂, mul_zero,
      zero_add]
    refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀_mem, ?_⟩)
    · exact pow_le_pow_left₀ (principalAngle_nonneg U₁ V₁ i) (hle i (Finset.mem_range.mp hi)) 2
    · exact pow_lt_pow_left₀ hi₀ (principalAngle_nonneg U₁ V₁ i₀) two_ne_zero
  · simp only [grassmannDistance_procrustes, procrustesDistance_def, hd₁, hd₂, hm₁, hm₂, zero_add]
    refine Real.sqrt_lt_sqrt
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀_mem, ?_⟩) zero_lt_two)
    · have hir : i < r := Finset.mem_range.mp hi
      have hhalf_le : principalAngle U₁ V₁ i / 2 ≤ principalAngle U₂ V₂ i / 2 :=
        div_le_div_of_nonneg_right (hle i hir) zero_le_two
      exact pow_le_pow_left₀ (sin_half_principalAngle_nonneg U₁ V₁ i)
        (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [principalAngle_nonneg U₁ V₁ i, Real.pi_pos])
          (by linarith [principalAngle_le_pi_div_two U₂ V₂ i, Real.pi_pos]) hhalf_le) 2
    · have hhalf_lt : principalAngle U₁ V₁ i₀ / 2 < principalAngle U₂ V₂ i₀ / 2 :=
        div_lt_div_of_pos_right hi₀ zero_lt_two
      exact pow_lt_pow_left₀
        (Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [principalAngle_nonneg U₁ V₁ i₀, Real.pi_pos])
          (by linarith [principalAngle_le_pi_div_two U₂ V₂ i₀, Real.pi_pos]) hhalf_lt)
        (sin_half_principalAngle_nonneg U₁ V₁ i₀) two_ne_zero

/-! ### 6. Mutual Comparisons Among Chordal, Geodesic, and Procrustes Distances -/

/-- The Procrustes distance is bounded above by the chordal distance:
`d_proc(U, V) ≤ d_ch(U, V)`. -/
theorem procrustesDistance_le_chordalDistance (U V : Submodule ℝ F) :
    procrustesDistance U V ≤ chordalDistance U V := by
  rw [procrustesDistance_def, chordalDistance_def, Finset.mul_sum]
  refine Real.sqrt_le_sqrt (add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _)
  rw [two_mul_sin_half_principalAngle_sq, sin_principalAngle_sq]
  have hle : principalAngleCos U V i ^ 2 ≤ principalAngleCos U V i := by
    rw [sq]
    exact mul_le_of_le_one_right (principalAngleCos_nonneg U V i) (principalAngleCos_le_one U V i)
  linarith

/-- The chordal distance is bounded above by `√2` times the Procrustes distance:
`d_ch(U, V) ≤ √2 * d_proc(U, V)`. -/
theorem chordalDistance_le_sqrt_two_mul_procrustesDistance (U V : Submodule ℝ F) :
    chordalDistance U V ≤ √2 * procrustesDistance U V := by
  rw [← Real.sqrt_sq (chordalDistance_nonneg U V),
    ← Real.sqrt_sq (procrustesDistance_nonneg U V), ← Real.sqrt_mul zero_le_two]
  refine Real.sqrt_le_sqrt ?_
  rw [sq_chordalDistance, sq_procrustesDistance_eq_add_sum_one_sub_principalAngleCos, mul_add,
    Finset.mul_sum]
  refine add_le_add (by linarith [dimDiscrepancy_nonneg U V]) (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [sin_principalAngle_sq]
  nlinarith [principalAngleCos_nonneg U V i, principalAngleCos_le_one U V i]

/-- The chordal distance is bounded above by the geodesic distance:
`d_ch(U, V) ≤ d_geo(U, V)`. -/
theorem chordalDistance_le_geodesicDistance (U V : Submodule ℝ F) :
    chordalDistance U V ≤ geodesicDistance U V := by
  rw [chordalDistance_def, geodesicDistance_def]
  have hpi : 1 ≤ (Real.pi / 2) ^ 2 := by
    nlinarith [Real.two_le_pi]
  refine Real.sqrt_le_sqrt (add_le_add
    (le_mul_of_one_le_left (dimDiscrepancy_nonneg U V) hpi)
    (Finset.sum_le_sum fun i _ ↦ ?_))
  exact pow_le_pow_left₀ (sin_principalAngle_nonneg U V i)
    (Real.sin_le (principalAngle_nonneg U V i)) 2

/-- Jordan's inequality bound for principal angles: `θ_i ≤ (π / 2) * sin θ_i`. -/
theorem principalAngle_le_pi_div_two_mul_sin (U V : Submodule ℝ F) (i : ℕ) :
    principalAngle U V i ≤ (Real.pi / 2) * Real.sin (principalAngle U V i) := by
  have h := Real.mul_le_sin (principalAngle_nonneg U V i) (principalAngle_le_pi_div_two U V i)
  have hpi : 0 < Real.pi := Real.pi_pos
  exact le_of_mul_le_mul_left (by
    calc (2 / Real.pi) * principalAngle U V i
        ≤ Real.sin (principalAngle U V i) := h
      _ = (2 / Real.pi) * ((Real.pi / 2) * Real.sin (principalAngle U V i)) := by
          field_simp) (by positivity)

/-- The geodesic distance is bounded above by `(π / 2)` times the chordal distance:
`d_geo(U, V) ≤ (π / 2) * d_ch(U, V)`. -/
theorem geodesicDistance_le_pi_div_two_mul_chordalDistance (U V : Submodule ℝ F) :
    geodesicDistance U V ≤ (Real.pi / 2) * chordalDistance U V := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  rw [← Real.sqrt_sq (geodesicDistance_nonneg U V),
    ← Real.sqrt_sq (mul_nonneg hpi (chordalDistance_nonneg U V)), mul_pow,
    sq_geodesicDistance, sq_chordalDistance, mul_add, Finset.mul_sum]
  refine Real.sqrt_le_sqrt (add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (principalAngle_nonneg U V i)
    (principalAngle_le_pi_div_two_mul_sin U V i) 2

/-! ### 7. Equal-Dimension Specializations, Frobenius Sine, and Identity of Indiscernibles -/

/-- On equal-dimension subspaces (`finrank ℝ U = finrank ℝ V`), the squared chordal distance is the
sum of the squared principal-angle sines over `i < finrank ℝ U`. -/
theorem sq_chordalDistance_of_finrank_eq {U V : Submodule ℝ F}
    (hdim : Module.finrank ℝ U = Module.finrank ℝ V) :
    chordalDistance U V ^ 2 =
      ∑ i ∈ Finset.range (Module.finrank ℝ U), Real.sin (principalAngle U V i) ^ 2 := by
  rw [sq_chordalDistance, dimDiscrepancy_eq_zero_of_finrank_eq hdim,
    minSubspaceDim_eq_left_of_finrank_eq hdim, zero_add]

/-- On equal-dimension subspaces (`finrank ℝ U = finrank ℝ V`), the squared geodesic distance is
the sum of the squared principal angles over `i < finrank ℝ U`. -/
theorem sq_geodesicDistance_of_finrank_eq {U V : Submodule ℝ F}
    (hdim : Module.finrank ℝ U = Module.finrank ℝ V) :
    geodesicDistance U V ^ 2 =
      ∑ i ∈ Finset.range (Module.finrank ℝ U), principalAngle U V i ^ 2 := by
  rw [sq_geodesicDistance, dimDiscrepancy_eq_zero_of_finrank_eq hdim,
    minSubspaceDim_eq_left_of_finrank_eq hdim, mul_zero, zero_add]

/-- On equal-dimension subspaces (`finrank ℝ U = finrank ℝ V`), the squared Procrustes distance is
`2 * ∑_{i < finrank ℝ U} sin²(θ_i / 2)`. -/
theorem sq_procrustesDistance_of_finrank_eq {U V : Submodule ℝ F}
    (hdim : Module.finrank ℝ U = Module.finrank ℝ V) :
    procrustesDistance U V ^ 2 =
      2 * ∑ i ∈ Finset.range (Module.finrank ℝ U), Real.sin (principalAngle U V i / 2) ^ 2 := by
  rw [sq_procrustesDistance, dimDiscrepancy_eq_zero_of_finrank_eq hdim,
    minSubspaceDim_eq_left_of_finrank_eq hdim, zero_add]

/-- On equal-dimension subspaces (`finrank ℝ U = finrank ℝ V`), the chordal distance coincides
with the Frobenius sine `U.sinThetaFrobenius V = ‖P_{Vᗮ} P_U‖_F`. -/
theorem chordalDistance_eq_sinThetaFrobenius {U V : Submodule ℝ F}
    (hdim : Module.finrank ℝ U = Module.finrank ℝ V) :
    chordalDistance U V = U.sinThetaFrobenius V := by
  obtain ⟨u, hu, hU⟩ := exists_orthonormal_span_eq U rfl
  obtain ⟨v, hv, hV⟩ := exists_orthonormal_span_eq V hdim.symm
  rw [← sq_eq_sq₀ (chordalDistance_nonneg U V) (U.sinThetaFrobenius_nonneg V),
    sq_chordalDistance_of_finrank_eq hdim,
    V.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal U hv hu hV hU,
    TauCeti.sinThetaSq_comm hv hu, TauCeti.sinThetaSq_def, Fintype.card_fin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sin_principalAngle_sq, principalAngleCos_apply_eq_singularValues_overlap hu hv hU hV,
    TauCeti.cosPrincipalAngles_def]

/-- The chordal distance of any subspace with itself is zero. -/
@[simp, grind =]
theorem chordalDistance_self (U : Submodule ℝ F) : chordalDistance U U = 0 := by
  rw [chordalDistance_eq_sinThetaFrobenius rfl, U.sinThetaFrobenius_self]

/-- The geodesic distance of any subspace with itself is zero. -/
@[simp, grind =]
theorem geodesicDistance_self (U : Submodule ℝ F) : geodesicDistance U U = 0 :=
  le_antisymm
    ((geodesicDistance_le_pi_div_two_mul_chordalDistance U U).trans_eq
      (by rw [chordalDistance_self, mul_zero]))
    (geodesicDistance_nonneg U U)

/-- The Procrustes distance of any subspace with itself is zero. -/
@[simp, grind =]
theorem procrustesDistance_self (U : Submodule ℝ F) : procrustesDistance U U = 0 :=
  le_antisymm
    ((procrustesDistance_le_chordalDistance U U).trans_eq (chordalDistance_self U))
    (procrustesDistance_nonneg U U)

/-- Every Grassmannian distance `d_⋆(U, U)` of a subspace with itself vanishes. -/
@[simp, grind =]
theorem grassmannDistance_self (kind : GrassmannDistanceKind) (U : Submodule ℝ F) :
    grassmannDistance kind U U = 0 := by
  cases kind
  · exact chordalDistance_self U
  · exact geodesicDistance_self U
  · exact procrustesDistance_self U

/-- **Identity of indiscernibles for `chordalDistance`:** `d_ch(U, V) = 0 ↔ U = V`. -/
@[simp, grind =]
theorem chordalDistance_eq_zero_iff {U V : Submodule ℝ F} :
    chordalDistance U V = 0 ↔ U = V := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ chordalDistance_self U⟩
  have hsq : chordalDistance U V ^ 2 = 0 := by simp [h]
  rw [sq_chordalDistance] at hsq
  have hsum_nonneg :
      0 ≤ ∑ i ∈ Finset.range (minSubspaceDim U V), Real.sin (principalAngle U V i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdim0 : dimDiscrepancy U V = 0 :=
    le_antisymm (by linarith) (dimDiscrepancy_nonneg U V)
  have hdim : Module.finrank ℝ U = Module.finrank ℝ V :=
    dimDiscrepancy_eq_zero_iff.mp hdim0
  have hsin0 : U.sinThetaFrobenius V = 0 := by
    rw [← chordalDistance_eq_sinThetaFrobenius hdim, h]
  exact Submodule.eq_of_le_of_finrank_eq ((U.sinThetaFrobenius_eq_zero_iff V).mp hsin0) hdim

/-- **Identity of indiscernibles for `geodesicDistance`:** `d_geo(U, V) = 0 ↔ U = V`. -/
@[simp, grind =]
theorem geodesicDistance_eq_zero_iff {U V : Submodule ℝ F} :
    geodesicDistance U V = 0 ↔ U = V := by
  refine ⟨fun h ↦ chordalDistance_eq_zero_iff.mp ?_, fun h ↦ h ▸ geodesicDistance_self U⟩
  exact le_antisymm ((chordalDistance_le_geodesicDistance U V).trans_eq h)
    (chordalDistance_nonneg U V)

/-- **Identity of indiscernibles for `procrustesDistance`:** `d_proc(U, V) = 0 ↔ U = V`. -/
@[simp, grind =]
theorem procrustesDistance_eq_zero_iff {U V : Submodule ℝ F} :
    procrustesDistance U V = 0 ↔ U = V := by
  refine ⟨fun h ↦ chordalDistance_eq_zero_iff.mp ?_, fun h ↦ h ▸ procrustesDistance_self U⟩
  exact le_antisymm
    ((chordalDistance_le_sqrt_two_mul_procrustesDistance U V).trans_eq (by rw [h, mul_zero]))
    (chordalDistance_nonneg U V)

/-- **Identity of indiscernibles for `grassmannDistance`:**
`d_⋆(U, V) = 0 ↔ U = V` for every `kind : GrassmannDistanceKind` (Section III, line 247). -/
@[simp, grind =]
theorem grassmannDistance_eq_zero_iff (kind : GrassmannDistanceKind) {U V : Submodule ℝ F} :
    grassmannDistance kind U V = 0 ↔ U = V := by
  cases kind
  · exact chordalDistance_eq_zero_iff
  · exact geodesicDistance_eq_zero_iff
  · exact procrustesDistance_eq_zero_iff

/-- On the canonical finite-dimensional Grassmannian carrier `TauCeti.finiteGrassmannian ℝ r N`,
`principalAngle` coincides with `TauCeti.finiteGrassmannian.ascendingPrincipalAngles`. -/
theorem principalAngle_toEuclidean_eq_ascendingPrincipalAngles {r N : ℕ}
    (V W : TauCeti.finiteGrassmannian ℝ r N) (i : Fin r) :
    principalAngle V.toEuclidean W.toEuclidean i.1 =
      TauCeti.finiteGrassmannian.ascendingPrincipalAngles V W i := by
  rw [principalAngle_def,
    TauCeti.finiteGrassmannian.ascendingPrincipalAngles_eq_arccos_principalCosines]

/-- On the canonical finite-dimensional Grassmannian carrier `TauCeti.finiteGrassmannian ℝ r N`,
`chordalDistance` coincides with `TauCeti.finiteGrassmannian.chordalDist`. -/
theorem chordalDistance_toEuclidean_eq_chordalDist {r N : ℕ}
    (V W : TauCeti.finiteGrassmannian ℝ r N) :
    chordalDistance V.toEuclidean W.toEuclidean =
      TauCeti.finiteGrassmannian.chordalDist V W := by
  have hdim : Module.finrank ℝ V.toEuclidean = Module.finrank ℝ W.toEuclidean := by
    simp [TauCeti.finiteGrassmannian.finrank_toEuclidean]
  rw [← sq_eq_sq₀ (chordalDistance_nonneg V.toEuclidean W.toEuclidean)
      (TauCeti.finiteGrassmannian.chordalDist_nonneg V W),
    sq_chordalDistance_of_finrank_eq hdim,
    TauCeti.finiteGrassmannian.finrank_toEuclidean,
    TauCeti.finiteGrassmannian.sq_chordalDist_eq_sum_sq_sin_ascendingPrincipalAngles,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [principalAngle_toEuclidean_eq_ascendingPrincipalAngles]

end FiniteDimensional

/-! ### 8. Invariance Under Linear Isometries and Orthogonal Coordinate Changes -/

section IsometryInvariance

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']

/-- Mapping subspaces along a linear isometry preserves `principalAngleCos`. -/
@[simp, grind =]
theorem principalAngleCos_map_linearIsometry (Φ : F →ₗᵢ[ℝ] F') (U V : Submodule ℝ F) (i : ℕ) :
    principalAngleCos (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) i =
      principalAngleCos U V i := by
  simp [principalAngleCos_def, Submodule.principalCosines_map_linearIsometry]

/-- Mapping subspaces along a linear isometry preserves `principalAngle`. -/
@[simp, grind =]
theorem principalAngle_map_linearIsometry (Φ : F →ₗᵢ[ℝ] F') (U V : Submodule ℝ F) (i : ℕ) :
    principalAngle (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) i =
      principalAngle U V i := by
  simp [principalAngle_def, Submodule.principalCosines_map_linearIsometry]

/-- Mapping subspaces along a linear isometry preserves `chordalDistance`. -/
@[simp, grind =]
theorem chordalDistance_map_linearIsometry (Φ : F →ₗᵢ[ℝ] F') (U V : Submodule ℝ F) :
    chordalDistance (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) = chordalDistance U V := by
  simp [chordalDistance_def]

/-- Mapping subspaces along a linear isometry preserves `geodesicDistance`. -/
@[simp, grind =]
theorem geodesicDistance_map_linearIsometry (Φ : F →ₗᵢ[ℝ] F') (U V : Submodule ℝ F) :
    geodesicDistance (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) = geodesicDistance U V := by
  simp [geodesicDistance_def]

/-- Mapping subspaces along a linear isometry preserves `procrustesDistance`. -/
@[simp, grind =]
theorem procrustesDistance_map_linearIsometry (Φ : F →ₗᵢ[ℝ] F') (U V : Submodule ℝ F) :
    procrustesDistance (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) = procrustesDistance U V := by
  simp [procrustesDistance_def]

/-- Mapping subspaces along a linear isometry preserves `grassmannDistance` for all distance kinds.
-/
@[simp, grind =]
theorem grassmannDistance_map_linearIsometry (kind : GrassmannDistanceKind) (Φ : F →ₗᵢ[ℝ] F')
    (U V : Submodule ℝ F) :
    grassmannDistance kind (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) =
      grassmannDistance kind U V := by
  cases kind <;> simp

/-- Mapping subspaces along a linear isometric equivalence `Φ : F ≃ₗᵢ[ℝ] F'` preserves
`principalAngleCos` (Proposition 1). -/
@[simp, grind =]
theorem principalAngleCos_map_linearIsometryEquiv (Φ : F ≃ₗᵢ[ℝ] F') (U V : Submodule ℝ F)
    (i : ℕ) :
    principalAngleCos (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) i =
      principalAngleCos U V i :=
  principalAngleCos_map_linearIsometry Φ.toLinearIsometry U V i

/-- Mapping subspaces along a linear isometric equivalence `Φ : F ≃ₗᵢ[ℝ] F'` preserves
`principalAngle` (Proposition 1). -/
@[simp, grind =]
theorem principalAngle_map_linearIsometryEquiv (Φ : F ≃ₗᵢ[ℝ] F') (U V : Submodule ℝ F) (i : ℕ) :
    principalAngle (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) i =
      principalAngle U V i :=
  principalAngle_map_linearIsometry Φ.toLinearIsometry U V i

/-- Mapping subspaces along a linear isometric equivalence `Φ : F ≃ₗᵢ[ℝ] F'` preserves
`chordalDistance` (Proposition 1). -/
@[simp, grind =]
theorem chordalDistance_map_linearIsometryEquiv (Φ : F ≃ₗᵢ[ℝ] F') (U V : Submodule ℝ F) :
    chordalDistance (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) = chordalDistance U V :=
  chordalDistance_map_linearIsometry Φ.toLinearIsometry U V

/-- Mapping subspaces along a linear isometric equivalence `Φ : F ≃ₗᵢ[ℝ] F'` preserves
`geodesicDistance` (Proposition 1). -/
@[simp, grind =]
theorem geodesicDistance_map_linearIsometryEquiv (Φ : F ≃ₗᵢ[ℝ] F') (U V : Submodule ℝ F) :
    geodesicDistance (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) = geodesicDistance U V :=
  geodesicDistance_map_linearIsometry Φ.toLinearIsometry U V

/-- Mapping subspaces along a linear isometric equivalence `Φ : F ≃ₗᵢ[ℝ] F'` preserves
`procrustesDistance` (Proposition 1). -/
@[simp, grind =]
theorem procrustesDistance_map_linearIsometryEquiv (Φ : F ≃ₗᵢ[ℝ] F') (U V : Submodule ℝ F) :
    procrustesDistance (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) = procrustesDistance U V :=
  procrustesDistance_map_linearIsometry Φ.toLinearIsometry U V

/-- Mapping subspaces along a linear isometric equivalence `Φ : F ≃ₗᵢ[ℝ] F'` preserves
`grassmannDistance` for every distance kind (Proposition 1). -/
@[simp, grind =]
theorem grassmannDistance_map_linearIsometryEquiv (kind : GrassmannDistanceKind) (Φ : F ≃ₗᵢ[ℝ] F')
    (U V : Submodule ℝ F) :
    grassmannDistance kind (U.map Φ.toLinearMap) (V.map Φ.toLinearMap) =
      grassmannDistance kind U V :=
  grassmannDistance_map_linearIsometry kind Φ.toLinearIsometry U V

end IsometryInvariance

end Papers.arxiv_2609_06875
