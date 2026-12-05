module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On dynamical
   semigroup for damped driven Jaynes-Cummings equations", arXiv:2603.17553 (v1),
   https://arxiv.org/abs/2603.17553. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Papers.arxiv_2603_17553.Defs
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Dissipator Properties, Spectral Resolution, and Exact Commutator Identity

This module formalizes the dissipator properties and Section 3 analysis for the Jaynes–Cummings
master equation:
* General dissipator closure properties and verification of **H1** and **H2** for `basicDissipator`
  ($D_1$), `shiftedBasicDissipator` ($D_1 - c I$), `adjointSwapDissipator` ($D_{a^\dagger}$), and
  `symmetricDissipator` ($D_{\mathrm{sym}}$).
* Exact formal adjoint `formalAdjointComplexDissipator` of $D_1$ (`D₁† = D_{a†} + I`), formal
  self-adjointness $D_{\mathrm{sym}}^\dagger = D_{\mathrm{sym}}$, and the trace reduction
  $\langle \rho, D_1 \rho \rangle_{\mathrm{HS}} = \mathrm{tr}(\rho a \rho a^\dagger -
  a^\dagger a \rho^2)$.
* Finite-dimensional spectral resolution of $\rho \in \mathcal{D}$ on photon-cutoff subspaces, the
  exact commutator-norm identity
  $\langle \rho, D_1 \rho \rangle_{\mathrm{HS}} = -\frac{1}{2}\|[a, \rho]\|_{\mathrm{HS}}^2
  + \frac{1}{2}\|\rho\|_{\mathrm{HS}}^2$ (for both $D_1$ and $D_1^\dagger$), and the eigenbasis
  spectral-sum representation repairing the sign/norm discrepancy.

## Source correspondence

* Section 3, eq. `(3.1)` (`DD`): `formalAdjointComplexDissipator_basicDissipator`,
  `formalAdjointComplexDissipator_basicDissipator_eq_adjointSwapDissipator_add_id`.
* Section 3, eq. `(3.2)` (`dtr2`): `inner_basicDissipator_eq_operatorTrace`,
  `inner_basicDissipator_eq_re_operatorTrace`.
* Section 3, eq. `(3.3)` (`eigro`): `spectral_resolution_of_bound`,
  `spectral_resolution_finiteRankCore`.
* Section 3, eq. `(3.4)` (`dtr3`, repaired): `inner_basicDissipator_eq_commutator_norm_sq`,
  `inner_formalAdjointBasicDissipator_eq_commutator_norm_sq`, `exists_spectral_sum_basicDissipator`.

All results in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2603_17553
noncomputable section
open scoped InnerProductSpace
universe u

section GeneralDissipatorLemmas
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- On `finiteRankCore ket`, the quadratic form of `formalAdjointOnCore` equals that of
`dissipatorOnCore`. -/
theorem inner_formalAdjointOnCore_self (ket : HilbertBasis ℕ ℂ F)
    (D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket)
    (hD1 : IsPolynomialDissipator ket D) (hD2 : IsSymmetricDissipator ket D)
    (ρ : finiteRankCore ket) :
    ⟪(ρ : HermitianHS F), formalAdjointOnCore ket D hD1 hD2 ρ⟫_ℝ =
      ⟪(ρ : HermitianHS F), dissipatorOnCore ket D hD2 ρ⟫_ℝ := by
  rw [real_inner_comm, ← inner_dissipatorOnCore_eq_formalAdjointOnCore ket D hD1 hD2 ρ ρ]

/-- The identity map on `finiteRankComplexCore ket` satisfies **H2**. -/
theorem isSymmetricDissipator_id (ket : HilbertBasis ℕ ℂ F) :
    IsSymmetricDissipator ket LinearMap.id := by
  rw [isSymmetricDissipator_iff_complexCoreStar]
  intro T
  rfl

/-- Sum of two symmetric dissipators satisfies **H2**. -/
theorem isSymmetricDissipator_add {ket : HilbertBasis ℕ ℂ F}
    {D₁ D₂ : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (h₁ : IsSymmetricDissipator ket D₁) (h₂ : IsSymmetricDissipator ket D₂) :
    IsSymmetricDissipator ket (D₁ + D₂) := by
  rw [isSymmetricDissipator_iff_complexCoreStar] at h₁ h₂ ⊢
  intro T
  simp [h₁ T, h₂ T]

/-- Difference of two symmetric dissipators satisfies **H2**. -/
theorem isSymmetricDissipator_sub {ket : HilbertBasis ℕ ℂ F}
    {D₁ D₂ : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (h₁ : IsSymmetricDissipator ket D₁) (h₂ : IsSymmetricDissipator ket D₂) :
    IsSymmetricDissipator ket (D₁ - D₂) := by
  rw [isSymmetricDissipator_iff_complexCoreStar] at h₁ h₂ ⊢
  intro T
  simp [h₁ T, h₂ T]

/-- Real scalar multiple of a symmetric dissipator satisfies **H2**. -/
theorem isSymmetricDissipator_real_smul {ket : HilbertBasis ℕ ℂ F}
    {D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (h : IsSymmetricDissipator ket D) (r : ℝ) :
    IsSymmetricDissipator ket ((r : ℂ) • D) := by
  rw [isSymmetricDissipator_iff_complexCoreStar] at h ⊢
  intro T
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smulₛₗ, Complex.conj_ofReal, h T]

/-- Finite list sum of polynomial dissipators satisfies **H1**. -/
theorem isPolynomialDissipator_list_sum (ket : HilbertBasis ℕ ℂ F)
    (L : List (finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket))
    (hL : ∀ D ∈ L, IsPolynomialDissipator ket D) :
    IsPolynomialDissipator ket L.sum := by
  induction L with
  | nil =>
    rw [List.sum_nil]
    exact isPolynomialDissipator_zero ket
  | cons D L' ih =>
    rw [List.sum_cons]
    exact (hL D (by simp)).add (ih fun D' hD' ↦ hL D' (by simp [hD']))

/-- Finite list sum of symmetric dissipators satisfies **H2**. -/
theorem isSymmetricDissipator_list_sum (ket : HilbertBasis ℕ ℂ F)
    (L : List (finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket))
    (hL : ∀ D ∈ L, IsSymmetricDissipator ket D) :
    IsSymmetricDissipator ket L.sum := by
  induction L with
  | nil =>
    rw [List.sum_nil, isSymmetricDissipator_iff_complexCoreStar]
    intro T
    simp
  | cons D L' ih =>
    rw [List.sum_cons]
    exact isSymmetricDissipator_add (hL D (by simp)) (ih fun D' hD' ↦ hL D' (by simp [hD']))

/-- Involution of `formalAdjointComplexDissipator` on polynomial dissipators. -/
theorem formalAdjointComplexDissipator_formalAdjointComplexDissipator
    {ket : HilbertBasis ℕ ℂ F}
    {D : finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket}
    (hD1 : IsPolynomialDissipator ket D) :
    formalAdjointComplexDissipator ket (formalAdjointComplexDissipator ket D) = D := by
  refine formalAdjointComplexDissipator_eq_of_inner ket _ D
    (isPolynomialDissipator_formalAdjointComplexDissipator ket hD1) fun S T ↦ ?_
  have h := congrArg (starRingEnd ℂ) (inner_formalAdjointComplexDissipator ket D hD1 T S)
  rw [inner_conj_symm (𝕜 := ℂ), inner_conj_symm (𝕜 := ℂ)] at h
  exact h.symm

end GeneralDissipatorLemmas

section BasicDissipatorProps
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Hypothesis **H1** holds for `basicDissipator ket`. -/
theorem isPolynomialDissipator_basicDissipator (ket : HilbertBasis ℕ ℂ F) :
    IsPolynomialDissipator ket (basicDissipator ket) := by
  rw [basicDissipator_def]
  exact ((isPolynomialDissipator_sandwichBosonPoly ket bpAnnihil bpCreate).sub
    ((isPolynomialDissipator_sandwichBosonPoly ket bpNumber 1).smul (1 / 2 : ℂ))).sub
    ((isPolynomialDissipator_sandwichBosonPoly ket 1 bpNumber).smul (1 / 2 : ℂ))

/-- Hypothesis **H2** holds for `basicDissipator ket`. -/
theorem isSymmetricDissipator_basicDissipator (ket : HilbertBasis ℕ ℂ F) :
    IsSymmetricDissipator ket (basicDissipator ket) := by
  rw [isSymmetricDissipator_iff_complexCoreStar]
  intro T
  have h1 : complexCoreStar ket (sandwichBosonPoly ket bpAnnihil bpCreate T) =
      sandwichBosonPoly ket bpAnnihil bpCreate (complexCoreStar ket T) := by
    rw [complexCoreStar_sandwichBosonPoly, bosonPolyStar_bpCreate, bosonPolyStar_bpAnnihil]
  have h2 : complexCoreStar ket (sandwichBosonPoly ket bpNumber 1 T) =
      sandwichBosonPoly ket 1 bpNumber (complexCoreStar ket T) := by
    rw [complexCoreStar_sandwichBosonPoly, bosonPolyStar_one, bosonPolyStar_bpNumber]
  have h3 : complexCoreStar ket (sandwichBosonPoly ket 1 bpNumber T) =
      sandwichBosonPoly ket bpNumber 1 (complexCoreStar ket T) := by
    rw [complexCoreStar_sandwichBosonPoly, bosonPolyStar_bpNumber, bosonPolyStar_one]
  simp only [basicDissipator_apply, LinearMap.map_sub, LinearMap.map_smulₛₗ, h1, h2, h3]
  rw [one_div, map_inv₀, map_ofNat, ← one_div]
  exact sub_right_comm _ _ _

/-- Hypothesis **H1** holds for `shiftedBasicDissipator ket c`. -/
theorem isPolynomialDissipator_shiftedBasicDissipator (ket : HilbertBasis ℕ ℂ F) (c : ℝ) :
    IsPolynomialDissipator ket (shiftedBasicDissipator ket c) := by
  rw [shiftedBasicDissipator_def]
  exact (isPolynomialDissipator_basicDissipator ket).sub
    ((isPolynomialDissipator_id ket).smul (c : ℂ))

/-- Hypothesis **H2** holds for `shiftedBasicDissipator ket c`. -/
theorem isSymmetricDissipator_shiftedBasicDissipator (ket : HilbertBasis ℕ ℂ F) (c : ℝ) :
    IsSymmetricDissipator ket (shiftedBasicDissipator ket c) := by
  rw [shiftedBasicDissipator_def]
  exact isSymmetricDissipator_sub (isSymmetricDissipator_basicDissipator ket)
    (isSymmetricDissipator_real_smul (isSymmetricDissipator_id ket) c)

/-- Hypothesis **H1** holds for `adjointSwapDissipator ket`. -/
theorem isPolynomialDissipator_adjointSwapDissipator (ket : HilbertBasis ℕ ℂ F) :
    IsPolynomialDissipator ket (adjointSwapDissipator ket) := by
  rw [adjointSwapDissipator_def]
  exact ((isPolynomialDissipator_sandwichBosonPoly ket bpCreate bpAnnihil).sub
    ((isPolynomialDissipator_sandwichBosonPoly ket (bpAnnihil * bpCreate) 1).smul (1 / 2 : ℂ))).sub
    ((isPolynomialDissipator_sandwichBosonPoly ket 1 (bpAnnihil * bpCreate)).smul (1 / 2 : ℂ))

/-- Hypothesis **H2** holds for `adjointSwapDissipator ket`. -/
theorem isSymmetricDissipator_adjointSwapDissipator (ket : HilbertBasis ℕ ℂ F) :
    IsSymmetricDissipator ket (adjointSwapDissipator ket) := by
  rw [isSymmetricDissipator_iff_complexCoreStar]
  intro T
  have hstar : bosonPolyStar (bpAnnihil * bpCreate) = bpAnnihil * bpCreate := by
    rw [bosonPolyStar_mul, bosonPolyStar_bpCreate, bosonPolyStar_bpAnnihil]
  have h1 : complexCoreStar ket (sandwichBosonPoly ket bpCreate bpAnnihil T) =
      sandwichBosonPoly ket bpCreate bpAnnihil (complexCoreStar ket T) := by
    rw [complexCoreStar_sandwichBosonPoly, bosonPolyStar_bpAnnihil, bosonPolyStar_bpCreate]
  have h2 : complexCoreStar ket (sandwichBosonPoly ket (bpAnnihil * bpCreate) 1 T) =
      sandwichBosonPoly ket 1 (bpAnnihil * bpCreate) (complexCoreStar ket T) := by
    rw [complexCoreStar_sandwichBosonPoly, bosonPolyStar_one, hstar]
  have h3 : complexCoreStar ket (sandwichBosonPoly ket 1 (bpAnnihil * bpCreate) T) =
      sandwichBosonPoly ket (bpAnnihil * bpCreate) 1 (complexCoreStar ket T) := by
    rw [complexCoreStar_sandwichBosonPoly, hstar, bosonPolyStar_one]
  simp only [adjointSwapDissipator_apply, LinearMap.map_sub, LinearMap.map_smulₛₗ, h1, h2, h3]
  rw [one_div, map_inv₀, map_ofNat, ← one_div]
  exact sub_right_comm _ _ _

/-- Hypothesis **H1** holds for `symmetricDissipator ket`. -/
theorem isPolynomialDissipator_symmetricDissipator (ket : HilbertBasis ℕ ℂ F) :
    IsPolynomialDissipator ket (symmetricDissipator ket) := by
  rw [symmetricDissipator_def]
  exact (isPolynomialDissipator_basicDissipator ket).add
    (isPolynomialDissipator_adjointSwapDissipator ket)

/-- Hypothesis **H2** holds for `symmetricDissipator ket`. -/
theorem isSymmetricDissipator_symmetricDissipator (ket : HilbertBasis ℕ ℂ F) :
    IsSymmetricDissipator ket (symmetricDissipator ket) := by
  rw [symmetricDissipator_def]
  exact isSymmetricDissipator_add (isSymmetricDissipator_basicDissipator ket)
    (isSymmetricDissipator_adjointSwapDissipator ket)

private lemma evalBosonPoly_annihil_create (ket : HilbertBasis ℕ ℂ F) :
    evalBosonPoly ket (bpAnnihil * bpCreate) = evalBosonPoly ket bpNumber + 1 := by
  rw [map_mul, evalBosonPoly_bpAnnihil, evalBosonPoly_bpCreate, evalBosonPoly_bpNumber,
    numberOp_def]
  exact (eq_add_of_sub_eq (commutator_annihilOp_createOp ket)).trans (add_comm 1 _)

/-- Left multiplication by `a a†` on `finiteRankComplexCore ket` equals left multiplication by
`a† a + 1` by `[a, a†] = 1`. -/
theorem sandwichBosonPoly_annihil_create_one (ket : HilbertBasis ℕ ℂ F) :
    sandwichBosonPoly ket (bpAnnihil * bpCreate) 1 =
      sandwichBosonPoly ket bpNumber 1 + LinearMap.id := by
  refine LinearMap.ext fun T ↦ ext_finiteRankComplexCore_of_inner ket fun u v ↦ ?_
  have hstar : bosonPolyStar (bpAnnihil * bpCreate) = bpAnnihil * bpCreate := by simp
  rw [LinearMap.add_apply, LinearMap.id_apply, Submodule.coe_add,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
    inner_add_right, inner_sandwichBosonPoly_apply, inner_sandwichBosonPoly_apply, hstar,
    bosonPolyStar_bpNumber, evalBosonPoly_annihil_create, LinearMap.add_apply,
    one_apply_eq_self, Submodule.coe_add, inner_add_left, map_one, one_apply_eq_self]

/-- Right multiplication by `a a†` on `finiteRankComplexCore ket` equals right multiplication by
`a† a + 1` by `[a, a†] = 1`. -/
theorem sandwichBosonPoly_one_annihil_create (ket : HilbertBasis ℕ ℂ F) :
    sandwichBosonPoly ket 1 (bpAnnihil * bpCreate) =
      sandwichBosonPoly ket 1 bpNumber + LinearMap.id := by
  refine LinearMap.ext fun T ↦ ext_finiteRankComplexCore_of_inner ket fun u v ↦ ?_
  rw [LinearMap.add_apply, LinearMap.id_apply, Submodule.coe_add,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
    inner_add_right, inner_sandwichBosonPoly_apply, inner_sandwichBosonPoly_apply,
    bosonPolyStar_one, map_one, one_apply_eq_self, evalBosonPoly_annihil_create,
    LinearMap.add_apply, one_apply_eq_self, Submodule.coe_add, map_add, inner_add_right]

/-- Explicit formula for `formalAdjointComplexDissipator ket (basicDissipator ket)`. -/
theorem formalAdjointComplexDissipator_basicDissipator (ket : HilbertBasis ℕ ℂ F) :
    formalAdjointComplexDissipator ket (basicDissipator ket) =
      sandwichBosonPoly ket bpCreate bpAnnihil -
        (1 / 2 : ℂ) • sandwichBosonPoly ket 1 bpNumber -
        (1 / 2 : ℂ) • sandwichBosonPoly ket bpNumber 1 := by
  refine formalAdjointComplexDissipator_eq_of_inner ket (basicDissipator ket) _
    (isPolynomialDissipator_basicDissipator ket) fun S T ↦ ?_
  have h1 : ⟪(S : ComplexHSOp F),
      (sandwichBosonPoly ket bpAnnihil bpCreate T : ComplexHSOp F)⟫_ℂ =
      ⟪(sandwichBosonPoly ket bpCreate bpAnnihil S : ComplexHSOp F), (T : ComplexHSOp F)⟫_ℂ := by
    rw [inner_sandwichBosonPoly_right, bosonPolyStar_bpAnnihil, bosonPolyStar_bpCreate]
  have h2 : ⟪(S : ComplexHSOp F),
      (sandwichBosonPoly ket bpNumber 1 T : ComplexHSOp F)⟫_ℂ =
      ⟪(sandwichBosonPoly ket bpNumber 1 S : ComplexHSOp F), (T : ComplexHSOp F)⟫_ℂ := by
    rw [inner_sandwichBosonPoly_right, bosonPolyStar_bpNumber, bosonPolyStar_one]
  have h3 : ⟪(S : ComplexHSOp F),
      (sandwichBosonPoly ket 1 bpNumber T : ComplexHSOp F)⟫_ℂ =
      ⟪(sandwichBosonPoly ket 1 bpNumber S : ComplexHSOp F), (T : ComplexHSOp F)⟫_ℂ := by
    rw [inner_sandwichBosonPoly_right, bosonPolyStar_one, bosonPolyStar_bpNumber]
  have hs : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [one_div, map_inv₀, map_ofNat, ← one_div]
  simp only [basicDissipator_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Submodule.coe_sub, Submodule.coe_smul_of_tower, inner_sub_right, inner_smul_right,
    inner_sub_left, inner_smul_left, hs, h1, h2, h3]
  exact sub_right_comm _ _ _

/-- On `finiteRankComplexCore ket`, $D_1^\dagger = D_{a^\dagger} + I$ because
$[a, a^\dagger] = 1$. -/
theorem formalAdjointComplexDissipator_basicDissipator_eq_adjointSwapDissipator_add_id
    (ket : HilbertBasis ℕ ℂ F) :
    formalAdjointComplexDissipator ket (basicDissipator ket) =
      adjointSwapDissipator ket + LinearMap.id := by
  rw [formalAdjointComplexDissipator_basicDissipator, adjointSwapDissipator_def,
    sandwichBosonPoly_annihil_create_one, sandwichBosonPoly_one_annihil_create]
  refine LinearMap.ext fun T ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  module

/-- Explicit formula for $D_1^\dagger$ on the Hermitian core `finiteRankCore ket` in
`ComplexHSOp F`. -/
theorem toHilbertSchmidtOp_formalAdjointOnCore_basicDissipator (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) :
    (formalAdjointOnCore ket (basicDissipator ket)
        (isPolynomialDissipator_basicDissipator ket)
        (isSymmetricDissipator_basicDissipator ket) ρ).toHilbertSchmidtOp =
      ((sandwichBosonPoly ket bpCreate bpAnnihil (toComplexCore ket ρ) -
        (1 / 2 : ℂ) • sandwichBosonPoly ket 1 bpNumber (toComplexCore ket ρ) -
        (1 / 2 : ℂ) • sandwichBosonPoly ket bpNumber 1 (toComplexCore ket ρ) :
          finiteRankComplexCore ket) : ComplexHSOp F) := by
  rw [toHilbertSchmidtOp_formalAdjointOnCore, formalAdjointComplexDissipator_basicDissipator]
  rfl

/-- Explicit formula for $D_1^\dagger$ on the Hermitian core `finiteRankCore ket` in
`JCStateSpace F →L[ℂ] JCStateSpace F`. -/
theorem toCLM_formalAdjointOnCore_basicDissipator (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) :
    (formalAdjointOnCore ket (basicDissipator ket)
        (isPolynomialDissipator_basicDissipator ket)
        (isSymmetricDissipator_basicDissipator ket) ρ).toCLM =
      ((sandwichBosonPoly ket bpCreate bpAnnihil (toComplexCore ket ρ) -
        (1 / 2 : ℂ) • sandwichBosonPoly ket 1 bpNumber (toComplexCore ket ρ) -
        (1 / 2 : ℂ) • sandwichBosonPoly ket bpNumber 1 (toComplexCore ket ρ) :
          finiteRankComplexCore ket) : ComplexHSOp F).toContinuousLinearMap := by
  rw [HermitianHS.toCLM_def, toHilbertSchmidtOp_formalAdjointOnCore_basicDissipator]

/-- On `finiteRankCore ket`, $D_1^\dagger \rho = D_{a^\dagger} \rho + \rho$. -/
theorem toHilbertSchmidtOp_formalAdjointOnCore_basicDissipator_eq_adjointSwap
    (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket) :
    (formalAdjointOnCore ket (basicDissipator ket)
        (isPolynomialDissipator_basicDissipator ket)
        (isSymmetricDissipator_basicDissipator ket) ρ).toHilbertSchmidtOp =
      ((adjointSwapDissipator ket (toComplexCore ket ρ) + toComplexCore ket ρ :
        finiteRankComplexCore ket) : ComplexHSOp F) := by
  rw [toHilbertSchmidtOp_formalAdjointOnCore,
    formalAdjointComplexDissipator_basicDissipator_eq_adjointSwapDissipator_add_id]
  rfl

/-- Formal adjoint of `adjointSwapDissipator ket` equals `basicDissipator ket - LinearMap.id`. -/
theorem formalAdjointComplexDissipator_adjointSwapDissipator (ket : HilbertBasis ℕ ℂ F) :
    formalAdjointComplexDissipator ket (adjointSwapDissipator ket) =
      basicDissipator ket - LinearMap.id := by
  have h : adjointSwapDissipator ket =
      formalAdjointComplexDissipator ket (basicDissipator ket) - LinearMap.id := by
    rw [formalAdjointComplexDissipator_basicDissipator_eq_adjointSwapDissipator_add_id,
      add_sub_cancel_right]
  rw [h, formalAdjointComplexDissipator_sub ket
      (isPolynomialDissipator_formalAdjointComplexDissipator ket
        (isPolynomialDissipator_basicDissipator ket))
      (isPolynomialDissipator_id ket),
    formalAdjointComplexDissipator_formalAdjointComplexDissipator
      (isPolynomialDissipator_basicDissipator ket),
    formalAdjointComplexDissipator_id]

/-- `symmetricDissipator ket` is formally self-adjoint:
$D_{\mathrm{sym}}^\dagger = D_{\mathrm{sym}}$. -/
theorem formalAdjointComplexDissipator_symmetricDissipator (ket : HilbertBasis ℕ ℂ F) :
    formalAdjointComplexDissipator ket (symmetricDissipator ket) = symmetricDissipator ket := by
  rw [symmetricDissipator_def, formalAdjointComplexDissipator_add ket
      (isPolynomialDissipator_basicDissipator ket)
      (isPolynomialDissipator_adjointSwapDissipator ket),
    formalAdjointComplexDissipator_basicDissipator_eq_adjointSwapDissipator_add_id,
    formalAdjointComplexDissipator_adjointSwapDissipator]
  refine LinearMap.ext fun T ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply]
  module

private lemma inner_number_sandwich_real (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket) :
    starRingEnd ℂ ⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
      (sandwichBosonPoly ket bpNumber 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ =
      ⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
        (sandwichBosonPoly ket bpNumber 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ := by
  have h1 : sandwichBosonPoly ket bpNumber 1 (toComplexCore ket ρ) =
      sandwichBosonPoly ket bpCreate 1
        (sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ)) := by
    rw [sandwichBosonPoly_sandwichBosonPoly, one_mul, bpNumber_def]
  rw [← coe_toComplexCore ket ρ, h1, inner_sandwichBosonPoly_right, bosonPolyStar_bpCreate,
    bosonPolyStar_one]
  have him : (⟪(sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F),
      (sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).im = 0 :=
    inner_self_im (𝕜 := ℂ) _
  exact Complex.conj_eq_iff_im.mpr him

/-- Trace reduction $\langle \rho, D_1 \rho \rangle_{\mathrm{HS}} =
\mathrm{tr}(\rho a \rho a^\dagger - a^\dagger a \rho^2)$ in $\mathbb{C}$. -/
theorem inner_basicDissipator_eq_operatorTrace (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) :
    ((⟪(ρ : HermitianHS F), dissipatorOnCore ket (basicDissipator ket)
        (isSymmetricDissipator_basicDissipator ket) ρ⟫_ℝ : ℝ) : ℂ) =
      ((ρ : HermitianHS F).toCLM ∘L
          (sandwichBosonPoly ket bpAnnihil bpCreate
            (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap -
        (sandwichBosonPoly ket bpNumber 1
          (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap ∘L
          (ρ : HermitianHS F).toCLM).operatorTrace := by
  let Dρ := dissipatorOnCore ket (basicDissipator ket)
    (isSymmetricDissipator_basicDissipator ket) ρ
  let T1 : ComplexHSOp F :=
    (sandwichBosonPoly ket bpAnnihil bpCreate (toComplexCore ket ρ) : ComplexHSOp F)
  let T2 : ComplexHSOp F :=
    (sandwichBosonPoly ket bpNumber 1 (toComplexCore ket ρ) : ComplexHSOp F)
  let T3 : ComplexHSOp F :=
    (sandwichBosonPoly ket 1 bpNumber (toComplexCore ket ρ) : ComplexHSOp F)
  have hL : ((⟪(ρ : HermitianHS F), Dρ⟫_ℝ : ℝ) : ℂ) =
      ⟪(ρ : HermitianHS F).toHilbertSchmidtOp, Dρ.toHilbertSchmidtOp⟫_ℂ :=
    (inner_toHilbertSchmidtOp_eq_inner (ρ : HermitianHS F) Dρ).symm
  have hDρ : Dρ.toHilbertSchmidtOp = T1 - (1 / 2 : ℂ) • T2 - (1 / 2 : ℂ) • T3 := by
    rw [toHilbertSchmidtOp_dissipatorOnCore, basicDissipator_apply]
    rfl
  have hT3 : ⟪(ρ : HermitianHS F).toHilbertSchmidtOp, T3⟫_ℂ =
      ⟪(ρ : HermitianHS F).toHilbertSchmidtOp, T2⟫_ℂ := by
    have hT3_adj : T3 = hsAdjoint T2 := by
      dsimp only [T3, T2]
      rw [← coe_complexCoreStar]
      congr 1
      rw [complexCoreStar_sandwichBosonPoly, bosonPolyStar_one, bosonPolyStar_bpNumber,
        complexCoreStar_toComplexCore]
    rw [hT3_adj]
    have hs : ⟪hsAdjoint T2, (ρ : HermitianHS F).toHilbertSchmidtOp⟫_ℂ =
        ⟪hsAdjoint (ρ : HermitianHS F).toHilbertSchmidtOp, T2⟫_ℂ :=
      inner_hsAdjoint_left T2 (ρ : HermitianHS F).toHilbertSchmidtOp
    have hρ : hsAdjoint (ρ : HermitianHS F).toHilbertSchmidtOp =
        (ρ : HermitianHS F).toHilbertSchmidtOp :=
      TauCeti.OperatorGauge.Carrier.ext <| by
        rw [toContinuousLinearMap_hsAdjoint, ← HermitianHS.toCLM_def,
          (ρ : HermitianHS F).adjoint_toCLM]
    rw [hρ] at hs
    rw [← inner_conj_symm, hs, inner_number_sandwich_real ket ρ]
  have hLHS : ((⟪(ρ : HermitianHS F), Dρ⟫_ℝ : ℝ) : ℂ) =
      ⟪(ρ : HermitianHS F).toHilbertSchmidtOp, T1⟫_ℂ -
        ⟪(ρ : HermitianHS F).toHilbertSchmidtOp, T2⟫_ℂ := by
    rw [hL, hDρ, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hT3]
    ring
  have h1 : ⟪(ρ : HermitianHS F).toHilbertSchmidtOp, T1⟫_ℂ =
      ((ρ : HermitianHS F).toCLM ∘L T1.toContinuousLinearMap).operatorTrace := by
    rw [TauCeti.HilbertSchmidtOp.inner_def, ← ContinuousLinearMap.operatorTrace_adjoint_comp,
      ← HermitianHS.toCLM_def, (ρ : HermitianHS F).adjoint_toCLM]
  have h2 : ⟪(ρ : HermitianHS F).toHilbertSchmidtOp, T2⟫_ℂ =
      (T2.toContinuousLinearMap ∘L (ρ : HermitianHS F).toCLM).operatorTrace := by
    rw [TauCeti.HilbertSchmidtOp.inner_def, ← ContinuousLinearMap.operatorTrace_adjoint_comp,
      ← HermitianHS.toCLM_def, (ρ : HermitianHS F).adjoint_toCLM]
    exact (ρ : HermitianHS F).isHilbertSchmidt_toCLM.operatorTrace_comp_comm
      T2.isHilbertSchmidt_toContinuousLinearMap
  have hsub : ((ρ : HermitianHS F).toCLM ∘L T1.toContinuousLinearMap -
        T2.toContinuousLinearMap ∘L (ρ : HermitianHS F).toCLM).operatorTrace =
      ((ρ : HermitianHS F).toCLM ∘L T1.toContinuousLinearMap).operatorTrace -
        (T2.toContinuousLinearMap ∘L (ρ : HermitianHS F).toCLM).operatorTrace := by
    have hm1 := ((ρ : HermitianHS F).isHilbertSchmidt_toCLM).comp_mem_traceClass
      T1.isHilbertSchmidt_toContinuousLinearMap
    have hm2 := (T2.isHilbertSchmidt_toContinuousLinearMap).comp_mem_traceClass
      (ρ : HermitianHS F).isHilbertSchmidt_toCLM
    have hdiag1 := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hm1
      (exists_hilbertBasis ℂ (JCStateSpace F)).choose_spec.choose
    have hdiag2 := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hm2
      (exists_hilbertBasis ℂ (JCStateSpace F)).choose_spec.choose
    exact ContinuousLinearMap.operatorTrace_sub hdiag1 hdiag2
  rw [hLHS, h1, h2, ← hsub]

/-- Real-part trace reduction $\langle \rho, D_1 \rho \rangle_{\mathrm{HS}} =
\mathrm{Re}\,\mathrm{tr}(\rho a \rho a^\dagger - a^\dagger a \rho^2)$. -/
theorem inner_basicDissipator_eq_re_operatorTrace (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) :
    ⟪(ρ : HermitianHS F), dissipatorOnCore ket (basicDissipator ket)
        (isSymmetricDissipator_basicDissipator ket) ρ⟫_ℝ =
      ((ρ : HermitianHS F).toCLM ∘L
          (sandwichBosonPoly ket bpAnnihil bpCreate
            (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap -
        (sandwichBosonPoly ket bpNumber 1
          (toComplexCore ket ρ) : ComplexHSOp F).toContinuousLinearMap ∘L
          (ρ : HermitianHS F).toCLM).operatorTrace.re := by
  have h := congrArg Complex.re (inner_basicDissipator_eq_operatorTrace ket ρ)
  simpa using h

end BasicDissipatorProps

section SpectralAndCommutator
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Finite-dimensional photon-cutoff subspace $\mathrm{span}\{|n, s\rangle : n \le N\}$. -/
def photonSubmodule (ket : HilbertBasis ℕ ℂ F) (N : ℕ) : Submodule ℂ (JCStateSpace F) :=
  Submodule.span ℂ (Set.range fun p : Fin (N + 1) × SpinSign ↦ basisKet ket p.1 p.2)

theorem photonSubmodule_def (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    photonSubmodule ket N =
      Submodule.span ℂ (Set.range fun p : Fin (N + 1) × SpinSign ↦ basisKet ket p.1 p.2) := by
  rfl

theorem basisKet_mem_photonSubmodule (ket : HilbertBasis ℕ ℂ F) {n N : ℕ} (hn : n ≤ N)
    (s : SpinSign) : basisKet ket n s ∈ photonSubmodule ket N := by
  rw [photonSubmodule_def]
  exact Submodule.subset_span ⟨(⟨n, Nat.lt_succ_of_le hn⟩, s), rfl⟩

theorem photonSubmodule_mono (ket : HilbertBasis ℕ ℂ F) {M N : ℕ} (hMN : M ≤ N) :
    photonSubmodule ket M ≤ photonSubmodule ket N := by
  rw [photonSubmodule_def, Submodule.span_le]
  rintro _ ⟨⟨k, s⟩, rfl⟩
  exact basisKet_mem_photonSubmodule ket (le_trans (Nat.lt_succ_iff.mp k.isLt) hMN) s

theorem photonSubmodule_le_finiteKetSubmodule (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    photonSubmodule ket N ≤ finiteKetSubmodule ket := by
  rw [photonSubmodule_def, Submodule.span_le]
  rintro _ ⟨⟨k, s⟩, rfl⟩
  exact basisKet_mem_finiteKetSubmodule ket k s

theorem mem_photonSubmodule_iff (ket : HilbertBasis ℕ ℂ F) (y : JCStateSpace F) (N : ℕ) :
    y ∈ photonSubmodule ket N ↔
      ∀ (n : ℕ) (s : SpinSign), N < n → ⟪basisKet ket n s, y⟫_ℂ = 0 := by
  constructor
  · intro hy n s hn
    rw [photonSubmodule_def] at hy
    refine Submodule.span_induction (fun _ ⟨p, hp⟩ ↦ hp ▸ ?_) (by simp)
      (fun _ _ _ _ hx hz ↦ by rw [inner_add_right, hx, hz, add_zero])
      (fun c _ _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hy
    rw [inner_basisKet]
    have hne : n ≠ (p.1 : ℕ) := ne_of_gt (lt_of_le_of_lt (Nat.lt_succ_iff.mp p.1.isLt) hn)
    simp [hne]
  · intro hy
    rw [eq_sum_basisKet_of_bound ket hy]
    refine Submodule.sum_mem _ fun n hn ↦ Submodule.sum_mem _ fun s _ ↦ ?_
    exact Submodule.smul_mem _ _ (basisKet_mem_photonSubmodule ket (Finset.mem_Iic.mp hn) s)

private def photonBasisKet (ket : HilbertBasis ℕ ℂ F) (N : ℕ) (p : Fin (N + 1) × SpinSign) :
    ↥(photonSubmodule ket N) :=
  ⟨basisKet ket p.1 p.2, basisKet_mem_photonSubmodule ket (Nat.lt_succ_iff.mp p.1.isLt) p.2⟩

private lemma orthonormal_photonBasisKet (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    Orthonormal ℂ (photonBasisKet ket N) := by
  rw [orthonormal_iff_ite]
  intro p q
  change ⟪basisKet ket p.1 p.2, basisKet ket q.1 q.2⟫_ℂ = _
  rw [inner_basisKet]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hneq : ¬((p.1 : ℕ) = (q.1 : ℕ) ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦
      hpq (Prod.ext (Fin.ext h1) h2)
    simp [hpq, hneq]

private lemma top_le_span_photonBasisKet (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    ⊤ ≤ Submodule.span ℂ (Set.range (photonBasisKet ket N)) := by
  intro u _
  have hu : (u : JCStateSpace F) ∈
      Submodule.map (photonSubmodule ket N).subtype
        (Submodule.span ℂ (Set.range (photonBasisKet ket N))) := by
    have hmem : (u : JCStateSpace F) ∈
        Submodule.span ℂ (Set.range fun p : Fin (N + 1) × SpinSign ↦ basisKet ket p.1 p.2) := by
      rw [← photonSubmodule_def]
      exact u.2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨p, rfl⟩
      exact ⟨photonBasisKet ket N p, Submodule.subset_span ⟨p, rfl⟩, rfl⟩
    · exact Submodule.zero_mem _
    · intro y z _ _ hy hz
      exact Submodule.add_mem _ hy hz
    · intro c y _ hy
      exact Submodule.smul_mem _ c hy
  rcases hu with ⟨v, hv, hvu⟩
  exact Subtype.ext hvu ▸ hv

/-- Orthonormal basis of `photonSubmodule ket N` indexed by `Fin (N + 1) × SpinSign`. -/
def photonOrthonormalBasis (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    OrthonormalBasis (Fin (N + 1) × SpinSign) ℂ ↥(photonSubmodule ket N) :=
  OrthonormalBasis.mk (orthonormal_photonBasisKet ket N) (top_le_span_photonBasisKet ket N)

private lemma finiteDimensional_photonSubmodule (ket : HilbertBasis ℕ ℂ F) (N : ℕ) :
    FiniteDimensional ℂ ↥(photonSubmodule ket N) :=
  Module.Finite.of_basis (photonOrthonormalBasis ket N).toBasis

private lemma annihilOp_mem_photonSubmodule (ket : HilbertBasis ℕ ℂ F) {N : ℕ}
    {u : finiteKetSubmodule ket} (hu : (u : JCStateSpace F) ∈ photonSubmodule ket N) :
    (annihilOp ket u : JCStateSpace F) ∈ photonSubmodule ket N := by
  rw [mem_photonSubmodule_iff] at hu ⊢
  intro n s hn
  rw [← coe_basisKetMem ket n s, ← inner_createOp_eq_annihilOp, createOp_basisKetMem,
    Submodule.coe_smul_of_tower, coe_basisKetMem, inner_smul_left,
    hu (n + 1) s (Nat.lt_succ_of_lt hn), mul_zero]

private lemma createOp_mem_photonSubmodule_succ (ket : HilbertBasis ℕ ℂ F) {N : ℕ}
    {u : finiteKetSubmodule ket} (hu : (u : JCStateSpace F) ∈ photonSubmodule ket N) :
    (createOp ket u : JCStateSpace F) ∈ photonSubmodule ket (N + 1) := by
  rw [mem_photonSubmodule_iff] at hu ⊢
  intro n s hn
  cases n with
  | zero => omega
  | succ m =>
    rw [← coe_basisKetMem ket (m + 1) s, ← inner_annihilOp_eq_createOp,
      annihilOp_basisKetMem_succ, Submodule.coe_smul_of_tower, coe_basisKetMem, inner_smul_left,
      hu m s (Nat.succ_lt_succ_iff.mp hn), mul_zero]

private lemma toCLM_basisKet_eq_zero_of_bound (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket)
    {M : ℕ} (hM : ∀ (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign),
      M < max n n' → matrixEntry ket ρ n s n' s' = 0)
    {n : ℕ} (hn : M < n) (s : SpinSign) :
    (ρ : HermitianHS F).toCLM (basisKet ket n s) = 0 := by
  have hzero (p : ℕ × SpinSign) :
      ((jcHilbertBasis ket).repr ((ρ : HermitianHS F).toCLM (basisKet ket n s)) p) •
        basisKet ket p.1 p.2 = 0 := by
    rw [HilbertBasis.repr_apply_apply, jcHilbertBasis_apply, ← matrixEntry_eq_inner,
      hM p.1 p.2 n s (lt_of_lt_of_le hn (le_max_right p.1 n)), zero_smul]
  rw [← ((jcHilbertBasis ket).hasSum_repr
    ((ρ : HermitianHS F).toCLM (basisKet ket n s))).tsum_eq]
  exact (tsum_congr fun p ↦ by
    simpa [jcHilbertBasis_apply] using hzero p).trans tsum_zero

private lemma toCLM_apply_mem_photonSubmodule_of_bound (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) {M : ℕ}
    (hM : ∀ (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign),
      M < max n n' → matrixEntry ket ρ n s n' s' = 0)
    (x : JCStateSpace F) :
    (ρ : HermitianHS F).toCLM x ∈ photonSubmodule ket M := by
  rw [mem_photonSubmodule_iff]
  intro n s hn
  rw [← (ρ : HermitianHS F).inner_toCLM_left, toCLM_basisKet_eq_zero_of_bound ket ρ hM hn s,
    inner_zero_left]

/-- Finite spectral resolution on a photon-cutoff subspace `photonSubmodule ket N`
containing the photon support of `ρ`. -/
theorem spectral_resolution_of_bound (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket)
    {M N : ℕ} (hM : ∀ (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign),
      M < max n n' → matrixEntry ket ρ n s n' s' = 0) (hMN : M ≤ N) :
    ∃ (ν : ℕ) (e : Fin ν → finiteKetSubmodule ket) (lam : Fin ν → ℝ),
      Orthonormal ℂ (fun i ↦ (e i : JCStateSpace F)) ∧
      (∀ i, (e i : JCStateSpace F) ∈ photonSubmodule ket N) ∧
      (∀ w : JCStateSpace F, w ∈ photonSubmodule ket N →
        w = ∑ i : Fin ν, ⟪(e i : JCStateSpace F), w⟫_ℂ • (e i : JCStateSpace F)) ∧
      (∀ i, (ρ : HermitianHS F).toCLM (e i : JCStateSpace F) =
        (lam i : ℂ) • (e i : JCStateSpace F)) ∧
      (ρ : HermitianHS F).toHilbertSchmidtOp =
        ∑ i : Fin ν, (lam i : ℂ) •
          TauCeti.HilbertSchmidtOp.rankOne (e i : JCStateSpace F) (e i : JCStateSpace F) := by
  have : FiniteDimensional ℂ ↥(photonSubmodule ket N) := finiteDimensional_photonSubmodule ket N
  let T : Module.End ℂ ↥(photonSubmodule ket N) :=
    { toFun x := ⟨(ρ : HermitianHS F).toCLM (x : JCStateSpace F),
        photonSubmodule_mono ket hMN (toCLM_apply_mem_photonSubmodule_of_bound ket ρ hM x.1)⟩
      map_add' x y := Subtype.ext (map_add _ _ _)
      map_smul' c x := Subtype.ext (map_smul _ _ _) }
  have hT : T.IsSymmetric := fun x y ↦ by
    change ⟪(ρ : HermitianHS F).toCLM (x : JCStateSpace F), (y : JCStateSpace F)⟫_ℂ =
      ⟪(x : JCStateSpace F), (ρ : HermitianHS F).toCLM (y : JCStateSpace F)⟫_ℂ
    exact (ρ : HermitianHS F).inner_toCLM_left x.1 y.1
  let ν : ℕ := Module.finrank ℂ ↥(photonSubmodule ket N)
  let b : OrthonormalBasis (Fin ν) ℂ ↥(photonSubmodule ket N) := hT.eigenvectorBasis rfl
  let lam : Fin ν → ℝ := hT.eigenvalues rfl
  let e : Fin ν → finiteKetSubmodule ket :=
    fun i ↦ ⟨(b i : JCStateSpace F), photonSubmodule_le_finiteKetSubmodule ket N (b i).2⟩
  refine ⟨ν, e, lam, ?_, fun i ↦ (b i).2, fun w hw ↦ ?_, fun i ↦ ?_, ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    change ⟪(b i : ↥(photonSubmodule ket N)), b j⟫_ℂ = _
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · have hrep := congrArg Subtype.val (b.sum_repr' ⟨w, hw⟩)
    simpa [e, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hrep.symm
  · have heig := congrArg Subtype.val (hT.apply_eigenvectorBasis rfl i)
    change (ρ : HermitianHS F).toCLM (e i : JCStateSpace F) =
      (lam i : ℂ) • (e i : JCStateSpace F) at heig
    exact heig
  · refine TauCeti.OperatorGauge.Carrier.ext ?_
    rw [← HermitianHS.toCLM_def]
    have hsum_clm : (∑ i : Fin ν, (lam i : ℂ) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ)
            (e i : JCStateSpace F) (e i : JCStateSpace F)).toContinuousLinearMap =
        ∑ i : Fin ν, ((lam i : ℂ) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ)
            (e i : JCStateSpace F) (e i : JCStateSpace F)).toContinuousLinearMap := by
      simp_rw [← TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]
      exact map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _) _ _
    rw [hsum_clm]
    have hdiff : (ρ : HermitianHS F).toCLM -
        ∑ i : Fin ν, ((lam i : ℂ) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ)
            (e i : JCStateSpace F) (e i : JCStateSpace F)).toContinuousLinearMap = 0 := by
      refine eq_zero_of_inner_basisKet_eq_zero ket fun m r n s ↦ ?_
      rw [sub_apply, inner_sub_right (𝕜 := ℂ), sum_apply, inner_sum (𝕜 := ℂ), sub_eq_zero]
      by_cases hn : n ≤ N
      · have hrep := congrArg Subtype.val (b.sum_repr'
          ⟨basisKet ket n s, basisKet_mem_photonSubmodule ket hn s⟩)
        have hket : basisKet ket n s =
            ∑ i : Fin ν, ⟪(e i : JCStateSpace F), basisKet ket n s⟫_ℂ • (e i : JCStateSpace F) :=
          by simpa [e, Submodule.coe_sum, Submodule.coe_smul_of_tower] using hrep.symm
        conv_lhs => rw [hket, map_sum, inner_sum (𝕜 := ℂ)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have heig := congrArg Subtype.val (hT.apply_eigenvectorBasis rfl i)
        change (ρ : HermitianHS F).toCLM (e i : JCStateSpace F) =
          (lam i : ℂ) • (e i : JCStateSpace F) at heig
        rw [map_smul, heig, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
          TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne, smul_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
          inner_smul_right, inner_smul_right, inner_smul_right]
        ring
      · have hMn : M < n := lt_of_le_of_lt hMN (not_le.mp hn)
        rw [toCLM_basisKet_eq_zero_of_bound ket ρ hM hMn s, inner_zero_right]
        refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
        have hei : ⟪(e i : JCStateSpace F), basisKet ket n s⟫_ℂ = 0 := by
          rw [← inner_conj_symm]
          have hmem : (e i : JCStateSpace F) ∈ photonSubmodule ket N := (b i).2
          rw [mem_photonSubmodule_iff] at hmem
          simp [hmem n s (not_le.mp hn)]
        rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
          TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne, smul_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hei, zero_smul, smul_zero,
          inner_zero_right]
    exact sub_eq_zero.mp hdiff

/-- Finite spectral resolution of every `ρ : finiteRankCore ket` in
`finiteKetSubmodule ket`. -/
theorem spectral_resolution_finiteRankCore (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket) :
    ∃ (ν : ℕ) (e : Fin ν → finiteKetSubmodule ket) (lam : Fin ν → ℝ),
      Orthonormal ℂ (fun i ↦ (e i : JCStateSpace F)) ∧
      (∀ i, (ρ : HermitianHS F).toCLM (e i : JCStateSpace F) =
        (lam i : ℂ) • (e i : JCStateSpace F)) ∧
      (ρ : HermitianHS F).toHilbertSchmidtOp =
        ∑ i : Fin ν, (lam i : ℂ) •
          TauCeti.HilbertSchmidtOp.rankOne (e i : JCStateSpace F) (e i : JCStateSpace F) := by
  obtain ⟨M, hM⟩ := (mem_finiteRankCore_iff_exists_bound ket (ρ : HermitianHS F)).mp ρ.2
  obtain ⟨ν, e, lam, hon, _, _, heig, hsum⟩ :=
    spectral_resolution_of_bound ket ρ hM (le_refl M)
  exact ⟨ν, e, lam, hon, heig, hsum⟩

/-- Commutator $[P, T] = P T - T P$ on `finiteRankComplexCore ket` for `P : BosonPoly`. -/
def commutatorPoly (ket : HilbertBasis ℕ ℂ F) (P : BosonPoly) :
    finiteRankComplexCore ket →ₗ[ℂ] finiteRankComplexCore ket :=
  sandwichBosonPoly ket P 1 - sandwichBosonPoly ket 1 P

theorem commutatorPoly_def (ket : HilbertBasis ℕ ℂ F) (P : BosonPoly) :
    commutatorPoly ket P = sandwichBosonPoly ket P 1 - sandwichBosonPoly ket 1 P := by rfl

@[simp, grind =] theorem commutatorPoly_apply (ket : HilbertBasis ℕ ℂ F) (P : BosonPoly)
    (T : finiteRankComplexCore ket) :
    commutatorPoly ket P T = sandwichBosonPoly ket P 1 T - sandwichBosonPoly ket 1 P T := by rfl

/-- Commutator $[a, \rho] = a \rho - \rho a$ on `finiteRankCore ket`. -/
def commutatorAnnihilCore (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket) :
    finiteRankComplexCore ket :=
  sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) -
    sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ)

theorem commutatorAnnihilCore_def (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket) :
    commutatorAnnihilCore ket ρ =
      sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) -
        sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) := by rfl

theorem commutatorAnnihilCore_eq_commutatorPoly (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) :
    commutatorAnnihilCore ket ρ = commutatorPoly ket bpAnnihil (toComplexCore ket ρ) := by rfl

private lemma inner_annihil_one_self (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket) :
    ⟪(sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F),
      (sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ =
      ⟪(sandwichBosonPoly ket bpNumber 1 (toComplexCore ket ρ) : ComplexHSOp F),
        (toComplexCore ket ρ : ComplexHSOp F)⟫_ℂ := by
  rw [inner_sandwichBosonPoly_right, bosonPolyStar_bpAnnihil, bosonPolyStar_one,
    sandwichBosonPoly_sandwichBosonPoly, one_mul, bpNumber_def]

private lemma inner_one_annihil_self (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket) :
    ⟪(sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) : ComplexHSOp F),
      (sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ =
      ⟪(sandwichBosonPoly ket 1 bpNumber (toComplexCore ket ρ) : ComplexHSOp F),
        (toComplexCore ket ρ : ComplexHSOp F)⟫_ℂ +
        ((‖(ρ : HermitianHS F)‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_sandwichBosonPoly_right, bosonPolyStar_one, bosonPolyStar_bpAnnihil,
    sandwichBosonPoly_sandwichBosonPoly, one_mul, sandwichBosonPoly_one_annihil_create,
    LinearMap.add_apply, LinearMap.id_apply, Submodule.coe_add, inner_add_left,
    coe_toComplexCore, inner_self_eq_norm_sq_to_K, ← HermitianHS.norm_def]
  norm_cast

private lemma inner_annihil_one_one_annihil (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket) :
    ⟪(sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F),
      (sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ =
      ⟪(sandwichBosonPoly ket bpAnnihil bpCreate (toComplexCore ket ρ) : ComplexHSOp F),
        (toComplexCore ket ρ : ComplexHSOp F)⟫_ℂ := by
  rw [inner_sandwichBosonPoly_right, bosonPolyStar_one, bosonPolyStar_bpAnnihil,
    sandwichBosonPoly_sandwichBosonPoly, one_mul, one_mul]

private lemma inner_basicDissipator_expand (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket) :
    ⟪(ρ : HermitianHS F), dissipatorOnCore ket (basicDissipator ket)
        (isSymmetricDissipator_basicDissipator ket) ρ⟫_ℝ =
      (⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
        (sandwichBosonPoly ket bpAnnihil bpCreate (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re -
      (1 / 2 : ℝ) * (⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
        (sandwichBosonPoly ket bpNumber 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re -
      (1 / 2 : ℝ) * (⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
        (sandwichBosonPoly ket 1 bpNumber (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re := by
  rw [HermitianHS.inner_def, toHilbertSchmidtOp_dissipatorOnCore, basicDissipator_apply,
    Submodule.coe_sub, Submodule.coe_sub, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower, inner_sub_right, inner_sub_right, inner_smul_right,
    inner_smul_right, Complex.sub_re, Complex.sub_re]
  simp [Complex.mul_re]

private lemma norm_sq_commutatorAnnihilCore_expand (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) :
    ‖(commutatorAnnihilCore ket ρ : ComplexHSOp F)‖ ^ 2 =
      (⟪(sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re +
      (⟪(sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re -
      2 * (⟪(sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), commutatorAnnihilCore_def, Submodule.coe_sub,
    inner_sub_left, inner_sub_right, inner_sub_right, RCLike.re_to_complex]
  simp only [Complex.sub_re]
  have hBA :
      (⟪(sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re =
      (⟪(sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re := by
    rw [← inner_conj_symm (𝕜 := ℂ), Complex.conj_re]
  linarith

/-- Exact commutator-norm identity:
$\langle \rho, D_1 \rho \rangle_{\mathrm{HS}} = -\frac{1}{2}\|[a, \rho]\|_{\mathrm{HS}}^2 +
\frac{1}{2}\|\rho\|_{\mathrm{HS}}^2$. -/
theorem inner_basicDissipator_eq_commutator_norm_sq (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) :
    ⟪(ρ : HermitianHS F), dissipatorOnCore ket (basicDissipator ket)
        (isSymmetricDissipator_basicDissipator ket) ρ⟫_ℝ =
      -(1 / 2 : ℝ) * ‖(commutatorAnnihilCore ket ρ : ComplexHSOp F)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(ρ : HermitianHS F)‖ ^ 2 := by
  have hAA_re :
      (⟪(sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re =
      (⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
        (sandwichBosonPoly ket bpNumber 1 (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re := by
    rw [inner_annihil_one_self, ← inner_conj_symm (𝕜 := ℂ), Complex.conj_re, coe_toComplexCore]
  have hBB_re :
      (⟪(sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re =
      (⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
        (sandwichBosonPoly ket 1 bpNumber (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re +
        ‖(ρ : HermitianHS F)‖ ^ 2 := by
    rw [inner_one_annihil_self, Complex.add_re, Complex.ofReal_re, ← inner_conj_symm (𝕜 := ℂ),
      Complex.conj_re, coe_toComplexCore]
  have hAB_re :
      (⟪(sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F),
        (sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) : ComplexHSOp F)⟫_ℂ).re =
      (⟪(ρ : HermitianHS F).toHilbertSchmidtOp,
        (sandwichBosonPoly ket bpAnnihil bpCreate (toComplexCore ket ρ) :
          ComplexHSOp F)⟫_ℂ).re := by
    rw [inner_annihil_one_one_annihil, ← inner_conj_symm (𝕜 := ℂ), Complex.conj_re,
      coe_toComplexCore]
  rw [norm_sq_commutatorAnnihilCore_expand, hAA_re, hBB_re, hAB_re, inner_basicDissipator_expand]
  ring

/-- Exact commutator-norm identity for the formal adjoint $D_1^\dagger$ on `finiteRankCore ket`. -/
theorem inner_formalAdjointBasicDissipator_eq_commutator_norm_sq (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) :
    ⟪(ρ : HermitianHS F), formalAdjointOnCore ket (basicDissipator ket)
        (isPolynomialDissipator_basicDissipator ket)
        (isSymmetricDissipator_basicDissipator ket) ρ⟫_ℝ =
      -(1 / 2 : ℝ) * ‖(commutatorAnnihilCore ket ρ : ComplexHSOp F)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖(ρ : HermitianHS F)‖ ^ 2 := by
  rw [inner_formalAdjointOnCore_self, inner_basicDissipator_eq_commutator_norm_sq]

private lemma sandwichBosonPoly_annihil_one_rankOneCore (ket : HilbertBasis ℕ ℂ F)
    (u v : finiteKetSubmodule ket) :
    sandwichBosonPoly ket bpAnnihil 1 (rankOneCore ket u v) =
      rankOneCore ket u (annihilOp ket v) := by
  refine ext_finiteRankComplexCore_of_inner ket fun x y ↦ ?_
  rw [inner_sandwichBosonPoly_apply, bosonPolyStar_bpAnnihil, map_one, one_apply_eq_self,
    evalBosonPoly_bpCreate, coe_rankOneCore, coe_rankOneCore,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    inner_smul_right, inner_smul_right, inner_createOp_eq_annihilOp, mul_comm]

private lemma sandwichBosonPoly_one_annihil_rankOneCore (ket : HilbertBasis ℕ ℂ F)
    (u v : finiteKetSubmodule ket) :
    sandwichBosonPoly ket 1 bpAnnihil (rankOneCore ket u v) =
      rankOneCore ket (createOp ket u) v := by
  refine ext_finiteRankComplexCore_of_inner ket fun x y ↦ ?_
  rw [inner_sandwichBosonPoly_apply, bosonPolyStar_one, map_one, one_apply_eq_self,
    evalBosonPoly_bpAnnihil, coe_rankOneCore, coe_rankOneCore,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
    TauCeti.HilbertSchmidtOp.toContinuousLinearMap_rankOne,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, innerSL_apply_apply,
    inner_smul_right, inner_smul_right, ← inner_createOp_eq_annihilOp]

private lemma spectral_rankOne_orthonormal (ket : HilbertBasis ℕ ℂ F) {ν : ℕ}
    (e : Fin ν → finiteKetSubmodule ket)
    (hon : Orthonormal ℂ (fun i ↦ (e i : JCStateSpace F))) :
    Orthonormal ℂ (fun p : Fin ν × Fin ν ↦
      TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ)
        (e p.2 : JCStateSpace F) (e p.1 : JCStateSpace F)) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [TauCeti.HilbertSchmidtOp.inner_rankOne, orthonormal_iff_ite.mp hon q.2 p.2,
    orthonormal_iff_ite.mp hon p.1 q.1]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;>
    simp [Prod.ext_iff, h1, h2, eq_comm]

private lemma spectral_norm_sq_eq (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket)
    {ν : ℕ} (e : Fin ν → finiteKetSubmodule ket) (lam : Fin ν → ℝ)
    (hon : Orthonormal ℂ (fun i ↦ (e i : JCStateSpace F)))
    (hspec : (ρ : HermitianHS F).toHilbertSchmidtOp =
      ∑ i : Fin ν, (lam i : ℂ) •
        TauCeti.HilbertSchmidtOp.rankOne (e i : JCStateSpace F) (e i : JCStateSpace F)) :
    ‖(ρ : HermitianHS F)‖ ^ 2 = ∑ i : Fin ν, lam i ^ 2 := by
  rw [HermitianHS.norm_def, hspec, norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right,
    TauCeti.HilbertSchmidtOp.inner_rankOne, Complex.conj_ofReal]
  have hdiag : ∀ j : Fin ν,
      (∑ i : Fin ν, (lam i : ℂ) * ((lam j : ℂ) *
        (⟪(e i : JCStateSpace F), (e j : JCStateSpace F)⟫_ℂ *
          ⟪(e j : JCStateSpace F), (e i : JCStateSpace F)⟫_ℂ))).re = lam j ^ 2 := by
    intro j
    rw [Finset.sum_eq_single j]
    · have h1 := (orthonormal_iff_ite.mp hon j j)
      simp only [↓reduceIte] at h1
      rw [h1, mul_one, mul_one, ← sq]
      norm_cast
    · intro i _ hij
      have h1 := (orthonormal_iff_ite.mp hon i j)
      simp [hij] at h1
      simp [h1]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [RCLike.re_to_complex, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ hdiag j

private lemma rankOne_sum_right {ν : ℕ} (u : JCStateSpace F) (c : Fin ν → ℂ)
    (v : Fin ν → JCStateSpace F) :
    TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) u (∑ i : Fin ν, c i • v i) =
      ∑ i : Fin ν, c i • TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) u (v i) := by
  induction (Finset.univ : Finset (Fin ν)) using Finset.cons_induction with
  | empty => simp [TauCeti.HilbertSchmidtOp.rankOne_zero_right]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, TauCeti.HilbertSchmidtOp.rankOne_add_right,
      TauCeti.HilbertSchmidtOp.rankOne_smul_right, ih]

private lemma rankOne_sum_left {ν : ℕ} (c : Fin ν → ℂ) (u : Fin ν → JCStateSpace F)
    (v : JCStateSpace F) :
    TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (∑ i : Fin ν, c i • u i) v =
      ∑ i : Fin ν, (starRingEnd ℂ (c i)) •
        TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ) (u i) v := by
  induction (Finset.univ : Finset (Fin ν)) using Finset.cons_induction with
  | empty => simp [TauCeti.HilbertSchmidtOp.rankOne_zero_left]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, TauCeti.HilbertSchmidtOp.rankOne_add_left,
      TauCeti.HilbertSchmidtOp.rankOne_smul_left, ih]

private lemma commutatorAnnihilCore_spectral_expand (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) {M ν : ℕ}
    (hM : ∀ (n : ℕ) (s : SpinSign) (n' : ℕ) (s' : SpinSign),
      M < max n n' → matrixEntry ket ρ n s n' s' = 0)
    (e : Fin ν → finiteKetSubmodule ket) (lam : Fin ν → ℝ)
    (he_mem : ∀ i, (e i : JCStateSpace F) ∈ photonSubmodule ket (M + 1))
    (hspan : ∀ w : JCStateSpace F, w ∈ photonSubmodule ket (M + 1) →
      w = ∑ i : Fin ν, ⟪(e i : JCStateSpace F), w⟫_ℂ • (e i : JCStateSpace F))
    (heig : ∀ i, (ρ : HermitianHS F).toCLM (e i : JCStateSpace F) =
      (lam i : ℂ) • (e i : JCStateSpace F))
    (hspec : (ρ : HermitianHS F).toHilbertSchmidtOp =
      ∑ i : Fin ν, (lam i : ℂ) •
        TauCeti.HilbertSchmidtOp.rankOne (e i : JCStateSpace F) (e i : JCStateSpace F)) :
    (commutatorAnnihilCore ket ρ : ComplexHSOp F) =
      ∑ i : Fin ν, ∑ k : Fin ν,
        (((lam k - lam i : ℝ) : ℂ) *
          ⟪(e i : JCStateSpace F), (annihilOp ket (e k) : JCStateSpace F)⟫_ℂ) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ)
            (e k : JCStateSpace F) (e i : JCStateSpace F) := by
  have hrho_core : toComplexCore ket ρ =
      ∑ k : Fin ν, (lam k : ℂ) • rankOneCore ket (e k) (e k) := by
    apply Subtype.ext
    rw [coe_toComplexCore, hspec, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, coe_rankOneCore]
  have ha_exp (k : Fin ν) : annihilOp ket (e k) =
      ∑ i : Fin ν, ⟪(e i : JCStateSpace F), (annihilOp ket (e k) : JCStateSpace F)⟫_ℂ • e i := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp_rw [Submodule.coe_smul_of_tower]
    exact hspan _ (annihilOp_mem_photonSubmodule ket (he_mem k))
  have hc_exp (k : Fin ν) (hk : lam k ≠ 0) : createOp ket (e k) =
      ∑ i : Fin ν, ⟪(e i : JCStateSpace F), (createOp ket (e k) : JCStateSpace F)⟫_ℂ • e i := by
    have hek_M : (e k : JCStateSpace F) ∈ photonSubmodule ket M := by
      have hvec : (e k : JCStateSpace F) =
          (lam k : ℂ)⁻¹ • (ρ : HermitianHS F).toCLM (e k : JCStateSpace F) := by
        rw [heig k, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hk), one_smul]
      rw [hvec]
      exact Submodule.smul_mem _ _ (toCLM_apply_mem_photonSubmodule_of_bound ket ρ hM _)
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp_rw [Submodule.coe_smul_of_tower]
    exact hspan _ (createOp_mem_photonSubmodule_succ ket hek_M)
  have hterm1 : (sandwichBosonPoly ket bpAnnihil 1 (toComplexCore ket ρ) : ComplexHSOp F) =
      ∑ i : Fin ν, ∑ k : Fin ν,
        ((lam k : ℂ) * ⟪(e i : JCStateSpace F), (annihilOp ket (e k) : JCStateSpace F)⟫_ℂ) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ)
            (e k : JCStateSpace F) (e i : JCStateSpace F) := by
    rw [hrho_core, map_sum, Submodule.coe_sum]
    have hswap : (∑ k : Fin ν, ((lam k : ℂ) •
        sandwichBosonPoly ket bpAnnihil 1 (rankOneCore ket (e k) (e k)) :
          ComplexHSOp F)) =
        ∑ k : Fin ν, ∑ i : Fin ν,
          ((lam k : ℂ) * ⟪(e i : JCStateSpace F),
            (annihilOp ket (e k) : JCStateSpace F)⟫_ℂ) •
            TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ)
              (e k : JCStateSpace F) (e i : JCStateSpace F) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sandwichBosonPoly_annihil_one_rankOneCore]
      conv_lhs => rw [ha_exp k]
      rw [coe_rankOneCore, Submodule.coe_sum]
      simp_rw [Submodule.coe_smul_of_tower]
      rw [rankOne_sum_right, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]
    rw [Finset.sum_comm] at hswap
    rw [← hswap]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [LinearMap.map_smul, Submodule.coe_smul_of_tower]
  have hterm2 : (sandwichBosonPoly ket 1 bpAnnihil (toComplexCore ket ρ) : ComplexHSOp F) =
      ∑ i : Fin ν, ∑ k : Fin ν,
        ((lam i : ℂ) * ⟪(e i : JCStateSpace F), (annihilOp ket (e k) : JCStateSpace F)⟫_ℂ) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ)
            (e k : JCStateSpace F) (e i : JCStateSpace F) := by
    rw [hrho_core, map_sum, Submodule.coe_sum]
    have hswap : (∑ k : Fin ν, ((lam k : ℂ) •
        sandwichBosonPoly ket 1 bpAnnihil (rankOneCore ket (e k) (e k)) :
          ComplexHSOp F)) =
        ∑ k : Fin ν, ∑ i : Fin ν,
          ((lam k : ℂ) * ⟪(e k : JCStateSpace F),
            (annihilOp ket (e i) : JCStateSpace F)⟫_ℂ) •
            TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ)
              (e i : JCStateSpace F) (e k : JCStateSpace F) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk : lam k = 0
      · simp [hk]
      rw [sandwichBosonPoly_one_annihil_rankOneCore, hc_exp k hk,
        coe_rankOneCore, Submodule.coe_sum]
      simp_rw [Submodule.coe_smul_of_tower]
      rw [rankOne_sum_left, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, inner_conj_symm, inner_createOp_eq_annihilOp]
    rw [← hswap]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [LinearMap.map_smul, Submodule.coe_smul_of_tower]
  rw [commutatorAnnihilCore_def, Submodule.coe_sub, hterm1, hterm2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sub_smul, Complex.ofReal_sub]
  congr 1
  ring

private lemma commutatorAnnihilCore_norm_sq_spectral (ket : HilbertBasis ℕ ℂ F)
    (ρ : finiteRankCore ket) {ν : ℕ} (e : Fin ν → finiteKetSubmodule ket) (lam : Fin ν → ℝ)
    (hon : Orthonormal ℂ (fun i ↦ (e i : JCStateSpace F)))
    (hcomm_expand : (commutatorAnnihilCore ket ρ : ComplexHSOp F) =
      ∑ i : Fin ν, ∑ k : Fin ν,
        (((lam k - lam i : ℝ) : ℂ) *
          ⟪(e i : JCStateSpace F), (annihilOp ket (e k) : JCStateSpace F)⟫_ℂ) •
          TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ)
            (e k : JCStateSpace F) (e i : JCStateSpace F)) :
    ‖(commutatorAnnihilCore ket ρ : ComplexHSOp F)‖ ^ 2 =
      ∑ i : Fin ν, ∑ k : Fin ν,
        ‖⟪(e i : JCStateSpace F), (annihilOp ket (e k) : JCStateSpace F)⟫_ℂ‖ ^ 2 *
          (lam i - lam k) ^ 2 := by
  have hrank_orth := spectral_rankOne_orthonormal ket e hon
  rw [hcomm_expand, norm_sq_eq_re_inner (𝕜 := ℂ), ← Fintype.sum_prod_type']
  let rhsF : Fin ν → Fin ν → ℝ := fun i k ↦
    ‖⟪(e i : JCStateSpace F), (annihilOp ket (e k) : JCStateSpace F)⟫_ℂ‖ ^ 2 *
      (lam i - lam k) ^ 2
  have hrhs : (∑ i : Fin ν, ∑ k : Fin ν,
      ‖⟪(e i : JCStateSpace F), (annihilOp ket (e k) : JCStateSpace F)⟫_ℂ‖ ^ 2 *
        (lam i - lam k) ^ 2) = ∑ p : Fin ν × Fin ν, rhsF p.1 p.2 :=
    (Fintype.sum_prod_type' rhsF).symm
  rw [hrhs]
  let c : Fin ν × Fin ν → ℂ := fun p ↦ ((lam p.2 - lam p.1 : ℝ) : ℂ) *
    ⟪(e p.1 : JCStateSpace F), (annihilOp ket (e p.2) : JCStateSpace F)⟫_ℂ
  change (⟪∑ p : Fin ν × Fin ν, c p • TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ)
        (e p.2 : JCStateSpace F) (e p.1 : JCStateSpace F),
      ∑ q : Fin ν × Fin ν, c q • TauCeti.HilbertSchmidtOp.rankOne (𝕜 := ℂ)
        (e q.2 : JCStateSpace F) (e q.1 : JCStateSpace F)⟫_ℂ).re =
    ∑ p : Fin ν × Fin ν, rhsF p.1 p.2
  rw [sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_sum, Complex.re_sum, Finset.sum_eq_single p]
  · rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp hrank_orth p p)]
    simp only [↓reduceIte, mul_one]
    have hsq : (starRingEnd ℂ (c p) * c p).re = ‖c p‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hsq]
    dsimp only [c, rhsF]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, sub_sq,
      sub_sq (lam p.1) (lam p.2)]
    ring
  · intro q _ hqp
    rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp hrank_orth p q)]
    simp [hqp.symm]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- Spectral-sum representation of $\langle \rho, D_1 \rho \rangle_{\mathrm{HS}}$ on an
orthonormal eigenbasis spanning `photonSubmodule ket (M + 1)`. -/
theorem exists_spectral_sum_basicDissipator (ket : HilbertBasis ℕ ℂ F) (ρ : finiteRankCore ket) :
    ∃ (ν : ℕ) (e : Fin ν → finiteKetSubmodule ket) (lam : Fin ν → ℝ),
      Orthonormal ℂ (fun i ↦ (e i : JCStateSpace F)) ∧
      (ρ : HermitianHS F).toHilbertSchmidtOp =
        ∑ i : Fin ν, (lam i : ℂ) •
          TauCeti.HilbertSchmidtOp.rankOne (e i : JCStateSpace F) (e i : JCStateSpace F) ∧
      ‖(ρ : HermitianHS F)‖ ^ 2 = ∑ i : Fin ν, lam i ^ 2 ∧
      ‖(commutatorAnnihilCore ket ρ : ComplexHSOp F)‖ ^ 2 =
        ∑ i : Fin ν, ∑ k : Fin ν,
          ‖⟪(e i : JCStateSpace F), (annihilOp ket (e k) : JCStateSpace F)⟫_ℂ‖ ^ 2 *
            (lam i - lam k) ^ 2 ∧
      ⟪(ρ : HermitianHS F), dissipatorOnCore ket (basicDissipator ket)
          (isSymmetricDissipator_basicDissipator ket) ρ⟫_ℝ =
        -(1 / 2 : ℝ) * (∑ i : Fin ν, ∑ k : Fin ν,
          ‖⟪(e i : JCStateSpace F), (annihilOp ket (e k) : JCStateSpace F)⟫_ℂ‖ ^ 2 *
            (lam i - lam k) ^ 2) +
          (1 / 2 : ℝ) * ∑ i : Fin ν, lam i ^ 2 := by
  obtain ⟨M, hM⟩ := (mem_finiteRankCore_iff_exists_bound ket (ρ : HermitianHS F)).mp ρ.2
  obtain ⟨ν, e, lam, hon, he_mem, hspan, heig, hspec⟩ :=
    spectral_resolution_of_bound ket ρ hM (Nat.le_succ M)
  have hnorm_rho := spectral_norm_sq_eq ket ρ e lam hon hspec
  have hcomm_expand :=
    commutatorAnnihilCore_spectral_expand ket ρ hM e lam he_mem hspan heig hspec
  have hnorm_comm := commutatorAnnihilCore_norm_sq_spectral ket ρ e lam hon hcomm_expand
  refine ⟨ν, e, lam, hon, hspec, hnorm_rho, hnorm_comm, ?_⟩
  rw [inner_basicDissipator_eq_commutator_norm_sq, hnorm_comm, hnorm_rho]

end SpectralAndCommutator

end
end Papers.arxiv_2603_17553
