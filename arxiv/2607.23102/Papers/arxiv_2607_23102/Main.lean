module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Wu and Hengyun Yang, "Local Derivations
   on a Block-type Lie Algebra", arXiv:2607.23102, https://arxiv.org/abs/2607.23102. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23102.Basic
import Papers.arxiv_2607_23102.Normalization
import Papers.arxiv_2607_23102.Vanishing

/-!
# Local Derivations on the Block-Type Lie Algebra Are Derivations

This module establishes the main theorem of Shiyu Wu and Hengyun Yang (*Local Derivations on a
Block-type Lie Algebra*, `arXiv:2607.23102`): every local Lie derivation of the Block-type Lie
algebra $\mathcal{B}$ over any field $K$ of characteristic zero (and in particular over
$\mathbb{C}$) is a global Lie derivation, i.e.,
$\mathrm{LDer}(\mathcal{B}) = \mathrm{Der}(\mathcal{B})$.

## Main declarations

* `Papers.arxiv_2607_23102.BlockTypeLie.isDerivation_of_isLocalDerivation`: over any field `K` of
  characteristic zero, every local Lie derivation of `BlockTypeLie K` equals a global Lie
  derivation.
* `Papers.arxiv_2607_23102.BlockTypeLie.isLocalDerivation_iff_exists_derivation`: equivalence
  between local and global Lie derivations on `BlockTypeLie K`.
* `Papers.arxiv_2607_23102.BlockTypeLie.not_isProperLocalDerivation`: `BlockTypeLie K` admits no
  proper local Lie derivations.
* `Papers.arxiv_2607_23102.BlockTypeLie.localDerivationSubmodule_eq_derivationSubmodule`:
  submodule equality $\mathrm{LDer}(\mathcal{B}) = \mathrm{Der}(\mathcal{B})$ over any field `K`
  of characteristic zero.
* `Papers.arxiv_2607_23102.BlockTypeLie.isDerivation_of_isLocalDerivation_complex` and
  `Papers.arxiv_2607_23102.BlockTypeLie.localDerivationSubmodule_eq_derivationSubmodule_complex`:
  explicit complex specializations over `ℂ`.
* `Papers.arxiv_2607_23102.BlockTypeLie.outerDerD0_mem_localDerivationSubmodule_complex` and
  `Papers.arxiv_2607_23102.BlockTypeLie.exists_not_isLocalDerivation_complex`: intended-domain
  non-vacuity and sharpness witnesses on `BlockTypeLie ℂ`.

## Source correspondence

In `local_derivations_on_a_Block-type_Lie_algebra.tex`:
* `\label{thm:main}`: `Papers.arxiv_2607_23102.BlockTypeLie.isDerivation_of_isLocalDerivation`,
  `Papers.arxiv_2607_23102.BlockTypeLie.isLocalDerivation_iff_exists_derivation`,
  `Papers.arxiv_2607_23102.BlockTypeLie.not_isProperLocalDerivation`,
  `Papers.arxiv_2607_23102.BlockTypeLie.localDerivationSubmodule_eq_derivationSubmodule`,
  `Papers.arxiv_2607_23102.BlockTypeLie.isDerivation_of_isLocalDerivation_complex`,
  `Papers.arxiv_2607_23102.BlockTypeLie.localDerivationSubmodule_eq_derivationSubmodule_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23102

namespace BlockTypeLie

section MainTheorem

variable {K : Type*} [Field K] [CharZero K]

/-- Every local Lie derivation of `BlockTypeLie K` over a field `K` of characteristic zero is a
global Lie derivation. -/
theorem isDerivation_of_isLocalDerivation
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K}
    (hΔ : LieDerivation.IsLocalDerivation Δ) :
    ∃ D : LieDerivation K (BlockTypeLie K) (BlockTypeLie K),
      (D : BlockTypeLie K →ₗ[K] BlockTypeLie K) = Δ := by
  obtain ⟨D, hD0, hDα⟩ := exists_der_sub_axes hΔ
  have hsub : Δ - (D : BlockTypeLie K →ₗ[K] BlockTypeLie K) = 0 :=
    eq_zero_of_isLocalDerivation_vanish_axes (hΔ.sub_derivation D) hD0 hDα
  exact ⟨D, (sub_eq_zero.mp hsub).symm⟩

/-- Over any field `K` of characteristic zero, a linear endomorphism of `BlockTypeLie K` is a local
Lie derivation if and only if it is a global Lie derivation. -/
theorem isLocalDerivation_iff_exists_derivation
    {Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K} :
    LieDerivation.IsLocalDerivation Δ ↔
      ∃ D : LieDerivation K (BlockTypeLie K) (BlockTypeLie K),
        (D : BlockTypeLie K →ₗ[K] BlockTypeLie K) = Δ :=
  ⟨isDerivation_of_isLocalDerivation,
    fun ⟨D, hD⟩ ↦ hD ▸ LieDerivation.isLocalDerivation_toLinearMap D⟩

/-- Over any field `K` of characteristic zero, `BlockTypeLie K` admits no proper local Lie
derivations. -/
theorem not_isProperLocalDerivation (Δ : BlockTypeLie K →ₗ[K] BlockTypeLie K) :
    ¬ LieDerivation.IsProperLocalDerivation Δ := fun h ↦ by
  rw [LieDerivation.isProperLocalDerivation_iff] at h
  exact h.2 (isDerivation_of_isLocalDerivation h.1)

/-- Equality of submodules $\mathrm{LDer}(\mathcal{B}) = \mathrm{Der}(\mathcal{B})$ inside
`Module.End K (BlockTypeLie K)` over any field `K` of characteristic zero. -/
theorem localDerivationSubmodule_eq_derivationSubmodule :
    localDerivationSubmodule K (BlockTypeLie K) =
      derivationSubmodule K (BlockTypeLie K) := by
  refine le_antisymm (fun Δ hΔ ↦ ?_)
    (derivationSubmodule_le_localDerivationSubmodule K (BlockTypeLie K))
  rw [mem_localDerivationSubmodule_iff] at hΔ
  rw [mem_derivationSubmodule_iff]
  exact isDerivation_of_isLocalDerivation hΔ

end MainTheorem

section ComplexSpecializations

/-- Every local Lie derivation of the complex Block-type Lie algebra `BlockTypeLie ℂ` is a global
Lie derivation. -/
theorem isDerivation_of_isLocalDerivation_complex
    {Δ : BlockTypeLie ℂ →ₗ[ℂ] BlockTypeLie ℂ}
    (hΔ : LieDerivation.IsLocalDerivation Δ) :
    ∃ D : LieDerivation ℂ (BlockTypeLie ℂ) (BlockTypeLie ℂ),
      (D : BlockTypeLie ℂ →ₗ[ℂ] BlockTypeLie ℂ) = Δ :=
  isDerivation_of_isLocalDerivation hΔ

/-- Equality of complex subspaces $\mathrm{LDer}(\mathcal{B}) = \mathrm{Der}(\mathcal{B})$ for
the complex Block-type Lie algebra `BlockTypeLie ℂ`. -/
theorem localDerivationSubmodule_eq_derivationSubmodule_complex :
    localDerivationSubmodule ℂ (BlockTypeLie ℂ) =
      derivationSubmodule ℂ (BlockTypeLie ℂ) :=
  localDerivationSubmodule_eq_derivationSubmodule

/-- Non-vacuity witness: the outer grading derivation `outerDerD0 ℂ` lies in
`localDerivationSubmodule ℂ (BlockTypeLie ℂ)`. -/
theorem outerDerD0_mem_localDerivationSubmodule_complex :
    ((outerDerD0 ℂ : LieDerivation ℂ (BlockTypeLie ℂ) (BlockTypeLie ℂ)) :
        BlockTypeLie ℂ →ₗ[ℂ] BlockTypeLie ℂ) ∈
      localDerivationSubmodule ℂ (BlockTypeLie ℂ) := by
  rw [mem_localDerivationSubmodule_iff]
  exact LieDerivation.isLocalDerivation_toLinearMap (outerDerD0 ℂ)

/-- Sharpness witness: there exists a `ℂ`-linear endomorphism of `BlockTypeLie ℂ` that is not a
local Lie derivation (sending `L_{0,0}` to `L_{0,1}` cannot match any derivation at `L_{0,0}`). -/
theorem exists_not_isLocalDerivation_complex :
    ∃ T : BlockTypeLie ℂ →ₗ[ℂ] BlockTypeLie ℂ, ¬ LieDerivation.IsLocalDerivation T := by
  let f : BlockTypeLie ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun x ↦ x.coeff 0 0
      map_add' := fun x y ↦ coeff_add x y 0 0
      map_smul' := fun r x ↦ coeff_smul r x 0 0 }
  refine ⟨f.smulRight (basisElem (R := ℂ) 0 1), fun hloc ↦ ?_⟩
  obtain ⟨v, d, hv⟩ := exists_ad_add_smul_outerDerD0 hloc (basisElem 0 0)
  have h01 := congrArg (fun x : BlockTypeLie ℂ ↦ x.coeff 0 1) hv
  have hlhs : ((f.smulRight (basisElem (R := ℂ) 0 1)) (basisElem 0 0)).coeff 0 1 = 1 := by
    rw [LinearMap.smulRight_apply]
    simp [f]
  have hrhs : (⁅v, basisElem (R := ℂ) 0 0⁆ + d • outerDerD0 ℂ (basisElem 0 0)).coeff 0 1 = 0 := by
    simp
  rw [hlhs, hrhs] at h01
  exact one_ne_zero h01

end ComplexSpecializations

end BlockTypeLie

end Papers.arxiv_2607_23102

end
