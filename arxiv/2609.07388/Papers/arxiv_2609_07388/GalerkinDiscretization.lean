module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morten Jakobsen, Jakob Seierstad Stokke,
   Kundan Kumar, Florin Adrian Radu, "Frequency Domain Biot--Allard Equations for Isotropic and
   Anisotropic Poroelastic Media: Two-field formulations and iterative splitting",
   arXiv:2609.07388, https://arxiv.org/abs/2609.07388. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2609_07388.CouplingBlocks
public import Papers.arxiv_2609_07388.DiagonalBlocks
public import Papers.arxiv_2609_07388.Formulations

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.W1p.Zero

/-! # Weak Formulation, Conforming Galerkin Discretization, and Assembly Matrices

Weak variational formulation of the frequency-domain velocity--pressure-rate Biot--Allard system,
bounded sesquilinear-form wrappers, strong-to-weak integration-by-parts identities, conforming
Galerkin subspaces, assembled complex block matrices, Remark 1 structural identities, and
genuine-carrier sign counterexamples on `B(0, 1) ⊆ ℝ¹` for `arXiv:2609.07388` (`v2`), proved under
standard Lean axioms.

## Source correspondence
- Section 3.3 (`eq: weak form`, lines 624–645): `weakFormA11Sesq`, `weakFormA12Sesq`,
  `weakFormA21Sesq`, `weakFormA22Sesq`, `IsWeakVPRSolution`,
  `weakFormA11Sesq_eq_poroelasticA11Sesq`, `sesqInner_strongPoroelasticA11_eq_weakForm`,
  `sesqInner_strongPoroelasticA22_eq_weakForm`.
- Section 3.3 (Galerkin assembly & Remark 1, lines 677–768): `IsGalerkinVPRSolution`,
  `galerkinMassRhoEff`, `galerkinStiffC`, `galerkinMassBeta`, `galerkinStiffB`, `galerkinEAlpha`,
  `galerkinQAlpha`, `galerkinQB`, `galerkinGB`, `galerkinBlockA11`–`galerkinBlockA22`,
  `galerkinMatrixSystem_iff_isGalerkinVPRSolution`, `galerkinGB_eq_conjTranspose_galerkinQB`,
  `galerkinEAlpha_eq_neg_conjTranspose_galerkinQAlpha`, `sesqInner_mobilityDiv_eq_neg_grad`.

## Formalization Notes
- In `SplittingarXivV2.tex` lines 640–641 (`eq: weak form`) and 759, the fluid diagonal block is
  written with negative signs `-⟨tr[β] ṗ, r⟩ - (iω)⁻¹ ⟨B ∇ṗ, ∇r⟩` (`paperWeakFormA22Sesq`), which
  is negative rather than coercive (`exists_counterexample_paperWeakFormA22_negative`) and opposes
  the coercive sign `+⟨M⁻¹ ṗ, r⟩ + (iω)⁻¹ ⟨B ∇ṗ, ∇r⟩` from `eq:block-operators-vpr` and Lemma 5;
  `weakFormA21Sesq` and `weakFormA22Sesq` record the canonical sign-consistent forms matching
  `eq:block-operators-vpr`.
- In Remark 1 (ii) (`SplittingarXivV2.tex` line 766), `E_α = Q_α^*` misses a minus sign: weak
  integration by parts yields `E_α = -Q_α^*` (`galerkinEAlpha_eq_neg_conjTranspose_galerkinQAlpha`),
  refuting `E_α = Q_α^*` on `B(0, 1) ⊆ ℝ¹`
  (`exists_counterexample_remark1_EAlpha_ne_conjTranspose_QAlpha`).
-/

public section
noncomputable section
namespace Papers.arxiv_2609_07388

open Filter MagneticSchrodinger MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Continuous Sesquilinear Form Builders -/

section SesqBuilders
variable {X Y H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def sesqOfOpsRight (L : X →L[ℂ] H) (R : Y →L[ℂ] H) (x : X) : Y →L⋆[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun y := sesqInner (L x) (R y)
      map_add' y₁ y₂ := by simp only [map_add, sesqInner_add_right]
      map_smul' c y := by simp only [map_smul, sesqInner_smul_right]; rfl }
    (‖L‖ * ‖R‖ * ‖x‖) fun y ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_sesqInner_le _ _).trans <|
        (mul_le_mul (L.le_opNorm x) (R.le_opNorm y) (norm_nonneg _)
          (mul_nonneg (norm_nonneg L) (norm_nonneg x))).trans_eq (by ring)

private theorem norm_sesqOfOpsRight_le (L : X →L[ℂ] H) (R : Y →L[ℂ] H) (x : X) :
    ‖sesqOfOpsRight L R x‖ ≤ ‖L‖ * ‖R‖ * ‖x‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg (norm_nonneg L) (norm_nonneg R)) (norm_nonneg x)) _

/-- Bounded sesquilinear form `(x, y) ↦ sesqInner (L x) (R y)` induced by two `ℂ`-linear maps. -/
def sesqOfOps (L : X →L[ℂ] H) (R : Y →L[ℂ] H) : X →L[ℂ] Y →L⋆[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun x := sesqOfOpsRight L R x
      map_add' x₁ x₂ := ContinuousLinearMap.ext fun y ↦ by
        simp only [sesqOfOpsRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          map_add, sesqInner_add_left, add_apply]
      map_smul' c x := ContinuousLinearMap.ext fun y ↦ by
        simp only [sesqOfOpsRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          map_smul, sesqInner_smul_left, smul_apply, smul_eq_mul, RingHom.id_apply] }
    (‖L‖ * ‖R‖) fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_sesqOfOpsRight_le L R x

@[simp] theorem sesqOfOps_apply (L : X →L[ℂ] H) (R : Y →L[ℂ] H) (x : X) (y : Y) :
    sesqOfOps L R x y = sesqInner (L x) (R y) := by rfl

theorem norm_sesqOfOps_apply_le (L : X →L[ℂ] H) (R : Y →L[ℂ] H) (x : X) (y : Y) :
    ‖sesqOfOps L R x y‖ ≤ ‖L x‖ * ‖R y‖ := by
  rw [sesqOfOps_apply]; exact norm_sesqInner_le (L x) (R y)

private def sesqFormMkRight (b : X → Y → ℂ)
    (haddR : ∀ x y₁ y₂, b x (y₁ + y₂) = b x y₁ + b x y₂)
    (hsmulR : ∀ x (c : ℂ) y, b x (c • y) = star c * b x y)
    (C : ℝ) (hC : ∀ x y, ‖b x y‖ ≤ C * ‖x‖ * ‖y‖) (x : X) : Y →L⋆[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun y := b x y
      map_add' y₁ y₂ := haddR x y₁ y₂
      map_smul' c y := hsmulR x c y }
    (C * ‖x‖) fun y ↦ hC x y

omit [NormedSpace ℂ X] in
private theorem norm_sesqFormMkRight_le (b : X → Y → ℂ)
    (haddR : ∀ x y₁ y₂, b x (y₁ + y₂) = b x y₁ + b x y₂)
    (hsmulR : ∀ x (c : ℂ) y, b x (c • y) = star c * b x y)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x y, ‖b x y‖ ≤ C * ‖x‖ * ‖y‖) (x : X) :
    ‖sesqFormMkRight b haddR hsmulR C hC x‖ ≤ C * ‖x‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg hC0 (norm_nonneg x)) _

private def sesqFormMk (b : X → Y → ℂ)
    (haddL : ∀ x₁ x₂ y, b (x₁ + x₂) y = b x₁ y + b x₂ y)
    (hsmulL : ∀ (c : ℂ) x y, b (c • x) y = c * b x y)
    (haddR : ∀ x y₁ y₂, b x (y₁ + y₂) = b x y₁ + b x y₂)
    (hsmulR : ∀ x (c : ℂ) y, b x (c • y) = star c * b x y)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ x y, ‖b x y‖ ≤ C * ‖x‖ * ‖y‖) : X →L[ℂ] Y →L⋆[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun x := sesqFormMkRight b haddR hsmulR C hC x
      map_add' x₁ x₂ := ContinuousLinearMap.ext fun y ↦ by
        simp only [sesqFormMkRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          add_apply]
        exact haddL x₁ x₂ y
      map_smul' c x := ContinuousLinearMap.ext fun y ↦ by
        simp only [sesqFormMkRight, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_apply, smul_eq_mul, RingHom.id_apply]
        exact hsmulL c x y }
    C fun x ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_sesqFormMkRight_le b haddR hsmulR C hC0 hC x
end SesqBuilders

/-! ### 2. Section 3.3 Weak Block Forms & Strong-to-Weak Integration by Parts -/

section WeakForms
variable {d : ℕ} {Ω : Opens (Euclid d)}
  {ρ_eff B α : Euclid d → Matrix (Fin d) (Fin d) ℂ}
  {C : Euclid d → Fin d → Fin d → Fin d → Fin d → ℂ}
  {invM : Euclid d → ℂ} {divα colDivB : Euclid d → Fin d → ℂ}

/-- Section 3.3 weak sesquilinear form of `A₁₁` using symmetric strain `ε(v)` (`eq: weak form`). -/
def weakFormA11Sesq (ω : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (v w : ComplexH10Vec d Ω) : ℂ :=
  -((ω ^ 2 : ℝ) : ℂ) * sesqInner (matrixVecMulL hρ_eff (complexH10VecToL2L v))
      (complexH10VecToL2L w) +
    sesqInner (stiffnessContractL hC (complexSymmStrainL (complexH10VecInclL v)))
      (complexSymmStrainL (complexH10VecInclL w))

theorem weakFormA11Sesq_def (ω : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    weakFormA11Sesq ω hρ_eff hC = fun v w ↦
      -((ω ^ 2 : ℝ) : ℂ) * sesqInner (matrixVecMulL hρ_eff (complexH10VecToL2L v))
          (complexH10VecToL2L w) +
        sesqInner (stiffnessContractL hC (complexSymmStrainL (complexH10VecInclL v)))
          (complexSymmStrainL (complexH10VecInclL w)) := by rfl

@[simp] theorem weakFormA11Sesq_apply (ω : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (v w : ComplexH10Vec d Ω) :
    weakFormA11Sesq ω hρ_eff hC v w =
      -((ω ^ 2 : ℝ) : ℂ) * sesqInner (matrixVecMulL hρ_eff (complexH10VecToL2L v))
          (complexH10VecToL2L w) +
        sesqInner (stiffnessContractL hC (complexSymmStrainL (complexH10VecInclL v)))
          (complexSymmStrainL (complexH10VecInclL w)) := by rfl

/-- Section 3.3 weak sesquilinear form of `A₁₂`: `⟨∇·(α p) - iω ρ_f B ∇p, w⟩`. -/
def weakFormA12Sesq (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (p : ComplexH10 Ω) (w : ComplexH10Vec d Ω) : ℂ :=
  sesqInner (couplingA12 ω ρ_f hα hdivα hB (complexH10InclL p)) (complexH10VecToL2L w)

theorem weakFormA12Sesq_def (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    weakFormA12Sesq ω ρ_f hα hdivα hB = fun p w ↦
      sesqInner (couplingA12 ω ρ_f hα hdivα hB (complexH10InclL p)) (complexH10VecToL2L w) := by rfl

@[simp] theorem weakFormA12Sesq_apply (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (p : ComplexH10 Ω) (w : ComplexH10Vec d Ω) :
    weakFormA12Sesq ω ρ_f hα hdivα hB p w =
      sesqInner (couplingA12 ω ρ_f hα hdivα hB (complexH10InclL p)) (complexH10VecToL2L w) := by rfl

/-- Canonical sign-consistent weak sesquilinear form of `A₂₁` matching `eq:block-operators-vpr`:
`⟨α : ε(v), r⟩ + iω ⟨ρ_f B v, ∇r⟩`. -/
def weakFormA21Sesq (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (v : ComplexH10Vec d Ω) (r : ComplexH10 Ω) : ℂ :=
  sesqInner (couplingA21Alpha hα (complexH10VecInclL v)) (complexH10ToL2L r) +
    (Complex.I * (ω : ℂ)) * sesqInner ((ρ_f : ℂ) • matrixVecMulL hB (complexH10VecToL2L v))
      (complexGradL (complexH10InclL r))

theorem weakFormA21Sesq_def (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    weakFormA21Sesq ω ρ_f hα hB = fun v r ↦
      sesqInner (couplingA21Alpha hα (complexH10VecInclL v)) (complexH10ToL2L r) +
        (Complex.I * (ω : ℂ)) * sesqInner ((ρ_f : ℂ) • matrixVecMulL hB (complexH10VecToL2L v))
          (complexGradL (complexH10InclL r)) := by rfl

@[simp] theorem weakFormA21Sesq_apply (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (v : ComplexH10Vec d Ω) (r : ComplexH10 Ω) :
    weakFormA21Sesq ω ρ_f hα hB v r =
      sesqInner (couplingA21Alpha hα (complexH10VecInclL v)) (complexH10ToL2L r) +
        (Complex.I * (ω : ℂ)) * sesqInner ((ρ_f : ℂ) • matrixVecMulL hB (complexH10VecToL2L v))
          (complexGradL (complexH10InclL r)) := by rfl

/-- Preprint `eq: weak form` (L639) variant of `A₂₁` with `-iω ⟨ρ_f B v, ∇r⟩`. -/
def paperWeakFormA21Sesq (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (v : ComplexH10Vec d Ω) (r : ComplexH10 Ω) : ℂ :=
  sesqInner (couplingA21Alpha hα (complexH10VecInclL v)) (complexH10ToL2L r) -
    (Complex.I * (ω : ℂ)) * sesqInner ((ρ_f : ℂ) • matrixVecMulL hB (complexH10VecToL2L v))
      (complexGradL (complexH10InclL r))

@[simp] theorem paperWeakFormA21Sesq_apply (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (v : ComplexH10Vec d Ω) (r : ComplexH10 Ω) :
    paperWeakFormA21Sesq ω ρ_f hα hB v r =
      sesqInner (couplingA21Alpha hα (complexH10VecInclL v)) (complexH10ToL2L r) -
        (Complex.I * (ω : ℂ)) * sesqInner ((ρ_f : ℂ) • matrixVecMulL hB (complexH10VecToL2L v))
          (complexGradL (complexH10InclL r)) := by rfl

/-- Canonical sign-consistent weak sesquilinear form of `A₂₂`: `+⟨M⁻¹ p, r⟩ + (iω)⁻¹⟨B ∇p, ∇r⟩`. -/
def weakFormA22Sesq (ω : ℝ) (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (p r : ComplexH10 Ω) : ℂ := poroelasticA22Sesq ω hM hB p r

theorem weakFormA22Sesq_def (ω : ℝ) (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    weakFormA22Sesq ω hM hB = poroelasticA22Sesq ω hM hB := by rfl

@[simp] theorem weakFormA22Sesq_apply (ω : ℝ)
    (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (p r : ComplexH10 Ω) :
    weakFormA22Sesq ω hM hB p r = poroelasticA22Sesq ω hM hB p r := by rfl

/-- Preprint `eq: weak form` (L640–641) negated `A₂₂`: `-⟨M⁻¹ p, r⟩ - (iω)⁻¹ ⟨B ∇p, ∇r⟩`. -/
def paperWeakFormA22Sesq (ω : ℝ) (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (p r : ComplexH10 Ω) : ℂ := -poroelasticA22Sesq ω hM hB p r

@[simp] theorem paperWeakFormA22Sesq_apply (ω : ℝ)
    (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (p r : ComplexH10 Ω) :
    paperWeakFormA22Sesq ω hM hB p r = -poroelasticA22Sesq ω hM hB p r := by rfl

/-- Continuous sesquilinear form wrapper for `weakFormA11Sesq`. -/
def weakFormA11CLM (ω : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    ComplexH10Vec d Ω →L[ℂ] ComplexH10Vec d Ω →L⋆[ℂ] ℂ :=
  sesqFormMk (weakFormA11Sesq ω hρ_eff hC)
    (fun v₁ v₂ w ↦ by simp only [weakFormA11Sesq_apply, map_add, sesqInner_add_left]; ring)
    (fun c v w ↦ by simp only [weakFormA11Sesq_apply, map_smul, sesqInner_smul_left]; ring)
    (fun v w₁ w₂ ↦ by simp only [weakFormA11Sesq_apply, map_add, sesqInner_add_right]; ring)
    (fun v c w ↦ by simp only [weakFormA11Sesq_apply, map_smul, sesqInner_smul_right]; ring)
    (ω ^ 2 * ‖matrixVecMulL hρ_eff‖ + ‖stiffnessContractL hC‖) (by positivity) fun v w ↦ by
      rw [weakFormA11Sesq_apply]
      have h1 : ‖-((ω ^ 2 : ℝ) : ℂ) * sesqInner (matrixVecMulL hρ_eff (complexH10VecToL2L v))
          (complexH10VecToL2L w)‖ ≤ ω ^ 2 * ‖matrixVecMulL hρ_eff‖ * ‖v‖ * ‖w‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ω)]
        have hle := (norm_sesqInner_le _ _).trans
          (mul_le_mul ((matrixVecMulL hρ_eff).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_left (norm_complexH10VecToL2L_le v) (norm_nonneg _)))
            (norm_complexH10VecToL2L_le w) (norm_nonneg _) (by positivity))
        exact (mul_le_mul_of_nonneg_left hle (sq_nonneg ω)).trans_eq (by ring)
      have hst : ∀ u : ComplexH10Vec d Ω,
          ‖complexSymmStrainL (complexH10VecInclL u)‖ ≤ ‖u‖ := fun u ↦
        (norm_complexSymmStrainL_le _).trans ((norm_complexVecGradL_le _).trans
          (norm_complexH10VecInclL u).le)
      have h2 : ‖sesqInner (stiffnessContractL hC (complexSymmStrainL (complexH10VecInclL v)))
          (complexSymmStrainL (complexH10VecInclL w))‖ ≤ ‖stiffnessContractL hC‖ * ‖v‖ * ‖w‖ :=
        (norm_sesqInner_le _ _).trans <|
          (mul_le_mul ((stiffnessContractL hC).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_left (hst v) (norm_nonneg _)))
            (hst w) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact (norm_add_le _ _).trans (by linarith)

@[simp] theorem weakFormA11CLM_apply (ω : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (v w : ComplexH10Vec d Ω) :
    weakFormA11CLM ω hρ_eff hC v w = weakFormA11Sesq ω hρ_eff hC v w := by rfl

/-- Continuous sesquilinear form wrapper for `poroelasticA11Sesq`. -/
def poroelasticA11CLM (ρ ω ρ_f : ℝ)
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    ComplexH10Vec d Ω →L[ℂ] ComplexH10Vec d Ω →L⋆[ℂ] ℂ :=
  sesqFormMk (poroelasticA11Sesq ρ ω ρ_f hC hB)
    (fun v₁ v₂ w ↦ by
      simp only [poroelasticA11Sesq_apply, elasticHelmholtzSesq_apply, map_add, smul_add,
        sesqInner_add_left]
      ring)
    (fun c v w ↦ by
      simp only [poroelasticA11Sesq_apply, elasticHelmholtzSesq_apply, map_smul,
        sesqInner_smul_left]
      ring)
    (fun v w₁ w₂ ↦ by
      simp only [poroelasticA11Sesq_apply, elasticHelmholtzSesq_apply, map_add,
        sesqInner_add_right]
      ring)
    (fun v c w ↦ by
      simp only [poroelasticA11Sesq_apply, elasticHelmholtzSesq_apply, map_smul,
        sesqInner_smul_right]
      ring)
    (|ρ| * ω ^ 2 + ‖stiffnessContractL hC‖ + |ω| ^ 3 * ρ_f ^ 2 * ‖matrixVecMulL hB‖)
    (by positivity) fun v w ↦ by
      rw [poroelasticA11Sesq_apply, elasticHelmholtzSesq_apply]
      have h1 : ‖-((ρ * ω ^ 2 : ℝ) : ℂ) * sesqInner (complexH10VecToL2L v)
          (complexH10VecToL2L w)‖ ≤ |ρ| * ω ^ 2 * ‖v‖ * ‖w‖ := by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg ω)]
        have hle := (norm_sesqInner_le _ _).trans
          (mul_le_mul (norm_complexH10VecToL2L_le v) (norm_complexH10VecToL2L_le w)
            (norm_nonneg _) (norm_nonneg _))
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
      have hgr : ∀ u : ComplexH10Vec d Ω,
          ‖complexVecGradL (complexH10VecInclL u)‖ ≤ ‖u‖ := fun u ↦
        (norm_complexVecGradL_le _).trans (norm_complexH10VecInclL u).le
      have h2 : ‖sesqInner (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
          (complexVecGradL (complexH10VecInclL w))‖ ≤ ‖stiffnessContractL hC‖ * ‖v‖ * ‖w‖ :=
        (norm_sesqInner_le _ _).trans <|
          (mul_le_mul ((stiffnessContractL hC).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_left (hgr v) (norm_nonneg _)))
            (hgr w) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have h3 : ‖sesqInner ((Complex.I * ((ω ^ 3 * ρ_f ^ 2 : ℝ) : ℂ)) •
          matrixVecMulL hB (complexH10VecToL2L v)) (complexH10VecToL2L w)‖ ≤
          |ω| ^ 3 * ρ_f ^ 2 * ‖matrixVecMulL hB‖ * ‖v‖ * ‖w‖ := by
        rw [sesqInner_smul_left, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg ρ_f)]
        have hle := (norm_sesqInner_le _ _).trans
          (mul_le_mul ((matrixVecMulL hB).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_left (norm_complexH10VecToL2L_le v) (norm_nonneg _)))
            (norm_complexH10VecToL2L_le w) (norm_nonneg _) (by positivity))
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
      calc ‖-((ρ * ω ^ 2 : ℝ) : ℂ) * sesqInner (complexH10VecToL2L v) (complexH10VecToL2L w) +
            sesqInner (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
              (complexVecGradL (complexH10VecInclL w)) +
            sesqInner ((Complex.I * ((ω ^ 3 * ρ_f ^ 2 : ℝ) : ℂ)) •
              matrixVecMulL hB (complexH10VecToL2L v)) (complexH10VecToL2L w)‖
          ≤ |ρ| * ω ^ 2 * ‖v‖ * ‖w‖ + ‖stiffnessContractL hC‖ * ‖v‖ * ‖w‖ +
            |ω| ^ 3 * ρ_f ^ 2 * ‖matrixVecMulL hB‖ * ‖v‖ * ‖w‖ :=
          (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
            (add_le_add (add_le_add h1 h2) h3)).trans_eq (by ring)
        _ = (|ρ| * ω ^ 2 + ‖stiffnessContractL hC‖ +
            |ω| ^ 3 * ρ_f ^ 2 * ‖matrixVecMulL hB‖) * ‖v‖ * ‖w‖ := by ring

@[simp] theorem poroelasticA11CLM_apply (ρ ω ρ_f : ℝ)
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (v w : ComplexH10Vec d Ω) :
    poroelasticA11CLM ρ ω ρ_f hC hB v w = poroelasticA11Sesq ρ ω ρ_f hC hB v w := by rfl

/-- Continuous sesquilinear form wrapper for `weakFormA12Sesq`. -/
def weakFormA12CLM (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    ComplexH10 Ω →L[ℂ] ComplexH10Vec d Ω →L⋆[ℂ] ℂ :=
  sesqOfOps ((couplingA12 ω ρ_f hα hdivα hB).comp complexH10InclL) complexH10VecToL2L

@[simp] theorem weakFormA12CLM_apply (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (p : ComplexH10 Ω) (w : ComplexH10Vec d Ω) :
    weakFormA12CLM ω ρ_f hα hdivα hB p w = weakFormA12Sesq ω ρ_f hα hdivα hB p w := by
  dsimp only [weakFormA12CLM]; simp

/-- Continuous sesquilinear form wrapper for `weakFormA21Sesq`. -/
def weakFormA21CLM (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    ComplexH10Vec d Ω →L[ℂ] ComplexH10 Ω →L⋆[ℂ] ℂ :=
  sesqOfOps ((couplingA21Alpha hα).comp complexH10VecInclL) complexH10ToL2L +
    (Complex.I * (ω : ℂ) * (ρ_f : ℂ)) •
      sesqOfOps ((matrixVecMulL hB).comp complexH10VecToL2L) (complexGradL.comp complexH10InclL)

@[simp] theorem weakFormA21CLM_apply (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (v : ComplexH10Vec d Ω) (r : ComplexH10 Ω) :
    weakFormA21CLM ω ρ_f hα hB v r = weakFormA21Sesq ω ρ_f hα hB v r := by
  simp [weakFormA21CLM, weakFormA21Sesq, mul_assoc]

/-- Continuous sesquilinear form wrapper for `poroelasticA22Sesq`. -/
def poroelasticA22CLM (ω : ℝ) (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    ComplexH10 Ω →L[ℂ] ComplexH10 Ω →L⋆[ℂ] ℂ :=
  sesqOfOps ((scalarMulL hM).comp complexH10ToL2L) complexH10ToL2L +
    (Complex.I * (ω : ℂ))⁻¹ •
      sesqOfOps ((matrixVecMulL hB).comp (complexGradL.comp complexH10InclL))
        (complexGradL.comp complexH10InclL)

@[simp] theorem poroelasticA22CLM_apply (ω : ℝ)
    (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (p r : ComplexH10 Ω) :
    poroelasticA22CLM ω hM hB p r = poroelasticA22Sesq ω hM hB p r := by
  simp [poroelasticA22CLM, poroelasticA22Sesq_apply]

/-! ### 3. Minor Symmetries and Strong-to-Weak Equivalence -/

private theorem complexSymmStrainL_apply_ae' (v : ComplexH1Vec d Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), ∀ i j : Fin d,
      complexSymmStrainL v i j x =
        (2 : ℂ)⁻¹ * (complexVecGradL v i j x + complexVecGradL v j i x) :=
  eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ by
    filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹
        (complexPartialDerivL j (v i) + complexPartialDerivL i (v j)),
      Lp.coeFn_add (complexPartialDerivL j (v i)) (complexPartialDerivL i (v j))] with x hs ha
    rw [complexSymmStrainL_apply, hs, Pi.smul_apply, smul_eq_mul, ha, Pi.add_apply,
      complexVecGradL_apply, complexVecGradL_apply]

private theorem sesqInner_conjTranspose_grad_eq
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (r : ComplexH10 Ω) (v : ComplexH10Vec d Ω) :
    sesqInner (matVecMulCouplingL (M := fun x ↦ (B x).conjTranspose)
        (fun j k ↦ memLp_star_top (hB k j)) (complexGradL (complexH10InclL r)))
      (complexH10VecToL2L v) =
      sesqInner (complexGradL (complexH10InclL r)) (matrixVecMulL hB (complexH10VecToL2L v)) := by
  let Bct : Euclid d → Matrix (Fin d) (Fin d) ℂ := fun x i j ↦ star (B x j i)
  have hBct : ∀ i j, MemLp (fun x ↦ Bct x i j) ∞ (volume.restrict (Ω : Set (Euclid d))) :=
    fun i j ↦ memLp_star_top (hB j i)
  have hmc : matVecMulCouplingL (M := fun x ↦ (B x).conjTranspose)
      (fun j k ↦ memLp_star_top (hB k j)) (complexGradL (complexH10InclL r)) =
      matrixVecMulL hBct (complexGradL (complexH10InclL r)) := by
    refine PiLp.ext fun i ↦ Lp.ext ?_
    filter_upwards [matVecMulCouplingL_apply_ae (M := fun x ↦ (B x).conjTranspose)
        (fun j k ↦ memLp_star_top (hB k j)) (complexGradL (complexH10InclL r)) i,
      matrixVecMulL_apply_ae hBct (complexGradL (complexH10InclL r))] with x h1 h2
    exact h1.trans (h2 i).symm
  rw [hmc, sesqInner_matrixVecMulL hBct, ← conj_sesqInner,
    sesqInner_matrixVecMulL hB (complexH10VecToL2L v), Complex.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [map_sum, map_mul, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Bct]; rw [Complex.star_def]; ring

/-- Dual column-divergence integration by parts on `H¹₀` with `matrixVecMulL`. -/
theorem sesqInner_weakColDiv_grad_h10
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hrowBT : HasWeakRowDivOn Ω (fun x ↦ (B x).transpose) colDivB)
    (v : ComplexH10Vec d Ω) (r : ComplexH10 Ω) :
    sesqInner (vecDotL hdivBT (complexH10VecToL2L v) +
        matDoubleContractL (M := fun x ↦ (B x).transpose) (fun j k ↦ hB k j)
          (complexVecGradL (complexH10VecInclL v))) (complexH10ToL2L r) =
      -sesqInner (matrixVecMulL hB (complexH10VecToL2L v))
        (complexGradL (complexH10InclL r)) := by
  have h := congrArg star (sesqInner_weakColDiv_h10 hB hdivBT hrowBT r v)
  have hadj := sesqInner_conjTranspose_grad_eq hB r v
  calc sesqInner (vecDotL hdivBT (complexH10VecToL2L v) +
          matDoubleContractL (M := fun x ↦ (B x).transpose) (fun j k ↦ hB k j)
            (complexVecGradL (complexH10VecInclL v))) (complexH10ToL2L r)
      = star (sesqInner (complexH10ToL2L r) (vecDotL hdivBT (complexH10VecToL2L v) +
          matDoubleContractL (M := fun x ↦ (B x).transpose) (fun j k ↦ hB k j)
            (complexVecGradL (complexH10VecInclL v)))) := (conj_sesqInner _ _).symm
    _ = -star (sesqInner (matVecMulCouplingL (M := fun x ↦ (B x).conjTranspose)
          (fun j k ↦ memLp_star_top (hB k j)) (complexGradL (complexH10InclL r)))
          (complexH10VecToL2L v)) := by rw [h, star_neg]
    _ = -star (sesqInner (complexGradL (complexH10InclL r))
          (matrixVecMulL hB (complexH10VecToL2L v))) := by rw [hadj]
    _ = -sesqInner (matrixVecMulL hB (complexH10VecToL2L v))
          (complexGradL (complexH10InclL r)) := by rw [conj_sesqInner]

/-- Right minor symmetry `C_{ijkl} = C_{ijlk}` reduces `C : ε(v)` to `C : ∇v`. -/
theorem stiffnessContractL_complexSymmStrainL_eq
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC_right : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      ∀ i j k l : Fin d, C x i j k l = C x i j l k)
    (v : ComplexH1Vec d Ω) :
    stiffnessContractL hC (complexSymmStrainL v) = stiffnessContractL hC (complexVecGradL v) := by
  refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ Lp.ext ?_
  filter_upwards [stiffnessContractL_apply_ae hC (complexSymmStrainL v),
    stiffnessContractL_apply_ae hC (complexVecGradL v),
    complexSymmStrainL_apply_ae' v, hC_right] with x h1 h2 hst hr
  rw [h1 i j, h2 i j]
  have hswap : (∑ k : Fin d, ∑ l : Fin d, C x i j k l * complexVecGradL v l k x) =
      ∑ k : Fin d, ∑ l : Fin d, C x i j k l * complexVecGradL v k l x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hr i j k l]
  calc ∑ k : Fin d, ∑ l : Fin d, C x i j k l * complexSymmStrainL v k l x
      = ∑ k : Fin d, ∑ l : Fin d,
          C x i j k l * ((2 : ℂ)⁻¹ * (complexVecGradL v k l x + complexVecGradL v l k x)) :=
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hst k l]
    _ = (2 : ℂ)⁻¹ * ((∑ k : Fin d, ∑ l : Fin d, C x i j k l * complexVecGradL v k l x) +
          (∑ k : Fin d, ∑ l : Fin d, C x i j k l * complexVecGradL v l k x)) := by
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    _ = ∑ k : Fin d, ∑ l : Fin d, C x i j k l * complexVecGradL v k l x := by
        rw [hswap, ← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

/-- Left minor symmetry `C_{ijkl} = C_{jikl}` reduces `⟨C : G, ε(w)⟩` to `⟨C : G, ∇w⟩`. -/
theorem sesqInner_stiffnessContractL_complexSymmStrainL_eq
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC_left : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      ∀ i j k l : Fin d, C x i j k l = C x j i k l)
    (G : ComplexL2Mat d Ω) (w : ComplexH1Vec d Ω) :
    sesqInner (stiffnessContractL hC G) (complexSymmStrainL w) =
      sesqInner (stiffnessContractL hC G) (complexVecGradL w) := by
  rw [sesqInner_stiffnessContractL, sesqInner_stiffnessContractL]
  refine integral_congr_ae ?_
  filter_upwards [complexSymmStrainL_apply_ae' w, hC_left] with x hst hl
  have hsym (i j : Fin d) :
      (∑ k : Fin d, ∑ l : Fin d, C x j i k l * G k l x) =
        ∑ k : Fin d, ∑ l : Fin d, C x i j k l * G k l x :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by rw [hl j i k l]
  have hswap : (∑ i : Fin d, ∑ j : Fin d,
        (∑ k : Fin d, ∑ l : Fin d, C x i j k l * G k l x) * star (complexVecGradL w j i x)) =
      ∑ i : Fin d, ∑ j : Fin d,
        (∑ k : Fin d, ∑ l : Fin d, C x i j k l * G k l x) * star (complexVecGradL w i j x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsym i j]
  calc ∑ i : Fin d, ∑ j : Fin d, (∑ k, ∑ l, C x i j k l * G k l x) *
          star (complexSymmStrainL w i j x)
      = ∑ i : Fin d, ∑ j : Fin d, (∑ k, ∑ l, C x i j k l * G k l x) *
          star ((2 : ℂ)⁻¹ * (complexVecGradL w i j x + complexVecGradL w j i x)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hst i j]
    _ = (2 : ℂ)⁻¹ *
          ((∑ i, ∑ j, (∑ k, ∑ l, C x i j k l * G k l x) * star (complexVecGradL w i j x)) +
           (∑ i, ∑ j, (∑ k, ∑ l, C x i j k l * G k l x) * star (complexVecGradL w j i x))) := by
        simp only [star_mul', star_add, show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num]
        simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin d, ∑ j : Fin d,
          (∑ k : Fin d, ∑ l : Fin d, C x i j k l * G k l x) * star (complexVecGradL w i j x) := by
        rw [hswap, ← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

/-- Vector identity `matrixVecMulL hρ_eff u = ρ u - iω ρ_f² B u` for constant `ρ : ℝ`. -/
theorem matrixVecMulL_effectiveDensityTensor (ω ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) (ρ : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞
      (volume.restrict (Ω : Set (Euclid d))))
    (u : ComplexL2Vec d Ω) :
    matrixVecMulL hρ_eff u =
      (ρ : ℂ) • u - (Complex.I * (ω : ℂ) * (ρ_f : ℂ) ^ 2) • matrixVecMulL hB u := by
  refine PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [matrixVecMulL_apply_ae hρ_eff u, matrixVecMulL_apply_ae hB u,
    Lp.coeFn_sub ((ρ : ℂ) • u i)
      ((Complex.I * (ω : ℂ) * (ρ_f : ℂ) ^ 2) • matrixVecMulL hB u i),
    Lp.coeFn_smul (ρ : ℂ) (u i),
    Lp.coeFn_smul (Complex.I * (ω : ℂ) * (ρ_f : ℂ) ^ 2) (matrixVecMulL hB u i)]
    with x h1 h2 hsub hs1 hs2
  have hsub' : ((ρ : ℂ) • u - (Complex.I * (ω : ℂ) * (ρ_f : ℂ) ^ 2) • matrixVecMulL hB u) i =
      (ρ : ℂ) • u i - (Complex.I * (ω : ℂ) * (ρ_f : ℂ) ^ 2) • matrixVecMulL hB u i := rfl
  rw [h1 i, hsub', hsub, Pi.sub_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, h2 i]
  simp_rw [effectiveDensityTensor_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc, ← Finset.mul_sum]

/-- Under minor symmetries of `C` and `ρ_eff = effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B`,
`weakFormA11Sesq` equals `poroelasticA11Sesq`. -/
theorem weakFormA11Sesq_eq_poroelasticA11Sesq (ω ρ_f : ℝ)
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) (ρ : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞
      (volume.restrict (Ω : Set (Euclid d))))
    (hC_right : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      ∀ i j k l : Fin d, C x i j k l = C x i j l k)
    (hC_left : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      ∀ i j k l : Fin d, C x i j k l = C x j i k l)
    (v w : ComplexH10Vec d Ω) :
    weakFormA11Sesq ω hρ_eff hC v w = poroelasticA11Sesq ρ ω ρ_f hC hB v w := by
  have hstiff : sesqInner (stiffnessContractL hC (complexSymmStrainL (complexH10VecInclL v)))
      (complexSymmStrainL (complexH10VecInclL w)) =
      sesqInner (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
        (complexVecGradL (complexH10VecInclL w)) := by
    rw [stiffnessContractL_complexSymmStrainL_eq hC hC_right,
      sesqInner_stiffnessContractL_complexSymmStrainL_eq hC hC_left]
  rw [weakFormA11Sesq_apply, poroelasticA11Sesq_apply, elasticHelmholtzSesq_apply, hstiff,
    matrixVecMulL_effectiveDensityTensor ω ρ_f hB ρ hρ_eff, sesqInner_sub_left,
    sesqInner_smul_left, sesqInner_smul_left, sesqInner_smul_left]
  push_cast; ring

/-- Strong-to-weak integration by parts for `A₁₁` under minor symmetries of `C`. -/
theorem sesqInner_strongPoroelasticA11_eq_weakForm (ω ρ_f : ℝ)
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) (ρ : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞
      (volume.restrict (Ω : Set (Euclid d))))
    (hC_right : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      ∀ i j k l : Fin d, C x i j k l = C x i j l k)
    (hC_left : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      ∀ i j k l : Fin d, C x i j k l = C x j i k l)
    (v w : ComplexH10Vec d Ω) (divStress : ComplexL2Vec d Ω)
    (hdiv : HasWeakFluxDivL2 (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
      divStress) :
    sesqInner (strongPoroelasticA11 ρ ω ρ_f hB v divStress) (complexH10VecToL2L w) =
      weakFormA11Sesq ω hρ_eff hC v w :=
  (sesqInner_strongPoroelasticA11_eq ρ ω ρ_f hC hB v w divStress hdiv).trans
    (weakFormA11Sesq_eq_poroelasticA11Sesq ω ρ_f hC hB ρ hρ_eff hC_right hC_left v w).symm

/-- Decomposition of `weakFormA12Sesq` into `A₁₂^α` and `A₁₂^B`. -/
theorem weakFormA12Sesq_eq_alpha_sub_B (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (p : ComplexH10 Ω) (w : ComplexH10Vec d Ω) :
    weakFormA12Sesq ω ρ_f hα hdivα hB p w =
      sesqInner (couplingA12Alpha hα hdivα (complexH10InclL p)) (complexH10VecToL2L w) -
        (Complex.I * (ω : ℂ) * (ρ_f : ℂ)) *
          sesqInner (matVecMulCouplingL hB (complexGradL (complexH10InclL p)))
            (complexH10VecToL2L w) := by
  rw [weakFormA12Sesq_apply, couplingA12_apply, couplingA12B_apply, sesqInner_add_left,
    sesqInner_smul_left]; ring

/-- Equivalence between `matVecMulCouplingL` and `matrixVecMulL` on `ComplexL2Vec d Ω`. -/
theorem matVecMulCouplingL_eq_matrixVecMulL
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (u : ComplexL2Vec d Ω) : matVecMulCouplingL hB u = matrixVecMulL hB u := by
  refine PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [matVecMulCouplingL_apply_ae hB u i, matrixVecMulL_apply_ae hB u] with x h1 h2
  exact h1.trans (h2 i).symm

/-- Strong-to-weak integration by parts linking `couplingA21` and `weakFormA21Sesq`. -/
theorem weakFormA21Sesq_eq_sesqInner_couplingA21 (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hrowBT : HasWeakRowDivOn Ω (fun x ↦ (B x).transpose) colDivB)
    (v : ComplexH10Vec d Ω) (r : ComplexH10 Ω) :
    weakFormA21Sesq ω ρ_f hα hB v r =
      sesqInner (couplingA21 ω ρ_f hα hB hdivBT (complexH10VecInclL v)) (complexH10ToL2L r) := by
  have hincl : complexH1VecToL2L (complexH10VecInclL v) = complexH10VecToL2L v :=
    PiLp.ext fun i ↦ by simp [complexH10ToL2L_apply]
  rw [weakFormA21Sesq_apply, couplingA21_apply, couplingA21B_apply, sesqInner_add_left]
  simp_rw [sesqInner_smul_left, hincl]
  rw [sesqInner_weakColDiv_grad_h10 hB hdivBT hrowBT v r]
  ring

/-- Strong-to-weak integration by parts linking `strongPoroelasticA22` and `weakFormA22Sesq`. -/
theorem sesqInner_strongPoroelasticA22_eq_weakForm (ω : ℝ)
    (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (p r : ComplexH10 Ω) (divBGradP : ComplexL2 Ω)
    (hdiv : ∀ q : ComplexH10 Ω, sesqInner divBGradP (complexH10ToL2L q) =
      -sesqInner (matrixVecMulL hB (complexGradL (complexH10InclL p)))
        (complexGradL (complexH10InclL q))) :
    sesqInner (strongPoroelasticA22 ω hM p divBGradP) (complexH10ToL2L r) =
      weakFormA22Sesq ω hM hB p r :=
  sesqInner_strongPoroelasticA22_eq ω hM hB p r divBGradP hdiv

/-! ### 4. Continuous Weak and Conforming Galerkin Solution Predicates -/

/-- Canonical sign-consistent weak solution predicate for the Section 3.3 velocity--pressure-rate
system matching `eq:block-operators-vpr`. -/
def IsWeakVPRSolution (ω ρ_f : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (F_form : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω →L⋆[ℂ] ℂ)
    (v : ComplexH10Vec d Ω) (p : ComplexH10 Ω) : Prop :=
  (∀ w : ComplexH10Vec d Ω,
    weakFormA11Sesq ω hρ_eff hC v w + weakFormA12Sesq ω ρ_f hα hdivα hB p w = F_form w) ∧
  (∀ r : ComplexH10 Ω,
    weakFormA21Sesq ω ρ_f hα hB v r + weakFormA22Sesq ω hM hB p r = S_form r)

@[simp] theorem isWeakVPRSolution_iff (ω ρ_f : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (F_form : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω →L⋆[ℂ] ℂ)
    (v : ComplexH10Vec d Ω) (p : ComplexH10 Ω) :
    IsWeakVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM F_form S_form v p ↔
      (∀ w : ComplexH10Vec d Ω,
        weakFormA11Sesq ω hρ_eff hC v w + weakFormA12Sesq ω ρ_f hα hdivα hB p w = F_form w) ∧
      (∀ r : ComplexH10 Ω,
        weakFormA21Sesq ω ρ_f hα hB v r + weakFormA22Sesq ω hM hB p r = S_form r) := by rfl

/-- Conforming Galerkin weak solution predicate on subspaces `V_h ≤ ComplexH10Vec d Ω` and
`Q_h ≤ ComplexH10 Ω`. -/
def IsGalerkinVPRSolution (ω ρ_f : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (V_h : Submodule ℂ (ComplexH10Vec d Ω)) (Q_h : Submodule ℂ (ComplexH10 Ω))
    (F_form : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω →L⋆[ℂ] ℂ)
    (v_h : ComplexH10Vec d Ω) (p_h : ComplexH10 Ω) : Prop :=
  v_h ∈ V_h ∧ p_h ∈ Q_h ∧
    (∀ w_h ∈ V_h,
      weakFormA11Sesq ω hρ_eff hC v_h w_h + weakFormA12Sesq ω ρ_f hα hdivα hB p_h w_h =
        F_form w_h) ∧
    (∀ r_h ∈ Q_h,
      weakFormA21Sesq ω ρ_f hα hB v_h r_h + weakFormA22Sesq ω hM hB p_h r_h = S_form r_h)

@[simp] theorem isGalerkinVPRSolution_iff (ω ρ_f : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (V_h : Submodule ℂ (ComplexH10Vec d Ω)) (Q_h : Submodule ℂ (ComplexH10 Ω))
    (F_form : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω →L⋆[ℂ] ℂ)
    (v_h : ComplexH10Vec d Ω) (p_h : ComplexH10 Ω) :
    IsGalerkinVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM V_h Q_h F_form S_form v_h p_h ↔
      v_h ∈ V_h ∧ p_h ∈ Q_h ∧
        (∀ w_h ∈ V_h,
          weakFormA11Sesq ω hρ_eff hC v_h w_h + weakFormA12Sesq ω ρ_f hα hdivα hB p_h w_h =
            F_form w_h) ∧
        (∀ r_h ∈ Q_h,
          weakFormA21Sesq ω ρ_f hα hB v_h r_h + weakFormA22Sesq ω hM hB p_h r_h =
            S_form r_h) := by rfl

/-- On full spaces `(⊤, ⊤)`, `IsGalerkinVPRSolution` reduces to `IsWeakVPRSolution`. -/
theorem isGalerkinVPRSolution_top_iff (ω ρ_f : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (F_form : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω →L⋆[ℂ] ℂ)
    (v : ComplexH10Vec d Ω) (p : ComplexH10 Ω) :
    IsGalerkinVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM ⊤ ⊤ F_form S_form v p ↔
      IsWeakVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM F_form S_form v p := by
  simp

/-- Strong-to-weak soundness: any strong solution of the block equations solves
`IsWeakVPRSolution`. -/
theorem isWeakVPRSolution_of_strong (ω ρ_f ρ : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ effectiveDensityTensor ω (fun _ ↦ ρ) ρ_f B x i j) ∞
      (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC_right : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      ∀ i j k l : Fin d, C x i j k l = C x i j l k)
    (hC_left : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      ∀ i j k l : Fin d, C x i j k l = C x j i k l)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hrowBT : HasWeakRowDivOn Ω (fun x ↦ (B x).transpose) colDivB)
    (fDot divStress : ComplexL2Vec d Ω) (qSrc divBGradP : ComplexL2 Ω)
    (v : ComplexH10Vec d Ω) (p : ComplexH10 Ω)
    (hdivS : HasWeakFluxDivL2 (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
      divStress)
    (hdivB : ∀ r : ComplexH10 Ω, sesqInner divBGradP (complexH10ToL2L r) =
      -sesqInner (matrixVecMulL hB (complexGradL (complexH10InclL p)))
        (complexGradL (complexH10InclL r)))
    (heq1 : strongPoroelasticA11 ρ ω ρ_f hB v divStress +
      couplingA12 ω ρ_f hα hdivα hB (complexH10InclL p) = fDot)
    (heq2 : couplingA21 ω ρ_f hα hB hdivBT (complexH10VecInclL v) +
      strongPoroelasticA22 ω hM p divBGradP = qSrc) :
    IsWeakVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM
      (sesqOfOps (ContinuousLinearMap.id ℂ _) complexH10VecToL2L fDot)
      (sesqOfOps (ContinuousLinearMap.id ℂ _) complexH10ToL2L qSrc) v p := by
  refine ⟨fun w ↦ ?_, fun r ↦ ?_⟩
  · have h1 := congrArg (fun u ↦ sesqInner u (complexH10VecToL2L w)) heq1
    rw [sesqInner_add_left,
      sesqInner_strongPoroelasticA11_eq_weakForm ω ρ_f hC hB ρ hρ_eff hC_right hC_left v w
        divStress hdivS,
      ← weakFormA12Sesq_apply] at h1
    simpa [sesqOfOps_apply] using h1
  · have h2 := congrArg (fun u ↦ sesqInner u (complexH10ToL2L r)) heq2
    rw [sesqInner_add_left,
      ← weakFormA21Sesq_eq_sesqInner_couplingA21 ω ρ_f hα hB hdivBT hrowBT v r,
      sesqInner_strongPoroelasticA22_eq_weakForm ω hM hB p r divBGradP hdivB] at h2
    simpa [sesqOfOps_apply] using h2

/-! ### 5. Complex Galerkin Assembly Matrices & Remark 1 -/

section GalerkinMatrices
variable {I J : Type*} (φV : I → ComplexH10Vec d Ω) (φQ : J → ComplexH10 Ω)

/-- Velocity mass matrix `[M_{ρ_eff}]_{j i} = ⟨ρ_eff φ_i^V, φ_j^V⟩`. -/
def galerkinMassRhoEff
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix I I ℂ := Matrix.of fun j i ↦
  sesqInner (matrixVecMulL hρ_eff (complexH10VecToL2L (φV i))) (complexH10VecToL2L (φV j))

/-- Stiffness matrix `[K_C]_{j i} = ⟨C : ε(φ_i^V), ε(φ_j^V)⟩`. -/
def galerkinStiffC
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix I I ℂ := Matrix.of fun j i ↦
  sesqInner (stiffnessContractL hC (complexSymmStrainL (complexH10VecInclL (φV i))))
    (complexSymmStrainL (complexH10VecInclL (φV j)))

/-- Fluid storage mass matrix `[M_β]_{j i} = ⟨invM φ_i^Q, φ_j^Q⟩`. -/
def galerkinMassBeta (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix J J ℂ := Matrix.of fun j i ↦
  sesqInner (scalarMulL hM (complexH10ToL2L (φQ i))) (complexH10ToL2L (φQ j))

/-- Fluid diffusion stiffness matrix `[K_B]_{j i} = ⟨B ∇φ_i^Q, ∇φ_j^Q⟩`. -/
def galerkinStiffB
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix J J ℂ := Matrix.of fun j i ↦
  sesqInner (matrixVecMulL hB (complexGradL (complexH10InclL (φQ i))))
    (complexGradL (complexH10InclL (φQ j)))

/-- Divergence effective-stress coupling matrix `[E_α]_{j i} = ⟨∇·(α φ_i^Q), φ_j^V⟩`. -/
def galerkinEAlpha
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix I J ℂ := Matrix.of fun j i ↦
  sesqInner (couplingA12Alpha hα hdivα (complexH10InclL (φQ i))) (complexH10VecToL2L (φV j))

/-- Strain effective-stress coupling matrix `[Q_α]_{j i} = ⟨α : ε(φ_i^V), φ_j^Q⟩`. -/
def galerkinQAlpha
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix J I ℂ := Matrix.of fun j i ↦
  sesqInner (couplingA21Alpha hα (complexH10VecInclL (φV i))) (complexH10ToL2L (φQ j))

/-- Fluid-to-pressure mobility coupling matrix `[Q_B]_{j i} = ⟨ρ_f B φ_i^V, ∇φ_j^Q⟩`. -/
def galerkinQB (ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix J I ℂ := Matrix.of fun j i ↦
  sesqInner ((ρ_f : ℂ) • matrixVecMulL hB (complexH10VecToL2L (φV i)))
    (complexGradL (complexH10InclL (φQ j)))

/-- Pressure-to-momentum mobility coupling matrix `[G_B]_{j i} = ⟨ρ_f B ∇φ_i^Q, φ_j^V⟩`. -/
def galerkinGB (ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix I J ℂ := Matrix.of fun j i ↦
  sesqInner ((ρ_f : ℂ) • matrixVecMulL hB (complexGradL (complexH10InclL (φQ i))))
    (complexH10VecToL2L (φV j))

/-- Assembled solid block matrix `A₁₁ = -ω² M_{ρ_eff} + K_C`. -/
def galerkinBlockA11 (ω : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix I I ℂ :=
  -((ω ^ 2 : ℝ) : ℂ) • galerkinMassRhoEff φV hρ_eff + galerkinStiffC φV hC

/-- Assembled pressure-to-momentum coupling matrix `A₁₂ = E_α - iω G_B`. -/
def galerkinBlockA12 (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix I J ℂ :=
  galerkinEAlpha φV φQ hα hdivα - (Complex.I * (ω : ℂ)) • galerkinGB φV φQ ρ_f hB

/-- Canonical sign-consistent velocity-to-mass matrix `A₂₁ = Q_α + iω Q_B`. -/
def galerkinBlockA21 (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix J I ℂ :=
  galerkinQAlpha φV φQ hα + (Complex.I * (ω : ℂ)) • galerkinQB φV φQ ρ_f hB

/-- Preprint `eq: weak form` (L758) `A₂₁` matrix `Q_α - iω Q_B`. -/
def paperGalerkinBlockA21 (ω ρ_f : ℝ)
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix J I ℂ :=
  galerkinQAlpha φV φQ hα - (Complex.I * (ω : ℂ)) • galerkinQB φV φQ ρ_f hB

/-- Canonical sign-consistent fluid block matrix `A₂₂ = M_β + (iω)⁻¹ K_B`. -/
def galerkinBlockA22 (ω : ℝ) (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix J J ℂ :=
  galerkinMassBeta φQ hM + (Complex.I * (ω : ℂ))⁻¹ • galerkinStiffB φQ hB

/-- Preprint `eq: weak form` (L759) negated `A₂₂` matrix `-M_β - (iω)⁻¹ K_B`. -/
def paperGalerkinBlockA22 (ω : ℝ) (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) :
    Matrix J J ℂ :=
  -galerkinMassBeta φQ hM - (Complex.I * (ω : ℂ))⁻¹ • galerkinStiffB φQ hB

@[simp] theorem galerkinMassRhoEff_apply
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (j i : I) :
    galerkinMassRhoEff φV hρ_eff j i =
      sesqInner (matrixVecMulL hρ_eff (complexH10VecToL2L (φV i)))
        (complexH10VecToL2L (φV j)) := by rfl

@[simp] theorem galerkinStiffC_apply
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (j i : I) :
    galerkinStiffC φV hC j i =
      sesqInner (stiffnessContractL hC (complexSymmStrainL (complexH10VecInclL (φV i))))
        (complexSymmStrainL (complexH10VecInclL (φV j))) := by rfl

@[simp] theorem galerkinMassBeta_apply
    (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d)))) (j i : J) :
    galerkinMassBeta φQ hM j i =
      sesqInner (scalarMulL hM (complexH10ToL2L (φQ i))) (complexH10ToL2L (φQ j)) := by rfl

@[simp] theorem galerkinStiffB_apply
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) (j i : J) :
    galerkinStiffB φQ hB j i =
      sesqInner (matrixVecMulL hB (complexGradL (complexH10InclL (φQ i))))
        (complexGradL (complexH10InclL (φQ j))) := by rfl

@[simp] theorem galerkinEAlpha_apply
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (j : I) (i : J) :
    galerkinEAlpha φV φQ hα hdivα j i =
      sesqInner (couplingA12Alpha hα hdivα (complexH10InclL (φQ i)))
        (complexH10VecToL2L (φV j)) := by rfl

@[simp] theorem galerkinQAlpha_apply
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (j : J) (i : I) :
    galerkinQAlpha φV φQ hα j i =
      sesqInner (couplingA21Alpha hα (complexH10VecInclL (φV i)))
        (complexH10ToL2L (φQ j)) := by rfl

@[simp] theorem galerkinQB_apply (ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (j : J) (i : I) :
    galerkinQB φV φQ ρ_f hB j i =
      sesqInner ((ρ_f : ℂ) • matrixVecMulL hB (complexH10VecToL2L (φV i)))
        (complexGradL (complexH10InclL (φQ j))) := by rfl

@[simp] theorem galerkinGB_apply (ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (j : I) (i : J) :
    galerkinGB φV φQ ρ_f hB j i =
      sesqInner ((ρ_f : ℂ) • matrixVecMulL hB (complexGradL (complexH10InclL (φQ i))))
        (complexH10VecToL2L (φV j)) := by rfl

private theorem dotProduct_star_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) (c : m → ℂ) (d : n → ℂ) :
    star c ⬝ᵥ (M *ᵥ d) = ∑ j : m, ∑ i : n, d i * star (c j) * M j i := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem sesq_sum_basis {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : X →L[ℂ] Y →L⋆[ℂ] ℂ) (φ : ι → X) (ψ : κ → Y) (d : ι → ℂ) (c : κ → ℂ) :
    a (∑ i : ι, d i • φ i) (∑ j : κ, c j • ψ j) =
      ∑ j : κ, ∑ i : ι, d i * star (c j) * a (φ i) (ψ j) := by
  simp only [map_sum, sum_apply, map_smul, smul_apply, map_smulₛₗ, Complex.star_def, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private theorem sesq_sum_left {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {ι : Type*} [Fintype ι]
    (a : X →L[ℂ] Y →L⋆[ℂ] ℂ) (φ : ι → X) (d : ι → ℂ) (y : Y) :
    a (∑ i : ι, d i • φ i) y = ∑ i : ι, a (φ i) y * d i := by
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Basis-expansion equivalence: solving the assembled block matrix system is equivalent to
solving `IsGalerkinVPRSolution` on `(V_h, Q_h)`. -/
theorem galerkinMatrixSystem_iff_isGalerkinVPRSolution [Fintype I] [Fintype J]
    (ω ρ_f : ℝ)
    (hρ_eff : ∀ i j, MemLp (fun x ↦ ρ_eff x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
    (V_h : Submodule ℂ (ComplexH10Vec d Ω)) (Q_h : Submodule ℂ (ComplexH10 Ω))
    (bV : Module.Basis I ℂ V_h) (bQ : Module.Basis J ℂ Q_h)
    (F_form : ComplexH10Vec d Ω →L⋆[ℂ] ℂ) (S_form : ComplexH10 Ω →L⋆[ℂ] ℂ)
    (V_coeff : I → ℂ) (P_coeff : J → ℂ) :
    let φV : I → ComplexH10Vec d Ω := fun i ↦ (bV i : ComplexH10Vec d Ω)
    let φQ : J → ComplexH10 Ω := fun j ↦ (bQ j : ComplexH10 Ω)
    let F_vec : I → ℂ := fun j ↦ F_form (φV j)
    let S_vec : J → ℂ := fun j ↦ S_form (φQ j)
    (galerkinBlockA11 φV ω hρ_eff hC *ᵥ V_coeff +
        galerkinBlockA12 φV φQ ω ρ_f hα hdivα hB *ᵥ P_coeff = F_vec ∧
      galerkinBlockA21 φV φQ ω ρ_f hα hB *ᵥ V_coeff +
        galerkinBlockA22 φQ ω hM hB *ᵥ P_coeff = S_vec) ↔
      IsGalerkinVPRSolution ω ρ_f hρ_eff hC hα hdivα hB hM V_h Q_h F_form S_form
        (∑ i : I, V_coeff i • φV i) (∑ i : J, P_coeff i • φQ i) := by
  classical
  intro φV φQ F_vec S_vec
  have hv_mem : (∑ i : I, V_coeff i • φV i) ∈ V_h :=
    V_h.sum_mem fun i _ ↦ V_h.smul_mem (V_coeff i) (bV i).2
  have hp_mem : (∑ i : J, P_coeff i • φQ i) ∈ Q_h :=
    Q_h.sum_mem fun i _ ↦ Q_h.smul_mem (P_coeff i) (bQ i).2
  have h11 (j : I) (i : I) :
      galerkinBlockA11 φV ω hρ_eff hC j i = weakFormA11CLM ω hρ_eff hC (φV i) (φV j) := by
    simp [galerkinBlockA11, weakFormA11CLM_apply]
  have h12 (j : I) (i : J) :
      galerkinBlockA12 φV φQ ω ρ_f hα hdivα hB j i =
        weakFormA12CLM ω ρ_f hα hdivα hB (φQ i) (φV j) := by
    simp [galerkinBlockA12, weakFormA12CLM_apply, matVecMulCouplingL_eq_matrixVecMulL,
      sesqInner_smul_left]; ring
  have h21 (j : J) (i : I) :
      galerkinBlockA21 φV φQ ω ρ_f hα hB j i =
        weakFormA21CLM ω ρ_f hα hB (φV i) (φQ j) := by
    simp [galerkinBlockA21, weakFormA21CLM_apply]
  have h22 (j : J) (i : J) :
      galerkinBlockA22 φQ ω hM hB j i = poroelasticA22CLM ω hM hB (φQ i) (φQ j) := by
    simp [galerkinBlockA22, poroelasticA22CLM_apply]
  constructor
  · rintro ⟨hm1, hm2⟩
    refine ⟨hv_mem, hp_mem, fun w_h hw_h ↦ ?_, fun r_h hr_h ↦ ?_⟩
    · let w_sub : V_h := ⟨w_h, hw_h⟩
      have hw_exp : w_h = ∑ j : I, bV.repr w_sub j • φV j := by
        simpa only [φV, Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (bV.sum_repr w_sub).symm
      rw [hw_exp, ← weakFormA11CLM_apply, ← weakFormA12CLM_apply,
        sesq_sum_basis (weakFormA11CLM ω hρ_eff hC),
        sesq_sum_basis (weakFormA12CLM ω ρ_f hα hdivα hB)]
      simp_rw [← h11, ← h12, ← dotProduct_star_mulVec, ← dotProduct_add, hm1]
      simp only [dotProduct, Pi.star_apply, map_sum, map_smulₛₗ, Complex.star_def, smul_eq_mul,
        F_vec]
    · let r_sub : Q_h := ⟨r_h, hr_h⟩
      have hr_exp : r_h = ∑ j : J, bQ.repr r_sub j • φQ j := by
        simpa only [φQ, Submodule.coe_sum, SetLike.val_smul] using
          congrArg Subtype.val (bQ.sum_repr r_sub).symm
      rw [hr_exp, weakFormA22Sesq_apply, ← weakFormA21CLM_apply, ← poroelasticA22CLM_apply,
        sesq_sum_basis (weakFormA21CLM ω ρ_f hα hB), sesq_sum_basis (poroelasticA22CLM ω hM hB)]
      simp_rw [← h21, ← h22, ← dotProduct_star_mulVec, ← dotProduct_add, hm2]
      simp only [dotProduct, Pi.star_apply, map_sum, map_smulₛₗ, Complex.star_def, smul_eq_mul,
        S_vec]
  · rintro ⟨-, -, hg1, hg2⟩
    constructor
    · ext j; have h := hg1 (φV j) (bV j).2
      rw [← weakFormA11CLM_apply, ← weakFormA12CLM_apply, sesq_sum_left, sesq_sum_left] at h
      simp_rw [← h11, ← h12] at h; exact h
    · ext j; have h := hg2 (φQ j) (bQ j).2
      rw [weakFormA22Sesq_apply, ← weakFormA21CLM_apply, ← poroelasticA22CLM_apply,
        sesq_sum_left, sesq_sum_left] at h
      simp_rw [← h21, ← h22] at h; exact h

/-- Remark 1 (ii): for a.e. Hermitian `B`, `G_B = Q_B^*`. -/
theorem galerkinGB_eq_conjTranspose_galerkinQB (ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hHerm : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), (B x).IsHermitian) :
    galerkinGB φV φQ ρ_f hB = (galerkinQB φV φQ ρ_f hB)ᴴ := by
  ext j i
  rw [Matrix.conjTranspose_apply, galerkinGB_apply, galerkinQB_apply, sesqInner_smul_left,
    sesqInner_smul_left, sesqInner_matrixVecMulL hB, sesqInner_matrixVecMulL hB,
    Complex.star_def, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hHerm] with x hh
  simp only [map_sum, map_mul, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hBkl : star (B x k l) = B x l k := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hh l) k
  rw [← Complex.star_def, hBkl]; ring

/-- Remark 1 (ii) corrected: for a.e. real symmetric `α` with `HasWeakRowDivOn Ω α divα`,
`E_α = -Q_α^*` (NOT `+Q_α^*`). -/
theorem galerkinEAlpha_eq_neg_conjTranspose_galerkinQAlpha
    (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hrowα : HasWeakRowDivOn Ω α divα)
    (hα_symm : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      (∀ i j, (α x i j).im = 0) ∧ (α x).IsSymm) :
    galerkinEAlpha φV φQ hα hdivα = -(galerkinQAlpha φV φQ hα)ᴴ := by
  ext j i
  rw [Matrix.neg_apply, Matrix.conjTranspose_apply, galerkinEAlpha_apply, galerkinQAlpha_apply,
    sesqInner_couplingA12Alpha_eq_neg hα hdivα hrowα hα_symm (φQ i) (φV j), conj_sesqInner]

/-- Remark 1 (iii): `± iω ⟨∇·(ρ_f B v), r⟩ = ∓ iω ⟨ρ_f B v, ∇r⟩` in weak form. -/
theorem sesqInner_mobilityDiv_eq_neg_grad (ω ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hrowBT : HasWeakRowDivOn Ω (fun x ↦ (B x).transpose) colDivB)
    (v : ComplexH10Vec d Ω) (r : ComplexH10 Ω) :
    (Complex.I * (ω : ℂ)) * sesqInner ((ρ_f : ℂ) • (vecDotL hdivBT (complexH10VecToL2L v) +
        matDoubleContractL (M := fun x ↦ (B x).transpose) (fun j k ↦ hB k j)
          (complexVecGradL (complexH10VecInclL v)))) (complexH10ToL2L r) =
      -(Complex.I * (ω : ℂ)) * sesqInner ((ρ_f : ℂ) • matrixVecMulL hB (complexH10VecToL2L v))
        (complexGradL (complexH10InclL r)) := by
  rw [sesqInner_smul_left, sesqInner_smul_left,
    sesqInner_weakColDiv_grad_h10 hB hdivBT hrowBT v r]
  ring

/-- Dual sign of Remark 1 (iii): `-iω ⟨∇·(ρ_f B v), r⟩ = +iω ⟨ρ_f B v, ∇r⟩`. -/
theorem sesqInner_neg_mobilityDiv_eq_grad (ω ρ_f : ℝ)
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hdivBT : ∀ j, MemLp (fun x ↦ colDivB x j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (hrowBT : HasWeakRowDivOn Ω (fun x ↦ (B x).transpose) colDivB)
    (v : ComplexH10Vec d Ω) (r : ComplexH10 Ω) :
    -(Complex.I * (ω : ℂ)) * sesqInner ((ρ_f : ℂ) • (vecDotL hdivBT (complexH10VecToL2L v) +
        matDoubleContractL (M := fun x ↦ (B x).transpose) (fun j k ↦ hB k j)
          (complexVecGradL (complexH10VecInclL v)))) (complexH10ToL2L r) =
      (Complex.I * (ω : ℂ)) * sesqInner ((ρ_f : ℂ) • matrixVecMulL hB (complexH10VecToL2L v))
        (complexGradL (complexH10InclL r)) := by
  have h := sesqInner_mobilityDiv_eq_neg_grad ω ρ_f hB hdivBT hrowBT v r
  linear_combination -h
end GalerkinMatrices
end WeakForms

/-! ### 6. Genuine-Carrier Sign Counterexamples on `B(0, 1) ⊆ ℝ¹` -/

/-- Every nonempty open set `Ω ⊆ ℝ¹` admits a real test function `φ ∈ 𝓓(Ω, ℝ)` and its
derivative `ψ = ∂_0 φ ∈ 𝓓(Ω, ℝ)` with nonzero `H¹₀` images satisfying
`∂_0 (ofRealTestFunctionH10 φ) = toL2 (ofRealTestFunctionH10 ψ)`. -/
theorem exists_h10_testFunction_deriv_pair {Ω : Opens (Euclid 1)}
    (hΩ : (Ω : Set (Euclid 1)).Nonempty) {C_Ω : ℝ} (hP : IsPoincareConstant Ω C_Ω) :
    ∃ (p₀ q₀ : ComplexH10 Ω),
      complexH10ToL2L p₀ ≠ 0 ∧ complexH10ToL2L q₀ ≠ 0 ∧
      complexPartialDerivL 0 (complexH10InclL p₀) = complexH10ToL2L q₀ := by
  obtain ⟨x₀, hx₀⟩ := hΩ
  obtain ⟨g, hgs, hgc, hg, _, hgx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω.isOpen.mem_nhds hx₀)
  let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
  let e0 : Euclid 1 := EuclideanSpace.single 0 1
  let ψ : 𝓓(Ω, ℝ) := LineDeriv.lineDerivOp e0 φ
  let p₀ : ComplexH10 Ω := ofRealTestFunctionH10 φ
  let q₀ : ComplexH10 Ω := ofRealTestFunctionH10 ψ
  have hp_ne : complexH10ToL2L p₀ ≠ 0 := by
    intro h0
    have hw : W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := by
      have hsq : ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ^ 2 = 0 := by
        have hp' : ‖complexH10ToL2L p₀‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
        rwa [complexH10ToL2L_apply, complexH10InclL_ofRealTestFunctionH10,
          norm_complexH1ToL2L_sq, ComplexW12.re_ofTestFunction, ComplexW12.im_ofTestFunction,
          show W1p.value (0 : W1p volume Ω 2) = 0 by rw [← W1p.valueL_apply, map_zero],
          norm_zero, zero_pow two_ne_zero, add_zero] at hp'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [W1p.value_ofTestFunctionₗ] at hw
    have hzeroTest : testFunctionLp (mu := volume) (Omega := Ω) 2 (0 : 𝓓(Ω, ℝ)) = 0 :=
      Lp.ext <| Filter.EventuallyEq.trans
        (testFunctionLp_apply_ae (mu := volume) 2 (0 : 𝓓(Ω, ℝ)))
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (Euclid 1)))).symm
    have hφ0 : φ = 0 := testFunctionLp_injective 2 (hw.trans hzeroTest.symm)
    have hgx0 : g x₀ = 0 := by simpa [φ] using congrArg (fun q : 𝓓(Ω, ℝ) ↦ q x₀) hφ0
    linarith
  have hderiv : complexPartialDerivL 0 (complexH10InclL p₀) = complexH10ToL2L q₀ := by
    refine Lp.ext ?_
    filter_upwards [complexPartialDerivL_ofTestFunction_ae 0 φ,
      complexH10ToL2L_ofRealTestFunctionH10_ae ψ] with x h1 h2
    rw [complexH10InclL_ofRealTestFunctionH10, h1, h2]
    exact congrArg Complex.ofReal (TestFunction.lineDerivOp_apply_eq_fderiv φ e0 x).symm
  refine ⟨p₀, q₀, hp_ne, fun hq0 ↦ hp_ne ?_, hderiv⟩
  have hp_grad : complexGradL (complexH10InclL p₀) = 0 := by
    refine PiLp.ext fun j ↦ ?_
    rw [complexGradL_apply, Fin.eq_zero j, hderiv, hq0]; rfl
  have hle : ‖complexH10ToL2L p₀‖ ≤ 0 := by
    simpa [hp_grad] using hP.norm_le p₀
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- Genuine-carrier counterexample on `B(0, 1) ⊆ ℝ¹`: the negated `A₂₂` weak form written in
`SplittingarXivV2.tex` lines 640–641 (`eq: weak form`) is strictly negative rather than coercive. -/
theorem exists_counterexample_paperWeakFormA22_negative :
    let Ω1 : Opens (Euclid 1) := ⟨ball (0 : Euclid 1) 1, isOpen_ball⟩
    ∃ (invM : Euclid 1 → ℂ)
      (hM : MemLp invM ∞ (volume.restrict (Ω1 : Set (Euclid 1))))
      (B : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω1 : Set (Euclid 1))))
      (ω β_star γ_star C_Ω : ℝ) (p : ComplexH10 Ω1),
      0 < ω ∧ 0 < β_star ∧ 0 < γ_star ∧ IsPoincareConstant Ω1 C_Ω ∧
      (∀ᵐ x ∂volume.restrict (Ω1 : Set (Euclid 1)), β_star ≤ (invM x).re) ∧
      (∀ᵐ x ∂volume.restrict (Ω1 : Set (Euclid 1)), ∀ q : Fin 1 → ℂ,
        γ_star * (∑ i, ‖q i‖ ^ 2) ≤
          (∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re) ∧
      complexH10ToL2L p ≠ 0 ∧
      (paperWeakFormA22Sesq 1 hM hB p p).re < 0 := by
  intro Ω1
  let invM : Euclid 1 → ℂ := fun _ ↦ 1
  have hM : MemLp invM ∞ (volume.restrict (Ω1 : Set (Euclid 1))) := memLp_top_const 1
  let B : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ Complex.I • 1
  have hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω1 : Set (Euclid 1))) :=
    fun i j ↦ memLp_top_const (B 0 i j)
  obtain ⟨p, hp⟩ := exists_complexH10_toL2_ne_zero (Ω := Ω1) (nonempty_ball.mpr zero_lt_one)
  have hP : IsPoincareConstant Ω1 2 := by
    simpa only [mul_one] using isPoincareConstant_of_subset_ball (Ω := Ω1) zero_lt_one Subset.rfl
  have hB_pos : ∀ᵐ x ∂volume.restrict (Ω1 : Set (Euclid 1)), ∀ q : Fin 1 → ℂ,
      (1 : ℝ) * (∑ i, ‖q i‖ ^ 2) ≤
        (∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re :=
    Filter.Eventually.of_forall fun _ q ↦ by
      simp only [Fin.sum_univ_one, B, mobilityImagHermitian_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, one_mul, Complex.star_def, Complex.conj_I]
      rw [show (2 * Complex.I)⁻¹ * (Complex.I - -Complex.I) = 1 by
          field_simp [Complex.I_ne_zero]; ring,
        one_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hcoer := re_poroelasticA22Sesq_ge (ω := 1) (β_star := 1) (γ_star := 1) (C_Ω := 2)
    zero_lt_one hP zero_le_one hM (Filter.Eventually.of_forall fun _ ↦ by simp [invM]) hB hB_pos p
  have hpos : 0 < poroelasticAlpha22 1 1 1 2 * ‖complexH10ToL2L p‖ ^ 2 := by
    rw [poroelasticAlpha22_apply]
    exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hp))
  refine ⟨invM, hM, B, hB, 1, 1, 1, 2, p, zero_lt_one, zero_lt_one, zero_lt_one, hP,
    Filter.Eventually.of_forall fun _ ↦ by simp [invM], hB_pos, hp, ?_⟩
  rw [paperWeakFormA22Sesq_apply, Complex.neg_re]; linarith

/-- Genuine-carrier counterexample on `B(0, 1) ⊆ ℝ¹`: Remark 1 (ii) (`SplittingarXivV2.tex` line
766) claims `E_α = Q_α^*`, whereas `E_α = -Q_α^* ≠ 0` so `E_α ≠ Q_α^*`. -/
theorem exists_counterexample_remark1_EAlpha_ne_conjTranspose_QAlpha :
    let Ω1 : Opens (Euclid 1) := ⟨ball (0 : Euclid 1) 1, isOpen_ball⟩
    ∃ (α : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ) (divα : Euclid 1 → Fin 1 → ℂ)
      (hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω1 : Set (Euclid 1))))
      (hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω1 : Set (Euclid 1))))
      (φV : Fin 1 → ComplexH10Vec 1 Ω1) (φQ : Fin 1 → ComplexH10 Ω1),
      HasWeakRowDivOn Ω1 α divα ∧
      (∀ x, (∀ i j, (α x i j).im = 0) ∧ (α x).IsSymm) ∧
      galerkinEAlpha φV φQ hα hdivα = -(galerkinQAlpha φV φQ hα)ᴴ ∧
      galerkinEAlpha φV φQ hα hdivα ≠ (galerkinQAlpha φV φQ hα)ᴴ := by
  intro Ω1
  let α : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let divα : Euclid 1 → Fin 1 → ℂ := 0
  have hα : ∀ i j, MemLp (fun x ↦ α x i j) ∞ (volume.restrict (Ω1 : Set (Euclid 1))) :=
    fun i j ↦ memLp_top_const (α 0 i j)
  have hdivα : ∀ i, MemLp (fun x ↦ divα x i) ∞ (volume.restrict (Ω1 : Set (Euclid 1))) :=
    fun _ ↦ memLp_top_const 0
  have hP : IsPoincareConstant Ω1 2 := by
    simpa only [mul_one] using isPoincareConstant_of_subset_ball (Ω := Ω1) zero_lt_one Subset.rfl
  obtain ⟨p₀, q₀, _, hq0, hderiv⟩ :=
    exists_h10_testFunction_deriv_pair (nonempty_ball.mpr zero_lt_one) hP
  let φV : Fin 1 → ComplexH10Vec 1 Ω1 := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ q₀)
  let φQ : Fin 1 → ComplexH10 Ω1 := fun _ ↦ p₀
  have hrow : HasWeakRowDivOn Ω1 α divα := hasWeakRowDivOn_const Ω1 1
  have hsymm : ∀ x, (∀ i j, (α x i j).im = 0) ∧ (α x).IsSymm := fun _ ↦
    ⟨fun i j ↦ by by_cases h : i = j <;> simp [α, h], Matrix.isSymm_one⟩
  have heq := galerkinEAlpha_eq_neg_conjTranspose_galerkinQAlpha φV φQ hα hdivα hrow
    (Filter.Eventually.of_forall hsymm)
  have hE00 : galerkinEAlpha φV φQ hα hdivα 0 0 = (‖complexH10ToL2L q₀‖ : ℂ) ^ 2 := by
    rw [galerkinEAlpha_apply, couplingA12Alpha_apply, sesqInner_add_left, sesqInner_piLp,
      sesqInner_piLp, Fin.sum_univ_one, Fin.sum_univ_one]
    have h0 : vecScalarMulL hdivα (complexH10ToL2L (φQ 0)) 0 = 0 := Lp.ext <| by
      filter_upwards [vecScalarMulL_apply_ae hdivα (complexH10ToL2L (φQ 0)) 0,
        Lp.coeFn_zero ℂ 2 (volume.restrict (Ω1 : Set (Euclid 1)))] with x h1 h2
      rw [h1, h2]; simp [divα]
    have h1 : matVecMulCouplingL hα (complexGradL (complexH10InclL (φQ 0))) 0 =
        complexH10ToL2L q₀ := Lp.ext <| by
      filter_upwards [matVecMulCouplingL_apply_ae hα (complexGradL (complexH10InclL (φQ 0))) 0]
        with x hx
      rw [hx, Fin.sum_univ_one, show α x 0 0 = 1 from rfl, one_mul, complexGradL_apply, hderiv]
    rw [← complexH10ToL2L_apply (φQ 0), h0, sesqInner_zero_left, zero_add, h1,
      complexH10VecToL2L_apply (φV 0) 0, sesqInner_self]
  refine ⟨α, divα, hα, hdivα, φV, φQ, hrow, hsymm, heq, fun hbad ↦ ?_⟩
  have h2 : (2 : ℂ) * galerkinEAlpha φV φQ hα hdivα 0 0 = 0 := by
    have hneg := congrFun (congrFun (heq.symm.trans hbad) 0) 0
    rw [Matrix.neg_apply] at hneg
    have hbad0 := congrFun (congrFun hbad 0) 0
    linear_combination 2 * hbad0 - hneg
  have hne : galerkinEAlpha φV φQ hα hdivα 0 0 ≠ 0 := by
    rw [hE00]; exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq0))
  exact hne ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

end Papers.arxiv_2609_07388
end
