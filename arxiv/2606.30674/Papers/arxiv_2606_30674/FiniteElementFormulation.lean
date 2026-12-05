module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaowei Liu, Long Jin, Andrew McBride,
   Weicheng Huang, Tiantang Yu, Peiliang Bian, Paul Steinmann, "Unveiling the Multiphysics
   Complexity: An Isogeometric Framework for Inducing Bifurcation and Tracing Post-Buckling
   Paths in Electroelastic Thin Shells", arXiv:2606.30674 (arXiv:2606.30674v1),
   https://arxiv.org/abs/2606.30674v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2606_30674.Discretisation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Integrated Shell Tangent Moduli, Weak Form, and Finite Element Linearisation

Formalizes Sections 3.3 and 3.4 of `arXiv:2606.30674`
(`arXiv:2606.30674v1`) under standard Lean axioms: thickness-integrated constitutive tangent
operators `𝔸, 𝔹, 𝔻`, linearised internal virtual work, consistent finite element residual and
stiffness matrices `K = K_mat + K_geo`, exact pointwise and quadrature Newton linearisation, and
a non-degenerate `3 × 3` regular bi-cubic B-spline patch witness.

## Main declarations

- `shellTangentA`, `shellTangentB`, `shellTangentD`, `shellTangentB_swap_major`,
  `resultantMembraneIncrement`, `resultantBendingIncrement`, `internalVirtualWork`,
  `linearisedInternalVirtualWork`, `linearisedInternalVirtualWork_eq_constitutive`.
- `feInternalForce`, `feResidual`, `feInternalForceQuad`, `feResidualQuad`,
  `feMaterialStiffness`, `feGeometricStiffness`, `feTangentStiffness`,
  `feMaterialStiffnessQuad`, `feGeometricStiffnessQuad`, `feTangentStiffnessQuad`,
  `isSymm_feTangentStiffness`, `isSymm_feTangentStiffnessQuad`,
  `hasFDerivAt_feInternalForceDensity`, `hasFDerivAt_feResidualQuad`,
  `fderiv_feResidualQuad_eq_mulVec`, `exists_regular_bicubic_patch_witness`.

## Source correspondence

Corresponds to `dielectric_shells.tex`, Section 3
(`\label{sec:implementation}`, lines 963–1118): Sec. 3.3 (`\label{sec:weak_form_discretisation}`,
lines 963–994, Eqs. (979), (983)–(984), (988)–(990)) and Sec. 3.4 (`\label{sec:FE_form}`,
lines 995–1117, Eqs. (1000), (1008), (1034), (1102)).

## Formalization Notes

None in Section 3.
-/

public section

namespace Papers.arxiv_2606_30674

open Filter MeasureTheory Matrix
open scoped Matrix Matrix.Norms.Operator Topology

noncomputable section

/-! ### Weak form, resultant increments, and integrated tangent operators -/

section
variable (hbar : ℝ) (Chat : ℝ → Elasticity.FourthOrderTensor (Fin 2)) (Jc : ℝ → ℝ)

/-- Membrane constitutive tangent tensor `𝔸 = ∫_{-h̄/2}^{h̄/2} Ĉ J_c dθ³`. -/
def shellTangentA : Elasticity.FourthOrderTensor (Fin 2) :=
  fun α β γ δ ↦ ∫ θ3 in -(hbar / 2)..(hbar / 2), Chat θ3 α β γ δ * Jc θ3
theorem shellTangentA_def : shellTangentA hbar Chat Jc =
    fun α β γ δ ↦ ∫ θ3 in -(hbar / 2)..(hbar / 2), Chat θ3 α β γ δ * Jc θ3 := by rfl
@[simp, grind =] theorem shellTangentA_apply (α β γ δ : Fin 2) :
    shellTangentA hbar Chat Jc α β γ δ =
      ∫ θ3 in -(hbar / 2)..(hbar / 2), Chat θ3 α β γ δ * Jc θ3 := by rfl

/-- Membrane-bending coupling tangent tensor `𝔹 = ∫_{-h̄/2}^{h̄/2} Ĉ θ³ J_c dθ³`. -/
def shellTangentB : Elasticity.FourthOrderTensor (Fin 2) :=
  fun α β γ δ ↦ ∫ θ3 in -(hbar / 2)..(hbar / 2), Chat θ3 α β γ δ * θ3 * Jc θ3
theorem shellTangentB_def : shellTangentB hbar Chat Jc =
    fun α β γ δ ↦ ∫ θ3 in -(hbar / 2)..(hbar / 2), Chat θ3 α β γ δ * θ3 * Jc θ3 := by rfl
@[simp, grind =] theorem shellTangentB_apply (α β γ δ : Fin 2) :
    shellTangentB hbar Chat Jc α β γ δ =
      ∫ θ3 in -(hbar / 2)..(hbar / 2), Chat θ3 α β γ δ * θ3 * Jc θ3 := by rfl

/-- Bending constitutive tangent tensor `𝔻 = ∫_{-h̄/2}^{h̄/2} Ĉ (θ³)² J_c dθ³`. -/
def shellTangentD : Elasticity.FourthOrderTensor (Fin 2) :=
  fun α β γ δ ↦ ∫ θ3 in -(hbar / 2)..(hbar / 2), Chat θ3 α β γ δ * θ3 ^ 2 * Jc θ3
theorem shellTangentD_def : shellTangentD hbar Chat Jc =
    fun α β γ δ ↦ ∫ θ3 in -(hbar / 2)..(hbar / 2), Chat θ3 α β γ δ * θ3 ^ 2 * Jc θ3 := by rfl
@[simp, grind =] theorem shellTangentD_apply (α β γ δ : Fin 2) :
    shellTangentD hbar Chat Jc α β γ δ =
      ∫ θ3 in -(hbar / 2)..(hbar / 2), Chat θ3 α β γ δ * θ3 ^ 2 * Jc θ3 := by rfl

end

private lemma hasMinorSymm_shellTangent_aux (hbar : ℝ) (w : ℝ → ℝ)
    {Chat : ℝ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC : ∀ θ3, Elasticity.HasMinorSymm (Chat θ3)) (Jc : ℝ → ℝ) :
    Elasticity.HasMinorSymm (fun α β γ δ ↦
      ∫ θ3 in -(hbar / 2)..(hbar / 2), Chat θ3 α β γ δ * w θ3 * Jc θ3) := by
  rw [Elasticity.hasMinorSymm_iff]; intro α β γ δ
  refine ⟨intervalIntegral.integral_congr fun θ3 _ ↦ ?_,
    intervalIntegral.integral_congr fun θ3 _ ↦ ?_⟩ <;>
    simp [(Elasticity.hasMinorSymm_iff.mp (hC θ3) α β γ δ).1,
      (Elasticity.hasMinorSymm_iff.mp (hC θ3) α β γ δ).2]
private lemma hasMajorSymm_shellTangent_aux (hbar : ℝ) (w : ℝ → ℝ)
    {Chat : ℝ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC : ∀ θ3, Elasticity.HasMajorSymm (Chat θ3)) (Jc : ℝ → ℝ) :
    Elasticity.HasMajorSymm (fun α β γ δ ↦
      ∫ θ3 in -(hbar / 2)..(hbar / 2), Chat θ3 α β γ δ * w θ3 * Jc θ3) := by
  rw [Elasticity.hasMajorSymm_iff]; intro α β γ δ
  exact intervalIntegral.integral_congr fun θ3 _ ↦ by
    simp [Elasticity.hasMajorSymm_iff.mp (hC θ3) α β γ δ]

theorem hasMinorSymm_shellTangentA (hbar : ℝ) {Chat : ℝ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC : ∀ θ3, Elasticity.HasMinorSymm (Chat θ3)) (Jc : ℝ → ℝ) :
    Elasticity.HasMinorSymm (shellTangentA hbar Chat Jc) := by
  simpa [shellTangentA_def] using hasMinorSymm_shellTangent_aux hbar (fun _ ↦ 1) hC Jc
theorem hasMinorSymm_shellTangentB (hbar : ℝ) {Chat : ℝ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC : ∀ θ3, Elasticity.HasMinorSymm (Chat θ3)) (Jc : ℝ → ℝ) :
    Elasticity.HasMinorSymm (shellTangentB hbar Chat Jc) :=
  hasMinorSymm_shellTangent_aux hbar (fun θ3 ↦ θ3) hC Jc
theorem hasMinorSymm_shellTangentD (hbar : ℝ) {Chat : ℝ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC : ∀ θ3, Elasticity.HasMinorSymm (Chat θ3)) (Jc : ℝ → ℝ) :
    Elasticity.HasMinorSymm (shellTangentD hbar Chat Jc) :=
  hasMinorSymm_shellTangent_aux hbar (fun θ3 ↦ θ3 ^ 2) hC Jc
theorem hasMajorSymm_shellTangentA (hbar : ℝ) {Chat : ℝ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC : ∀ θ3, Elasticity.HasMajorSymm (Chat θ3)) (Jc : ℝ → ℝ) :
    Elasticity.HasMajorSymm (shellTangentA hbar Chat Jc) := by
  simpa [shellTangentA_def] using hasMajorSymm_shellTangent_aux hbar (fun _ ↦ 1) hC Jc
theorem hasMajorSymm_shellTangentB (hbar : ℝ) {Chat : ℝ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC : ∀ θ3, Elasticity.HasMajorSymm (Chat θ3)) (Jc : ℝ → ℝ) :
    Elasticity.HasMajorSymm (shellTangentB hbar Chat Jc) :=
  hasMajorSymm_shellTangent_aux hbar (fun θ3 ↦ θ3) hC Jc
theorem hasMajorSymm_shellTangentD (hbar : ℝ) {Chat : ℝ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC : ∀ θ3, Elasticity.HasMajorSymm (Chat θ3)) (Jc : ℝ → ℝ) :
    Elasticity.HasMajorSymm (shellTangentD hbar Chat Jc) :=
  hasMajorSymm_shellTangent_aux hbar (fun θ3 ↦ θ3 ^ 2) hC Jc
/-- Symmetry identification `𝔹^{γδαβ} = 𝔹^{αβγδ}` linking the coupling transpose to
`applyMatrix B Δε`. -/
theorem shellTangentB_swap_major (hbar : ℝ) {Chat : ℝ → Elasticity.FourthOrderTensor (Fin 2)}
    (hC : ∀ θ3, Elasticity.HasMajorSymm (Chat θ3)) (Jc : ℝ → ℝ) (α β γ δ : Fin 2) :
    shellTangentB hbar Chat Jc γ δ α β = shellTangentB hbar Chat Jc α β γ δ :=
  Elasticity.hasMajorSymm_iff.mp (hasMajorSymm_shellTangentB hbar hC Jc) α β γ δ

/-- Linearised membrane stress resultant increment `Δn = 𝔸 : Δε + 𝔹 : Δκ`. -/
def resultantMembraneIncrement (A B : Elasticity.FourthOrderTensor (Fin 2))
    (Δε Δκ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Elasticity.applyMatrix A Δε + Elasticity.applyMatrix B Δκ
theorem resultantMembraneIncrement_def (A B : Elasticity.FourthOrderTensor (Fin 2))
    (Δε Δκ : Matrix (Fin 2) (Fin 2) ℝ) : resultantMembraneIncrement A B Δε Δκ =
    Elasticity.applyMatrix A Δε + Elasticity.applyMatrix B Δκ := by rfl
@[simp, grind =] theorem resultantMembraneIncrement_apply
    (A B : Elasticity.FourthOrderTensor (Fin 2)) (Δε Δκ : Matrix (Fin 2) (Fin 2) ℝ)
    (α β : Fin 2) : resultantMembraneIncrement A B Δε Δκ α β =
    Elasticity.applyMatrix A Δε α β + Elasticity.applyMatrix B Δκ α β := by rfl

/-- Linearised bending resultant increment `Δm^{αβ} = 𝔹^{γδαβ} Δε_{γδ} + 𝔻^{αβγδ} Δκ_{γδ}`. -/
def resultantBendingIncrement (B D : Elasticity.FourthOrderTensor (Fin 2))
    (Δε Δκ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun α β ↦ ∑ γ : Fin 2, ∑ δ : Fin 2, B γ δ α β * Δε γ δ) +
    Elasticity.applyMatrix D Δκ
theorem resultantBendingIncrement_def (B D : Elasticity.FourthOrderTensor (Fin 2))
    (Δε Δκ : Matrix (Fin 2) (Fin 2) ℝ) : resultantBendingIncrement B D Δε Δκ =
    Matrix.of (fun α β ↦ ∑ γ : Fin 2, ∑ δ : Fin 2, B γ δ α β * Δε γ δ) +
      Elasticity.applyMatrix D Δκ := by rfl
@[simp, grind =] theorem resultantBendingIncrement_apply
    (B D : Elasticity.FourthOrderTensor (Fin 2)) (Δε Δκ : Matrix (Fin 2) (Fin 2) ℝ)
    (α β : Fin 2) : resultantBendingIncrement B D Δε Δκ α β =
    (∑ γ : Fin 2, ∑ δ : Fin 2, B γ δ α β * Δε γ δ) + Elasticity.applyMatrix D Δκ α β := by rfl
theorem resultantBendingIncrement_eq_applyMatrix {B D : Elasticity.FourthOrderTensor (Fin 2)}
    (hB : Elasticity.HasMajorSymm B) (Δε Δκ : Matrix (Fin 2) (Fin 2) ℝ) :
    resultantBendingIncrement B D Δε Δκ =
      Elasticity.applyMatrix B Δε + Elasticity.applyMatrix D Δκ := by
  ext α β; simp [resultantBendingIncrement_apply, Elasticity.applyMatrix_apply,
    Elasticity.hasMajorSymm_iff.mp hB α β]
theorem isSymm_resultantMembraneIncrement {A B : Elasticity.FourthOrderTensor (Fin 2)}
    (hA : Elasticity.HasMinorSymm A) (hB : Elasticity.HasMinorSymm B)
    (Δε Δκ : Matrix (Fin 2) (Fin 2) ℝ) : (resultantMembraneIncrement A B Δε Δκ).IsSymm :=
  (Elasticity.isSymm_applyMatrix_of_hasMinorSymm hA Δε).add
    (Elasticity.isSymm_applyMatrix_of_hasMinorSymm hB Δκ)
theorem isSymm_resultantBendingIncrement {B D : Elasticity.FourthOrderTensor (Fin 2)}
    (hB : Elasticity.HasMinorSymm B) (hD : Elasticity.HasMinorSymm D)
    (Δε Δκ : Matrix (Fin 2) (Fin 2) ℝ) : (resultantBendingIncrement B D Δε Δκ).IsSymm := by
  ext α β
  have hD' := (Elasticity.isSymm_applyMatrix_of_hasMinorSymm hD Δκ).apply α β
  simp only [Matrix.transpose_apply, resultantBendingIncrement_apply] at hD' ⊢
  rw [show (∑ γ : Fin 2, ∑ δ : Fin 2, B γ δ β α * Δε γ δ) =
      ∑ γ : Fin 2, ∑ δ : Fin 2, B γ δ α β * Δε γ δ from
    Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ by
      rw [(Elasticity.hasMinorSymm_iff.mp hB γ δ α β).2]]
  linarith [hD']

/-- Internal virtual work `δΠ_int = ∫_{Ω_p} [n : δε + m : δκ] J̄ dθ`. -/
def internalVirtualWork (Ωp : Set (EuclideanSpace ℝ (Fin 2)))
    (n m δε δκ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (Jbar : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ θ in Ωp, (Matrix.frobInner (n θ) (δε θ) + Matrix.frobInner (m θ) (δκ θ)) * Jbar θ
theorem internalVirtualWork_def (Ωp : Set (EuclideanSpace ℝ (Fin 2)))
    (n m δε δκ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (Jbar : EuclideanSpace ℝ (Fin 2) → ℝ) : internalVirtualWork Ωp n m δε δκ Jbar =
    ∫ θ in Ωp,
      (Matrix.frobInner (n θ) (δε θ) + Matrix.frobInner (m θ) (δκ θ)) * Jbar θ := by rfl

/-- Linearised increment of internal virtual work `Δ(δΠ_int)`. -/
def linearisedInternalVirtualWork (Ωp : Set (EuclideanSpace ℝ (Fin 2)))
    (n m Δn Δm δε δκ Δδε Δδκ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (Jbar : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ θ in Ωp, (Matrix.frobInner (Δn θ) (δε θ) + Matrix.frobInner (n θ) (Δδε θ) +
    Matrix.frobInner (Δm θ) (δκ θ) + Matrix.frobInner (m θ) (Δδκ θ)) * Jbar θ
theorem linearisedInternalVirtualWork_def (Ωp : Set (EuclideanSpace ℝ (Fin 2)))
    (n m Δn Δm δε δκ Δδε Δδκ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (Jbar : EuclideanSpace ℝ (Fin 2) → ℝ) : linearisedInternalVirtualWork Ωp n m Δn Δm δε δκ
      Δδε Δδκ Jbar =
    ∫ θ in Ωp, (Matrix.frobInner (Δn θ) (δε θ) + Matrix.frobInner (n θ) (Δδε θ) +
      Matrix.frobInner (Δm θ) (δκ θ) + Matrix.frobInner (m θ) (Δδκ θ)) * Jbar θ := by rfl
/-- Substituting the constitutive resultant increments into `linearisedInternalVirtualWork`. -/
theorem linearisedInternalVirtualWork_eq_constitutive {Ωp : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : MeasurableSet Ωp)
    (A B D : EuclideanSpace ℝ (Fin 2) → Elasticity.FourthOrderTensor (Fin 2))
    (n m Δε Δκ δε δκ Δδε Δδκ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (Jbar : EuclideanSpace ℝ (Fin 2) → ℝ) :
    linearisedInternalVirtualWork Ωp n m
        (fun θ ↦ resultantMembraneIncrement (A θ) (B θ) (Δε θ) (Δκ θ))
        (fun θ ↦ resultantBendingIncrement (B θ) (D θ) (Δε θ) (Δκ θ)) δε δκ Δδε Δδκ Jbar =
      ∫ θ in Ωp, (Matrix.frobInner (δε θ) (Elasticity.applyMatrix (A θ) (Δε θ)) +
        Matrix.frobInner (δε θ) (Elasticity.applyMatrix (B θ) (Δκ θ)) +
        Matrix.frobInner (δκ θ)
          (Matrix.of fun α β ↦ ∑ γ : Fin 2, ∑ δ : Fin 2, B θ γ δ α β * Δε θ γ δ) +
        Matrix.frobInner (δκ θ) (Elasticity.applyMatrix (D θ) (Δκ θ)) +
        Matrix.frobInner (n θ) (Δδε θ) + Matrix.frobInner (m θ) (Δδκ θ)) * Jbar θ := by
  rw [linearisedInternalVirtualWork_def]; refine setIntegral_congr_fun hΩ fun θ _ ↦ ?_
  rw [resultantMembraneIncrement_def, resultantBendingIncrement_def,
    Matrix.frobInner_add_left, Matrix.frobInner_add_left,
    Matrix.frobInner_comm _ (δε θ), Matrix.frobInner_comm _ (δε θ),
    Matrix.frobInner_comm _ (δκ θ), Matrix.frobInner_comm _ (δκ θ)]; ring

/-! ### Finite element residual, stiffness matrices, and Newton linearisation -/

private def mat2EntryCLM (α β : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  let f : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M α β, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  ⟨f, f.continuous_of_finiteDimensional⟩
private def clmMat2Entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) : E →L[ℝ] ℝ :=
  let f : E →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ L v α β, map_add' := fun u v ↦ by simp,
      map_smul' := fun c v ↦ by simp }
  ⟨f, (continuous_apply β).comp ((continuous_apply α).comp L.continuous)⟩
private lemma clmMat2Entry_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) (v : E) :
    clmMat2Entry L α β v = L v α β := rfl
private lemma hasFDerivAt_mat2Entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix (Fin 2) (Fin 2) ℝ} {L : E →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ} {x : E}
    (hf : HasFDerivAt f L x) (α β : Fin 2) :
    HasFDerivAt (fun y ↦ f y α β) (clmMat2Entry L α β) x :=
  ((mat2EntryCLM α β).hasFDerivAt.comp x hf).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
private lemma fderiv_mat2Entry_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix (Fin 2) (Fin 2) ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (α β : Fin 2) (v : E) : fderiv ℝ (fun y ↦ f y α β) x v = fderiv ℝ f x v α β := by
  have hd := (mat2EntryCLM α β).hasFDerivAt.comp x hf.hasFDerivAt
  change fderiv ℝ (⇑(mat2EntryCLM α β) ∘ f) x v = _; rw [hd.fderiv]; rfl
private lemma pi_eq_sum_single {κ : Type*} [Fintype κ] [DecidableEq κ] (v : κ → ℝ) :
    v = ∑ j : κ, v j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ]
variable (Ωp : Set (EuclideanSpace ℝ (Fin 2))) (qp : κ → EuclideanSpace ℝ (Fin 2)) (qw : κ → ℝ)
variable (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (Xbar : ι → EuclideanSpace ℝ (Fin 3))
variable (u : ι × Fin 3 → ℝ) (θ : EuclideanSpace ℝ (Fin 2))

/-- First partial derivative `∂ε_{αβ} / ∂u^i` of discretised membrane strain. -/
def discreteMembraneStrainPartial (i : ι × Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ fderiv ℝ (fun w ↦ discreteMembraneStrain N Xbar w θ α β) u (Pi.single i 1)
theorem discreteMembraneStrainPartial_def (i : ι × Fin 3) :
    discreteMembraneStrainPartial N Xbar u θ i = Matrix.of fun α β ↦
      fderiv ℝ (fun w ↦ discreteMembraneStrain N Xbar w θ α β) u (Pi.single i 1) := by rfl
@[simp, grind =] theorem discreteMembraneStrainPartial_apply (i : ι × Fin 3) (α β : Fin 2) :
    discreteMembraneStrainPartial N Xbar u θ i α β =
      fderiv ℝ (fun w ↦ discreteMembraneStrain N Xbar w θ α β) u (Pi.single i 1) := by rfl

/-- First partial derivative `∂κ_{αβ} / ∂u^i` of discretised bending strain. -/
def discreteBendingStrainPartial (i : ι × Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ fderiv ℝ (fun w ↦ discreteBendingStrain N Xbar w θ α β) u (Pi.single i 1)
theorem discreteBendingStrainPartial_def (i : ι × Fin 3) :
    discreteBendingStrainPartial N Xbar u θ i = Matrix.of fun α β ↦
      fderiv ℝ (fun w ↦ discreteBendingStrain N Xbar w θ α β) u (Pi.single i 1) := by rfl
@[simp, grind =] theorem discreteBendingStrainPartial_apply (i : ι × Fin 3) (α β : Fin 2) :
    discreteBendingStrainPartial N Xbar u θ i α β =
      fderiv ℝ (fun w ↦ discreteBendingStrain N Xbar w θ α β) u (Pi.single i 1) := by rfl

/-- Second partial derivative `∂²ε_{αβ} / (∂u^i ∂u^j)` of discretised membrane strain. -/
def discreteMembraneStrainSecondPartial (i j : ι × Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ fderiv ℝ (fun v ↦ fderiv ℝ
    (fun w ↦ discreteMembraneStrain N Xbar w θ α β) v (Pi.single i 1)) u (Pi.single j 1)
theorem discreteMembraneStrainSecondPartial_def (i j : ι × Fin 3) :
    discreteMembraneStrainSecondPartial N Xbar u θ i j = Matrix.of fun α β ↦ fderiv ℝ
      (fun v ↦ fderiv ℝ (fun w ↦ discreteMembraneStrain N Xbar w θ α β) v (Pi.single i 1))
      u (Pi.single j 1) := by rfl
@[simp, grind =] theorem discreteMembraneStrainSecondPartial_apply (i j : ι × Fin 3)
    (α β : Fin 2) : discreteMembraneStrainSecondPartial N Xbar u θ i j α β = fderiv ℝ
      (fun v ↦ fderiv ℝ (fun w ↦ discreteMembraneStrain N Xbar w θ α β) v (Pi.single i 1))
      u (Pi.single j 1) := by rfl

/-- Second partial derivative `∂²κ_{αβ} / (∂u^i ∂u^j)` of discretised bending strain. -/
def discreteBendingStrainSecondPartial (i j : ι × Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α β ↦ fderiv ℝ (fun v ↦ fderiv ℝ
    (fun w ↦ discreteBendingStrain N Xbar w θ α β) v (Pi.single i 1)) u (Pi.single j 1)
theorem discreteBendingStrainSecondPartial_def (i j : ι × Fin 3) :
    discreteBendingStrainSecondPartial N Xbar u θ i j = Matrix.of fun α β ↦ fderiv ℝ
      (fun v ↦ fderiv ℝ (fun w ↦ discreteBendingStrain N Xbar w θ α β) v (Pi.single i 1))
      u (Pi.single j 1) := by rfl
@[simp, grind =] theorem discreteBendingStrainSecondPartial_apply (i j : ι × Fin 3)
    (α β : Fin 2) : discreteBendingStrainSecondPartial N Xbar u θ i j α β = fderiv ℝ
      (fun v ↦ fderiv ℝ (fun w ↦ discreteBendingStrain N Xbar w θ α β) v (Pi.single i 1))
      u (Pi.single j 1) := by rfl

/-- Pointwise internal force integrand `n : ∂ε/∂u^i + m : ∂κ/∂u^i`. -/
def feInternalForceDensity (n m : Matrix (Fin 2) (Fin 2) ℝ) : ι × Fin 3 → ℝ := fun i ↦
  Matrix.frobInner n (discreteMembraneStrainPartial N Xbar u θ i) +
    Matrix.frobInner m (discreteBendingStrainPartial N Xbar u θ i)
theorem feInternalForceDensity_def (n m : Matrix (Fin 2) (Fin 2) ℝ) :
    feInternalForceDensity N Xbar u θ n m = fun i ↦
      Matrix.frobInner n (discreteMembraneStrainPartial N Xbar u θ i) +
        Matrix.frobInner m (discreteBendingStrainPartial N Xbar u θ i) := by rfl
@[simp, grind =] theorem feInternalForceDensity_apply (n m : Matrix (Fin 2) (Fin 2) ℝ)
    (i : ι × Fin 3) : feInternalForceDensity N Xbar u θ n m i =
    Matrix.frobInner n (discreteMembraneStrainPartial N Xbar u θ i) +
      Matrix.frobInner m (discreteBendingStrainPartial N Xbar u θ i) := by rfl

section
variable (n m : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)

/-- Assembled FE internal force vector `F^{int}` over parametric domain `Ω_p`. -/
def feInternalForce : ι × Fin 3 → ℝ := fun i ↦ ∫ θ in Ωp,
  feInternalForceDensity N Xbar u θ (n θ) (m θ) i * midSurfaceJacobian (interpMidSurface N Xbar) θ
theorem feInternalForce_def : feInternalForce Ωp N Xbar u n m = fun i ↦ ∫ θ in Ωp,
    feInternalForceDensity N Xbar u θ (n θ) (m θ) i *
      midSurfaceJacobian (interpMidSurface N Xbar) θ := by rfl
@[simp, grind =] theorem feInternalForce_apply (i : ι × Fin 3) :
    feInternalForce Ωp N Xbar u n m i = ∫ θ in Ωp,
      feInternalForceDensity N Xbar u θ (n θ) (m θ) i *
        midSurfaceJacobian (interpMidSurface N Xbar) θ := by rfl

/-- Assembled FE residual vector `R = F^{int} - F^{ext}` over `Ω_p`. -/
def feResidual (Fext : ι × Fin 3 → ℝ) : ι × Fin 3 → ℝ := feInternalForce Ωp N Xbar u n m - Fext
theorem feResidual_def (Fext : ι × Fin 3 → ℝ) :
    feResidual Ωp N Xbar u n m Fext = feInternalForce Ωp N Xbar u n m - Fext := by rfl
@[simp, grind =] theorem feResidual_apply (Fext : ι × Fin 3 → ℝ) (i : ι × Fin 3) :
    feResidual Ωp N Xbar u n m Fext i = feInternalForce Ωp N Xbar u n m i - Fext i := by rfl

end

section
variable (n m : κ → Matrix (Fin 2) (Fin 2) ℝ)

/-- Gauss-quadrature FE internal force vector `F^{int}_quad` over rule `(qp, qw)`. -/
def feInternalForceQuad : ι × Fin 3 → ℝ := fun i ↦ ∑ q : κ,
  (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q)) *
    feInternalForceDensity N Xbar u (qp q) (n q) (m q) i
theorem feInternalForceQuad_def : feInternalForceQuad qp qw N Xbar u n m = fun i ↦ ∑ q : κ,
    (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q)) *
      feInternalForceDensity N Xbar u (qp q) (n q) (m q) i := by rfl
@[simp, grind =] theorem feInternalForceQuad_apply (i : ι × Fin 3) :
    feInternalForceQuad qp qw N Xbar u n m i = ∑ q : κ,
      (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q)) *
        feInternalForceDensity N Xbar u (qp q) (n q) (m q) i := by rfl

/-- Gauss-quadrature FE residual vector `R_quad = F^{int}_quad - F^{ext}`. -/
def feResidualQuad (Fext : ι × Fin 3 → ℝ) : ι × Fin 3 → ℝ :=
  feInternalForceQuad qp qw N Xbar u n m - Fext
theorem feResidualQuad_def (Fext : ι × Fin 3 → ℝ) :
    feResidualQuad qp qw N Xbar u n m Fext = feInternalForceQuad qp qw N Xbar u n m - Fext := by rfl
@[simp, grind =] theorem feResidualQuad_apply (Fext : ι × Fin 3 → ℝ) (i : ι × Fin 3) :
    feResidualQuad qp qw N Xbar u n m Fext i =
      feInternalForceQuad qp qw N Xbar u n m i - Fext i := by rfl

end

section
variable (A B D : Elasticity.FourthOrderTensor (Fin 2))

/-- Pointwise material stiffness matrix density `K_{mat}`. -/
def feMaterialStiffnessDensity : Matrix (ι × Fin 3) (ι × Fin 3) ℝ := Matrix.of fun i j ↦
  Matrix.frobInner (discreteMembraneStrainPartial N Xbar u θ i)
    (resultantMembraneIncrement A B (discreteMembraneStrainPartial N Xbar u θ j)
      (discreteBendingStrainPartial N Xbar u θ j)) +
  Matrix.frobInner (discreteBendingStrainPartial N Xbar u θ i)
    (resultantBendingIncrement B D (discreteMembraneStrainPartial N Xbar u θ j)
      (discreteBendingStrainPartial N Xbar u θ j))
theorem feMaterialStiffnessDensity_def : feMaterialStiffnessDensity N Xbar u θ A B D =
    Matrix.of fun i j ↦ Matrix.frobInner (discreteMembraneStrainPartial N Xbar u θ i)
      (resultantMembraneIncrement A B (discreteMembraneStrainPartial N Xbar u θ j)
        (discreteBendingStrainPartial N Xbar u θ j)) +
      Matrix.frobInner (discreteBendingStrainPartial N Xbar u θ i)
        (resultantBendingIncrement B D (discreteMembraneStrainPartial N Xbar u θ j)
          (discreteBendingStrainPartial N Xbar u θ j)) := by rfl
@[simp, grind =] theorem feMaterialStiffnessDensity_apply (i j : ι × Fin 3) :
    feMaterialStiffnessDensity N Xbar u θ A B D i j =
      Matrix.frobInner (discreteMembraneStrainPartial N Xbar u θ i)
        (resultantMembraneIncrement A B (discreteMembraneStrainPartial N Xbar u θ j)
          (discreteBendingStrainPartial N Xbar u θ j)) +
      Matrix.frobInner (discreteBendingStrainPartial N Xbar u θ i)
        (resultantBendingIncrement B D (discreteMembraneStrainPartial N Xbar u θ j)
          (discreteBendingStrainPartial N Xbar u θ j)) := by rfl
theorem feMaterialStiffnessDensity_eq_four_terms (i j : ι × Fin 3) :
    feMaterialStiffnessDensity N Xbar u θ A B D i j =
      Matrix.frobInner (discreteMembraneStrainPartial N Xbar u θ i)
        (Elasticity.applyMatrix A (discreteMembraneStrainPartial N Xbar u θ j)) +
      Matrix.frobInner (discreteMembraneStrainPartial N Xbar u θ i)
        (Elasticity.applyMatrix B (discreteBendingStrainPartial N Xbar u θ j)) +
      Matrix.frobInner (discreteBendingStrainPartial N Xbar u θ i)
        (Matrix.of fun α β ↦ ∑ γ : Fin 2, ∑ δ : Fin 2,
          B γ δ α β * discreteMembraneStrainPartial N Xbar u θ j γ δ) +
      Matrix.frobInner (discreteBendingStrainPartial N Xbar u θ i)
        (Elasticity.applyMatrix D (discreteBendingStrainPartial N Xbar u θ j)) := by
  simp only [feMaterialStiffnessDensity_apply, resultantMembraneIncrement_def,
    resultantBendingIncrement_def, Matrix.frobInner_add_right]; ring

end

/-- Pointwise geometric stiffness matrix density `K_{geo}`. -/
def feGeometricStiffnessDensity (n m : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (ι × Fin 3) (ι × Fin 3) ℝ := Matrix.of fun i j ↦
  Matrix.frobInner n (discreteMembraneStrainSecondPartial N Xbar u θ i j) +
    Matrix.frobInner m (discreteBendingStrainSecondPartial N Xbar u θ i j)
theorem feGeometricStiffnessDensity_def (n m : Matrix (Fin 2) (Fin 2) ℝ) :
    feGeometricStiffnessDensity N Xbar u θ n m = Matrix.of fun i j ↦
      Matrix.frobInner n (discreteMembraneStrainSecondPartial N Xbar u θ i j) +
        Matrix.frobInner m (discreteBendingStrainSecondPartial N Xbar u θ i j) := by rfl
@[simp, grind =] theorem feGeometricStiffnessDensity_apply (n m : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : ι × Fin 3) : feGeometricStiffnessDensity N Xbar u θ n m i j =
    Matrix.frobInner n (discreteMembraneStrainSecondPartial N Xbar u θ i j) +
      Matrix.frobInner m (discreteBendingStrainSecondPartial N Xbar u θ i j) := by rfl

/-- Pointwise consistent tangent stiffness density `K = K_mat + K_geo`. -/
def feTangentStiffnessDensity (A B D : Elasticity.FourthOrderTensor (Fin 2))
    (n m : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (ι × Fin 3) (ι × Fin 3) ℝ :=
  feMaterialStiffnessDensity N Xbar u θ A B D + feGeometricStiffnessDensity N Xbar u θ n m
theorem feTangentStiffnessDensity_def (A B D : Elasticity.FourthOrderTensor (Fin 2))
    (n m : Matrix (Fin 2) (Fin 2) ℝ) : feTangentStiffnessDensity N Xbar u θ A B D n m =
    feMaterialStiffnessDensity N Xbar u θ A B D +
      feGeometricStiffnessDensity N Xbar u θ n m := by rfl
@[simp, grind =] theorem feTangentStiffnessDensity_apply
    (A B D : Elasticity.FourthOrderTensor (Fin 2)) (n m : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : ι × Fin 3) : feTangentStiffnessDensity N Xbar u θ A B D n m i j =
    feMaterialStiffnessDensity N Xbar u θ A B D i j +
      feGeometricStiffnessDensity N Xbar u θ n m i j := by rfl

section
variable (A B D : EuclideanSpace ℝ (Fin 2) → Elasticity.FourthOrderTensor (Fin 2))
  (n m : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)

/-- Assembled FE material stiffness matrix `K_mat` over `Ω_p`. -/
def feMaterialStiffness : Matrix (ι × Fin 3) (ι × Fin 3) ℝ := Matrix.of fun i j ↦ ∫ θ in Ωp,
  feMaterialStiffnessDensity N Xbar u θ (A θ) (B θ) (D θ) i j *
    midSurfaceJacobian (interpMidSurface N Xbar) θ
theorem feMaterialStiffness_def : feMaterialStiffness Ωp N Xbar u A B D = Matrix.of fun i j ↦
    ∫ θ in Ωp, feMaterialStiffnessDensity N Xbar u θ (A θ) (B θ) (D θ) i j *
      midSurfaceJacobian (interpMidSurface N Xbar) θ := by rfl
@[simp, grind =] theorem feMaterialStiffness_apply (i j : ι × Fin 3) :
    feMaterialStiffness Ωp N Xbar u A B D i j = ∫ θ in Ωp,
      feMaterialStiffnessDensity N Xbar u θ (A θ) (B θ) (D θ) i j *
        midSurfaceJacobian (interpMidSurface N Xbar) θ := by rfl

/-- Assembled FE geometric stiffness matrix `K_geo` over `Ω_p`. -/
def feGeometricStiffness : Matrix (ι × Fin 3) (ι × Fin 3) ℝ := Matrix.of fun i j ↦ ∫ θ in Ωp,
  feGeometricStiffnessDensity N Xbar u θ (n θ) (m θ) i j *
    midSurfaceJacobian (interpMidSurface N Xbar) θ
theorem feGeometricStiffness_def : feGeometricStiffness Ωp N Xbar u n m = Matrix.of fun i j ↦
    ∫ θ in Ωp, feGeometricStiffnessDensity N Xbar u θ (n θ) (m θ) i j *
      midSurfaceJacobian (interpMidSurface N Xbar) θ := by rfl
@[simp, grind =] theorem feGeometricStiffness_apply (i j : ι × Fin 3) :
    feGeometricStiffness Ωp N Xbar u n m i j = ∫ θ in Ωp,
      feGeometricStiffnessDensity N Xbar u θ (n θ) (m θ) i j *
        midSurfaceJacobian (interpMidSurface N Xbar) θ := by rfl

/-- Assembled FE consistent tangent stiffness matrix `K = K_mat + K_geo` over `Ω_p`. -/
def feTangentStiffness : Matrix (ι × Fin 3) (ι × Fin 3) ℝ :=
  feMaterialStiffness Ωp N Xbar u A B D + feGeometricStiffness Ωp N Xbar u n m
theorem feTangentStiffness_def : feTangentStiffness Ωp N Xbar u A B D n m =
    feMaterialStiffness Ωp N Xbar u A B D + feGeometricStiffness Ωp N Xbar u n m := by rfl
@[simp, grind =] theorem feTangentStiffness_apply (i j : ι × Fin 3) :
    feTangentStiffness Ωp N Xbar u A B D n m i j =
      feMaterialStiffness Ωp N Xbar u A B D i j + feGeometricStiffness Ωp N Xbar u n m i j := by rfl

end

section
variable (A B D : κ → Elasticity.FourthOrderTensor (Fin 2)) (n m : κ → Matrix (Fin 2) (Fin 2) ℝ)

/-- Gauss-quadrature FE material stiffness matrix `K_{mat,quad}`. -/
def feMaterialStiffnessQuad : Matrix (ι × Fin 3) (ι × Fin 3) ℝ := Matrix.of fun i j ↦ ∑ q : κ,
  (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q)) *
    feMaterialStiffnessDensity N Xbar u (qp q) (A q) (B q) (D q) i j
theorem feMaterialStiffnessQuad_def : feMaterialStiffnessQuad qp qw N Xbar u A B D =
    Matrix.of fun i j ↦ ∑ q : κ, (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q)) *
      feMaterialStiffnessDensity N Xbar u (qp q) (A q) (B q) (D q) i j := by rfl
@[simp, grind =] theorem feMaterialStiffnessQuad_apply (i j : ι × Fin 3) :
    feMaterialStiffnessQuad qp qw N Xbar u A B D i j = ∑ q : κ,
      (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q)) *
        feMaterialStiffnessDensity N Xbar u (qp q) (A q) (B q) (D q) i j := by rfl

/-- Gauss-quadrature FE geometric stiffness matrix `K_{geo,quad}`. -/
def feGeometricStiffnessQuad : Matrix (ι × Fin 3) (ι × Fin 3) ℝ := Matrix.of fun i j ↦ ∑ q : κ,
  (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q)) *
    feGeometricStiffnessDensity N Xbar u (qp q) (n q) (m q) i j
theorem feGeometricStiffnessQuad_def : feGeometricStiffnessQuad qp qw N Xbar u n m =
    Matrix.of fun i j ↦ ∑ q : κ, (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q)) *
      feGeometricStiffnessDensity N Xbar u (qp q) (n q) (m q) i j := by rfl
@[simp, grind =] theorem feGeometricStiffnessQuad_apply (i j : ι × Fin 3) :
    feGeometricStiffnessQuad qp qw N Xbar u n m i j = ∑ q : κ,
      (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q)) *
        feGeometricStiffnessDensity N Xbar u (qp q) (n q) (m q) i j := by rfl

/-- Gauss-quadrature FE tangent stiffness matrix `K_quad = K_{mat,quad} + K_{geo,quad}`. -/
def feTangentStiffnessQuad : Matrix (ι × Fin 3) (ι × Fin 3) ℝ :=
  feMaterialStiffnessQuad qp qw N Xbar u A B D + feGeometricStiffnessQuad qp qw N Xbar u n m
theorem feTangentStiffnessQuad_def : feTangentStiffnessQuad qp qw N Xbar u A B D n m =
    feMaterialStiffnessQuad qp qw N Xbar u A B D +
      feGeometricStiffnessQuad qp qw N Xbar u n m := by rfl
@[simp, grind =] theorem feTangentStiffnessQuad_apply (i j : ι × Fin 3) :
    feTangentStiffnessQuad qp qw N Xbar u A B D n m i j =
      feMaterialStiffnessQuad qp qw N Xbar u A B D i j +
        feGeometricStiffnessQuad qp qw N Xbar u n m i j := by rfl

end

theorem isSymm_feMaterialStiffnessDensity {A D : Elasticity.FourthOrderTensor (Fin 2)}
    (hA : Elasticity.HasMajorSymm A) (hD : Elasticity.HasMajorSymm D)
    (B : Elasticity.FourthOrderTensor (Fin 2)) :
    (feMaterialStiffnessDensity N Xbar u θ A B D).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, feMaterialStiffnessDensity_eq_four_terms,
    Matrix.frobInner_fin_two, Elasticity.applyMatrix_apply, Matrix.of_apply, Fin.sum_univ_two,
    Elasticity.hasMajorSymm_iff.mp hA, Elasticity.hasMajorSymm_iff.mp hD]; ring

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem discreteMembraneStrainPartial_eq_deriv {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, DifferentiableAt ℝ (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u : ι × Fin 3 → ℝ) (i : ι × Fin 3) :
    discreteMembraneStrainPartial N Xbar u θ i =
      discreteMembraneStrainDeriv N Xbar u θ (Pi.single i 1) := by
  ext α β; rw [discreteMembraneStrainPartial_apply,
    (hasFDerivAt_mat2Entry (hasFDerivAt_discreteMembraneStrain hN Xbar u) α β).fderiv,
    clmMat2Entry_apply]
theorem differentiableAt_discreteMembraneStrainPartial_entry
    {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hN : ∀ A, DifferentiableAt ℝ (N A) θ) (Xbar : ι → EuclideanSpace ℝ (Fin 3))
    (u₀ : ι × Fin 3 → ℝ) (i : ι × Fin 3) (α β : Fin 2) :
    DifferentiableAt ℝ (fun u ↦ discreteMembraneStrainPartial N Xbar u θ i α β) u₀ := by
  have hfun : (fun u ↦ discreteMembraneStrainPartial N Xbar u θ i α β) =
      fun u ↦ discreteMembraneStrainDeriv N Xbar u θ (Pi.single i 1) α β :=
    funext fun u ↦ congr_fun (congr_fun (discreteMembraneStrainPartial_eq_deriv hN Xbar u i) α) β
  rw [hfun]; exact (hasFDerivAt_mat2Entry
    (hasFDerivAt_discreteMembraneStrainDeriv hN Xbar u₀ (Pi.single i 1)) α β).differentiableAt
theorem discreteMembraneStrainSecondPartial_eq {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, DifferentiableAt ℝ (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u₀ : ι × Fin 3 → ℝ) (i j : ι × Fin 3) :
    discreteMembraneStrainSecondPartial N Xbar u₀ θ i j =
      discreteMembraneStrainSecondDeriv N θ (Pi.single i 1) (Pi.single j 1) := by
  ext α β
  have hfun : (fun v ↦ fderiv ℝ (fun w ↦ discreteMembraneStrain N Xbar w θ α β) v (Pi.single i 1)) =
      fun u ↦ discreteMembraneStrainDeriv N Xbar u θ (Pi.single i 1) α β :=
    funext fun u ↦ congr_fun (congr_fun (discreteMembraneStrainPartial_eq_deriv hN Xbar u i) α) β
  rw [discreteMembraneStrainSecondPartial_apply, hfun, (hasFDerivAt_mat2Entry
    (hasFDerivAt_discreteMembraneStrainDeriv hN Xbar u₀ (Pi.single i 1)) α β).fderiv,
    clmMat2Entry_apply]
theorem discreteMembraneStrainSecondPartial_comm {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, DifferentiableAt ℝ (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) (u₀ : ι × Fin 3 → ℝ) (i j : ι × Fin 3) :
    discreteMembraneStrainSecondPartial N Xbar u₀ θ j i =
      discreteMembraneStrainSecondPartial N Xbar u₀ θ i j := by
  rw [discreteMembraneStrainSecondPartial_eq hN, discreteMembraneStrainSecondPartial_eq hN,
    discreteMembraneStrainSecondDeriv_comm]

theorem discreteBendingStrainPartial_eq_fderiv {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, ContDiffAt ℝ 2 (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) {u₀ : ι × Fin 3 → ℝ}
    (hJ : midSurfaceJacobian (discreteMidSurface N Xbar u₀) θ ≠ 0) (i : ι × Fin 3) :
    discreteBendingStrainPartial N Xbar u₀ θ i =
      fderiv ℝ (fun w ↦ discreteBendingStrain N Xbar w θ) u₀ (Pi.single i 1) := by
  ext α β; have hd := (contDiffAt_discreteBendingStrain hN Xbar hJ).differentiableAt (by norm_num)
  rw [discreteBendingStrainPartial_apply, fderiv_mat2Entry_apply hd α β]
theorem differentiableAt_discreteBendingStrainPartial_entry
    {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hN : ∀ A, ContDiffAt ℝ 2 (N A) θ) (Xbar : ι → EuclideanSpace ℝ (Fin 3)) {u₀ : ι × Fin 3 → ℝ}
    (hJ : midSurfaceJacobian (discreteMidSurface N Xbar u₀) θ ≠ 0) (i : ι × Fin 3)
    (α β : Fin 2) :
    DifferentiableAt ℝ (fun u ↦ discreteBendingStrainPartial N Xbar u θ i α β) u₀ := by
  have hd1 : DifferentiableAt ℝ (fderiv ℝ fun w ↦ discreteBendingStrain N Xbar w θ α β) u₀ :=
    ((contDiffAt_discreteBendingStrain_entry hN Xbar hJ α β).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  exact hd1.clm_apply (differentiableAt_const _)
theorem discreteBendingStrainSecondPartial_comm {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, ContDiffAt ℝ 2 (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) {u₀ : ι × Fin 3 → ℝ}
    (hJ : midSurfaceJacobian (discreteMidSurface N Xbar u₀) θ ≠ 0) (i j : ι × Fin 3) :
    discreteBendingStrainSecondPartial N Xbar u₀ θ j i =
      discreteBendingStrainSecondPartial N Xbar u₀ θ i j := by
  ext α β; have hcd := contDiffAt_discreteBendingStrain_entry hN Xbar hJ α β
  have hd1 : DifferentiableAt ℝ (fderiv ℝ fun w ↦ discreteBendingStrain N Xbar w θ α β) u₀ :=
    (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hsymm := (hcd.isSymmSndFDerivAt (by norm_num)).eq (Pi.single i 1) (Pi.single j 1)
  simp only [discreteBendingStrainSecondPartial_apply, TauCeti.fderiv_clm_apply_const_apply hd1,
    hsymm]

theorem isSymm_feGeometricStiffnessDensity {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, ContDiffAt ℝ 2 (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) {u : ι × Fin 3 → ℝ}
    (hJ : midSurfaceJacobian (discreteMidSurface N Xbar u) θ ≠ 0)
    (n m : Matrix (Fin 2) (Fin 2) ℝ) :
    (feGeometricStiffnessDensity N Xbar u θ n m).IsSymm := by
  have hN1 : ∀ A, DifferentiableAt ℝ (N A) θ := fun A ↦ (hN A).differentiableAt (by norm_num)
  ext i j; simp only [Matrix.transpose_apply, feGeometricStiffnessDensity_apply,
    discreteMembraneStrainSecondPartial_comm hN1,
    discreteBendingStrainSecondPartial_comm hN Xbar hJ]
theorem isSymm_feTangentStiffnessDensity {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, ContDiffAt ℝ 2 (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) {u : ι × Fin 3 → ℝ}
    (hJ : midSurfaceJacobian (discreteMidSurface N Xbar u) θ ≠ 0)
    {A D : Elasticity.FourthOrderTensor (Fin 2)} (hA : Elasticity.HasMajorSymm A)
    (hD : Elasticity.HasMajorSymm D) (B : Elasticity.FourthOrderTensor (Fin 2))
    (n m : Matrix (Fin 2) (Fin 2) ℝ) :
    (feTangentStiffnessDensity N Xbar u θ A B D n m).IsSymm :=
  (isSymm_feMaterialStiffnessDensity N Xbar u θ hA hD B).add
    (isSymm_feGeometricStiffnessDensity hN Xbar hJ n m)
/-- Symmetry of `feMaterialStiffness`, `feGeometricStiffness`, and `feTangentStiffness` over
`Ω_p`. -/
theorem isSymm_feTangentStiffness {Ωp : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : MeasurableSet Ωp)
    {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ} (hN : ∀ θ ∈ Ωp, ∀ A, ContDiffAt ℝ 2 (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) {u : ι × Fin 3 → ℝ}
    (hJ : ∀ θ ∈ Ωp, midSurfaceJacobian (discreteMidSurface N Xbar u) θ ≠ 0)
    {A D : EuclideanSpace ℝ (Fin 2) → Elasticity.FourthOrderTensor (Fin 2)}
    (hA : ∀ θ ∈ Ωp, Elasticity.HasMajorSymm (A θ))
    (hD : ∀ θ ∈ Ωp, Elasticity.HasMajorSymm (D θ))
    (B : EuclideanSpace ℝ (Fin 2) → Elasticity.FourthOrderTensor (Fin 2))
    (n m : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) :
    (feMaterialStiffness Ωp N Xbar u A B D).IsSymm ∧
      (feGeometricStiffness Ωp N Xbar u n m).IsSymm ∧
      (feTangentStiffness Ωp N Xbar u A B D n m).IsSymm := by
  have hMat : (feMaterialStiffness Ωp N Xbar u A B D).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, feMaterialStiffness_apply]
    exact setIntegral_congr_fun hΩ fun θ hθ ↦ by
      rw [(isSymm_feMaterialStiffnessDensity N Xbar u θ (hA θ hθ) (hD θ hθ) (B θ)).apply i j]
  have hGeo : (feGeometricStiffness Ωp N Xbar u n m).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, feGeometricStiffness_apply]
    exact setIntegral_congr_fun hΩ fun θ hθ ↦ by
      rw [(isSymm_feGeometricStiffnessDensity (hN θ hθ) Xbar (hJ θ hθ) (n θ) (m θ)).apply i j]
  exact ⟨hMat, hGeo, hMat.add hGeo⟩
/-- Symmetry of Gauss-quadrature stiffness matrices `K_{mat,quad}`, `K_{geo,quad}`, `K_quad`. -/
theorem isSymm_feTangentStiffnessQuad {κ : Type*} [Fintype κ]
    (qp : κ → EuclideanSpace ℝ (Fin 2)) (qw : κ → ℝ) {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hN : ∀ q, ∀ A, ContDiffAt ℝ 2 (N A) (qp q)) (Xbar : ι → EuclideanSpace ℝ (Fin 3))
    {u : ι × Fin 3 → ℝ} (hJ : ∀ q, midSurfaceJacobian (discreteMidSurface N Xbar u) (qp q) ≠ 0)
    {A D : κ → Elasticity.FourthOrderTensor (Fin 2)}
    (hA : ∀ q, Elasticity.HasMajorSymm (A q)) (hD : ∀ q, Elasticity.HasMajorSymm (D q))
    (B : κ → Elasticity.FourthOrderTensor (Fin 2)) (n m : κ → Matrix (Fin 2) (Fin 2) ℝ) :
    (feMaterialStiffnessQuad qp qw N Xbar u A B D).IsSymm ∧
      (feGeometricStiffnessQuad qp qw N Xbar u n m).IsSymm ∧
      (feTangentStiffnessQuad qp qw N Xbar u A B D n m).IsSymm := by
  have hMat : (feMaterialStiffnessQuad qp qw N Xbar u A B D).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, feMaterialStiffnessQuad_apply]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [(isSymm_feMaterialStiffnessDensity N Xbar u (qp q) (hA q) (hD q) (B q)).apply i j]
  have hGeo : (feGeometricStiffnessQuad qp qw N Xbar u n m).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, feGeometricStiffnessQuad_apply]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [(isSymm_feGeometricStiffnessDensity (hN q) Xbar (hJ q) (n q) (m q)).apply i j]
  exact ⟨hMat, hGeo, hMat.add hGeo⟩

/-- Pointwise exact Newton linearisation of `feInternalForceDensity`. -/
theorem hasFDerivAt_feInternalForceDensity {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hN : ∀ A, ContDiffAt ℝ 2 (N A) θ)
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) {u₀ : ι × Fin 3 → ℝ}
    (hJ : midSurfaceJacobian (discreteMidSurface N Xbar u₀) θ ≠ 0)
    (A B D : Elasticity.FourthOrderTensor (Fin 2))
    {n m : (ι × Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {Ln Lm : (ι × Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (hn : HasFDerivAt n Ln u₀) (hm : HasFDerivAt m Lm u₀)
    (hLn : ∀ j, Ln (Pi.single j 1) = resultantMembraneIncrement A B
      (discreteMembraneStrainPartial N Xbar u₀ θ j) (discreteBendingStrainPartial N Xbar u₀ θ j))
    (hLm : ∀ j, Lm (Pi.single j 1) = resultantBendingIncrement B D
      (discreteMembraneStrainPartial N Xbar u₀ θ j) (discreteBendingStrainPartial N Xbar u₀ θ j)) :
    HasFDerivAt (fun u ↦ feInternalForceDensity N Xbar u θ (n u) (m u))
      (Matrix.toLin'
        (feTangentStiffnessDensity N Xbar u₀ θ A B D (n u₀) (m u₀))).toContinuousLinearMap
      u₀ := by
  have hN1 : ∀ C, DifferentiableAt ℝ (N C) θ := fun C ↦ (hN C).differentiableAt (by norm_num)
  have hcomp : ∀ i : ι × Fin 3, ∃ L : (ι × Fin 3 → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun u ↦ feInternalForceDensity N Xbar u θ (n u) (m u) i) L u₀ ∧
      ∀ j, L (Pi.single j 1) = feTangentStiffnessDensity N Xbar u₀ θ A B D (n u₀) (m u₀) i j := by
    intro i
    let dε_fd : Fin 2 → Fin 2 → (ι × Fin 3 → ℝ) →L[ℝ] ℝ := fun α β ↦
      fderiv ℝ (fun u ↦ discreteMembraneStrainPartial N Xbar u θ i α β) u₀
    let dκ_fd : Fin 2 → Fin 2 → (ι × Fin 3 → ℝ) →L[ℝ] ℝ := fun α β ↦
      fderiv ℝ (fun u ↦ discreteBendingStrainPartial N Xbar u θ i α β) u₀
    let L : (ι × Fin 3 → ℝ) →L[ℝ] ℝ := ∑ α : Fin 2, ∑ β : Fin 2,
      ((n u₀ α β • dε_fd α β +
          discreteMembraneStrainPartial N Xbar u₀ θ i α β • clmMat2Entry Ln α β) +
        (m u₀ α β • dκ_fd α β +
          discreteBendingStrainPartial N Xbar u₀ θ i α β • clmMat2Entry Lm α β))
    refine ⟨L, ?_, ?_⟩
    · have hfun : (fun u ↦ feInternalForceDensity N Xbar u θ (n u) (m u) i) =
          fun u ↦ ∑ α : Fin 2, ∑ β : Fin 2,
            (n u α β * discreteMembraneStrainPartial N Xbar u θ i α β +
              m u α β * discreteBendingStrainPartial N Xbar u θ i α β) := by
        ext u; simp [feInternalForceDensity_apply, Matrix.frobInner_eq_sum, Finset.sum_add_distrib]
      rw [hfun]; refine HasFDerivAt.fun_sum fun α _ ↦ HasFDerivAt.fun_sum fun β _ ↦ ?_
      exact ((hasFDerivAt_mat2Entry hn α β).mul
        (differentiableAt_discreteMembraneStrainPartial_entry hN1 Xbar u₀ i α β).hasFDerivAt).add
        ((hasFDerivAt_mat2Entry hm α β).mul
          (differentiableAt_discreteBendingStrainPartial_entry hN Xbar hJ i α β).hasFDerivAt)
    · intro j
      have hd2ε : ∀ α β, dε_fd α β (Pi.single j 1) =
          discreteMembraneStrainSecondPartial N Xbar u₀ θ i j α β := fun α β ↦ rfl
      have hd2κ : ∀ α β, dκ_fd α β (Pi.single j 1) =
          discreteBendingStrainSecondPartial N Xbar u₀ θ i j α β := fun α β ↦ rfl
      simp only [L, sum_apply, add_apply, smul_apply, clmMat2Entry_apply, smul_eq_mul, hd2ε,
        hd2κ, hLn j, hLm j, feTangentStiffnessDensity_apply, feMaterialStiffnessDensity_apply,
        feGeometricStiffnessDensity_apply, Matrix.frobInner_eq_sum, Finset.sum_add_distrib]; ring
  choose L hL hLeval using hcomp
  refine (hasFDerivAt_pi.mpr hL).congr_fderiv (ContinuousLinearMap.ext fun du ↦ ?_)
  ext i; rw [ContinuousLinearMap.pi_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  conv_lhs => rw [pi_eq_sum_single du]
  simp only [map_sum, map_smul, smul_eq_mul, hLeval, mul_comm]

section
variable {κ : Type*} [Fintype κ]
  (qp : κ → EuclideanSpace ℝ (Fin 2)) (qw : κ → ℝ) {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
  (hN : ∀ q, ∀ A, ContDiffAt ℝ 2 (N A) (qp q)) (Xbar : ι → EuclideanSpace ℝ (Fin 3))
  {u₀ : ι × Fin 3 → ℝ} (hJ : ∀ q, midSurfaceJacobian (discreteMidSurface N Xbar u₀) (qp q) ≠ 0)
  (A B D : κ → Elasticity.FourthOrderTensor (Fin 2))
  {n m : (ι × Fin 3 → ℝ) → κ → Matrix (Fin 2) (Fin 2) ℝ}
  {Ln Lm : κ → (ι × Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
  (hn : ∀ q, HasFDerivAt (fun u ↦ n u q) (Ln q) u₀)
  (hm : ∀ q, HasFDerivAt (fun u ↦ m u q) (Lm q) u₀)
  (hLn : ∀ q j, Ln q (Pi.single j 1) = resultantMembraneIncrement (A q) (B q)
    (discreteMembraneStrainPartial N Xbar u₀ (qp q) j)
    (discreteBendingStrainPartial N Xbar u₀ (qp q) j))
  (hLm : ∀ q j, Lm q (Pi.single j 1) = resultantBendingIncrement (B q) (D q)
    (discreteMembraneStrainPartial N Xbar u₀ (qp q) j)
    (discreteBendingStrainPartial N Xbar u₀ (qp q) j))
  (Fext : ι × Fin 3 → ℝ)
include hN hJ hn hm hLn hLm

/-- Quadrature Newton linearisation of `feResidualQuad` (`∂R_quad/∂u = K_quad`). -/
theorem hasFDerivAt_feResidualQuad :
    HasFDerivAt (fun u ↦ feResidualQuad qp qw N Xbar u (n u) (m u) Fext)
      (Matrix.toLin' (feTangentStiffnessQuad qp qw N Xbar u₀ A B D (n u₀)
        (m u₀))).toContinuousLinearMap u₀ := by
  have hfun : (fun u ↦ feResidualQuad qp qw N Xbar u (n u) (m u) Fext) =
      (fun u ↦ ∑ q : κ, (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q)) •
        feInternalForceDensity N Xbar u (qp q) (n u q) (m u q)) - fun _ ↦ Fext := by
    ext u i; simp [feResidualQuad_apply, feInternalForceQuad_apply]
  have hsum : HasFDerivAt
      (fun u ↦ ∑ q : κ, (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q)) •
        feInternalForceDensity N Xbar u (qp q) (n u q) (m u q))
      (∑ q : κ, (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q)) •
        (Matrix.toLin' (feTangentStiffnessDensity N Xbar u₀ (qp q)
          (A q) (B q) (D q) (n u₀ q) (m u₀ q))).toContinuousLinearMap) u₀ :=
    HasFDerivAt.fun_sum fun q _ ↦ by
      simpa only [Pi.smul_def] using
        (hasFDerivAt_feInternalForceDensity (hN q) Xbar (hJ q) (A q) (B q) (D q)
          (hn q) (hm q) (hLn q) (hLm q)).const_smul
          (qw q * midSurfaceJacobian (interpMidSurface N Xbar) (qp q))
  rw [hfun]
  refine (hsum.sub_const Fext).congr_fderiv (ContinuousLinearMap.ext fun du ↦ ?_); ext i
  rw [sum_apply]
  simp only [Finset.sum_apply, smul_apply, Pi.smul_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec_apply, dotProduct,
    Matrix.row_apply, feTangentStiffnessQuad_apply, feMaterialStiffnessQuad_apply,
    feGeometricStiffnessQuad_apply, feTangentStiffnessDensity_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]

/-- Action of the Fréchet derivative of `feResidualQuad` recovers `K_quad *ᵥ Δu`. -/
theorem fderiv_feResidualQuad_eq_mulVec (Δu : ι × Fin 3 → ℝ) :
    fderiv ℝ (fun u ↦ feResidualQuad qp qw N Xbar u (n u) (m u) Fext) u₀ Δu =
      feTangentStiffnessQuad qp qw N Xbar u₀ A B D (n u₀) (m u₀) *ᵥ Δu := by
  rw [(hasFDerivAt_feResidualQuad qp qw hN Xbar hJ A B D hn hm hLn hLm Fext).fderiv,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]

end

end

/-! ### Non-degenerate `3 × 3` regular bi-cubic B-spline patch witness -/

private def bernstein3 (i : Fin 4) (t : ℝ) : ℝ :=
  match i with
  | 0 => (1 - t) ^ 3 | 1 => 3 * t * (1 - t) ^ 2 | 2 => 3 * t ^ 2 * (1 - t) | 3 => t ^ 3
private lemma contDiff_bernstein3 (i : Fin 4) : ContDiff ℝ 2 (bernstein3 i) := by
  fin_cases i
  · exact (contDiff_const.sub contDiff_id).pow 3
  · exact (contDiff_const.mul contDiff_id).mul ((contDiff_const.sub contDiff_id).pow 2)
  · exact (contDiff_const.mul (contDiff_id.pow 2)).mul (contDiff_const.sub contDiff_id)
  · exact contDiff_id.pow 3
private lemma bicubicSpline1D_3_eq (i : Fin 4) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    bicubicSpline1D 3 0 1 i t = bernstein3 i t := by
  have hk4 : BSpline.clampedUniformKnot 3 3 0 1 4 = 1 :=
    BSpline.clampedUniformKnot_of_ge (le_refl 3) 0 1 (by omega)
  rw [bicubicSpline1D_apply,
    BSpline.clampedBasis_eq_basis_of_lt _ 3 3 i.1 (by rw [hk4]; exact ht.2)]
  fin_cases i <;> simp [bernstein3, BSpline.basis_succ_apply, ht.1.le, ht.2] <;> ring
private def embed23CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun θ ↦ WithLp.toLp 2 ![θ 0, θ 1, 0],
      map_add' := fun a b ↦ by ext k; fin_cases k <;> simp,
      map_smul' := fun c a ↦ by ext k; fin_cases k <;> simp }
  ⟨f, f.continuous_of_finiteDimensional⟩
private def stretch23CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun θ ↦ WithLp.toLp 2 ![2 * θ 0, θ 1, 0],
      map_add' := fun a b ↦ by ext k; fin_cases k <;> simp [mul_add],
      map_smul' := fun c a ↦ by ext k; fin_cases k <;> simp [mul_left_comm] }
  ⟨f, f.continuous_of_finiteDimensional⟩

/-- Non-degenerate `3 × 3` regular bi-cubic B-spline patch witness on `[0, 1] × [0, 1]`. -/
theorem exists_regular_bicubic_patch_witness :
    let N := bicubicTensorBasis 3 3 0 1 0 1
    let Xbar : Fin 4 × Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      fun A ↦ WithLp.toLp 2 ![(A.1 : ℝ) / 3, (A.2 : ℝ) / 3, 0]
    let u₀ : (Fin 4 × Fin 4) × Fin 3 → ℝ :=
      fun (A, k) ↦ if k = 0 then (A.1 : ℝ) / 3 else 0
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    (∀ θ A, 0 ≤ N A θ ∧ N A θ ≤ 1) ∧
    (∀ θ : EuclideanSpace ℝ (Fin 2), θ 0 ∈ Set.Icc 0 1 → θ 1 ∈ Set.Icc 0 1 →
      ∑ A, N A θ = 1) ∧
    (∀ A, ContDiffAt ℝ 2 (N A) θ₀) ∧
    midSurfaceJacobian (interpMidSurface N Xbar) θ₀ = 1 ∧
    midSurfaceJacobian (discreteMidSurface N Xbar u₀) θ₀ = 2 ∧
    discreteThicknessStretch N Xbar u₀ θ₀ = 1 / 2 ∧
    discreteMembraneStrain N Xbar u₀ θ₀ 0 0 = 3 / 2 ∧
    ContDiffAt ℝ 2 (fun u ↦ discreteBendingStrain N Xbar u θ₀) u₀ ∧
    IsSymmSndFDerivAt ℝ (fun u ↦ discreteBendingStrain N Xbar u θ₀) u₀ := by
  intro N Xbar u₀ θ₀
  have hθ0_open : ∀ᶠ θ in 𝓝 θ₀, θ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ θ 1 ∈ Set.Ioo (0 : ℝ) 1 := by
    have hopen : IsOpen {θ : EuclideanSpace ℝ (Fin 2) |
        θ 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ θ 1 ∈ Set.Ioo (0 : ℝ) 1} :=
      (isOpen_Ioo.preimage (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous).inter
        (isOpen_Ioo.preimage (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).continuous)
    exact hopen.mem_nhds ⟨by norm_num [θ₀], by norm_num [θ₀]⟩
  have hN_eval : ∀ {θ : EuclideanSpace ℝ (Fin 2)},
      θ 0 ∈ Set.Ioo (0 : ℝ) 1 → θ 1 ∈ Set.Ioo (0 : ℝ) 1 → ∀ (i j : Fin 4),
      N (i, j) θ = bernstein3 i (θ 0) * bernstein3 j (θ 1) := fun h0 h1 i j ↦ by
    dsimp only [N]
    rw [bicubicTensorBasis_apply, bicubicSpline1D_3_eq i h0, bicubicSpline1D_3_eq j h1]
  have hNcd : ∀ A, ContDiffAt ℝ 2 (N A) θ₀ := fun A ↦ by
    have hpoly : ContDiffAt ℝ 2 (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        bernstein3 A.1 (θ 0) * bernstein3 A.2 (θ 1)) θ₀ :=
      ((contDiff_bernstein3 A.1).contDiffAt.comp θ₀
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).contDiff.contDiffAt).mul
        ((contDiff_bernstein3 A.2).contDiffAt.comp θ₀
          (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).contDiff.contDiffAt)
    exact hpoly.congr_of_eventuallyEq (hθ0_open.mono fun θ hθ ↦ hN_eval hθ.1 hθ.2 A.1 A.2)
  have hbar_ev : interpMidSurface N Xbar =ᶠ[𝓝 θ₀] embed23CLM := hθ0_open.mono fun θ hθ ↦ by
    ext k; fin_cases k <;> simp [interpMidSurface_apply, Xbar, embed23CLM, Fintype.sum_prod_type,
      Fin.sum_univ_four, hN_eval hθ.1 hθ.2, bernstein3] <;> ring
  have hdef_ev : discreteMidSurface N Xbar u₀ =ᶠ[𝓝 θ₀] stretch23CLM :=
    hθ0_open.mono fun θ hθ ↦ by
      ext k; fin_cases k <;> simp [discreteMidSurface_apply, interpMidSurface_apply, Xbar, u₀,
        stretch23CLM, Fintype.sum_prod_type, Fin.sum_univ_four, hN_eval hθ.1 hθ.2, bernstein3] <;>
        ring
  have hbar_tan : ∀ α : Fin 2, midSurfaceTangent (interpMidSurface N Xbar) α θ₀ =
      embed23CLM (EuclideanSpace.single α 1) := fun α ↦ by
    rw [midSurfaceTangent_def, surfPartial_def, hbar_ev.fderiv_eq, embed23CLM.hasFDerivAt.fderiv]
  have hdef_tan : ∀ α : Fin 2, midSurfaceTangent (discreteMidSurface N Xbar u₀) α θ₀ =
      stretch23CLM (EuclideanSpace.single α 1) := fun α ↦ by
    rw [midSurfaceTangent_def, surfPartial_def, hdef_ev.fderiv_eq, stretch23CLM.hasFDerivAt.fderiv]
  have hJbar : midSurfaceJacobian (interpMidSurface N Xbar) θ₀ = 1 := by
    rw [midSurfaceJacobian_def, hbar_tan 0, hbar_tan 1]
    have hc : TauCeti.PDE.crossVec3 (embed23CLM (EuclideanSpace.single 0 1))
        (embed23CLM (EuclideanSpace.single 1 1)) = WithLp.toLp 2 ![0, 0, 1] := by
      ext k; fin_cases k <;> simp [TauCeti.PDE.crossVec3_def, embed23CLM, crossProduct]
    rw [hc, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [Fin.sum_univ_three]
  have hJdef : midSurfaceJacobian (discreteMidSurface N Xbar u₀) θ₀ = 2 := by
    rw [midSurfaceJacobian_def, hdef_tan 0, hdef_tan 1]
    have hc : TauCeti.PDE.crossVec3 (stretch23CLM (EuclideanSpace.single 0 1))
        (stretch23CLM (EuclideanSpace.single 1 1)) = WithLp.toLp 2 ![0, 0, 2] := by
      ext k; fin_cases k <;> simp [TauCeti.PDE.crossVec3_def, stretch23CLM, crossProduct]
    rw [hc, ← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply]
    simp [Fin.sum_univ_three]
  have hJ_ne : midSurfaceJacobian (discreteMidSurface N Xbar u₀) θ₀ ≠ 0 := by rw [hJdef]; norm_num
  refine ⟨fun θ A ↦ ⟨bicubicTensorBasis_nonneg 3 3 zero_le_one zero_le_one A θ,
      bicubicTensorBasis_le_one 3 3 zero_le_one zero_le_one A θ⟩,
    fun θ h0 h1 ↦
      sum_bicubicTensorBasis_eq_one (le_refl 3) (le_refl 3) zero_lt_one zero_lt_one h0 h1,
    hNcd, hJbar, hJdef, ?_, ?_,
    contDiffAt_discreteBendingStrain hNcd Xbar hJ_ne,
    isSymmSndFDerivAt_discreteBendingStrain hNcd Xbar hJ_ne⟩
  · rw [discreteThicknessStretch_apply, hJbar, hJdef]
  · simp only [discreteMembraneStrain_apply, membraneStrain_apply, midSurfaceMetric2D_apply,
      hbar_tan 0, hdef_tan 0, PiLp.inner_apply]
    simp [embed23CLM, stretch23CLM, Fin.sum_univ_three]; norm_num

end

end Papers.arxiv_2606_30674

end
