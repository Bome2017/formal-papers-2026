module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien V. Le and Kristof Cools,
   "Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE,
   Müller, and Multitrace Müller Integral Equations", arXiv:2608.08314 (v1),
   https://arxiv.org/abs/2608.08314. Original paper copyright (c) 2026 Chien V. Le and Kristof
   Cools, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.BoundaryElement.BlockConditioning
public import PaperLib.NumericalAnalysis.BoundaryElement.BlockVectorScaling
public import PaperLib.NumericalAnalysis.BoundaryElement.QuasiHelmholtzProjector
public import PaperLib.NumericalAnalysis.BoundaryElement.SurfaceMeshExt
public import Papers.arxiv_2608_08314.FarField
public import Papers.arxiv_2608_08314.MFIE
public import Papers.arxiv_2608_08314.MFIEScaling
public import Papers.arxiv_2608_08314.Mueller

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Stabilized Müller Block Scaling, Conditioning Convergence, and Discrete Far Field

Formalization under standard Lean axioms of Section III.B (`arXiv:2608.08314v1`): $2 \times 2$
block-scaling laws, $6 \times 6$ exponent tensors, stabilized Müller block scaling (literal and
reordered dual bases), concrete single-layer wiring, balanced RHS scaling, $l_2$ conditioning
convergence, and discrete stabilized far-field equivalence.

## Main declarations

* `hasBlockScaling2x3_const_diagBlockAntiLowerTri_mul`,
  `hasVecScaling2x3_const_diagBlockAntiLowerTri_mulVec`.
* `muellerUnscaledExponentsLiteralDual`, `muellerUnscaledExponentsReordered`,
  `muellerTransformedExponents`, `muellerStabilizedExponents`.
* `hasBlockScaling2x3_transformedMueller_literalDual`,
  `hasBlockScaling2x3_stabilizedMueller_literalDual`,
  `hasBlockScaling2x3_stabilizedMuellerMatrix_literalDual`,
  `hasBlockScaling2x3_stabilizedMueller_reorderedDual`,
  `hasBlockScaling2x3_stabilizedMueller_from_blocks_literalDual`,
  `hasBlockScaling2x3_stabilizedMueller_unextracted_from_blocks_literalDual`.
* `hasVecScaling2x3_stabilizedMuellerRhs_literalDual`, `tendsto_l2CondNumber_stabilizedMueller`,
  `discreteStabilizedMuellerFarField`, `discreteStabilizedMuellerFarField_eq_unextracted`.

## Source correspondence & formalization notes

* `arXiv_qHP_MFIE_Mueller.tex` (Section III.B, lines 505–538;
  , ).
* Dual-basis row ordering (inherited from Section II.B into lines 506–518): literal
  $\widetilde{\mathbf{D}}$ gives `muellerUnscaledExponentsLiteralDual`, whereas
  $\widetilde{\mathbf{D}}_{\mathrm{ord}}$ gives `muellerUnscaledExponentsReordered`; both attain
  `muellerStabilizedExponents`. See `Papers/arxiv_2608_08314/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2608_08314

open Asymptotics BoundaryElement Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Private Scaling and Block-Matrix Helpers -/

private noncomputable def rightRescalingFactor (c d : ℝ) (_ : Fin 2) (i : Fin 3) (ω : ℝ) : ℂ :=
  match i with | 0 => Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ) | 1 => 1 | 2 => 1

private noncomputable def invRightRescalingFactor (c d : ℝ) (_ : Fin 2) (i : Fin 3) (ω : ℝ) :
    ℂ :=
  match i with | 0 => (Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ))⁻¹ | 1 => 1 | 2 => 1

private lemma one_isBigO_zpow_zero :
    (fun _ : ℝ ↦ (1 : ℂ)) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω ^ (0 : ℤ) :=
  Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma rightRescaling_diag_exponents (c d : ℝ) (r : Fin 2) (i : Fin 3) :
    rightRescalingFactor c d r i =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω : ℝ ↦ ω ^ (match i with | 0 => (1 : ℤ) | 1 => 0 | 2 => 0) := by
  fin_cases i
  · change (fun ω : ℝ ↦ Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ)) =O[_] fun ω ↦ ω ^ (1 : ℤ)
    refine Asymptotics.IsBigO.of_bound (|c⁻¹ * d|) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [zpow_one, Real.norm_eq_abs, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul,
      Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_inv, abs_mul c⁻¹ d]
    exact le_of_eq (by ring)
  · exact one_isBigO_zpow_zero
  · exact one_isBigO_zpow_zero

private lemma invRightRescaling_diag_exponents {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (r : Fin 2) (i : Fin 3) :
    invRightRescalingFactor c d r i =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω : ℝ ↦ ω ^ (match i with | 0 => (-1 : ℤ) | 1 => 0 | 2 => 0) := by
  fin_cases i
  · change (fun ω : ℝ ↦ (Complex.I * (ω : ℂ) * (c : ℂ)⁻¹ * (d : ℂ))⁻¹) =O[_]
      fun ω ↦ ω ^ (-1 : ℤ)
    refine Asymptotics.IsBigO.of_bound (c * d⁻¹) ?_
    filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    rw [zpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr hω.le), norm_inv, Complex.norm_mul,
      Complex.norm_mul, Complex.norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hω.le,
      Real.norm_of_nonneg hc.le, Real.norm_of_nonneg hd.le]
    exact le_of_eq (by field_simp [hc.ne', hd.ne', hω.ne'])
  · exact one_isBigO_zpow_zero
  · exact one_isBigO_zpow_zero

private lemma hasBlockScaling2x3_congr_eventuallyEq {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    {A B : ℝ → Matrix ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ} {p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling2x3 A p) (heq : ∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), A ω = B ω) :
    HasBlockScaling2x3 B p := by
  rw [hasBlockScaling2x3_iff] at hA ⊢; intro r c; rw [hasBlockScaling3_iff]; intro i j
  exact ((hasBlockScaling3_iff _ _).mp (hA r c) i j).congr'
    (heq.mono fun ω hω ↦ by dsimp only; rw [hω]) Filter.EventuallyEq.rfl

private lemma hasVecScaling2x3_congr_eventuallyEq {α₁ α₂ α₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃]
    {u v : ℝ → ((α₁ ⊕ α₂ ⊕ α₃) ⊕ (α₁ ⊕ α₂ ⊕ α₃) → ℂ)} {p : Fin 2 → Fin 3 → ℤ}
    (hu : HasVecScaling2x3 u p) (heq : ∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), u ω = v ω) :
    HasVecScaling2x3 v p := by
  rw [hasVecScaling2x3_iff] at hu ⊢; intro r; rw [hasVecScaling3_iff]; intro i
  exact ((hasVecScaling3_iff _ _).mp (hu r) i).congr'
    (heq.mono fun ω hω ↦ by dsimp only; rw [hω]) Filter.EventuallyEq.rfl

private lemma block300_eq_zero_of_isBlockAntiLowerTri3 {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} (hL : IsBlockAntiLowerTri3 L) :
    block300 L = 0 := by ext i j; rw [block300_apply, Matrix.zero_apply]; exact hL.apply₁₁ i j

private lemma block301_eq_zero_of_isBlockAntiLowerTri3 {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} (hL : IsBlockAntiLowerTri3 L) :
    block301 L = 0 := by ext i j; rw [block301_apply, Matrix.zero_apply]; exact hL.apply₁₂ i j

private lemma block310_eq_zero_of_isBlockAntiLowerTri3 {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} (hL : IsBlockAntiLowerTri3 L) :
    block310 L = 0 := by ext i j; rw [block310_apply, Matrix.zero_apply]; exact hL.apply₂₁ i j

private lemma block2_fromBlocks_mul_fromBlocks {μ ν γ δ : Type*} [Fintype γ] [Fintype δ]
    (L : Matrix μ γ ℂ) (A : Matrix (γ ⊕ γ) (δ ⊕ δ) ℂ) (R : Matrix δ ν ℂ) (r c : Fin 2) :
    block2 (Matrix.fromBlocks L 0 0 L * A * Matrix.fromBlocks R 0 0 R) r c =
      L * block2 A r c * R := by
  rw [block2_mul_fromBlocks, block2_fromBlocks_mul]; fin_cases r <;> fin_cases c <;> rfl

section WithHelmholtzBasis

variable (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
  (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
    M.quasiHarmonicSubspace)

private lemma block2_dualBasis_conj {γ : Type*}
    (Dtilde : Matrix M.E γ ℂ) (A : ℝ → Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ) (r c : Fin 2) :
    (fun ω ↦ Dtildeᵀ * block2 (A ω) r c * helmholtzBasisComplex M f₀ v₀ bH) =
      fun ω ↦ block2 ((Matrix.fromBlocks Dtilde 0 0 Dtilde)ᵀ * A ω *
        muellerHelmholtzBasis M f₀ v₀ bH) r c := by
  ext ω i j
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, muellerHelmholtzBasis_def,
    block2_fromBlocks_mul_fromBlocks]

private lemma muellerHelmholtzBasisInv_mul_inv_gram
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G) :
    muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerGramMatrix G)⁻¹ =
      Matrix.fromBlocks (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹) 0 0
        (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹) := by
  rw [inv_muellerGramMatrix hG, muellerHelmholtzBasisInv_def, muellerGramMatrix_def,
    Matrix.fromBlocks_multiply]; simp

private lemma muellerRescaling_mul_helmholtzBasis (c d ω : ℝ) :
    muellerRescaling M c d ω * muellerHelmholtzBasis M f₀ v₀ bH =
      Matrix.fromBlocks (mfieRightRescaling M c d ω * helmholtzBasisComplex M f₀ v₀ bH) 0 0
        (mfieRightRescaling M c d ω * helmholtzBasisComplex M f₀ v₀ bH) := by
  rw [muellerRescaling_def, muellerHelmholtzBasis_def, Matrix.fromBlocks_multiply]; simp

private lemma mueller_transformed_mul_eq {γ : Type*} [Fintype γ]
    {c d : ℝ} {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (Dtilde : Matrix M.E γ ℂ) (DtildeInv : Matrix γ M.E ℂ) (hDtilde : Dtilde * DtildeInv = 1)
    (A : Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ) (ω : ℝ) :
    Matrix.fromBlocks (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * DtildeInvᵀ) 0 0
          (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * DtildeInvᵀ) *
        (((Matrix.fromBlocks Dtilde 0 0 Dtilde)ᵀ * A * muellerHelmholtzBasis M f₀ v₀ bH) *
          blockDiag2x3 (α₁ := {f : M.F // f ≠ f₀})
            (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
            (α₃ := {v : M.V // v ≠ v₀}) (fun r i ↦ rightRescalingFactor c d r i ω)) =
      muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerGramMatrix G)⁻¹ * A *
        muellerRescaling M c d ω * muellerHelmholtzBasis M f₀ v₀ bH := by
  let B := Matrix.fromBlocks Dtilde 0 0 Dtilde
  let Binv := Matrix.fromBlocks DtildeInv 0 0 DtildeInv
  have hB : B * Binv = 1 := by
    rw [Matrix.fromBlocks_multiply]; simp [hDtilde, Matrix.fromBlocks_one]
  have hL2 : Matrix.fromBlocks (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * DtildeInvᵀ) 0 0
        (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * DtildeInvᵀ) =
      muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerGramMatrix G)⁻¹ * Binvᵀ := by
    rw [muellerHelmholtzBasisInv_mul_inv_gram M f₀ v₀ bH hG, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, Matrix.fromBlocks_multiply]; simp
  have hP := muellerHelmholtzBasisInv_mul_muellerRescaling_mul M f₀ v₀ bH c d ω
  calc _ = muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerGramMatrix G)⁻¹ * (Binvᵀ * Bᵀ) * A *
          (muellerHelmholtzBasis M f₀ v₀ bH * (muellerHelmholtzBasisInv M f₀ v₀ bH *
            muellerRescaling M c d ω * muellerHelmholtzBasis M f₀ v₀ bH)) := by
          erw [hL2, hP]; simp only [Matrix.mul_assoc]; rfl
    _ = muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerGramMatrix G)⁻¹ * A *
          ((muellerHelmholtzBasis M f₀ v₀ bH * muellerHelmholtzBasisInv M f₀ v₀ bH) *
            muellerRescaling M c d ω * muellerHelmholtzBasis M f₀ v₀ bH) := by
          rw [← Matrix.transpose_mul, hB, Matrix.transpose_one, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [muellerHelmholtzBasis_mul_inv, Matrix.one_mul]; simp only [Matrix.mul_assoc]

private lemma mueller_invRescaling_mul_transformed {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (G : Matrix M.E M.E ℂ) (A : ℝ → Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ) :
    (fun ω ↦ blockDiag2x3 (α₁ := {f : M.F // f ≠ f₀})
          (α₂ := Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
          (α₃ := {v : M.V // v ≠ v₀}) (fun r i ↦ invRightRescalingFactor c d r i ω) *
        (muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerGramMatrix G)⁻¹ * A ω *
          muellerRescaling M c d ω * muellerHelmholtzBasis M f₀ v₀ bH)) =ᶠ[nhdsWithin 0
        (Set.Ioi 0)]
      fun ω ↦ muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerRescaling M c d ω)⁻¹ *
        (muellerGramMatrix G)⁻¹ * A ω * muellerRescaling M c d ω *
        muellerHelmholtzBasis M f₀ v₀ bH := by
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  have hPinv := muellerHelmholtzBasisInv_mul_inv_muellerRescaling_mul M f₀ v₀ bH
    hc.ne' hd.ne' hω.ne'
  calc _ = (muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerRescaling M c d ω)⁻¹ *
          (muellerHelmholtzBasis M f₀ v₀ bH * muellerHelmholtzBasisInv M f₀ v₀ bH)) *
          (muellerGramMatrix G)⁻¹ * A ω * muellerRescaling M c d ω *
          muellerHelmholtzBasis M f₀ v₀ bH := by erw [← hPinv]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [muellerHelmholtzBasis_mul_inv, Matrix.mul_one]

private lemma block2_transformedMueller_diag {c d : ℝ} {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (A : ℝ → Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ) (r : Fin 2) :
    (fun ω ↦ block2 (muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerGramMatrix G)⁻¹ * A ω *
        muellerRescaling M c d ω * muellerHelmholtzBasis M f₀ v₀ bH) r r) =
      fun ω ↦ helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * block2 (A ω) r r *
        mfieRightRescaling M c d ω * helmholtzBasisComplex M f₀ v₀ bH := by
  funext ω
  rw [Matrix.mul_assoc (muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerGramMatrix G)⁻¹ * A ω),
    muellerHelmholtzBasisInv_mul_inv_gram M f₀ v₀ bH hG,
    muellerRescaling_mul_helmholtzBasis M f₀ v₀ bH c d ω,
    block2_fromBlocks_mul_fromBlocks]
  simp only [Matrix.mul_assoc]

private lemma block2_stabilizedMueller_diag {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (A : ℝ → Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ) (r : Fin 2) :
    (fun ω ↦ block2 (muellerHelmholtzBasisInv M f₀ v₀ bH *
        (muellerRescaling M c d ω)⁻¹ * (muellerGramMatrix G)⁻¹ * A ω *
        muellerRescaling M c d ω * muellerHelmholtzBasis M f₀ v₀ bH) r r) =ᶠ[nhdsWithin 0
        (Set.Ioi 0)]
      fun ω ↦ helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c d ω)⁻¹ * G⁻¹ *
        block2 (A ω) r r * mfieRightRescaling M c d ω * helmholtzBasisComplex M f₀ v₀ bH := by
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  have hL₀ : muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerRescaling M c d ω)⁻¹ *
        (muellerGramMatrix G)⁻¹ =
      Matrix.fromBlocks
        (helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c d ω)⁻¹ * G⁻¹) 0 0
        (helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c d ω)⁻¹ * G⁻¹) := by
    rw [inv_muellerRescaling M hc.ne' hd.ne' hω.ne', muellerHelmholtzBasisInv_def,
      inv_muellerGramMatrix hG, muellerGramMatrix_def, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]; simp
  rw [Matrix.mul_assoc _ (muellerRescaling M c d ω) (muellerHelmholtzBasis M f₀ v₀ bH),
    Matrix.mul_assoc _ (A ω) _, hL₀, muellerRescaling_mul_helmholtzBasis M f₀ v₀ bH c d ω,
    ← Matrix.mul_assoc (Matrix.fromBlocks _ 0 0 _) (A ω),
    block2_fromBlocks_mul_fromBlocks]
  simp only [Matrix.mul_assoc]

end WithHelmholtzBasis

/-! ### Local $2 \times 3$ Anti-Lower-Triangular Scaling Laws (`§III.B`) -/

section Block2x3AntiLowerTriLaws

/-- Left multiplication of a $2 \times 2$ block matrix of $3 \times 3$ blocks by a block-diagonal
matrix $\mathrm{diag}(L_0, L_1)$ with `IsBlockAntiLowerTri3` blocks $L_0, L_1$ propagates row
exponents by taking the suffix minimum in each outer block. -/
theorem hasBlockScaling2x3_const_diagBlockAntiLowerTri_mul
    {α₁ α₂ α₃ β₁ β₂ β₃ γ₁ γ₂ γ₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    {L₀ L₁ : Matrix (α₁ ⊕ α₂ ⊕ α₃) (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ}
    (hL₀00 : block300 L₀ = 0) (hL₀01 : block301 L₀ = 0) (hL₀10 : block310 L₀ = 0)
    (hL₁00 : block300 L₁ = 0) (hL₁01 : block301 L₁ = 0) (hL₁10 : block310 L₁ = 0)
    {A : ℝ → Matrix ((γ₁ ⊕ γ₂ ⊕ γ₃) ⊕ (γ₁ ⊕ γ₂ ⊕ γ₃))
      ((β₁ ⊕ β₂ ⊕ β₃) ⊕ (β₁ ⊕ β₂ ⊕ β₃)) ℂ}
    {p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ} (hA : HasBlockScaling2x3 A p) :
    HasBlockScaling2x3 (fun ω ↦ Matrix.fromBlocks L₀ 0 0 L₁ * A ω)
      (fun r c i j ↦ match i with
        | 0 => p r c 2 j
        | 1 => min (p r c 1 j) (p r c 2 j)
        | 2 => min (p r c 0 j) (min (p r c 1 j) (p r c 2 j))) := by
  rw [hasBlockScaling2x3_iff] at hA ⊢; intro r c
  rw [show (fun ω ↦ block2 (Matrix.fromBlocks L₀ 0 0 L₁ * A ω) r c) =
      fun ω ↦ (match r with | 0 => L₀ | 1 => L₁) * block2 (A ω) r c from
    funext fun ω ↦ block2_fromBlocks_mul L₀ L₁ (A ω) r c]
  obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
  · exact (hA 0 c).const_blockAntiLowerTri_mul hL₀00 hL₀01 hL₀10
  · exact (hA 1 c).const_blockAntiLowerTri_mul hL₁00 hL₁01 hL₁10

/-- Left multiplication of a $2$-block vector of $3$-block vectors by a block-diagonal matrix
$\mathrm{diag}(L_0, L_1)$ with `IsBlockAntiLowerTri3` blocks $L_0, L_1$ propagates block exponents
by taking the suffix minimum in each outer block. -/
theorem hasVecScaling2x3_const_diagBlockAntiLowerTri_mulVec
    {α₁ α₂ α₃ γ₁ γ₂ γ₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype γ₁] [Fintype γ₂] [Fintype γ₃]
    {L₀ L₁ : Matrix (α₁ ⊕ α₂ ⊕ α₃) (γ₁ ⊕ γ₂ ⊕ γ₃) ℂ}
    (hL₀00 : block300 L₀ = 0) (hL₀01 : block301 L₀ = 0) (hL₀10 : block310 L₀ = 0)
    (hL₁00 : block300 L₁ = 0) (hL₁01 : block301 L₁ = 0) (hL₁10 : block310 L₁ = 0)
    {v : ℝ → ((γ₁ ⊕ γ₂ ⊕ γ₃) ⊕ (γ₁ ⊕ γ₂ ⊕ γ₃) → ℂ)}
    {p : Fin 2 → Fin 3 → ℤ} (hv : HasVecScaling2x3 v p) :
    HasVecScaling2x3 (fun ω ↦ Matrix.fromBlocks L₀ 0 0 L₁ *ᵥ v ω)
      (fun r i ↦ match i with
        | 0 => p r 2
        | 1 => min (p r 1) (p r 2)
        | 2 => min (p r 0) (min (p r 1) (p r 2))) := by
  rw [hasVecScaling2x3_iff] at hv ⊢; intro r
  rw [show (fun ω ↦ vecBlock2 (Matrix.fromBlocks L₀ 0 0 L₁ *ᵥ v ω) r) =
      fun ω ↦ (match r with | 0 => L₀ | 1 => L₁) *ᵥ vecBlock2 (v ω) r from
    funext fun ω ↦ vecBlock2_fromBlocks_mulVec L₀ L₁ (v ω) r]
  obtain rfl | rfl : r = 0 ∨ r = 1 := by fin_cases r <;> simp
  · exact (hv 0).const_blockAntiLowerTri_mulVec hL₀00 hL₀01 hL₀10
  · exact (hv 1).const_blockAntiLowerTri_mulVec hL₁00 hL₁01 hL₁10

end Block2x3AntiLowerTriLaws

/-! ### $6 \times 6$ Mueller Exponent Tensors (`§III.B`) -/

section MuellerExponents

/-- Mirror-ordered unscaled Müller block scaling exponents under the literal dual basis
$\widetilde{\mathbf{D}} = \mathrm{diag}(\widetilde{D}, \widetilde{D})$ with
$\widetilde{D} = [\Lambda\;\mathrm{H}\;\Sigma]$. -/
def muellerUnscaledExponentsLiteralDual : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ :=
  fun r c ↦ if r = c then mfieUnscaledExponentsLiteralDual else fun _ _ ↦ 1

lemma muellerUnscaledExponentsLiteralDual_def :
    muellerUnscaledExponentsLiteralDual =
      fun r c ↦ if r = c then mfieUnscaledExponentsLiteralDual else fun _ _ ↦ 1 := by rfl

@[simp, grind =]
theorem muellerUnscaledExponentsLiteralDual_apply (r c : Fin 2) :
    muellerUnscaledExponentsLiteralDual r c =
      if r = c then mfieUnscaledExponentsLiteralDual else fun _ _ ↦ 1 := by rfl

/-- Literal $6 \times 6$ unscaled Müller block scaling exponents (Section III.B), realized under
the reordered dual basis $\widetilde{\mathbf{D}}_{\mathrm{ord}} =
\mathrm{diag}(\widetilde{D}_{\mathrm{ord}}, \widetilde{D}_{\mathrm{ord}})$. -/
def muellerUnscaledExponentsReordered : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ :=
  fun r c ↦ if r = c then mfieUnscaledExponentsReordered else fun _ _ ↦ 1

lemma muellerUnscaledExponentsReordered_def :
    muellerUnscaledExponentsReordered =
      fun r c ↦ if r = c then mfieUnscaledExponentsReordered else fun _ _ ↦ 1 := by rfl

@[simp, grind =]
theorem muellerUnscaledExponentsReordered_apply (r c : Fin 2) :
    muellerUnscaledExponentsReordered r c =
      if r = c then mfieUnscaledExponentsReordered else fun _ _ ↦ 1 := by rfl

/-- Exponent tensor for the Gram-inverted right-rescaled Müller matrix
$\mathbf{D}^{-1}\mathbf{G}^{-1}\mathbf{M}_{\mu}\mathbf{P}(\omega)\mathbf{D}$. -/
def muellerTransformedExponents : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ :=
  fun r c ↦ if r = c then mfieTransformedExponents else ![![2, 1, 1], ![2, 1, 1], ![2, 1, 1]]

lemma muellerTransformedExponents_def :
    muellerTransformedExponents = fun r c ↦
      if r = c then mfieTransformedExponents else ![![2, 1, 1], ![2, 1, 1], ![2, 1, 1]] := by
  rfl

@[simp, grind =]
theorem muellerTransformedExponents_apply (r c : Fin 2) :
    muellerTransformedExponents r c =
      if r = c then mfieTransformedExponents else ![![2, 1, 1], ![2, 1, 1], ![2, 1, 1]] := by
  rfl

/-- Exponent tensor for the stabilized Müller matrix:
$\mathbf{D}^{-1}\mathbf{P}(\omega)^{-1}\mathbf{G}^{-1}\mathbf{M}_{\mu}\mathbf{P}(\omega)
\mathbf{D}$. -/
def muellerStabilizedExponents : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ :=
  fun r c ↦ if r = c then mfieStabilizedExponents else ![![1, 0, 0], ![2, 1, 1], ![2, 1, 1]]

lemma muellerStabilizedExponents_def :
    muellerStabilizedExponents = fun r c ↦
      if r = c then mfieStabilizedExponents else ![![1, 0, 0], ![2, 1, 1], ![2, 1, 1]] := by rfl

@[simp, grind =]
theorem muellerStabilizedExponents_apply (r c : Fin 2) :
    muellerStabilizedExponents r c =
      if r = c then mfieStabilizedExponents else ![![1, 0, 0], ![2, 1, 1], ![2, 1, 1]] := by rfl

/-- Diagonal blocks of `muellerStabilizedExponents` agree with `mfieStabilizedExponents`. -/
theorem muellerStabilizedExponents_diag (r : Fin 2) :
    muellerStabilizedExponents r r = mfieStabilizedExponents := by simp

/-- Off-diagonal blocks of `muellerStabilizedExponents` equal
`![![1, 0, 0], ![2, 1, 1], ![2, 1, 1]]`. -/
theorem muellerStabilizedExponents_offDiag {r c : Fin 2} (hrc : r ≠ c) :
    muellerStabilizedExponents r c = ![![1, 0, 0], ![2, 1, 1], ![2, 1, 1]] := by simp [hrc]

/-- Entry-by-entry verification of both off-diagonal $3 \times 3$ blocks of
`muellerStabilizedExponents`. -/
theorem muellerStabilizedExponents_offDiag_entries (i j : Fin 3) :
    muellerStabilizedExponents 0 1 i j = ![![1, 0, 0], ![2, 1, 1], ![2, 1, 1]] i j ∧
      muellerStabilizedExponents 1 0 i j = ![![1, 0, 0], ![2, 1, 1], ![2, 1, 1]] i j := by
  fin_cases i <;> fin_cases j <;> simp

/-- Every entry of the off-diagonal blocks of `muellerStabilizedExponents` is nonnegative. -/
theorem muellerStabilizedExponents_offDiag_nonneg {r c : Fin 2} (hrc : r ≠ c) (i j : Fin 3) :
    0 ≤ muellerStabilizedExponents r c i j := by fin_cases i <;> fin_cases j <;> simp [hrc]

end MuellerExponents

/-! ### Stabilized Müller Block Scaling and Concrete Wiring (`§III.B`) -/

section WithHelmholtzBasis₂

variable (M : ClosedOrientableSurfaceMesh) (f₀ : M.F) (v₀ : M.V)
  (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
    M.quasiHarmonicSubspace)

private lemma hasBlockScaling2x3_stabilized_of_transformed {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G) (A : ℝ → Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ)
    {pTrans : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (htr : HasBlockScaling2x3
      (fun ω ↦ muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerGramMatrix G)⁻¹ * A ω *
        muellerRescaling M c d ω * muellerHelmholtzBasis M f₀ v₀ bH) pTrans)
    (hoff : ∀ {r c₂ : Fin 2}, r ≠ c₂ → ∀ i j : Fin 3,
      muellerStabilizedExponents r c₂ i j ≤
        (match i with | 0 => -1 | 1 => 0 | 2 => 0) + pTrans r c₂ i j)
    (hdiag : ∀ r : Fin 2, HasBlockScaling3
      (fun ω ↦ helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c d ω)⁻¹ * G⁻¹ *
        block2 (A ω) r r * mfieRightRescaling M c d ω * helmholtzBasisComplex M f₀ v₀ bH)
      mfieStabilizedExponents) :
    HasBlockScaling2x3
      (fun ω ↦ muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerRescaling M c d ω)⁻¹ *
        (muellerGramMatrix G)⁻¹ * A ω * muellerRescaling M c d ω *
        muellerHelmholtzBasis M f₀ v₀ bH)
      muellerStabilizedExponents := by
  have hleft_congr := hasBlockScaling2x3_congr_eventuallyEq
    (htr.blockDiag2x3_mul (invRightRescaling_diag_exponents hc hd))
    (mueller_invRescaling_mul_transformed M f₀ v₀ bH hc hd G A)
  rw [hasBlockScaling2x3_iff] at hleft_congr ⊢; intro r c₂
  by_cases hrc : r = c₂
  · subst hrc
    have hst := hdiag r
    have heqOut := block2_stabilizedMueller_diag M f₀ v₀ bH hc hd hG A r
    rw [muellerStabilizedExponents_diag]; rw [hasBlockScaling3_iff] at hst ⊢; intro i j
    exact (hst i j).congr' (heqOut.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
      Filter.EventuallyEq.rfl
  · exact (hleft_congr r c₂).mono (hoff hrc)

section MuellerBlockScaling

/-- Block scaling of the Gram-inverted right-rescaled Müller matrix under the literal dual basis
$\widetilde{\mathbf{D}} = \mathrm{diag}(\widetilde{D}, \widetilde{D})$:
given `HasBlockScaling2x3` of $\widetilde{\mathbf{D}}^\top A(\omega) \mathbf{D}$ with exponents
`muellerUnscaledExponentsLiteralDual`, left multiplication by
$\mathbf{D}^{-1}\mathbf{G}^{-1}\widetilde{\mathbf{D}}^{-\top}$ and right multiplication by
$\mathbf{P}(\omega)$ yields `muellerTransformedExponents`. -/
theorem hasBlockScaling2x3_transformedMueller_literalDual
    {c d : ℝ} {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH))
    (A : ℝ → Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ)
    (hA : HasBlockScaling2x3
      (fun ω ↦ (muellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ * A ω * muellerHelmholtzBasis M f₀ v₀ bH)
      muellerUnscaledExponentsLiteralDual) :
    HasBlockScaling2x3
      (fun ω ↦ muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerGramMatrix G)⁻¹ * A ω *
        muellerRescaling M c d ω * muellerHelmholtzBasis M f₀ v₀ bH)
      muellerTransformedExponents := by
  have hL := isBlockAntiLowerTri3_invGram_literalDual M f₀ v₀ bH hG hanti
  have hA' : HasBlockScaling2x3
      (fun ω ↦ (Matrix.fromBlocks (dualHelmholtzBasisComplex M f₀ v₀ bH) 0 0
        (dualHelmholtzBasisComplex M f₀ v₀ bH))ᵀ * A ω * muellerHelmholtzBasis M f₀ v₀ bH)
      muellerUnscaledExponentsLiteralDual := by
    simpa only [muellerDualHelmholtzBasis_def] using hA
  let L := helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
    (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ
  have h2 := hasBlockScaling2x3_const_diagBlockAntiLowerTri_mul (L₀ := L) (L₁ := L)
    (block300_eq_zero_of_isBlockAntiLowerTri3 hL) (block301_eq_zero_of_isBlockAntiLowerTri3 hL)
    (block310_eq_zero_of_isBlockAntiLowerTri3 hL) (block300_eq_zero_of_isBlockAntiLowerTri3 hL)
    (block301_eq_zero_of_isBlockAntiLowerTri3 hL) (block310_eq_zero_of_isBlockAntiLowerTri3 hL)
    (hA'.mul_blockDiag2x3 (rightRescaling_diag_exponents c d))
  have h2' := hasBlockScaling2x3_congr_eventuallyEq h2 <| Filter.Eventually.of_forall fun ω ↦
    mueller_transformed_mul_eq M f₀ v₀ bH hG (dualHelmholtzBasisComplex M f₀ v₀ bH)
      (dualHelmholtzBasisInvComplex M f₀ v₀ bH) (dualHelmholtzBasisComplex_mul_inv M f₀ v₀ bH)
      (A ω) ω (c := c) (d := d)
  rw [hasBlockScaling2x3_iff] at hA h2' ⊢; intro r c₂
  by_cases hrc : r = c₂
  · subst hrc
    have hdiag : HasBlockScaling3
        (fun ω ↦ (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * block2 (A ω) r r *
          helmholtzBasisComplex M f₀ v₀ bH) mfieUnscaledExponentsLiteralDual := by
      rw [block2_dualBasis_conj]
      simpa only [muellerDualHelmholtzBasis_def, muellerUnscaledExponentsLiteralDual_apply,
        ↓reduceIte] using hA r r
    have htr := hasBlockScaling3_transformedMFIE_literalDual M f₀ v₀ bH hG hanti
      (fun ω ↦ block2 (A ω) r r) hdiag (c₀ := c) (d := d)
    simpa only [muellerTransformedExponents_apply, ↓reduceIte,
      block2_transformedMueller_diag M f₀ v₀ bH hG A r] using htr
  · refine (h2' r c₂).mono fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [hrc, muellerUnscaledExponentsLiteralDual, muellerTransformedExponents]

/-- Full stabilized Müller $6 \times 6$ block scaling under the
literal dual basis $\widetilde{\mathbf{D}} = \mathrm{diag}(\widetilde{D}, \widetilde{D})$. -/
theorem hasBlockScaling2x3_stabilizedMueller_literalDual
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH))
    (A : ℝ → Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ)
    (hA : HasBlockScaling2x3
      (fun ω ↦ (muellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ * A ω * muellerHelmholtzBasis M f₀ v₀ bH)
      muellerUnscaledExponentsLiteralDual) :
    HasBlockScaling2x3
      (fun ω ↦ muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerRescaling M c d ω)⁻¹ *
        (muellerGramMatrix G)⁻¹ * A ω * muellerRescaling M c d ω *
        muellerHelmholtzBasis M f₀ v₀ bH)
      muellerStabilizedExponents := by
  refine hasBlockScaling2x3_stabilized_of_transformed M f₀ v₀ bH hc hd hG A
    (hasBlockScaling2x3_transformedMueller_literalDual M f₀ v₀ bH hG hanti A hA)
    (fun hrc i j ↦ ?_) (fun r ↦ ?_)
  · fin_cases i <;> fin_cases j <;>
      simp [hrc, muellerTransformedExponents, muellerStabilizedExponents]
  · refine hasBlockScaling3_stabilizedMFIE_literalDual M f₀ v₀ bH hc hd hG hanti _ ?_
    rw [block2_dualBasis_conj]
    have hArr := (hasBlockScaling2x3_iff _ _).mp hA r r
    simpa only [muellerDualHelmholtzBasis_def, muellerUnscaledExponentsLiteralDual_apply,
      ↓reduceIte] using hArr

/-- Corollary of `hasBlockScaling2x3_stabilizedMueller_literalDual` expressed directly in terms of
`stabilizedMuellerMatrix`. -/
theorem hasBlockScaling2x3_stabilizedMuellerMatrix_literalDual
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH))
    (A : ℝ → Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ)
    (hA : HasBlockScaling2x3
      (fun ω ↦ (muellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ * A ω * muellerHelmholtzBasis M f₀ v₀ bH)
      muellerUnscaledExponentsLiteralDual) :
    HasBlockScaling2x3
      (fun ω ↦ muellerHelmholtzBasisInv M f₀ v₀ bH * stabilizedMuellerMatrix M c d ω G (A ω) *
        muellerHelmholtzBasis M f₀ v₀ bH)
      muellerStabilizedExponents :=
  hasBlockScaling2x3_congr_eventuallyEq
    (hasBlockScaling2x3_stabilizedMueller_literalDual M f₀ v₀ bH hc hd hG hanti A hA)
    (Filter.Eventually.of_forall fun _ ↦ by
      simp only [stabilizedMuellerMatrix_def, Matrix.mul_assoc])

/-- Full stabilized Müller $6 \times 6$ block scaling under the
reordered dual basis $\widetilde{\mathbf{D}}_{\mathrm{ord}} =
\mathrm{diag}(\widetilde{D}_{\mathrm{ord}}, \widetilde{D}_{\mathrm{ord}})$, where the
unstabilized system has the literal paper exponents `muellerUnscaledExponentsReordered`. -/
theorem hasBlockScaling2x3_stabilizedMueller_reorderedDual
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH))
    (A : ℝ → Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ)
    (hA : HasBlockScaling2x3
      (fun ω ↦ (muellerReorderedDualHelmholtzBasis M f₀ v₀ bH)ᵀ * A ω *
        muellerHelmholtzBasis M f₀ v₀ bH)
      muellerUnscaledExponentsReordered) :
    HasBlockScaling2x3
      (fun ω ↦ muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerRescaling M c d ω)⁻¹ *
        (muellerGramMatrix G)⁻¹ * A ω * muellerRescaling M c d ω *
        muellerHelmholtzBasis M f₀ v₀ bH)
      muellerStabilizedExponents := by
  have hL := isBlockLowerTri3_invGram_reorderedDual M f₀ v₀ bH hG hanti
  have hA' : HasBlockScaling2x3
      (fun ω ↦ (Matrix.fromBlocks (reorderedDualHelmholtzBasisComplex M f₀ v₀ bH) 0 0
        (reorderedDualHelmholtzBasisComplex M f₀ v₀ bH))ᵀ * A ω *
        muellerHelmholtzBasis M f₀ v₀ bH)
      muellerUnscaledExponentsReordered := by
    simpa only [muellerReorderedDualHelmholtzBasis_def] using hA
  let L := helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
    (reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ
  have hL01 : block301 L = 0 := by
    ext i j; rw [block301_apply, Matrix.zero_apply]; exact hL.apply₁₂ i j
  have hL02 : block302 L = 0 := by
    ext i j; rw [block302_apply, Matrix.zero_apply]; exact hL.apply₁₃ i j
  have hL12 : block312 L = 0 := by
    ext i j; rw [block312_apply, Matrix.zero_apply]; exact hL.apply₂₃ i j
  have h2 := (hA'.mul_blockDiag2x3
    (rightRescaling_diag_exponents c d)).const_diagBlockLowerTri_mul (L₀ := L) (L₁ := L)
    hL01 hL02 hL12 hL01 hL02 hL12
  have htr := hasBlockScaling2x3_congr_eventuallyEq h2 <| Filter.Eventually.of_forall fun ω ↦
    mueller_transformed_mul_eq M f₀ v₀ bH hG (reorderedDualHelmholtzBasisComplex M f₀ v₀ bH)
      (reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH)
      (reorderedDualHelmholtzBasisComplex_mul_inv M f₀ v₀ bH) (A ω) ω (c := c) (d := d)
  refine hasBlockScaling2x3_stabilized_of_transformed M f₀ v₀ bH hc hd hG A htr
    (fun hrc i j ↦ ?_) (fun r ↦ ?_)
  · fin_cases i <;> fin_cases j <;>
      simp [hrc, muellerUnscaledExponentsReordered, muellerStabilizedExponents]
  · refine hasBlockScaling3_stabilizedMFIE_reorderedDual M f₀ v₀ bH hc hd hG hanti _ ?_
    rw [block2_dualBasis_conj]
    have hArr := (hasBlockScaling2x3_iff _ _).mp hA r r
    simpa only [muellerReorderedDualHelmholtzBasis_def, muellerUnscaledExponentsReordered_apply,
      ↓reduceIte] using hArr

/-- End-to-end block-wiring theorem for the stabilized Müller matrix with static-extracted
off-diagonal single-layer blocks
`singleLayerOpExtMatrix`: combining MFIE-type diagonal blocks with $\mathcal{O}(\omega)$
off-diagonal single-layer blocks yields `HasBlockScaling2x3` with
`muellerStabilizedExponents`. -/
theorem hasBlockScaling2x3_stabilizedMueller_from_blocks_literalDual
    (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (ε₀ μ₀ ε₁ μ₁ : ℝ) {c₀ c₁ c d : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc : 0 < c) (hd : 0 < d)
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH))
    (K₀ K₁ : ℝ → Matrix M.E M.E ℂ)
    (g f : M.E → Euclid3 → Vec3C) (divF : M.E → Euclid3 → ℂ)
    (h00 : HasBlockScaling3
      (fun ω ↦ (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ *
        ((((ε₁ + ε₀) / 2 : ℝ) : ℂ) • G + (ε₁ : ℂ) • K₁ ω - (ε₀ : ℂ) • K₀ ω) *
        helmholtzBasisComplex M f₀ v₀ bH)
      mfieUnscaledExponentsLiteralDual)
    (h11 : HasBlockScaling3
      (fun ω ↦ (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ *
        ((((μ₁ + μ₀) / 2 : ℝ) : ℂ) • G + (μ₁ : ℂ) • K₁ ω - (μ₀ : ℂ) • K₀ ω) *
        helmholtzBasisComplex M f₀ v₀ bH)
      mfieUnscaledExponentsLiteralDual)
    (hg : ∀ m, Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖) σ)
    (hf : ∀ k, AEStronglyMeasurable (f k) σ) (hdiv : ∀ k, Integrable (divF k) σ)
    (hvec : ∀ m k,
      Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖ * ∫ y, ‖staticGreen x y • f k y‖ ∂σ) σ) :
    let Msys : ℝ → Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ := fun ω ↦
      muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G (K₀ ω) (K₁ ω)
        (singleLayerOpExtMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF)
        (singleLayerOpExtMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF)
    HasBlockScaling2x3
      (fun ω ↦ muellerHelmholtzBasisInv M f₀ v₀ bH * stabilizedMuellerMatrix M c d ω G (Msys ω) *
        muellerHelmholtzBasis M f₀ v₀ bH)
      muellerStabilizedExponents := by
  intro Msys
  have hM : HasBlockScaling2x3
      (fun ω ↦ (muellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ * Msys ω *
        muellerHelmholtzBasis M f₀ v₀ bH)
      muellerUnscaledExponentsLiteralDual := by
    have h01 := hasBlockScaling3_muellerOffDiagExt σ n hc₀ hc₁
      (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ (helmholtzBasisComplex M f₀ v₀ bH)
      g f divF hg hf hdiv hvec
    have h10 := hasBlockScaling3_muellerOffDiagExt_sub σ n hc₀ hc₁
      (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ (helmholtzBasisComplex M f₀ v₀ bH)
      g f divF hg hf hdiv hvec
    rw [hasBlockScaling2x3_iff]; intro r c₂
    rw [muellerDualHelmholtzBasis_def, ← block2_dualBasis_conj]
    have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    have hc₂ : c₂ = 0 ∨ c₂ = 1 := by fin_cases c₂ <;> simp
    rcases hr with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · simpa only [Msys, block2_muellerSystemMatrix_zero_zero,
        muellerUnscaledExponentsLiteralDual_apply, ↓reduceIte] using h00
    · have hm : muellerUnscaledExponentsLiteralDual 0 1 = fun _ _ ↦ 1 := by simp
      rw [hm]; simpa only [Msys, block2_muellerSystemMatrix_zero_one] using h01
    · have hm : muellerUnscaledExponentsLiteralDual 1 0 = fun _ _ ↦ 1 := by simp
      rw [hm]; simpa only [Msys, block2_muellerSystemMatrix_one_zero] using h10
    · simpa only [Msys, block2_muellerSystemMatrix_one_one,
        muellerUnscaledExponentsLiteralDual_apply, ↓reduceIte] using h11
  exact hasBlockScaling2x3_stabilizedMuellerMatrix_literalDual M f₀ v₀ bH hc hd hG hanti Msys hM

/-- End-to-end block-wiring theorem for the stabilized Müller matrix with unextracted
single-layer operators `singleLayerOpMatrix`,
via hyper-singularity cancellation `muellerSystemMatrix_eq_singleLayerExt`. -/
theorem hasBlockScaling2x3_stabilizedMueller_unextracted_from_blocks_literalDual
    {σ : Measure Euclid3} [NullSingletonClass σ] (n : Euclid3 → Euclid3)
    (ε₀ μ₀ ε₁ μ₁ : ℝ) {c₀ c₁ c d : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc : 0 < c) (hd : 0 < d)
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH))
    (K₀ K₁ : ℝ → Matrix M.E M.E ℂ)
    (g f : M.E → Euclid3 → Vec3C) (divF : M.E → Euclid3 → ℂ)
    (h00 : HasBlockScaling3
      (fun ω ↦ (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ *
        ((((ε₁ + ε₀) / 2 : ℝ) : ℂ) • G + (ε₁ : ℂ) • K₁ ω - (ε₀ : ℂ) • K₀ ω) *
        helmholtzBasisComplex M f₀ v₀ bH)
      mfieUnscaledExponentsLiteralDual)
    (h11 : HasBlockScaling3
      (fun ω ↦ (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ *
        ((((μ₁ + μ₀) / 2 : ℝ) : ℂ) • G + (μ₁ : ℂ) • K₁ ω - (μ₀ : ℂ) • K₀ ω) *
        helmholtzBasisComplex M f₀ v₀ bH)
      mfieUnscaledExponentsLiteralDual)
    (hg : ∀ m, Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖) σ)
    (hf : ∀ k, AEStronglyMeasurable (f k) σ) (hdiv : ∀ k, Integrable (divF k) σ)
    (hvec : ∀ m k,
      Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖ * ∫ y, ‖staticGreen x y • f k y‖ ∂σ) σ)
    (hstat_int : ∀ k, ∀ᵐ x ∂σ, ∀ d : Fin 3, ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      Integrable (fun y ↦ staticGreen (x + t • tangentCrossDir (n x) d) y * divF k y) σ)
    (hstat_diff : ∀ k, ∀ᵐ x ∂σ, ∀ d : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ ↦ ∫ y, staticGreen (x + t • tangentCrossDir (n x) d) y * divF k y ∂σ) 0)
    (hp : ∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
        (singleLayerOp σ n ((ω / c₁ : ℝ) : ℂ) (f k) (divF k) x)) σ) ∧
      (∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
        (singleLayerOp σ n ((ω / c₀ : ℝ) : ℂ) (f k) (divF k) x)) σ) ∧
      (∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
        (singleLayerOpExt σ n ((ω / c₁ : ℝ) : ℂ) (f k) (divF k) x)) σ) ∧
      (∀ m k, Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
        (singleLayerOpExt σ n ((ω / c₀ : ℝ) : ℂ) (f k) (divF k) x)) σ)) :
    let Msys : ℝ → Matrix (M.E ⊕ M.E) (M.E ⊕ M.E) ℂ := fun ω ↦
      muellerSystemMatrix ε₀ μ₀ ε₁ μ₁ c₀ c₁ G (K₀ ω) (K₁ ω)
        (singleLayerOpMatrix σ n ((ω / c₀ : ℝ) : ℂ) g f divF)
        (singleLayerOpMatrix σ n ((ω / c₁ : ℝ) : ℂ) g f divF)
    HasBlockScaling2x3
      (fun ω ↦ muellerHelmholtzBasisInv M f₀ v₀ bH * stabilizedMuellerMatrix M c d ω G (Msys ω) *
        muellerHelmholtzBasis M f₀ v₀ bH)
      muellerStabilizedExponents := by
  intro Msys
  have hext := hasBlockScaling2x3_stabilizedMueller_from_blocks_literalDual M f₀ v₀ bH σ n
    ε₀ μ₀ ε₁ μ₁ hc₀ hc₁ hc hd hG hanti K₀ K₁ g f divF h00 h11 hg hf hdiv hvec
  refine hasBlockScaling2x3_congr_eventuallyEq hext ?_
  filter_upwards [hp, self_mem_nhdsWithin] with ω ⟨hp1, hp0, hpe1, hpe0⟩ (hω : 0 < ω)
  dsimp only [Msys]
  rw [muellerSystemMatrix_eq_singleLayerExt n ε₀ μ₀ ε₁ μ₁ hc₀.ne' hc₁.ne' hω.ne' G (K₀ ω) (K₁ ω)
    g f divF hdiv hstat_int hstat_diff hp1 hp0 hpe1 hpe0]

end MuellerBlockScaling

/-! ### Balanced RHS, Conditioning Convergence, and Discrete Stabilized Far Field (`§III.B`) -/

section RhsConditioning

/-- Balanced stabilized Müller right-hand side scaling:
if $\widetilde{\mathbf{D}}^\top \mathbf{u}^{\mathrm{inc}}(\omega)$ has exponent `(0, 0, 1)` in
both electric and magnetic blocks under $\widetilde{D} = [\Lambda\;\mathrm{H}\;\Sigma]$, then
$\mathbf{D}^{-1}\mathbf{P}(\omega)^{-1}\mathbf{G}^{-1}\mathbf{u}^{\mathrm{inc}}(\omega)$ has
balanced exponent `0` in all six Helmholtz blocks as $\omega \to 0^+$. -/
theorem hasVecScaling2x3_stabilizedMuellerRhs_literalDual
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH))
    (uInc : ℝ → (M.E ⊕ M.E → ℂ))
    (hu : HasVecScaling2x3
      (fun ω ↦ (muellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ *ᵥ uInc ω) (fun _ ↦ ![0, 0, 1])) :
    HasVecScaling2x3
      (fun ω ↦ muellerHelmholtzBasisInv M f₀ v₀ bH *ᵥ stabilizedMuellerRhs M c d ω G (uInc ω))
      (fun _ _ ↦ 0) := by
  have hL := isBlockAntiLowerTri3_invGram_literalDual M f₀ v₀ bH hG hanti
  let L := helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
    (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ
  have hGinv : HasVecScaling2x3
      (fun ω ↦ muellerHelmholtzBasisInv M f₀ v₀ bH *ᵥ ((muellerGramMatrix G)⁻¹ *ᵥ uInc ω))
      (fun _ ↦ ![1, 0, 0]) := by
    have h1 := hasVecScaling2x3_const_diagBlockAntiLowerTri_mulVec (L₀ := L) (L₁ := L)
      (block300_eq_zero_of_isBlockAntiLowerTri3 hL) (block301_eq_zero_of_isBlockAntiLowerTri3 hL)
      (block310_eq_zero_of_isBlockAntiLowerTri3 hL) (block300_eq_zero_of_isBlockAntiLowerTri3 hL)
      (block301_eq_zero_of_isBlockAntiLowerTri3 hL) (block310_eq_zero_of_isBlockAntiLowerTri3 hL)
      hu
    have heq : (fun ω ↦ Matrix.fromBlocks L 0 0 L *ᵥ
          ((muellerDualHelmholtzBasis M f₀ v₀ bH)ᵀ *ᵥ uInc ω)) =
        fun ω ↦ muellerHelmholtzBasisInv M f₀ v₀ bH *ᵥ ((muellerGramMatrix G)⁻¹ *ᵥ uInc ω) := by
      ext ω i
      have hL2 : Matrix.fromBlocks L 0 0 L =
          muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerGramMatrix G)⁻¹ *
            (muellerDualHelmholtzBasisInv M f₀ v₀ bH)ᵀ := by
        rw [muellerHelmholtzBasisInv_mul_inv_gram M f₀ v₀ bH hG, muellerDualHelmholtzBasisInv_def,
          Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
        dsimp only [L]; simp
      rw [Matrix.mulVec_mulVec, hL2,
        Matrix.mul_assoc _ (muellerDualHelmholtzBasisInv M f₀ v₀ bH)ᵀ _,
        ← Matrix.transpose_mul, muellerDualHelmholtzBasis_mul_inv, Matrix.transpose_one,
        Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [← heq]; refine h1.mono fun _ i ↦ ?_; fin_cases i <;> simp
  have h2 := hGinv.blockDiag2x3_mulVec (invRightRescaling_diag_exponents hc hd)
  refine hasVecScaling2x3_congr_eventuallyEq (h2.mono fun _ i ↦ ?_) ?_
  · fin_cases i <;> simp
  · filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    have hPinv := muellerHelmholtzBasisInv_mul_inv_muellerRescaling_mul M f₀ v₀ bH
      hc.ne' hd.ne' hω.ne'
    rw [stabilizedMuellerRhs_def]
    calc _ = (muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerRescaling M c d ω)⁻¹ *
            muellerHelmholtzBasis M f₀ v₀ bH) *ᵥ
          (muellerHelmholtzBasisInv M f₀ v₀ bH *ᵥ ((muellerGramMatrix G)⁻¹ *ᵥ uInc ω)) := by
            erw [← hPinv]
      _ = ((muellerHelmholtzBasisInv M f₀ v₀ bH * (muellerRescaling M c d ω)⁻¹) *
            (muellerHelmholtzBasis M f₀ v₀ bH * muellerHelmholtzBasisInv M f₀ v₀ bH)) *ᵥ
          ((muellerGramMatrix G)⁻¹ *ᵥ uInc ω) := by
            rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [muellerHelmholtzBasis_mul_inv, Matrix.mul_one, ← Matrix.mulVec_mulVec]

/-- Low-frequency Euclidean conditioning convergence of the stabilized Müller system
(Section III.B): whenever the stabilized Müller matrix decomposes in Helmholtz coordinates as
$S_0 + R(\omega)$ with invertible static limit $S_0$ and positive-order perturbation
$R(\omega) = \mathcal{O}(\omega^p)$ ($p_{rc,ij} \ge 1$), both the Helmholtz-coordinate system and
the RWG-coordinate stabilized Müller matrix are eventually invertible as $\omega \to 0^+$ and have
bounded, convergent $l_2$-condition numbers. -/
theorem tendsto_l2CondNumber_stabilizedMueller
    (A R : ℝ → Matrix (M.HelmholtzIdx f₀ v₀ ⊕ M.HelmholtzIdx f₀ v₀)
      (M.HelmholtzIdx f₀ v₀ ⊕ M.HelmholtzIdx f₀ v₀) ℂ)
    (S₀ : Matrix (M.HelmholtzIdx f₀ v₀ ⊕ M.HelmholtzIdx f₀ v₀)
      (M.HelmholtzIdx f₀ v₀ ⊕ M.HelmholtzIdx f₀ v₀) ℂ)
    (hS₀ : IsUnit S₀) {p : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℤ}
    (hp : ∀ r c i j, 1 ≤ p r c i j)
    (hR : HasBlockScaling2x3 R p) (hEq : ∀ ω, A ω = S₀ + R ω) :
    (∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (A ω)) ∧
      Filter.Tendsto (fun ω ↦ (A ω).l2CondNumber) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds S₀.l2CondNumber) ∧
      Filter.Tendsto
        (fun ω ↦ (muellerHelmholtzBasis M f₀ v₀ bH * A ω *
          muellerHelmholtzBasisInv M f₀ v₀ bH).l2CondNumber)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (muellerHelmholtzBasis M f₀ v₀ bH * S₀ *
          muellerHelmholtzBasisInv M f₀ v₀ bH).l2CondNumber) := by
  have hAt : Filter.Tendsto A (nhdsWithin 0 (Set.Ioi 0)) (nhds S₀) := hR.tendsto_of_pos hp hEq
  have hC := tendsto_l2CondNumber_of_tendsto_isUnit hAt hS₀
  let D := muellerHelmholtzBasis M f₀ v₀ bH
  let Dinv := muellerHelmholtzBasisInv M f₀ v₀ bH
  have hDUnit : IsUnit (D * S₀ * Dinv) := by
    obtain ⟨S₀Inv, hS₀Inv⟩ := hS₀
    refine ⟨⟨D * S₀ * Dinv, D * S₀Inv.inv * Dinv, ?_, ?_⟩, rfl⟩
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dinv D _, muellerHelmholtzBasisInv_mul_matrix, Matrix.one_mul,
        ← Matrix.mul_assoc S₀ _ _, ← hS₀Inv, S₀Inv.val_inv, Matrix.one_mul,
        muellerHelmholtzBasis_mul_inv]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Dinv D _, muellerHelmholtzBasisInv_mul_matrix, Matrix.one_mul,
        ← Matrix.mul_assoc S₀Inv.inv _ _, ← hS₀Inv, S₀Inv.inv_val, Matrix.one_mul,
        muellerHelmholtzBasis_mul_inv]
  have hDAt : Filter.Tendsto (fun ω ↦ D * A ω * Dinv) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (D * S₀ * Dinv)) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const).continuousAt.tendsto.comp hAt
  exact ⟨hC.1, hC.2, (tendsto_l2CondNumber_of_tendsto_isUnit hDAt hDUnit).2⟩

end RhsConditioning

end WithHelmholtzBasis₂

section MuellerFarField

/-- Discrete stabilized Müller far-field pair evaluated directly from the balanced auxiliary
unknown $\mathbf{v}$ (Section III.B, analogous to ), applying
`discreteStabilizedFarField` to the magnetic and electric components of $\mathbf{v}$. -/
noncomputable def discreteStabilizedMuellerFarField (M : ClosedOrientableSurfaceMesh)
    (σ : Measure Euclid3) (μ₀ ε₀ c₀ d ω : ℝ) (xHat : Euclid3)
    (f : M.E → Euclid3 → Vec3C) (vVec : M.E ⊕ M.E → ℂ) : Vec3C × Vec3C :=
  (discreteStabilizedFarField M σ μ₀ ε₀ c₀ d ω xHat f (vecBlock2 vVec 0),
    discreteStabilizedFarField M σ μ₀ ε₀ c₀ d ω xHat f (vecBlock2 vVec 1))

lemma discreteStabilizedMuellerFarField_def (M : ClosedOrientableSurfaceMesh)
    (σ : Measure Euclid3) (μ₀ ε₀ c₀ d ω : ℝ) (xHat : Euclid3)
    (f : M.E → Euclid3 → Vec3C) (vVec : M.E ⊕ M.E → ℂ) :
    discreteStabilizedMuellerFarField M σ μ₀ ε₀ c₀ d ω xHat f vVec =
      (discreteStabilizedFarField M σ μ₀ ε₀ c₀ d ω xHat f (vecBlock2 vVec 0),
        discreteStabilizedFarField M σ μ₀ ε₀ c₀ d ω xHat f (vecBlock2 vVec 1)) := by rfl

/-- Exact equivalence between `discreteStabilizedMuellerFarField` (in terms of $\mathbf{v}$) and
componentwise `unextractedFarField` (in terms of $\mathbf{u} = \mathbf{P}(\omega)\mathbf{v}$)
whenever the solenoidal projections of both surface currents have zero surface mean. -/
theorem discreteStabilizedMuellerFarField_eq_unextracted (M : ClosedOrientableSurfaceMesh)
    (σ : Measure Euclid3) (μ₀ ε₀ c₀ d ω : ℝ) (xHat : Euclid3)
    (f : M.E → Euclid3 → Vec3C) (vVec : M.E ⊕ M.E → ℂ)
    (hf : ∀ n, Integrable (f n) σ)
    (hmean₀ : ∫ y, rwgExpansion f (vecBlock2 (muellerSolenoidalProjector M *ᵥ vVec) 0) y ∂σ = 0)
    (hmean₁ : ∫ y, rwgExpansion f (vecBlock2 (muellerSolenoidalProjector M *ᵥ vVec) 1) y ∂σ = 0) :
    discreteStabilizedMuellerFarField M σ μ₀ ε₀ c₀ d ω xHat f vVec =
      (unextractedFarField σ μ₀ ε₀ ω xHat
          (rwgExpansion f (vecBlock2 (muellerRescaling M c₀ d ω *ᵥ vVec) 0)),
        unextractedFarField σ μ₀ ε₀ ω xHat
          (rwgExpansion f (vecBlock2 (muellerRescaling M c₀ d ω *ᵥ vVec) 1))) := by
  rw [muellerSolenoidalProjector_def, vecBlock2_fromBlocks_mulVec] at hmean₀ hmean₁
  dsimp only at hmean₀ hmean₁
  rw [discreteStabilizedMuellerFarField_def, muellerRescaling_def,
    vecBlock2_fromBlocks_mulVec, vecBlock2_fromBlocks_mulVec]
  dsimp only
  rw [discreteStabilizedFarField_eq_unextracted M σ μ₀ ε₀ c₀ d ω xHat f (vecBlock2 vVec 0) hf
      hmean₀,
    discreteStabilizedFarField_eq_unextracted M σ μ₀ ε₀ c₀ d ω xHat f (vecBlock2 vVec 1) hf
      hmean₁]

end MuellerFarField

end Papers.arxiv_2608_08314
