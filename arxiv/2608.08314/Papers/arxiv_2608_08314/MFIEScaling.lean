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

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Stabilized MFIE Scaling, Conditioning Convergence, and Discrete Far Field

Formalization of the stabilized MFIE equation, three-block
Helmholtz scaling theorems, balanced right-hand side scaling, low-frequency $l_2$
conditioning convergence, and the discrete stabilized far-field equivalence in Section II.B of
Chien V. Le and Kristof Cools, *Suppressing
Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE, Müller, and Multitrace
Müller Integral Equations* (`arXiv:2608.08314v1`).

## Main declarations

* `Papers.arxiv_2608_08314.stabilizedMFIEMatrix`, `Papers.arxiv_2608_08314.stabilizedMFIERhs`,
  `Papers.arxiv_2608_08314.stabilizedMFIE_mulVec_iff`.
* `Papers.arxiv_2608_08314.mfieUnscaledExponentsLiteralDual`,
  `Papers.arxiv_2608_08314.mfieUnscaledExponentsReordered`,
  `Papers.arxiv_2608_08314.mfieTransformedExponents`,
  `Papers.arxiv_2608_08314.mfieStabilizedExponents`.
* `Papers.arxiv_2608_08314.hasBlockScaling3_transformedMFIE_literalDual`,
  `Papers.arxiv_2608_08314.hasBlockScaling3_stabilizedMFIE_literalDual`,
  `Papers.arxiv_2608_08314.hasBlockScaling3_stabilizedMFIE_reorderedDual`,
  `Papers.arxiv_2608_08314.hasVecScaling3_stabilizedMFIERhs_literalDual`,
  `Papers.arxiv_2608_08314.tendsto_l2CondNumber_stabilizedMFIE`,
  `Papers.arxiv_2608_08314.discreteStabilizedFarField`,
  `Papers.arxiv_2608_08314.discreteStabilizedFarField_eq_unextracted`.

## Source correspondence

* `arXiv_qHP_MFIE_Mueller.tex`:
  * Section II.B (, ,
    , ,
    , , lines 297–390).
-/

public section

namespace Papers.arxiv_2608_08314

open Asymptotics BoundaryElement Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Stabilized MFIE Formulation and Equivalence (`§II.B`) -/

section StabilizedMFIE

/-- Stabilized MFIE system matrix:
$\tfrac{1}{2} I - P(\omega)^{-1} G^{-1} K(\omega) P(\omega)$. -/
noncomputable def stabilizedMFIEMatrix (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ)
    (G K : Matrix M.E M.E ℂ) : Matrix M.E M.E ℂ :=
  (1 / 2 : ℂ) • (1 : Matrix M.E M.E ℂ) -
    (mfieRightRescaling M c₀ d ω)⁻¹ * G⁻¹ * K * mfieRightRescaling M c₀ d ω

/-- Definitional expansion of `stabilizedMFIEMatrix`. -/
lemma stabilizedMFIEMatrix_def (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ)
    (G K : Matrix M.E M.E ℂ) :
    stabilizedMFIEMatrix M c₀ d ω G K =
      (1 / 2 : ℂ) • (1 : Matrix M.E M.E ℂ) -
        (mfieRightRescaling M c₀ d ω)⁻¹ * G⁻¹ * K * mfieRightRescaling M c₀ d ω := by rfl

/-- Factorization identity:
`stabilizedMFIEMatrix M c₀ d ω G K = P(ω)⁻¹ * G⁻¹ * mfieSystemMatrix G K * P(ω)`. -/
theorem stabilizedMFIEMatrix_eq_inv_mul_system_mul (M : ClosedOrientableSurfaceMesh) {c₀ d ω : ℝ}
    (hc₀ : c₀ ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0)
    {G : Matrix M.E M.E ℂ} (hG : IsUnit G) (K : Matrix M.E M.E ℂ) :
    stabilizedMFIEMatrix M c₀ d ω G K =
      (mfieRightRescaling M c₀ d ω)⁻¹ * G⁻¹ * mfieSystemMatrix G K *
        mfieRightRescaling M c₀ d ω := by
  have hP := isUnit_mfieRightRescaling M hc₀ hd hω
  have hPdet : IsUnit (mfieRightRescaling M c₀ d ω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  rw [stabilizedMFIEMatrix_def, mfieSystemMatrix_def, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc (mfieRightRescaling M c₀ d ω)⁻¹ G⁻¹ G,
    Matrix.nonsing_inv_mul _ hGdet, Matrix.mul_one, Matrix.nonsing_inv_mul _ hPdet]

/-- Stabilized MFIE right-hand side vector $P(\omega)^{-1} G^{-1}
\mathbf{h}^{\mathrm{inc}}(\omega)$. -/
noncomputable def stabilizedMFIERhs (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ)
    (G : Matrix M.E M.E ℂ) (h : M.E → ℂ) : M.E → ℂ :=
  (mfieRightRescaling M c₀ d ω)⁻¹ *ᵥ (G⁻¹ *ᵥ h)

/-- Definitional expansion of `stabilizedMFIERhs`. -/
lemma stabilizedMFIERhs_def (M : ClosedOrientableSurfaceMesh) (c₀ d ω : ℝ)
    (G : Matrix M.E M.E ℂ) (h : M.E → ℂ) :
    stabilizedMFIERhs M c₀ d ω G h = (mfieRightRescaling M c₀ d ω)⁻¹ *ᵥ (G⁻¹ *ᵥ h) := by rfl

/-- Exact equivalence between the stabilized MFIE and the mixed
MFIE: for `c₀ ≠ 0`, `d ≠ 0`, `ω ≠ 0`, `IsUnit G`, and
`j = P(ω) i`, `stabilizedMFIEMatrix *ᵥ i = stabilizedMFIERhs` iff `mfieSystemMatrix *ᵥ j = h`. -/
theorem stabilizedMFIE_mulVec_iff (M : ClosedOrientableSurfaceMesh) {c₀ d ω : ℝ}
    (hc₀ : c₀ ≠ 0) (hd : d ≠ 0) (hω : ω ≠ 0) {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (K : Matrix M.E M.E ℂ) (i h : M.E → ℂ) :
    stabilizedMFIEMatrix M c₀ d ω G K *ᵥ i = stabilizedMFIERhs M c₀ d ω G h ↔
      mfieSystemMatrix G K *ᵥ (mfieRightRescaling M c₀ d ω *ᵥ i) = h := by
  let P := mfieRightRescaling M c₀ d ω
  have hP : IsUnit P := isUnit_mfieRightRescaling M hc₀ hd hω
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  rw [stabilizedMFIEMatrix_eq_inv_mul_system_mul M hc₀ hd hω hG K, stabilizedMFIERhs_def]
  change (P⁻¹ * G⁻¹ * mfieSystemMatrix G K * P) *ᵥ i = P⁻¹ *ᵥ (G⁻¹ *ᵥ h) ↔
    mfieSystemMatrix G K *ᵥ (P *ᵥ i) = h
  constructor
  · intro heq
    have hmul := congrArg (fun v ↦ G *ᵥ (P *ᵥ v)) heq
    have hlhs : G *ᵥ (P *ᵥ ((P⁻¹ * G⁻¹ * mfieSystemMatrix G K * P) *ᵥ i)) =
        mfieSystemMatrix G K *ᵥ (P *ᵥ i) := by
      calc G *ᵥ (P *ᵥ ((P⁻¹ * G⁻¹ * mfieSystemMatrix G K * P) *ᵥ i))
          = (((G * P) * P⁻¹) * G⁻¹ * mfieSystemMatrix G K * P) *ᵥ i := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (mfieSystemMatrix G K * P) *ᵥ i := by
              rw [Matrix.mul_assoc G P P⁻¹, Matrix.mul_nonsing_inv _ hPdet, Matrix.mul_one,
                Matrix.mul_nonsing_inv _ hGdet, Matrix.one_mul]
        _ = mfieSystemMatrix G K *ᵥ (P *ᵥ i) := by rw [← Matrix.mulVec_mulVec]
    have hrhs : G *ᵥ (P *ᵥ (P⁻¹ *ᵥ (G⁻¹ *ᵥ h))) = h := by
      calc G *ᵥ (P *ᵥ (P⁻¹ *ᵥ (G⁻¹ *ᵥ h)))
          = ((G * P * P⁻¹) * G⁻¹) *ᵥ h := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = h := by
              rw [Matrix.mul_assoc G P P⁻¹, Matrix.mul_nonsing_inv _ hPdet, Matrix.mul_one,
                Matrix.mul_nonsing_inv _ hGdet, Matrix.one_mulVec]
    exact hlhs.symm.trans (hmul.trans hrhs)
  · intro heq
    have hlhs : (P⁻¹ * G⁻¹ * mfieSystemMatrix G K * P) *ᵥ i =
        (P⁻¹ * G⁻¹) *ᵥ (mfieSystemMatrix G K *ᵥ (P *ᵥ i)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hlhs, heq, ← Matrix.mulVec_mulVec]

/-- Mirror-ordered unstabilized MFIE block scaling exponents under literal
$\widetilde{D} = [\Lambda\;\mathrm{H}\;\Sigma]$:
row 0 ($\widetilde{\Lambda}$) has `(0, 0, 0)`, row 1 ($\widetilde{\mathrm{H}}$) has `(0, 0, 2)`,
row 2 ($\widetilde{\Sigma}$) has `(0, 2, 2)`. -/
def mfieUnscaledExponentsLiteralDual : Fin 3 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![0, 0, 2], ![0, 2, 2]]

/-- Definitional expansion of `mfieUnscaledExponentsLiteralDual`. -/
lemma mfieUnscaledExponentsLiteralDual_def :
    mfieUnscaledExponentsLiteralDual = ![![0, 0, 0], ![0, 0, 2], ![0, 2, 2]] := by rfl

/-- Entrywise evaluation of `mfieUnscaledExponentsLiteralDual`. -/
@[simp, grind =]
theorem mfieUnscaledExponentsLiteralDual_apply (i j : Fin 3) :
    mfieUnscaledExponentsLiteralDual i j = ![![0, 0, 0], ![0, 0, 2], ![0, 2, 2]] i j := by rfl

/-- Literal paper  block scaling exponents (obtained under reordered
$\widetilde{D}_{\mathrm{ord}} = [\Sigma\;\mathrm{H}\;\Lambda]$):
`![![0, 2, 2], ![0, 0, 2], ![0, 0, 0]]`. -/
def mfieUnscaledExponentsReordered : Fin 3 → Fin 3 → ℤ :=
  ![![0, 2, 2], ![0, 0, 2], ![0, 0, 0]]

/-- Definitional expansion of `mfieUnscaledExponentsReordered`. -/
lemma mfieUnscaledExponentsReordered_def :
    mfieUnscaledExponentsReordered = ![![0, 2, 2], ![0, 0, 2], ![0, 0, 0]] := by rfl

/-- Entrywise evaluation of `mfieUnscaledExponentsReordered`. -/
@[simp, grind =]
theorem mfieUnscaledExponentsReordered_apply (i j : Fin 3) :
    mfieUnscaledExponentsReordered i j = ![![0, 2, 2], ![0, 0, 2], ![0, 0, 0]] i j := by rfl

/-- Exponent matrix for :
`![![1, 2, 2], ![1, 0, 2], ![1, 0, 0]]`. -/
def mfieTransformedExponents : Fin 3 → Fin 3 → ℤ :=
  ![![1, 2, 2], ![1, 0, 2], ![1, 0, 0]]

/-- Definitional expansion of `mfieTransformedExponents`. -/
lemma mfieTransformedExponents_def :
    mfieTransformedExponents = ![![1, 2, 2], ![1, 0, 2], ![1, 0, 0]] := by rfl

/-- Entrywise evaluation of `mfieTransformedExponents`. -/
@[simp, grind =]
theorem mfieTransformedExponents_apply (i j : Fin 3) :
    mfieTransformedExponents i j = ![![1, 2, 2], ![1, 0, 2], ![1, 0, 0]] i j := by rfl

/-- Exponent matrix for the stabilized MFIE:
`![![0, 1, 1], ![1, 0, 2], ![1, 0, 0]]`. -/
def mfieStabilizedExponents : Fin 3 → Fin 3 → ℤ :=
  ![![0, 1, 1], ![1, 0, 2], ![1, 0, 0]]

/-- Definitional expansion of `mfieStabilizedExponents`. -/
lemma mfieStabilizedExponents_def :
    mfieStabilizedExponents = ![![0, 1, 1], ![1, 0, 2], ![1, 0, 0]] := by rfl

/-- Entrywise evaluation of `mfieStabilizedExponents`. -/
@[simp, grind =]
theorem mfieStabilizedExponents_apply (i j : Fin 3) :
    mfieStabilizedExponents i j = ![![0, 1, 1], ![1, 0, 2], ![1, 0, 0]] i j := by rfl

private lemma imagFreqFactor_isBigO (c₀ d : ℝ) :
    (fun ω : ℝ ↦ Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω : ℝ ↦ ω ^ (1 : ℤ) := by
  refine Asymptotics.IsBigO.of_bound (|c₀⁻¹ * d|) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [zpow_one, Real.norm_eq_abs, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul,
    Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_inv, abs_mul (c₀⁻¹) d]
  exact le_of_eq (by ring)

private lemma inv_imagFreqFactor_isBigO {c₀ d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) :
    (fun ω : ℝ ↦ (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω : ℝ ↦ ω ^ (-1 : ℤ) := by
  refine Asymptotics.IsBigO.of_bound (c₀ * d⁻¹) ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  rw [zpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr hω.le), norm_inv, Complex.norm_mul,
    Complex.norm_mul, Complex.norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hω.le,
    Real.norm_of_nonneg hc₀.le, Real.norm_of_nonneg hd.le]
  exact le_of_eq (by field_simp [hc₀.ne', hd.ne', hω.ne'])

private lemma one_isBigO_zpow_zero :
    (fun _ : ℝ ↦ (1 : ℂ)) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω ^ (0 : ℤ) := by
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp

private lemma rightRescaling_diag_exponents (c₀ d : ℝ) (i : Fin 3) :
    (fun ω : ℝ ↦ match i with
      | 0 => Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)
      | 1 => (1 : ℂ)
      | 2 => (1 : ℂ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω : ℝ ↦ ω ^ (match i with | 0 => (1 : ℤ) | 1 => 0 | 2 => 0) := by
  fin_cases i
  · exact imagFreqFactor_isBigO c₀ d
  · exact one_isBigO_zpow_zero
  · exact one_isBigO_zpow_zero

private lemma invRightRescaling_diag_exponents {c₀ d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (i : Fin 3) :
    (fun ω : ℝ ↦ match i with
      | 0 => (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹
      | 1 => (1 : ℂ)
      | 2 => (1 : ℂ)) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω : ℝ ↦ ω ^ (match i with | 0 => (-1 : ℤ) | 1 => 0 | 2 => 0) := by
  fin_cases i
  · exact inv_imagFreqFactor_isBigO hc₀ hd
  · exact one_isBigO_zpow_zero
  · exact one_isBigO_zpow_zero

private lemma hasBlockScaling3_congr_eventuallyEq {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    {A B : ℝ → Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} {p : Fin 3 → Fin 3 → ℤ}
    (hA : HasBlockScaling3 A p)
    (heq : ∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), A ω = B ω) :
    HasBlockScaling3 B p := by
  rw [hasBlockScaling3_iff] at hA ⊢
  intro i j
  refine (hA i j).congr' ?_ Filter.EventuallyEq.rfl
  exact heq.mono fun ω hω ↦ by dsimp only; rw [hω]

private lemma hasVecScaling3_congr_eventuallyEq {α₁ α₂ α₃ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃]
    {u v : ℝ → (α₁ ⊕ α₂ ⊕ α₃ → ℂ)} {p : Fin 3 → ℤ}
    (hu : HasVecScaling3 u p)
    (heq : ∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), u ω = v ω) :
    HasVecScaling3 v p := by
  rw [hasVecScaling3_iff] at hu ⊢
  intro i
  refine (hu i).congr' ?_ Filter.EventuallyEq.rfl
  exact heq.mono fun ω hω ↦ by dsimp only; rw [hω]

private lemma block300_eq_zero_of_isBlockAntiLowerTri3 {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} (hL : IsBlockAntiLowerTri3 L) :
    block300 L = 0 := by
  ext i j; rw [block300_apply, Matrix.zero_apply]; exact hL.apply₁₁ i j

private lemma block301_eq_zero_of_isBlockAntiLowerTri3 {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} (hL : IsBlockAntiLowerTri3 L) :
    block301 L = 0 := by
  ext i j; rw [block301_apply, Matrix.zero_apply]; exact hL.apply₁₂ i j

private lemma block310_eq_zero_of_isBlockAntiLowerTri3 {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} (hL : IsBlockAntiLowerTri3 L) :
    block310 L = 0 := by
  ext i j; rw [block310_apply, Matrix.zero_apply]; exact hL.apply₂₁ i j

private lemma block301_eq_zero_of_isBlockLowerTri3 {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} (hL : IsBlockLowerTri3 L) :
    block301 L = 0 := by
  ext i j; rw [block301_apply, Matrix.zero_apply]; exact hL.apply₁₂ i j

private lemma block302_eq_zero_of_isBlockLowerTri3 {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} (hL : IsBlockLowerTri3 L) :
    block302 L = 0 := by
  ext i j; rw [block302_apply, Matrix.zero_apply]; exact hL.apply₁₃ i j

private lemma block312_eq_zero_of_isBlockLowerTri3 {α₁ α₂ α₃ β₁ β₂ β₃ : Type*}
    {L : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ} (hL : IsBlockLowerTri3 L) :
    block312 L = 0 := by
  ext i j; rw [block312_apply, Matrix.zero_apply]; exact hL.apply₂₃ i j

/-- Block scaling of the Gram-inverted transformed MFIE
under the literal dual basis $\widetilde{D} = [\Lambda\;\mathrm{H}\;\Sigma]$:
given `HasBlockScaling3` of $\widetilde{D}^\top M_{\mathrm{MFIE}}(\omega) D$ with exponents
`mfieUnscaledExponentsLiteralDual`, left multiplication by `IsBlockAntiLowerTri3`
$D^{-1} G^{-1} \widetilde{D}^{-\top}$ and right multiplication by $P(\omega)$ yields the exact
target exponent matrix `mfieTransformedExponents`. -/
theorem hasBlockScaling3_transformedMFIE_literalDual (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    {c₀ d : ℝ} {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH))
    (A : ℝ → Matrix M.E M.E ℂ)
    (hA : HasBlockScaling3
      (fun ω ↦ (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * A ω * helmholtzBasisComplex M f₀ v₀ bH)
      mfieUnscaledExponentsLiteralDual) :
    HasBlockScaling3
      (fun ω ↦ helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * A ω *
        mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH)
      mfieTransformedExponents := by
  have hL := isBlockAntiLowerTri3_invGram_literalDual M f₀ v₀ bH hG hanti
  have h1 := hA.mul_blockDiag3 (rightRescaling_diag_exponents c₀ d)
  let L := helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
    (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ
  have h2 := h1.const_blockAntiLowerTri_mul (block300_eq_zero_of_isBlockAntiLowerTri3 hL)
    (block301_eq_zero_of_isBlockAntiLowerTri3 hL) (block310_eq_zero_of_isBlockAntiLowerTri3 hL)
  have hcongr : (fun ω ↦ L *
        (((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * A ω * helmholtzBasisComplex M f₀ v₀ bH) *
          blockDiag3 (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) 1 1)) =
      fun ω ↦ helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * A ω *
        mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH := by
    ext ω i j
    have hP := helmholtzBasisInv_mul_mfieRightRescaling_mul M f₀ v₀ bH c₀ d ω
    have hmul :
        L * (((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * A ω * helmholtzBasisComplex M f₀ v₀ bH) *
            blockDiag3 (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) 1 1) =
          helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * A ω *
            mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH := by
      calc L * (((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * A ω *
              helmholtzBasisComplex M f₀ v₀ bH) *
              blockDiag3 (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) 1 1)
          = helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
              ((dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ *
                (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ) * A ω *
              (helmholtzBasisComplex M f₀ v₀ bH *
                (helmholtzBasisInvComplex M f₀ v₀ bH * mfieRightRescaling M c₀ d ω *
                  helmholtzBasisComplex M f₀ v₀ bH)) := by
              rw [hP]
              simp only [L, Matrix.mul_assoc]
        _ = helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * A ω *
              ((helmholtzBasisComplex M f₀ v₀ bH * helmholtzBasisInvComplex M f₀ v₀ bH) *
                mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH) := by
              rw [← Matrix.transpose_mul, dualHelmholtzBasisComplex_mul_inv,
                Matrix.transpose_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * A ω *
              mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH := by
              rw [helmholtzBasisComplex_mul_inv, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
    exact congrFun (congrFun hmul i) j
  rw [← hcongr]
  refine h2.mono fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [mfieUnscaledExponentsLiteralDual, mfieTransformedExponents]

/-- Full stabilized MFIE block scaling (, lines 365–371) under literal
$\widetilde{D} = [\Lambda\;\mathrm{H}\;\Sigma]$:
$D^{-1} P(\omega)^{-1} G^{-1} A(\omega) P(\omega) D = \mathcal{O}\begin{pmatrix} 1 & \omega & \omega
\\ \omega & 1 & \omega^2 \\ \omega & 1 & 1 \end{pmatrix}$. -/
theorem hasBlockScaling3_stabilizedMFIE_literalDual (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    {c₀ d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH))
    (A : ℝ → Matrix M.E M.E ℂ)
    (hA : HasBlockScaling3
      (fun ω ↦ (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * A ω * helmholtzBasisComplex M f₀ v₀ bH)
      mfieUnscaledExponentsLiteralDual) :
    HasBlockScaling3
      (fun ω ↦ helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c₀ d ω)⁻¹ *
        G⁻¹ * A ω * mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH)
      mfieStabilizedExponents := by
  have htr := hasBlockScaling3_transformedMFIE_literalDual M f₀ v₀ bH hG hanti A hA (c₀ := c₀)
    (d := d)
  have hleft := htr.blockDiag3_mul (invRightRescaling_diag_exponents hc₀ hd)
  refine hasBlockScaling3_congr_eventuallyEq (hleft.mono fun i j ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;> simp [mfieTransformedExponents, mfieStabilizedExponents]
  · filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    have hPinv := helmholtzBasisInv_mul_inv_mfieRightRescaling_mul M f₀ v₀ bH hc₀.ne' hd.ne' hω.ne'
    calc blockDiag3 (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ 1 1 *
            (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * A ω * mfieRightRescaling M c₀ d ω *
              helmholtzBasisComplex M f₀ v₀ bH)
        = (helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c₀ d ω)⁻¹ *
            (helmholtzBasisComplex M f₀ v₀ bH * helmholtzBasisInvComplex M f₀ v₀ bH)) *
            G⁻¹ * A ω * mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH := by
            rw [← hPinv]
            simp only [Matrix.mul_assoc]
      _ = helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c₀ d ω)⁻¹ *
            G⁻¹ * A ω * mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH := by
            rw [helmholtzBasisComplex_mul_inv, Matrix.mul_one]

/-- Full stabilized MFIE block scaling under the reordered dual
basis $\widetilde{D}_{\mathrm{ord}} = [\Sigma\;\mathrm{H}\;\Lambda]$, where the unstabilized
matrix has literal  exponents `![![0, 2, 2], ![0, 0, 2], ![0, 0, 0]]`. -/
theorem hasBlockScaling3_stabilizedMFIE_reorderedDual (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    {c₀ d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH))
    (A : ℝ → Matrix M.E M.E ℂ)
    (hA : HasBlockScaling3
      (fun ω ↦ (reorderedDualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * A ω *
        helmholtzBasisComplex M f₀ v₀ bH)
      mfieUnscaledExponentsReordered) :
    HasBlockScaling3
      (fun ω ↦ helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c₀ d ω)⁻¹ *
        G⁻¹ * A ω * mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH)
      mfieStabilizedExponents := by
  have hL := isBlockLowerTri3_invGram_reorderedDual M f₀ v₀ bH hG hanti
  have h1 := hA.mul_blockDiag3 (rightRescaling_diag_exponents c₀ d)
  let L := helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
    (reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ
  have h2 := h1.const_blockLowerTri_mul (block301_eq_zero_of_isBlockLowerTri3 hL)
    (block302_eq_zero_of_isBlockLowerTri3 hL) (block312_eq_zero_of_isBlockLowerTri3 hL)
  have htr : HasBlockScaling3
      (fun ω ↦ helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * A ω *
        mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH)
      mfieTransformedExponents := by
    have hcongr : (fun ω ↦ L *
          (((reorderedDualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * A ω *
            helmholtzBasisComplex M f₀ v₀ bH) *
            blockDiag3 (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) 1 1)) =
        fun ω ↦ helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * A ω *
          mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH := by
      ext ω i j
      have hP := helmholtzBasisInv_mul_mfieRightRescaling_mul M f₀ v₀ bH c₀ d ω
      have hmul :
          L * (((reorderedDualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * A ω *
              helmholtzBasisComplex M f₀ v₀ bH) *
              blockDiag3 (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) 1 1) =
            helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * A ω *
              mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH := by
        calc L * (((reorderedDualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * A ω *
                helmholtzBasisComplex M f₀ v₀ bH) *
                blockDiag3 (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) 1 1)
            = helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
                ((reorderedDualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ *
                  (reorderedDualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ) * A ω *
                (helmholtzBasisComplex M f₀ v₀ bH *
                  (helmholtzBasisInvComplex M f₀ v₀ bH * mfieRightRescaling M c₀ d ω *
                    helmholtzBasisComplex M f₀ v₀ bH)) := by
                rw [hP]
                simp only [L, Matrix.mul_assoc]
          _ = helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * A ω *
                ((helmholtzBasisComplex M f₀ v₀ bH * helmholtzBasisInvComplex M f₀ v₀ bH) *
                  mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH) := by
                rw [← Matrix.transpose_mul, reorderedDualHelmholtzBasisComplex_mul_inv,
                  Matrix.transpose_one, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
          _ = helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * A ω *
                mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH := by
                rw [helmholtzBasisComplex_mul_inv, Matrix.one_mul]
                simp only [Matrix.mul_assoc]
      exact congrFun (congrFun hmul i) j
    rw [← hcongr]
    refine h2.mono fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [mfieUnscaledExponentsReordered, mfieTransformedExponents]
  have hleft := htr.blockDiag3_mul (invRightRescaling_diag_exponents hc₀ hd)
  refine hasBlockScaling3_congr_eventuallyEq (hleft.mono fun i j ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;> simp [mfieTransformedExponents, mfieStabilizedExponents]
  · filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    have hPinv := helmholtzBasisInv_mul_inv_mfieRightRescaling_mul M f₀ v₀ bH hc₀.ne' hd.ne' hω.ne'
    calc blockDiag3 (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ 1 1 *
            (helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ * A ω * mfieRightRescaling M c₀ d ω *
              helmholtzBasisComplex M f₀ v₀ bH)
        = (helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c₀ d ω)⁻¹ *
            (helmholtzBasisComplex M f₀ v₀ bH * helmholtzBasisInvComplex M f₀ v₀ bH)) *
            G⁻¹ * A ω * mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH := by
            rw [← hPinv]
            simp only [Matrix.mul_assoc]
      _ = helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c₀ d ω)⁻¹ *
            G⁻¹ * A ω * mfieRightRescaling M c₀ d ω * helmholtzBasisComplex M f₀ v₀ bH := by
            rw [helmholtzBasisComplex_mul_inv, Matrix.mul_one]

/-- Balanced stabilized MFIE right-hand side scaling (, line 375):
if $\widetilde{D}^\top \mathbf{h}^{\mathrm{inc}}(\omega)$ has exponent `(0, 0, 1)` under
$\widetilde{D} = [\Lambda\;\mathrm{H}\;\Sigma]$, then
$D^{-1} P(\omega)^{-1} G^{-1} \mathbf{h}^{\mathrm{inc}}(\omega)$ has balanced exponent `(0, 0, 0)`
as $\omega \to 0^+$. -/
theorem hasVecScaling3_stabilizedMFIERhs_literalDual (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    {c₀ d : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) {G : Matrix M.E M.E ℂ} (hG : IsUnit G)
    (hanti : IsBlockAntiUpperTri3
      ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ * G * helmholtzBasisComplex M f₀ v₀ bH))
    (hInc : ℝ → M.E → ℂ)
    (hh : HasVecScaling3 (fun ω ↦ (dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ *ᵥ hInc ω) ![0, 0, 1]) :
    HasVecScaling3
      (fun ω ↦ helmholtzBasisInvComplex M f₀ v₀ bH *ᵥ stabilizedMFIERhs M c₀ d ω G (hInc ω))
      (fun _ ↦ 0) := by
  have hL := isBlockAntiLowerTri3_invGram_literalDual M f₀ v₀ bH hG hanti
  let L := helmholtzBasisInvComplex M f₀ v₀ bH * G⁻¹ *
    (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ
  have hGinv : HasVecScaling3
      (fun ω ↦ helmholtzBasisInvComplex M f₀ v₀ bH *ᵥ (G⁻¹ *ᵥ hInc ω)) ![1, 0, 0] := by
    have h1 := hh.const_blockAntiLowerTri_mulVec
      (block300_eq_zero_of_isBlockAntiLowerTri3 hL)
      (block301_eq_zero_of_isBlockAntiLowerTri3 hL)
      (block310_eq_zero_of_isBlockAntiLowerTri3 hL)
    have heq : (fun ω ↦ L *ᵥ ((dualHelmholtzBasisComplex M f₀ v₀ bH)ᵀ *ᵥ hInc ω)) =
        fun ω ↦ helmholtzBasisInvComplex M f₀ v₀ bH *ᵥ (G⁻¹ *ᵥ hInc ω) := by
      ext ω i
      rw [Matrix.mulVec_mulVec]
      simp only [L]
      rw [Matrix.mul_assoc _ (dualHelmholtzBasisInvComplex M f₀ v₀ bH)ᵀ _,
        ← Matrix.transpose_mul, dualHelmholtzBasisComplex_mul_inv, Matrix.transpose_one,
        Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [← heq]
    refine h1.mono fun i ↦ ?_
    fin_cases i <;> simp
  have h2 := hGinv.blockDiag3_mulVec (invRightRescaling_diag_exponents hc₀ hd)
  refine hasVecScaling3_congr_eventuallyEq (h2.mono fun i ↦ ?_) ?_
  · fin_cases i <;> simp
  · filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
    have hPinv := helmholtzBasisInv_mul_inv_mfieRightRescaling_mul M f₀ v₀ bH hc₀.ne' hd.ne' hω.ne'
    rw [stabilizedMFIERhs_def]
    calc blockDiag3 (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ))⁻¹ 1 1 *ᵥ
            (helmholtzBasisInvComplex M f₀ v₀ bH *ᵥ (G⁻¹ *ᵥ hInc ω))
        = (helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c₀ d ω)⁻¹ *
            helmholtzBasisComplex M f₀ v₀ bH) *ᵥ
            (helmholtzBasisInvComplex M f₀ v₀ bH *ᵥ (G⁻¹ *ᵥ hInc ω)) := by rw [← hPinv]
      _ = ((helmholtzBasisInvComplex M f₀ v₀ bH * (mfieRightRescaling M c₀ d ω)⁻¹) *
            (helmholtzBasisComplex M f₀ v₀ bH * helmholtzBasisInvComplex M f₀ v₀ bH)) *ᵥ
            (G⁻¹ *ᵥ hInc ω) := by
            rw [Matrix.mulVec_mulVec]
            simp only [Matrix.mul_assoc]
      _ = helmholtzBasisInvComplex M f₀ v₀ bH *ᵥ
            ((mfieRightRescaling M c₀ d ω)⁻¹ *ᵥ (G⁻¹ *ᵥ hInc ω)) := by
            rw [helmholtzBasisComplex_mul_inv, Matrix.mul_one, ← Matrix.mulVec_mulVec]

/-- Low-frequency Euclidean conditioning convergence of the stabilized MFIE
(Section II.B, line 377):
whenever the stabilized MFIE matrix decomposes in Helmholtz coordinates as $S_0 + R(\omega)$ with
invertible static limit $S_0$ and positive-order perturbation $R(\omega) = \mathcal{O}(\omega^p)$
($p_{ij} \ge 1$), both the Helmholtz-coordinate system and the RWG-coordinate stabilized MFIE
matrix are eventually invertible as $\omega \to 0^+$ and have bounded, convergent $l_2$-condition
numbers. -/
theorem tendsto_l2CondNumber_stabilizedMFIE (M : ClosedOrientableSurfaceMesh)
    (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (A R : ℝ → Matrix (M.HelmholtzIdx f₀ v₀) (M.HelmholtzIdx f₀ v₀) ℂ)
    (S₀ : Matrix (M.HelmholtzIdx f₀ v₀) (M.HelmholtzIdx f₀ v₀) ℂ)
    (hS₀ : IsUnit S₀) {p : Fin 3 → Fin 3 → ℤ} (hp : ∀ i j, 1 ≤ p i j)
    (hR : HasBlockScaling3 R p) (hEq : ∀ ω, A ω = S₀ + R ω) :
    (∀ᶠ ω in nhdsWithin (0 : ℝ) (Set.Ioi 0), IsUnit (A ω)) ∧
      Filter.Tendsto (fun ω ↦ (A ω).l2CondNumber) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds S₀.l2CondNumber) ∧
      Filter.Tendsto (fun ω ↦ (helmholtzBasisComplex M f₀ v₀ bH * A ω *
          helmholtzBasisInvComplex M f₀ v₀ bH).l2CondNumber) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (helmholtzBasisComplex M f₀ v₀ bH * S₀ *
          helmholtzBasisInvComplex M f₀ v₀ bH).l2CondNumber) := by
  have hAt : Filter.Tendsto A (nhdsWithin 0 (Set.Ioi 0)) (nhds S₀) := hR.tendsto_of_pos hp hEq
  have hC := tendsto_l2CondNumber_of_tendsto_isUnit hAt hS₀
  let D : Matrix M.E (M.HelmholtzIdx f₀ v₀) ℂ := helmholtzBasisComplex M f₀ v₀ bH
  let Dinv : Matrix (M.HelmholtzIdx f₀ v₀) M.E ℂ := helmholtzBasisInvComplex M f₀ v₀ bH
  have hDUnit : IsUnit (D * S₀ * Dinv) := by
    obtain ⟨S₀Inv, hS₀Inv⟩ := hS₀
    refine ⟨⟨D * S₀ * Dinv, D * S₀Inv.inv * Dinv, ?_, ?_⟩, rfl⟩
    · calc (D * S₀ * Dinv) * (D * S₀Inv.inv * Dinv)
          = D * S₀ * ((Dinv * D) * S₀Inv.inv) * Dinv := by simp only [Matrix.mul_assoc]
        _ = D * (S₀ * S₀Inv.inv) * Dinv := by
            rw [helmholtzBasisInvComplex_mul_matrix, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = D * Dinv := by rw [← hS₀Inv, S₀Inv.val_inv, Matrix.mul_one]
        _ = 1 := helmholtzBasisComplex_mul_inv M f₀ v₀ bH
    · calc (D * S₀Inv.inv * Dinv) * (D * S₀ * Dinv)
          = D * S₀Inv.inv * ((Dinv * D) * S₀) * Dinv := by simp only [Matrix.mul_assoc]
        _ = D * (S₀Inv.inv * S₀) * Dinv := by
            rw [helmholtzBasisInvComplex_mul_matrix, Matrix.one_mul]
            simp only [Matrix.mul_assoc]
        _ = D * Dinv := by rw [← hS₀Inv, S₀Inv.inv_val, Matrix.mul_one]
        _ = 1 := helmholtzBasisComplex_mul_inv M f₀ v₀ bH
  have hDAt : Filter.Tendsto (fun ω ↦ D * A ω * Dinv) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (D * S₀ * Dinv)) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul
      continuous_const).continuousAt.tendsto.comp hAt
  exact ⟨hC.1, hC.2, (tendsto_l2CondNumber_of_tendsto_isUnit hDAt hDUnit).2⟩

/-- Discrete stabilized far-field evaluation from the balanced auxiliary unknown $\mathbf{i}$
(, lines 385–390):
$\mathbf{E}^{\mathrm{far}}(\hat{x}) = (\iota \omega c_0^{-1} d) \sum_n [P^{\Sigma}\mathbf{i}]_n
\int_{\Gamma} e^{-\iota \kappa_0 \hat{x}\cdot y} \mathbf{f}_n(y)\,d\sigma(y) + \sum_n
[P^{\Lambda\mathrm{H}} \mathbf{i}]_n \int_{\Gamma} (e^{-\iota \kappa_0 \hat{x}\cdot y} - 1)
\mathbf{f}_n(y)\,d\sigma(y)$. -/
noncomputable def discreteStabilizedFarField (M : ClosedOrientableSurfaceMesh)
    (σ : Measure Euclid3) (μ₀ ε₀ c₀ d ω : ℝ) (xHat : Euclid3)
    (f : M.E → Euclid3 → Vec3C) (iVec : M.E → ℂ) : Vec3C :=
  (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) •
      (∑ n : M.E, (M.starProjectorComplex *ᵥ iVec) n •
        ∫ y, farFieldPhase μ₀ ε₀ ω xHat y • f n y ∂σ) +
    ∑ n : M.E, (M.solenoidalProjectorComplex *ᵥ iVec) n •
      ∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • f n y ∂σ

/-- Definitional expansion of `discreteStabilizedFarField`. -/
lemma discreteStabilizedFarField_def (M : ClosedOrientableSurfaceMesh)
    (σ : Measure Euclid3) (μ₀ ε₀ c₀ d ω : ℝ) (xHat : Euclid3)
    (f : M.E → Euclid3 → Vec3C) (iVec : M.E → ℂ) :
    discreteStabilizedFarField M σ μ₀ ε₀ c₀ d ω xHat f iVec =
      (Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)) •
          (∑ n : M.E, (M.starProjectorComplex *ᵥ iVec) n •
            ∫ y, farFieldPhase μ₀ ε₀ ω xHat y • f n y ∂σ) +
        ∑ n : M.E, (M.solenoidalProjectorComplex *ᵥ iVec) n •
          ∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • f n y ∂σ := by rfl

/-- Exact equivalence between `discreteStabilizedFarField` (in terms of $\mathbf{i}$) and
`unextractedFarField` (in terms of $\mathbf{j} = P(\omega) \mathbf{i}$) whenever the solenoidal
expansion $\mathbf{j}_{\mathrm{sol}} = \sum_n [P^{\Lambda\mathrm{H}} \mathbf{i}]_n \mathbf{f}_n$
has zero surface mean. -/
theorem discreteStabilizedFarField_eq_unextracted (M : ClosedOrientableSurfaceMesh)
    (σ : Measure Euclid3) (μ₀ ε₀ c₀ d ω : ℝ) (xHat : Euclid3)
    (f : M.E → Euclid3 → Vec3C) (iVec : M.E → ℂ)
    (hf : ∀ n, Integrable (f n) σ)
    (hmean : ∫ y, rwgExpansion f (M.solenoidalProjectorComplex *ᵥ iVec) y ∂σ = 0) :
    discreteStabilizedFarField M σ μ₀ ε₀ c₀ d ω xHat f iVec =
      unextractedFarField σ μ₀ ε₀ ω xHat
        (rwgExpansion f (mfieRightRescaling M c₀ d ω *ᵥ iVec)) := by
  let α : ℂ := Complex.I * (ω : ℂ) * (c₀ : ℂ)⁻¹ * (d : ℂ)
  let jSig := rwgExpansion f (α • (M.starProjectorComplex *ᵥ iVec))
  let jSol := rwgExpansion f (M.solenoidalProjectorComplex *ᵥ iVec)
  have hjSig : Integrable jSig σ := by
    have hEq : jSig = fun y ↦ ∑ n : M.E, (α • (M.starProjectorComplex *ᵥ iVec)) n • f n y := by
      funext y; simp [jSig, rwgExpansion_apply]
    rw [hEq]
    exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
      (hf n).smul ((α • (M.starProjectorComplex *ᵥ iVec)) n)
  have hjSol : Integrable jSol σ := by
    have hEq : jSol = fun y ↦ ∑ n : M.E, (M.solenoidalProjectorComplex *ᵥ iVec) n • f n y := by
      funext y; simp [jSol, rwgExpansion_apply]
    rw [hEq]
    exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
      (hf n).smul ((M.solenoidalProjectorComplex *ᵥ iVec) n)
  have hint_fn (n : M.E) : Integrable (fun y ↦ farFieldPhase μ₀ ε₀ ω xHat y • f n y) σ := by
    have hcont : Continuous (fun y ↦ farFieldPhase μ₀ ε₀ ω xHat y) := by
      simp only [farFieldPhase_def]; fun_prop
    exact (hf n).bdd_smul 1 hcont.measurable.aemeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ (norm_farFieldPhase μ₀ ε₀ ω xHat y).le)
  have hext_fn (n : M.E) :
      Integrable (fun y ↦ extractedFarFieldPhase μ₀ ε₀ ω xHat y • f n y) σ := by
    have hcont : Continuous (fun y ↦ extractedFarFieldPhase μ₀ ε₀ ω xHat y) := by
      simp only [extractedFarFieldPhase_def, farFieldPhase_def]; fun_prop
    refine (hf n).bdd_smul 2 hcont.measurable.aemeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    calc ‖extractedFarFieldPhase μ₀ ε₀ ω xHat y‖
        = ‖farFieldPhase μ₀ ε₀ ω xHat y - 1‖ := by rw [extractedFarFieldPhase_def]
      _ ≤ ‖farFieldPhase μ₀ ε₀ ω xHat y‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_farFieldPhase, norm_one]; norm_num
  have h1 : α • ∑ n : M.E, (M.starProjectorComplex *ᵥ iVec) n •
        ∫ y, farFieldPhase μ₀ ε₀ ω xHat y • f n y ∂σ =
      ∫ y, farFieldPhase μ₀ ε₀ ω xHat y • jSig y ∂σ := by
    have hsum : (fun y ↦ farFieldPhase μ₀ ε₀ ω xHat y • jSig y) =
        fun y ↦ ∑ n : M.E, (α * (M.starProjectorComplex *ᵥ iVec) n) •
          (farFieldPhase μ₀ ε₀ ω xHat y • f n y) := by
      funext y
      simp only [jSig, rwgExpansion_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_smul, smul_smul, mul_comm (farFieldPhase μ₀ ε₀ ω xHat y)]
    rw [hsum, MeasureTheory.integral_finsetSum Finset.univ
      (f := fun n y ↦ (α * (M.starProjectorComplex *ᵥ iVec) n) •
        (farFieldPhase μ₀ ε₀ ω xHat y • f n y))
      (fun n _ ↦ (hint_fn n).smul (α * (M.starProjectorComplex *ᵥ iVec) n)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_smul, integral_smul]
  have h2 : (∑ n : M.E, (M.solenoidalProjectorComplex *ᵥ iVec) n •
        ∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • f n y ∂σ) =
      ∫ y, extractedFarFieldPhase μ₀ ε₀ ω xHat y • jSol y ∂σ := by
    have hsum : (fun y ↦ extractedFarFieldPhase μ₀ ε₀ ω xHat y • jSol y) =
        fun y ↦ ∑ n : M.E, (M.solenoidalProjectorComplex *ᵥ iVec) n •
          (extractedFarFieldPhase μ₀ ε₀ ω xHat y • f n y) := by
      funext y
      simp only [jSol, rwgExpansion_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_smul, smul_smul, mul_comm (extractedFarFieldPhase μ₀ ε₀ ω xHat y)]
    rw [hsum, MeasureTheory.integral_finsetSum Finset.univ
      (f := fun n y ↦ (M.solenoidalProjectorComplex *ᵥ iVec) n •
        (extractedFarFieldPhase μ₀ ε₀ ω xHat y • f n y))
      (fun n _ ↦ (hext_fn n).smul ((M.solenoidalProjectorComplex *ᵥ iVec) n))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_smul]
  have hj_eq : (fun y ↦ jSig y + jSol y) =
      rwgExpansion f (mfieRightRescaling M c₀ d ω *ᵥ iVec) := by
    funext y
    simp only [jSig, jSol, rwgExpansion_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← add_smul, mfieRightRescaling_eq, Matrix.add_mulVec, Matrix.smul_mulVec]
    rfl
  rw [discreteStabilizedFarField_def, h1, h2, ← stabilizedFarField_def,
    stabilizedFarField_eq_unextractedFarField σ μ₀ ε₀ ω xHat hjSig hjSol hmean, hj_eq]

end StabilizedMFIE

end Papers.arxiv_2608_08314
