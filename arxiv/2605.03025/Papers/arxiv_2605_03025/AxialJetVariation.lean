module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shauvik Biswas, "Can wormholes have
   vanishing Love numbers?", arXiv:2605.03025 (v2), https://arxiv.org/abs/2605.03025v2, DOI:
   https://doi.org/10.1103/z8hm-fvx3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03025.AxialMetricFamily
public import Papers.arxiv_2605_03025.SpacetimeGeometry
public import Papers.arxiv_2605_03025.WormholeCurvature

import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Field
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Linearized Jet Curvature Calculus and Axial Parity Selection Rules

Establishes matrix-inverse derivatives, coordinate Schwarz symmetry, first-order jet variations
`christoffelVarOfJet`, `christoffelDerivVarOfJet`, `riemannVarOfJet`, `scalarCurvatureVarOfJet`,
intrinsic jet identifications of `leviCivitaRicci (fam.metric s)` and
`metricScalarCurvature (fam.metric s)`, and parity selection rules showing that same-parity
(`(j == 3) == (k == 3)`) Ricci variations vanish identically for axisymmetric perturbations.

## Source correspondence

`main.tex` (`arXiv:2605.03025v2`), Section 3 (`\label{sec-3}`,
`main.tex:118–154`): linearized curvature jet calculus for `axialMetricFamily`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_03025

open Bundle CovariantDerivative Filter Module Set TopologicalSpace TauCeti.Manifold
open scoped ContDiff Manifold Matrix Topology

/-! ### 1. Matrix Inverse Derivatives and First-Order Jet Variations -/

/-- Derivative of the inverse of a smooth `4 × 4` real matrix curve at an invertible point:
`(A⁻¹)'(0) = - (A 0)⁻¹ * A'(0) * (A 0)⁻¹`. -/
theorem hasDerivAt_matrix_inv {A : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {A' : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' i j) 0) (hdet : (A 0).det ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun s ↦ (A s)⁻¹ i j) (-((A 0)⁻¹ * A' * (A 0)⁻¹) i j) 0 := by
  have h := _root_.hasDerivAt_matrix_iff_entrywise.mp
    (_root_.hasDerivAt_matrix_inv_of_entrywise hA hdet) i j
  simpa only [Matrix.neg_mul, Matrix.neg_apply] using h

/-- Schwarz symmetry of mixed coordinate second derivatives for smooth scalar fields on `E4`. -/
theorem sndFDeriv_apply_comm {u : E4 → ℝ} {x : E4} (hu : ContDiffAt ℝ ∞ u x) (m q : Fin 4) :
    fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis q)) x (e4Basis m) =
      fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis m)) x (e4Basis q) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp)
  have h1 (a : Fin 4) : fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis a)) x =
      (ContinuousLinearMap.apply ℝ ℝ (e4Basis a)).comp (fderiv ℝ (fderiv ℝ u) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ (e4Basis a)).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [h1 q, h1 m]
  exact (hu.isSymmSndFDerivAt (by simp)).eq (e4Basis m) (e4Basis q)

/-- Off-diagonal `tφ`/`rφ` inverse variation entries. -/
def axialInv1 (a b : ℝ) (i j : Fin 4) : ℝ :=
  if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then a
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then b
  else 0

theorem axialInv1_apply (a b : ℝ) (i j : Fin 4) :
    axialInv1 a b i j =
      if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then a
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then b
      else 0 := by rfl

/-- First coordinate jet `∂_q h_{ab}` of the axial metric perturbation. -/
def axialJetD1 (u1 v1 : Fin 4 → ℝ) (q a b : Fin 4) : ℝ :=
  if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then u1 q
  else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then v1 q
  else 0

theorem axialJetD1_apply (u1 v1 : Fin 4 → ℝ) (q a b : Fin 4) :
    axialJetD1 u1 v1 q a b =
      if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then u1 q
      else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then v1 q
      else 0 := by rfl

/-- Second coordinate jet `∂_m ∂_q h_{ab}` of the axial metric perturbation. -/
def axialJetD2 (u2 v2 : Fin 4 → Fin 4 → ℝ) (m q a b : Fin 4) : ℝ :=
  if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then u2 m q
  else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then v2 m q
  else 0

theorem axialJetD2_apply (u2 v2 : Fin 4 → Fin 4 → ℝ) (m q a b : Fin 4) :
    axialJetD2 u2 v2 m q a b =
      if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then u2 m q
      else if (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then v2 m q
      else 0 := by rfl

/-- Christoffel symbol expressed directly in terms of an inverse metric matrix `M₀⁻¹`. -/
def christoffelOfJetInv (M₀inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k : Fin 4) : ℝ :=
  2⁻¹ * ∑ l, M₀inv k l * (dg i j l + dg j i l - dg l i j)

theorem christoffelOfJetInv_def (M₀inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k : Fin 4) :
    christoffelOfJetInv M₀inv dg i j k =
      2⁻¹ * ∑ l, M₀inv k l * (dg i j l + dg j i l - dg l i j) := by rfl

/-- First-order variation `δΓ^k_{ij}` from matrix-inverse and first-jet variations. -/
def christoffelVarOfJet (M₀inv M₁inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg₀ dg₁ : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k : Fin 4) : ℝ :=
  2⁻¹ * ∑ l, (M₁inv k l * (dg₀ i j l + dg₀ j i l - dg₀ l i j) +
    M₀inv k l * (dg₁ i j l + dg₁ j i l - dg₁ l i j))

theorem christoffelVarOfJet_def (M₀inv M₁inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg₀ dg₁ : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k : Fin 4) :
    christoffelVarOfJet M₀inv M₁inv dg₀ dg₁ i j k =
      2⁻¹ * ∑ l, (M₁inv k l * (dg₀ i j l + dg₀ j i l - dg₀ l i j) +
        M₀inv k l * (dg₁ i j l + dg₁ j i l - dg₁ l i j)) := by rfl

/-- First-order variation `δ(∂_m Γ^k_{ij})` from matrix-inverse, first-jet, and second-jet
variations. -/
def christoffelDerivVarOfJet (M₀inv M₁inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg₀ dg₁ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ddg₀ ddg₁ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (m i j k : Fin 4) : ℝ :=
  ∑ l, (M₁inv k l * (2⁻¹ * (ddg₀ m i j l + ddg₀ m j i l - ddg₀ m l i j) -
      ∑ q, dg₀ m q l * christoffelOfJetInv M₀inv dg₀ i j q) +
    M₀inv k l * (2⁻¹ * (ddg₁ m i j l + ddg₁ m j i l - ddg₁ m l i j) -
      ∑ q, (dg₁ m q l * christoffelOfJetInv M₀inv dg₀ i j q +
        dg₀ m q l * christoffelVarOfJet M₀inv M₁inv dg₀ dg₁ i j q)))

theorem christoffelDerivVarOfJet_def (M₀inv M₁inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg₀ dg₁ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ddg₀ ddg₁ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (m i j k : Fin 4) :
    christoffelDerivVarOfJet M₀inv M₁inv dg₀ dg₁ ddg₀ ddg₁ m i j k =
      ∑ l, (M₁inv k l * (2⁻¹ * (ddg₀ m i j l + ddg₀ m j i l - ddg₀ m l i j) -
          ∑ q, dg₀ m q l * christoffelOfJetInv M₀inv dg₀ i j q) +
        M₀inv k l * (2⁻¹ * (ddg₁ m i j l + ddg₁ m j i l - ddg₁ m l i j) -
          ∑ q, (dg₁ m q l * christoffelOfJetInv M₀inv dg₀ i j q +
            dg₀ m q l * christoffelVarOfJet M₀inv M₁inv dg₀ dg₁ i j q))) := by rfl

/-- First-order variation `δR^l_{kij}` of `riemannOfJet`. -/
def riemannVarOfJet (M₀inv M₁inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg₀ dg₁ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ddg₀ ddg₁ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k l : Fin 4) : ℝ :=
  christoffelDerivVarOfJet M₀inv M₁inv dg₀ dg₁ ddg₀ ddg₁ i j k l -
    christoffelDerivVarOfJet M₀inv M₁inv dg₀ dg₁ ddg₀ ddg₁ j i k l +
    ∑ m, (christoffelVarOfJet M₀inv M₁inv dg₀ dg₁ j k m * christoffelOfJetInv M₀inv dg₀ i m l +
      christoffelOfJetInv M₀inv dg₀ j k m * christoffelVarOfJet M₀inv M₁inv dg₀ dg₁ i m l -
      (christoffelVarOfJet M₀inv M₁inv dg₀ dg₁ i k m * christoffelOfJetInv M₀inv dg₀ j m l +
        christoffelOfJetInv M₀inv dg₀ i k m * christoffelVarOfJet M₀inv M₁inv dg₀ dg₁ j m l))

theorem riemannVarOfJet_def (M₀inv M₁inv : Matrix (Fin 4) (Fin 4) ℝ)
    (dg₀ dg₁ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ddg₀ ddg₁ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k l : Fin 4) :
    riemannVarOfJet M₀inv M₁inv dg₀ dg₁ ddg₀ ddg₁ i j k l =
      christoffelDerivVarOfJet M₀inv M₁inv dg₀ dg₁ ddg₀ ddg₁ i j k l -
        christoffelDerivVarOfJet M₀inv M₁inv dg₀ dg₁ ddg₀ ddg₁ j i k l +
        ∑ m, (christoffelVarOfJet M₀inv M₁inv dg₀ dg₁ j k m * christoffelOfJetInv M₀inv dg₀ i m l +
          christoffelOfJetInv M₀inv dg₀ j k m * christoffelVarOfJet M₀inv M₁inv dg₀ dg₁ i m l -
          (christoffelVarOfJet M₀inv M₁inv dg₀ dg₁ i k m * christoffelOfJetInv M₀inv dg₀ j m l +
            christoffelOfJetInv M₀inv dg₀ i k m *
              christoffelVarOfJet M₀inv M₁inv dg₀ dg₁ j m l)) := by rfl

/-- First-order variation `δR` of `scalarCurvatureOfJet`. -/
def scalarCurvatureVarOfJet (M₀ : Matrix (Fin 4) (Fin 4) ℝ)
    (M₁inv : Matrix (Fin 4) (Fin 4) ℝ) (dg₀ dg₁ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ddg₀ ddg₁ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ j, ∑ k, (M₁inv j k * ∑ i, riemannOfJet M₀ dg₀ ddg₀ i j k i +
    M₀⁻¹ j k * ∑ i, riemannVarOfJet M₀⁻¹ M₁inv dg₀ dg₁ ddg₀ ddg₁ i j k i)

theorem scalarCurvatureVarOfJet_def (M₀ : Matrix (Fin 4) (Fin 4) ℝ)
    (M₁inv : Matrix (Fin 4) (Fin 4) ℝ) (dg₀ dg₁ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ddg₀ ddg₁ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    scalarCurvatureVarOfJet M₀ M₁inv dg₀ dg₁ ddg₀ ddg₁ =
      ∑ j, ∑ k, (M₁inv j k * ∑ i, riemannOfJet M₀ dg₀ ddg₀ i j k i +
        M₀⁻¹ j k * ∑ i, riemannVarOfJet M₀⁻¹ M₁inv dg₀ dg₁ ddg₀ ddg₁ i j k i) := by rfl

private lemma hasDerivAt_christoffelOfJet {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {M' : Matrix (Fin 4) (Fin 4) ℝ} (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) 0)
    (hdet : (M 0).det ≠ 0) {dg : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {dg₁ : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hdg : ∀ q a b, HasDerivAt (fun s ↦ dg s q a b) (dg₁ q a b) 0) (i j k : Fin 4) :
    HasDerivAt (fun s ↦ christoffelOfJet (M s) (dg s) i j k)
      (christoffelVarOfJet (M 0)⁻¹ (-((M 0)⁻¹ * M' * (M 0)⁻¹)) (dg 0) dg₁ i j k) 0 := by
  have hinv := hasDerivAt_matrix_inv hM hdet
  have hsum : HasDerivAt (fun s ↦ ∑ l, (M s)⁻¹ k l * (dg s i j l + dg s j i l - dg s l i j))
      (∑ l, (-((M 0)⁻¹ * M' * (M 0)⁻¹) k l * (dg 0 i j l + dg 0 j i l - dg 0 l i j) +
        (M 0)⁻¹ k l * (dg₁ i j l + dg₁ j i l - dg₁ l i j))) 0 :=
    HasDerivAt.fun_sum fun l _ ↦
      (hinv k l).fun_mul (((hdg i j l).fun_add (hdg j i l)).fun_sub (hdg l i j))
  simp only [christoffelOfJet_def, christoffelVarOfJet_def]
  have hcm : HasDerivAt
      (fun s ↦ 2⁻¹ * ∑ l, (M s)⁻¹ k l * (dg s i j l + dg s j i l - dg s l i j))
      (2⁻¹ * ∑ l, (-((M 0)⁻¹ * M' * (M 0)⁻¹) k l * (dg 0 i j l + dg 0 j i l - dg 0 l i j) +
        (M 0)⁻¹ k l * (dg₁ i j l + dg₁ j i l - dg₁ l i j))) 0 :=
    ((hasDerivAt_const (0 : ℝ) (2⁻¹ : ℝ)).fun_mul hsum).congr_deriv (by rw [zero_mul, zero_add])
  convert hcm using 1
  simp [Matrix.neg_apply]

private lemma hasDerivAt_christoffelDerivOfJet {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {M' : Matrix (Fin 4) (Fin 4) ℝ} (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) 0)
    (hdet : (M 0).det ≠ 0) {dg : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {dg₁ : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hdg : ∀ q a b, HasDerivAt (fun s ↦ dg s q a b) (dg₁ q a b) 0)
    {ddg : ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {ddg₁ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hddg : ∀ m q a b, HasDerivAt (fun s ↦ ddg s m q a b) (ddg₁ m q a b) 0)
    (m i j k : Fin 4) :
    HasDerivAt (fun s ↦ christoffelDerivOfJet (M s) (dg s) (ddg s) m i j k)
      (christoffelDerivVarOfJet (M 0)⁻¹ (-((M 0)⁻¹ * M' * (M 0)⁻¹))
        (dg 0) dg₁ (ddg 0) ddg₁ m i j k) 0 := by
  have hinv := hasDerivAt_matrix_inv hM hdet
  have hΓ := hasDerivAt_christoffelOfJet hM hdet hdg
  simp only [christoffelDerivOfJet_def, christoffelDerivVarOfJet_def]
  refine HasDerivAt.fun_sum fun l _ ↦ ?_
  have hdd : HasDerivAt
      (fun s ↦ 2⁻¹ * (ddg s m i j l + ddg s m j i l - ddg s m l i j))
      (2⁻¹ * (ddg₁ m i j l + ddg₁ m j i l - ddg₁ m l i j)) 0 :=
    ((hasDerivAt_const (0 : ℝ) (2⁻¹ : ℝ)).fun_mul
      (((hddg m i j l).fun_add (hddg m j i l)).fun_sub (hddg m l i j))).congr_deriv
      (by rw [zero_mul, zero_add])
  have hq : HasDerivAt (fun s ↦ ∑ q, dg s m q l * christoffelOfJet (M s) (dg s) i j q)
      (∑ q, (dg₁ m q l * christoffelOfJetInv (M 0)⁻¹ (dg 0) i j q +
        dg 0 m q l * christoffelVarOfJet (M 0)⁻¹ (-((M 0)⁻¹ * M' * (M 0)⁻¹))
          (dg 0) dg₁ i j q)) 0 :=
    HasDerivAt.fun_sum fun q _ ↦ by
      have hm := (hdg m q l).fun_mul (hΓ i j q)
      simpa only [christoffelOfJetInv_def, christoffelOfJet_def] using hm
  have hmul := (hinv k l).fun_mul (hdd.fun_sub hq)
  convert hmul using 1; simp [christoffelOfJetInv_def, christoffelOfJet_def, Matrix.neg_apply]

/-- First derivative of `riemannOfJet` along curves `(M s, dg s, ddg s)`. -/
theorem hasDerivAt_riemannOfJet {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {M' : Matrix (Fin 4) (Fin 4) ℝ} (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) 0)
    (hdet : (M 0).det ≠ 0) {dg : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {dg₁ : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hdg : ∀ q a b, HasDerivAt (fun s ↦ dg s q a b) (dg₁ q a b) 0)
    {ddg : ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {ddg₁ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hddg : ∀ m q a b, HasDerivAt (fun s ↦ ddg s m q a b) (ddg₁ m q a b) 0)
    (i j k l : Fin 4) :
    HasDerivAt (fun s ↦ riemannOfJet (M s) (dg s) (ddg s) i j k l)
      (riemannVarOfJet (M 0)⁻¹ (-((M 0)⁻¹ * M' * (M 0)⁻¹))
        (dg 0) dg₁ (ddg 0) ddg₁ i j k l) 0 := by
  have hΓ := hasDerivAt_christoffelOfJet hM hdet hdg
  have hdΓ := hasDerivAt_christoffelDerivOfJet hM hdet hdg hddg
  simp only [riemannOfJet_def, riemannVarOfJet_def]
  refine ((hdΓ i j k l).fun_sub (hdΓ j i k l)).fun_add (HasDerivAt.fun_sum fun m _ ↦ ?_)
  have h1 := (hΓ j k m).fun_mul (hΓ i m l)
  have h2 := (hΓ i k m).fun_mul (hΓ j m l)
  simpa only [christoffelOfJetInv_def, christoffelOfJet_def] using h1.fun_sub h2

/-- First derivative of `scalarCurvatureOfJet` along curves `(M s, dg s, ddg s)`. -/
theorem hasDerivAt_scalarCurvatureOfJet {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    {M' : Matrix (Fin 4) (Fin 4) ℝ} (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) 0)
    (hdet : (M 0).det ≠ 0) {dg : ℝ → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {dg₁ : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hdg : ∀ q a b, HasDerivAt (fun s ↦ dg s q a b) (dg₁ q a b) 0)
    {ddg : ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {ddg₁ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hddg : ∀ m q a b, HasDerivAt (fun s ↦ ddg s m q a b) (ddg₁ m q a b) 0) :
    HasDerivAt (fun s ↦ scalarCurvatureOfJet (M s) (dg s) (ddg s))
      (scalarCurvatureVarOfJet (M 0) (-((M 0)⁻¹ * M' * (M 0)⁻¹))
        (dg 0) dg₁ (ddg 0) ddg₁) 0 := by
  have hinv := hasDerivAt_matrix_inv hM hdet
  have hR := hasDerivAt_riemannOfJet hM hdet hdg hddg
  simp only [scalarCurvatureOfJet_def, scalarCurvatureVarOfJet_def]
  exact HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦
    (hinv j k).fun_mul (HasDerivAt.fun_sum fun i _ ↦ hR i j k i)

lemma matrix_inv_diag4 (d : Fin 4 → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
  Matrix.inv_eq_right_inv (by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact mul_inv_cancel₀ (hd i)
    · rfl)

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

lemma wormhole_inv_mul_axial (f0 g0 r θ u0 v0 : ℝ)
    (hf0 : f0 ≠ 0) (hg0 : g0 ≠ 0) (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    let M₀ := Matrix.diagonal ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2];
    -(M₀⁻¹ * axialMat u0 v0 * M₀⁻¹) =
      Matrix.of (axialInv1 (u0 / (f0 * r ^ 2 * Real.sin θ ^ 2))
        (-(g0 * v0) / (r ^ 2 * Real.sin θ ^ 2))) := by
  intro M₀
  let d : Fin 4 → ℝ := ![-f0, g0⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2]
  have hd : ∀ q : Fin 4, d q ≠ 0 := by
    intro q; fin_cases q <;> simp [d, hf0, hg0, hr, hsin]
  have hd0 : d 0 = -f0 := rfl
  have hd1 : d 1 = g0⁻¹ := rfl
  have hd2 : d 2 = r ^ 2 := rfl
  have hd3 : d 3 = r ^ 2 * Real.sin θ ^ 2 := rfl
  have hinv : M₀⁻¹ = Matrix.diagonal (fun q ↦ (d q)⁻¹) := matrix_inv_diag4 d hd
  ext i j
  rw [hinv]
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases fin4_cases i with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    simp only [hd0, hd1, hd2, hd3, axialMat_apply, Matrix.of_apply, axialInv1_apply,
      Fin.isValue, Fin.reduceEq, and_self, and_false, or_self, or_false, false_or, and_true,
      ↓reduceIte, mul_zero, zero_mul, neg_zero] <;>
    field_simp [hf0, hg0, hr, hsin]

private lemma contDiffAt_eval₂ {b : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ} {x : E4}
    (hb : ContDiffAt ℝ ∞ b x) (a c : Fin 4) :
    ContDiffAt ℝ ∞ (fun z ↦ b z (e4Basis a) (e4Basis c)) x :=
  (hb.clm_apply contDiffAt_const).clm_apply contDiffAt_const

private lemma fderiv_axialBilin_eq {u v : E4 → ℝ} {z : E4} (q a b : Fin 4) :
    fderiv ℝ (fun z' ↦ axialBilin u v z' (e4Basis a) (e4Basis b)) z (e4Basis q) =
      axialJetD1 (fun p ↦ fderiv ℝ u z (e4Basis p))
        (fun p ↦ fderiv ℝ v z (e4Basis p)) q a b := by
  fin_cases a <;> fin_cases b <;>
    simp [axialBilin_apply, axialJetD1, e4Basis_apply]

private lemma fderiv_fderiv_axialBilin_eq {u v : E4 → ℝ} {x : E4} (m q a b : Fin 4) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ axialBilin u v z' (e4Basis a) (e4Basis b)) z (e4Basis q))
        x (e4Basis m) =
      axialJetD2
        (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis p₂)) x (e4Basis p₁))
        (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis p₂)) x (e4Basis p₁)) m q a b := by
  have hev : (fun z ↦ fderiv ℝ (fun z' ↦ axialBilin u v z' (e4Basis a) (e4Basis b)) z (e4Basis q)) =
      fun z ↦
        axialJetD1 (fun p ↦ fderiv ℝ u z (e4Basis p))
          (fun p ↦ fderiv ℝ v z (e4Basis p)) q a b :=
    funext fun z ↦ fderiv_axialBilin_eq q a b
  rw [hev]
  fin_cases a <;> fin_cases b <;> simp [axialJetD1, axialJetD2]

private lemma fderiv_axialFamilyAmbientBilin_eq {f g : ℝ → ℝ} {u v : E4 → ℝ} {δ s : ℝ} {x : E4}
    (hf : ContDiffAt ℝ ∞ f (x 1)) (hg : ContDiffAt ℝ ∞ g (x 1))
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (hg0 : g (x 1) ≠ 0) (q a b : Fin 4) :
    fderiv ℝ (fun z ↦ axialFamilyAmbientBilin f g u v δ s z (e4Basis a) (e4Basis b)) x
        (e4Basis q) =
      wormholeJetD1 (g (x 1)) (deriv f (x 1)) (deriv g (x 1)) (x 1) (x 2) q a b +
        bumpParam δ s * axialJetD1 (fun p ↦ fderiv ℝ u x (e4Basis p))
          (fun p ↦ fderiv ℝ v x (e4Basis p)) q a b := by
  have hw := (contDiffAt_eval₂ (contDiffAt_wormholeBilin hf hg hg0) a b).differentiableAt (by simp)
  have ha := (contDiffAt_eval₂ (contDiffAt_axialBilin hu hv) a b).differentiableAt (by simp)
  have hfn : (fun z ↦ axialFamilyAmbientBilin f g u v δ s z (e4Basis a) (e4Basis b)) =
      (fun z ↦ wormholeBilin f g z (e4Basis a) (e4Basis b)) +
        bumpParam δ s • (fun z ↦ axialBilin u v z (e4Basis a) (e4Basis b)) := by
    funext z
    simp [axialFamilyAmbientBilin_def]
  rw [hfn, fderiv_add hw (ha.const_smul _), fderiv_const_smul ha]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_wormholeBilin_eq_wormholeJetD1
      ((hf.differentiableAt (by simp)).hasDerivAt)
      ((hg.differentiableAt (by simp)).hasDerivAt) hg0 q a b,
    fderiv_axialBilin_eq q a b]

private lemma fderiv_fderiv_axialFamilyAmbientBilin_eq {f g : ℝ → ℝ} {u v : E4 → ℝ} {δ s : ℝ}
    {x : E4} (hf : ContDiffAt ℝ ∞ f (x 1)) (hg : ContDiffAt ℝ ∞ g (x 1))
    (hu : ContDiffAt ℝ ∞ u x) (hv : ContDiffAt ℝ ∞ v x)
    (hg0 : g (x 1) ≠ 0) (m q a b : Fin 4) :
    fderiv ℝ (fun z ↦ fderiv ℝ
        (fun z' ↦ axialFamilyAmbientBilin f g u v δ s z' (e4Basis a) (e4Basis b)) z (e4Basis q))
        x (e4Basis m) =
      wormholeJetD2 (g (x 1)) (deriv (deriv f) (x 1)) (deriv g (x 1)) (deriv (deriv g) (x 1))
        (x 1) (x 2) m q a b +
        bumpParam δ s * axialJetD2
          (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis p₂)) x (e4Basis p₁))
          (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis p₂)) x (e4Basis p₁)) m q a b := by
  have hw_cd := contDiffAt_eval₂ (contDiffAt_wormholeBilin hf hg hg0) a b
  have ha_cd := contDiffAt_eval₂ (contDiffAt_axialBilin hu hv) a b
  have hw_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ
      (fun z' ↦ wormholeBilin f g z' (e4Basis a) (e4Basis b)) z :=
    ((hw_cd.of_le (by simp) : ContDiffAt ℝ 1 _ x).eventually (by simp)).mono fun _ hz ↦
      hz.differentiableAt (by simp)
  have ha_ev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ
      (fun z' ↦ axialBilin u v z' (e4Basis a) (e4Basis b)) z :=
    ((ha_cd.of_le (by simp) : ContDiffAt ℝ 1 _ x).eventually (by simp)).mono fun _ hz ↦
      hz.differentiableAt (by simp)
  have hev : (fun z ↦ fderiv ℝ
      (fun z' ↦ axialFamilyAmbientBilin f g u v δ s z' (e4Basis a) (e4Basis b)) z (e4Basis q))
      =ᶠ[𝓝 x] fun z ↦
        fderiv ℝ (fun z' ↦ wormholeBilin f g z' (e4Basis a) (e4Basis b)) z (e4Basis q) +
          bumpParam δ s *
            fderiv ℝ (fun z' ↦ axialBilin u v z' (e4Basis a) (e4Basis b)) z (e4Basis q) := by
    filter_upwards [hw_ev, ha_ev] with z hzw hza
    have hfn : (fun z' ↦ axialFamilyAmbientBilin f g u v δ s z' (e4Basis a) (e4Basis b)) =
        (fun z' ↦ wormholeBilin f g z' (e4Basis a) (e4Basis b)) +
          bumpParam δ s • (fun z' ↦ axialBilin u v z' (e4Basis a) (e4Basis b)) := by
      funext z'; simp [axialFamilyAmbientBilin_def]
    rw [hfn, fderiv_add hzw (hza.const_smul _), fderiv_const_smul hza]
    simp [smul_eq_mul]
  have hw_d1 : DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (fun z' ↦ wormholeBilin f g z' (e4Basis a) (e4Basis b)) z (e4Basis q)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (e4Basis q)).differentiableAt).comp x
      ((hw_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp))
  have ha_d1 : DifferentiableAt ℝ
      (fun z ↦ fderiv ℝ (fun z' ↦ axialBilin u v z' (e4Basis a) (e4Basis b)) z (e4Basis q)) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (e4Basis q)).differentiableAt).comp x
      ((ha_cd.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp))
  have hsum_fn : (fun z ↦ fderiv ℝ (fun z' ↦ wormholeBilin f g z' (e4Basis a) (e4Basis b)) z
        (e4Basis q) + bumpParam δ s *
        fderiv ℝ (fun z' ↦ axialBilin u v z' (e4Basis a) (e4Basis b)) z (e4Basis q)) =
      (fun z ↦ fderiv ℝ (fun z' ↦ wormholeBilin f g z' (e4Basis a) (e4Basis b)) z (e4Basis q)) +
      bumpParam δ s • (fun z ↦
        fderiv ℝ (fun z' ↦ axialBilin u v z' (e4Basis a) (e4Basis b)) z (e4Basis q)) :=
    rfl
  rw [hev.fderiv_eq, hsum_fn, fderiv_add hw_d1 (ha_d1.const_smul _), fderiv_const_smul ha_d1]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_fderiv_wormholeBilin_eq_wormholeJetD2
      (radialJetAt_of_contDiffAt hf) (radialJetAt_of_contDiffAt hg) hg0 m q a b,
    fderiv_fderiv_axialBilin_eq m q a b]

/-- Frame-component formula identifying `leviCivitaRicci` of `axialMetricFamily` at parameter `s`
with contraction of `TauCeti.Manifold.riemannOfJet`. -/
theorem ricci_axialMetricFamily_eq_sum_riemannOfJet (U : Opens E4) (f g : ℝ → ℝ) (u v : E4 → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1)) (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0)
    (s : ℝ) (x : U) (j k : Fin 4) :
    let fam := axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd
    let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
    let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
    let r := (x : E4) 1
    let θ := (x : E4) 2
    let M₀ := Matrix.diagonal ![-f r, (g r)⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2]
    let M s := M₀ + bumpParam δ s • axialMat (u x.1) (v x.1)
    let dg₀ := wormholeJetD1 (g r) (deriv f r) (deriv g r) r θ
    let dg₁ := axialJetD1 (fun p ↦ fderiv ℝ u x.1 (e4Basis p))
      (fun p ↦ fderiv ℝ v x.1 (e4Basis p))
    let ddg₀ := wormholeJetD2 (g r) (deriv (deriv f) r) (deriv g r) (deriv (deriv g) r) r θ
    let ddg₁ := axialJetD2
      (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis p₂)) x.1 (e4Basis p₁))
      (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis p₂)) x.1 (e4Basis p₁))
    leviCivitaRicci (fam.metric s) x (B j) (B k) =
      ∑ i, riemannOfJet (M s) (fun q a b ↦ dg₀ q a b + bumpParam δ s * dg₁ q a b)
        (fun m q a b ↦ ddg₀ m q a b + bumpParam δ s * ddg₁ m q a b) i j k i := by
  intro fam e B r θ M₀ M dg₀ dg₁ ddg₀ ddg₁
  have hr := (isRegularMetricDomain_iff f g U).mp hreg x.1 x.2
  rw [opens_e4_ricciTensor_eq_sum_riemannOfJet U (axialFamilyAmbientBilin f g u v δ s)
    (fam.metric s) (fun y a b ↦ axialMetricFamily_apply U f g u v δ hδ hf hg hu hv hreg hnd s y a b)
    e4Basis x j k]
  have hmat : LinearMap.toMatrix₂ e4Basis e4Basis
      (axialFamilyAmbientBilin f g u v δ s x.1).toBilinForm = M s := by
    ext p q
    rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      axialFamilyAmbientBilin_def]
    simp only [add_apply, smul_apply, smul_eq_mul,
      M, Matrix.add_apply, Matrix.smul_apply]
    rw [← ContinuousLinearMap.toBilinForm_apply, ← LinearMap.toMatrix₂_apply,
      wormholeBilin_toMatrix, ← ContinuousLinearMap.toBilinForm_apply,
      ← LinearMap.toMatrix₂_apply, axialBilin_toMatrix]
  have hd1 : (fun q a b ↦ fderiv ℝ (fun z ↦
      axialFamilyAmbientBilin f g u v δ s z (e4Basis a) (e4Basis b)) x.1 (e4Basis q)) =
      fun q a b ↦ dg₀ q a b + bumpParam δ s * dg₁ q a b := by
    funext q a b
    exact fderiv_axialFamilyAmbientBilin_eq (hf x.1 x.2) (hg x.1 x.2) (hu x.1 x.2) (hv x.1 x.2)
      hr.2.2.2 q a b
  have hd2 : (fun m q a b ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦
      axialFamilyAmbientBilin f g u v δ s z' (e4Basis a) (e4Basis b)) z (e4Basis q))
      x.1 (e4Basis m)) =
      fun m q a b ↦ ddg₀ m q a b + bumpParam δ s * ddg₁ m q a b := by
    funext m q a b
    exact fderiv_fderiv_axialFamilyAmbientBilin_eq (hf x.1 x.2) (hg x.1 x.2) (hu x.1 x.2)
      (hv x.1 x.2) hr.2.2.2 m q a b
  rw [hmat, hd1, hd2]

/-- Identification of the intrinsic scalar curvature of `axialMetricFamily` at parameter `s` with
`scalarCurvatureOfJet`. -/
theorem scalarCurvature_axialMetricFamily_eq_scalarCurvatureOfJet (U : Opens E4) (f g : ℝ → ℝ)
    (u v : E4 → ℝ) (δ : ℝ) (hδ : 0 < δ) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 1))
    (hg : ∀ x ∈ U, ContDiffAt ℝ ∞ g (x 1)) (hu : ∀ x ∈ U, ContDiffAt ℝ ∞ u x)
    (hv : ∀ x ∈ U, ContDiffAt ℝ ∞ v x) (hreg : IsRegularMetricDomain f g U)
    (hnd : ∀ x ∈ U, ∀ η, |η| ≤ δ / 2 →
      -(f (x 1) * (x 1) ^ 4 * Real.sin (x 2) ^ 2 / g (x 1)) +
        η ^ 2 * (x 1) ^ 2 * (f (x 1) * v x ^ 2 - u x ^ 2 / g (x 1)) ≠ 0)
    (s : ℝ) (x : U) :
    let fam := axialMetricFamily U f g u v δ hδ hf hg hu hv hreg hnd
    let r := (x : E4) 1
    let θ := (x : E4) 2
    let M₀ := Matrix.diagonal ![-f r, (g r)⁻¹, r ^ 2, r ^ 2 * Real.sin θ ^ 2]
    let M s := M₀ + bumpParam δ s • axialMat (u x.1) (v x.1)
    let dg₀ := wormholeJetD1 (g r) (deriv f r) (deriv g r) r θ
    let dg₁ := axialJetD1 (fun p ↦ fderiv ℝ u x.1 (e4Basis p))
      (fun p ↦ fderiv ℝ v x.1 (e4Basis p))
    let ddg₀ := wormholeJetD2 (g r) (deriv (deriv f) r) (deriv g r) (deriv (deriv g) r) r θ
    let ddg₁ := axialJetD2
      (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ u z (e4Basis p₂)) x.1 (e4Basis p₁))
      (fun p₁ p₂ ↦ fderiv ℝ (fun z ↦ fderiv ℝ v z (e4Basis p₂)) x.1 (e4Basis p₁))
    metricScalarCurvature (fam.metric s) x =
      scalarCurvatureOfJet (M s) (fun q a b ↦ dg₀ q a b + bumpParam δ s * dg₁ q a b)
        (fun m q a b ↦ ddg₀ m q a b + bumpParam δ s * ddg₁ m q a b) := by
  intro fam r θ M₀ M dg₀ dg₁ ddg₀ ddg₁
  set Gs := fam.metric s
  let e := trivializationAt E4 (TangentSpace I4 : U → Type _) x
  let B := e.basisAt e4Basis (mem_baseSet_trivializationAt E4 _ x)
  have hcov : ContMDiffCovariantDerivative Gs.leviCivitaConnection ∞ :=
    Gs.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
  rw [metricScalarCurvature_def]
  change @ContMDiffNondegenerateMetric.scalarCurvature E4 _ _ _ E4 _ I4 U _ _ _ _ Gs
    Gs.leviCivitaConnection hcov x = _
  rw [@ContMDiffNondegenerateMetric.scalarCurvature_def E4 _ _ _ E4 _ I4 U _ _ _ _ Gs
    Gs.leviCivitaConnection hcov x,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (Gs x).toBilinForm (Gs.nondegenerate x) _ B]
  have hmatB : LinearMap.toMatrix₂ B B (Gs x).toBilinForm = M s := by
    ext p q
    rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
    change Gs x (B p) (B q) = _
    rw [axialMetricFamily_apply, tangentSpaceOpenEquiv_basisAt_e4Basis,
      tangentSpaceOpenEquiv_basisAt_e4Basis, axialFamilyAmbientBilin_def]
    simp only [add_apply, smul_apply, smul_eq_mul,
      M, Matrix.add_apply, Matrix.smul_apply]
    rw [← ContinuousLinearMap.toBilinForm_apply, ← LinearMap.toMatrix₂_apply,
      wormholeBilin_toMatrix, ← ContinuousLinearMap.toBilinForm_apply,
      ← LinearMap.toMatrix₂_apply, axialBilin_toMatrix]
  have hMs_symm : (M s)ᵀ = M s := by
    ext p q
    rw [Matrix.transpose_apply, ← hmatB, LinearMap.toMatrix₂_apply, LinearMap.toMatrix₂_apply]
    exact (Gs.symm x).eq (B q) (B p)
  have hMinv_symm (j k : Fin 4) : (M s)⁻¹ k j = (M s)⁻¹ j k := by
    rw [← Matrix.transpose_apply (M s)⁻¹ j k, Matrix.transpose_nonsing_inv, hMs_symm]
  have hdual_repr (j k : Fin 4) :
      B.repr ((Gs x).toBilinForm.dualBasis (Gs.nondegenerate x) B j) k = (M s)⁻¹ k j := by
    rw [LinearMap.BilinForm.Nondegenerate.repr_eq_sum_inv_toMatrix₂_mul_apply
        (Gs.nondegenerate x) B,
      hmatB]
    have hp (l : Fin 4) : (Gs x).toBilinForm (B l)
        ((Gs x).toBilinForm.dualBasis (Gs.nondegenerate x) B j) = if l = j then 1 else 0 := by
      rw [(Gs.symm x).eq]
      exact LinearMap.BilinForm.apply_dualBasis_left (Gs.nondegenerate x) B j l
    rw [Finset.sum_eq_single j (fun l _ hlj ↦ by rw [hp l]; simp [hlj])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim), hp j]
    simp
  rw [scalarCurvatureOfJet_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_lhs => rw [← B.sum_repr ((Gs x).toBilinForm.dualBasis (Gs.nondegenerate x) B j)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    hdual_repr, hMinv_symm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsymm_ric :
      (@CovariantDerivative.ricciTensor E4 _ _ _ E4 _ I4 U _ _ _ _
        Gs.leviCivitaConnection hcov x) (B k) (B j) = leviCivitaRicci Gs x (B j) (B k) := by
    rw [← leviCivitaRicci_def, leviCivitaRicci_def]
    exact Gs.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x (B k) (B j)
  rw [hsymm_ric, ricci_axialMetricFamily_eq_sum_riemannOfJet U f g u v δ hδ hf hg hu hv hreg hnd
    s x j k]

/-! ### 2. Azimuthal `φ`-Parity Selection Rules -/

/-- Boolean indicator `a == 3` distinguishing the azimuthal index `φ` (`3`) from `{t, r, θ}`. -/
def isPhi (a : Fin 4) : Bool := a == 3

theorem isPhi_def (a : Fin 4) : isPhi a = (a == 3) := by rfl

private lemma parity_3_xor {a b c : Bool} (h : (a ^^ b ^^ c) = true) :
    a = true ∨ (b ^^ c) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma parity_3_xor_cyc1 {a b c : Bool} (h : (a ^^ b ^^ c) = true) :
    (b ^^ a ^^ c) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma parity_3_xor_cyc2 {a b c : Bool} (h : (a ^^ b ^^ c) = true) :
    (c ^^ a ^^ b) = true := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma parity_3_xor_false {a b c : Bool} (h : (a ^^ b ^^ c) = false) :
    a = true ∨ (b ^^ c) = false := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma parity_3_xor_false_cyc1 {a b c : Bool} (h : (a ^^ b ^^ c) = false) :
    (b ^^ a ^^ c) = false := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma parity_3_xor_false_cyc2 {a b c : Bool} (h : (a ^^ b ^^ c) = false) :
    (c ^^ a ^^ b) = false := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma xor3_true_of_false_xor2 {i j k l : Bool}
    (h1 : (i ^^ j ^^ k) = false) (h2 : (k ^^ l) = true) :
    (i ^^ j ^^ l) = true := by
  cases i <;> cases j <;> cases k <;> cases l <;> simp_all

private lemma xor4_true_of_false_xor2 {m i j k l : Bool}
    (h1 : (m ^^ i ^^ j ^^ k) = false) (h2 : (k ^^ l) = true) :
    (m ^^ i ^^ j ^^ l) = true := by
  cases m <;> cases i <;> cases j <;> cases k <;> cases l <;> simp_all

private lemma xor4_true_c1 {m i j l : Bool} (h : (m ^^ i ^^ j ^^ l) = true) :
    m = true ∨ i = true ∨ (j ^^ l) = true := by
  cases m <;> cases i <;> cases j <;> cases l <;> simp_all

private lemma xor4_true_c2 {m i j l : Bool} (h : (m ^^ i ^^ j ^^ l) = true) :
    m = true ∨ j = true ∨ (i ^^ l) = true := by
  cases m <;> cases i <;> cases j <;> cases l <;> simp_all

private lemma xor4_true_c3 {m i j l : Bool} (h : (m ^^ i ^^ j ^^ l) = true) :
    m = true ∨ l = true ∨ (i ^^ j) = true := by
  cases m <;> cases i <;> cases j <;> cases l <;> simp_all

private lemma xor3_true_of_xor4_true {m i j l q : Bool}
    (h1 : (m ^^ i ^^ j ^^ l) = true) (h2 : ¬ (m = true ∨ (q ^^ l) = true)) :
    (i ^^ j ^^ q) = true := by
  cases m <;> cases i <;> cases j <;> cases l <;> cases q <;> simp_all

private lemma xor4_false_c1 {m i j k : Bool} (h : (m ^^ i ^^ j ^^ k) = false) :
    m = true ∨ i = true ∨ (j ^^ k) = false := by
  cases m <;> cases i <;> cases j <;> cases k <;> simp_all

private lemma xor4_false_c2 {m i j k : Bool} (h : (m ^^ i ^^ j ^^ k) = false) :
    m = true ∨ j = true ∨ (i ^^ k) = false := by
  cases m <;> cases i <;> cases j <;> cases k <;> simp_all

private lemma xor4_false_c3 {m i j k : Bool} (h : (m ^^ i ^^ j ^^ k) = false) :
    m = true ∨ k = true ∨ (i ^^ j) = false := by
  cases m <;> cases i <;> cases j <;> cases k <;> simp_all

private lemma xor3_true_of_xor4_false {m i j k q : Bool}
    (h1 : (m ^^ i ^^ j ^^ k) = false) (h2 : ¬ (m = true ∨ (q ^^ k) = false)) :
    (i ^^ j ^^ q) = true := by
  cases m <;> cases i <;> cases j <;> cases k <;> cases q <;> simp_all

private lemma xor3_false_of_xor4_false {m i j k q : Bool}
    (h1 : (m ^^ i ^^ j ^^ k) = false) (h2 : ¬ (m = true ∨ (q ^^ k) = true)) :
    (i ^^ j ^^ q) = false := by
  cases m <;> cases i <;> cases j <;> cases k <;> cases q <;> simp_all

private lemma xor4_false_same_outer {a b c : Bool} (h : (b ^^ c) = false) :
    (a ^^ b ^^ c ^^ a) = false := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma xor4_false_same_mid {a b c : Bool} (h : (b ^^ c) = false) :
    (b ^^ a ^^ c ^^ a) = false := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma xor3_eq_same_outer {a m : Bool} : (a ^^ m ^^ a) = m := by
  cases a <;> cases m <;> rfl

private lemma xor3_false_eq_r {a b m : Bool} (h : (a ^^ b) = false) : (a ^^ b ^^ m) = m := by
  cases a <;> cases b <;> cases m <;> simp_all

private lemma xor3_eq_of_eq23 {a b c m : Bool} (h : (b ^^ c) = false) :
    (b ^^ m ^^ a) = (a ^^ c ^^ m) := by
  cases a <;> cases b <;> cases c <;> cases m <;> simp_all

private lemma wormholeJetD1_parity {g0 f' g' r θ : ℝ} {q a b : Fin 4}
    (h : isPhi q = true ∨ Bool.xor (isPhi a) (isPhi b) = true) :
    wormholeJetD1 g0 f' g' r θ q a b = 0 := by
  fin_cases q <;> fin_cases a <;> fin_cases b <;> simp_all [isPhi, wormholeJetD1_apply]

private lemma wormholeJetD2_parity {g0 f'' g' g'' r θ : ℝ} {m q a b : Fin 4}
    (h : isPhi m = true ∨ isPhi q = true ∨ Bool.xor (isPhi a) (isPhi b) = true) :
    wormholeJetD2 g0 f'' g' g'' r θ m q a b = 0 := by
  fin_cases m <;> fin_cases q <;> fin_cases a <;> fin_cases b <;>
    simp_all [isPhi, wormholeJetD2_apply]

private lemma axialJetD1_parity {u1 v1 : Fin 4 → ℝ} (hu : u1 3 = 0) (hv : v1 3 = 0)
    {q a b : Fin 4} (h : isPhi q = true ∨ Bool.xor (isPhi a) (isPhi b) = false) :
    axialJetD1 u1 v1 q a b = 0 := by
  fin_cases q <;> fin_cases a <;> fin_cases b <;> simp_all [isPhi, axialJetD1]

private lemma axialJetD2_parity {u2 v2 : Fin 4 → Fin 4 → ℝ}
    (hu : ∀ m, u2 m 3 = 0 ∧ u2 3 m = 0) (hv : ∀ m, v2 m 3 = 0 ∧ v2 3 m = 0)
    {m q a b : Fin 4} (h : isPhi m = true ∨ isPhi q = true ∨ Bool.xor (isPhi a) (isPhi b) = false) :
    axialJetD2 u2 v2 m q a b = 0 := by
  fin_cases m <;> fin_cases q <;> fin_cases a <;> fin_cases b <;>
    simp_all [isPhi, axialJetD2]

private lemma christoffelOfJetInv_wormhole_parity {d : Fin 4 → ℝ} {g0 f' g' r θ : ℝ}
    {i j k : Fin 4} (h : Bool.xor (Bool.xor (isPhi i) (isPhi j)) (isPhi k) = true) :
    christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) i j k = 0 := by
  rw [christoffelOfJetInv, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hkl : k = l
  · subst hkl
    have hi := parity_3_xor h
    have hj := parity_3_xor (parity_3_xor_cyc1 h)
    have hk := parity_3_xor (parity_3_xor_cyc2 h)
    rw [wormholeJetD1_parity hi, wormholeJetD1_parity hj, wormholeJetD1_parity hk]
    ring
  · simp [hkl]

private lemma christoffelVarOfJet_axial_parity {d : Fin 4 → ℝ} {a1 b1 g0 f' g' r θ : ℝ}
    {u1 v1 : Fin 4 → ℝ} (hu : u1 3 = 0) (hv : v1 3 = 0) {i j k : Fin 4}
    (h : Bool.xor (Bool.xor (isPhi i) (isPhi j)) (isPhi k) = false) :
    christoffelVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
      (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) i j k = 0 := by
  rw [christoffelVarOfJet, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have h1 : Matrix.of (axialInv1 a1 b1) k l *
      (wormholeJetD1 g0 f' g' r θ i j l + wormholeJetD1 g0 f' g' r θ j i l -
        wormholeJetD1 g0 f' g' r θ l i j) = 0 := by
    by_cases hkl : Bool.xor (isPhi k) (isPhi l) = true
    · have hl : Bool.xor (Bool.xor (isPhi i) (isPhi j)) (isPhi l) = true :=
        xor3_true_of_false_xor2 h hkl
      have hi := parity_3_xor hl
      have hj := parity_3_xor (parity_3_xor_cyc1 hl)
      have hl' := parity_3_xor (parity_3_xor_cyc2 hl)
      rw [wormholeJetD1_parity hi, wormholeJetD1_parity hj, wormholeJetD1_parity hl']
      ring
    · have ha : axialInv1 a1 b1 k l = 0 := by
        fin_cases k <;> fin_cases l <;> simp_all [isPhi, axialInv1]
      simp [Matrix.of_apply, ha]
  have h2 : Matrix.diagonal d k l *
      (axialJetD1 u1 v1 i j l + axialJetD1 u1 v1 j i l - axialJetD1 u1 v1 l i j) = 0 := by
    by_cases hkl : k = l
    · subst hkl
      have hi := parity_3_xor_false h
      have hj := parity_3_xor_false (parity_3_xor_false_cyc1 h)
      have hk := parity_3_xor_false (parity_3_xor_false_cyc2 h)
      rw [axialJetD1_parity hu hv hi, axialJetD1_parity hu hv hj, axialJetD1_parity hu hv hk]
      ring
    · simp [hkl]
  rw [h1, h2, add_zero]

private lemma christoffelDerivVarOfJet_axial_parity {d : Fin 4 → ℝ}
    {a1 b1 g0 f' f'' g' g'' r θ : ℝ} {u1 v1 : Fin 4 → ℝ} {u2 v2 : Fin 4 → Fin 4 → ℝ}
    (hu1 : u1 3 = 0) (hv1 : v1 3 = 0)
    (hu2 : ∀ m, u2 m 3 = 0 ∧ u2 3 m = 0) (hv2 : ∀ m, v2 m 3 = 0 ∧ v2 3 m = 0)
    {m i j k : Fin 4}
    (h : Bool.xor (Bool.xor (Bool.xor (isPhi m) (isPhi i)) (isPhi j)) (isPhi k) = false) :
    christoffelDerivVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
      (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1)
      (wormholeJetD2 g0 f'' g' g'' r θ) (axialJetD2 u2 v2) m i j k = 0 := by
  rw [christoffelDerivVarOfJet]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have h1 : Matrix.of (axialInv1 a1 b1) k l *
      (2⁻¹ * (wormholeJetD2 g0 f'' g' g'' r θ m i j l + wormholeJetD2 g0 f'' g' g'' r θ m j i l -
        wormholeJetD2 g0 f'' g' g'' r θ m l i j) -
        ∑ q, wormholeJetD1 g0 f' g' r θ m q l *
          christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) i j q) = 0 := by
    by_cases hkl : Bool.xor (isPhi k) (isPhi l) = true
    · have hl := xor4_true_of_false_xor2 h hkl
      rw [wormholeJetD2_parity (xor4_true_c1 hl), wormholeJetD2_parity (xor4_true_c2 hl),
        wormholeJetD2_parity (xor4_true_c3 hl)]
      have hq0 : ∑ q, wormholeJetD1 g0 f' g' r θ m q l *
          christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) i j q = 0 := by
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        by_cases hmq : isPhi m = true ∨ Bool.xor (isPhi q) (isPhi l) = true
        · rw [wormholeJetD1_parity hmq, zero_mul]
        · rw [christoffelOfJetInv_wormhole_parity (xor3_true_of_xor4_true hl hmq), mul_zero]
      rw [hq0]; ring
    · have ha : axialInv1 a1 b1 k l = 0 := by
        fin_cases k <;> fin_cases l <;> simp_all [isPhi, axialInv1]
      simp [Matrix.of_apply, ha]
  have h2 : Matrix.diagonal d k l *
      (2⁻¹ * (axialJetD2 u2 v2 m i j l + axialJetD2 u2 v2 m j i l - axialJetD2 u2 v2 m l i j) -
        ∑ q, (axialJetD1 u1 v1 m q l *
            christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) i j q +
          wormholeJetD1 g0 f' g' r θ m q l *
            christoffelVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
              (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) i j q)) = 0 := by
    by_cases hkl : k = l
    · subst hkl
      rw [axialJetD2_parity hu2 hv2 (xor4_false_c1 h),
        axialJetD2_parity hu2 hv2 (xor4_false_c2 h),
        axialJetD2_parity hu2 hv2 (xor4_false_c3 h)]
      have hq0 : ∑ q, (axialJetD1 u1 v1 m q k *
            christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) i j q +
          wormholeJetD1 g0 f' g' r θ m q k *
            christoffelVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
              (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) i j q) = 0 := by
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hA : axialJetD1 u1 v1 m q k *
            christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) i j q = 0 := by
          by_cases hmq : isPhi m = true ∨ Bool.xor (isPhi q) (isPhi k) = false
          · rw [axialJetD1_parity hu1 hv1 hmq, zero_mul]
          · rw [christoffelOfJetInv_wormhole_parity (xor3_true_of_xor4_false h hmq), mul_zero]
        have hB : wormholeJetD1 g0 f' g' r θ m q k *
            christoffelVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
              (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) i j q = 0 := by
          by_cases hmq : isPhi m = true ∨ Bool.xor (isPhi q) (isPhi k) = true
          · rw [wormholeJetD1_parity hmq, zero_mul]
          · rw [christoffelVarOfJet_axial_parity hu1 hv1 (xor3_false_of_xor4_false h hmq),
              mul_zero]
        rw [hA, hB, add_zero]
      rw [hq0]; ring
    · simp [hkl]
  rw [h1, h2, add_zero]

/-- Vanishing of the Ricci variation `∑ i, δR^i_{jki}` for same-parity indices
`(isPhi j ^^ isPhi k) = false` along an axisymmetric axial perturbation. -/
theorem riemannVarOfJet_axial_sameParity {d : Fin 4 → ℝ} {a1 b1 g0 f' f'' g' g'' r θ : ℝ}
    {u1 v1 : Fin 4 → ℝ} {u2 v2 : Fin 4 → Fin 4 → ℝ}
    (hu1 : u1 3 = 0) (hv1 : v1 3 = 0)
    (hu2 : ∀ m, u2 m 3 = 0 ∧ u2 3 m = 0) (hv2 : ∀ m, v2 m 3 = 0 ∧ v2 3 m = 0)
    {j k : Fin 4} (hjk : Bool.xor (isPhi j) (isPhi k) = false) :
    ∑ i, riemannVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
      (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1)
      (wormholeJetD2 g0 f'' g' g'' r θ) (axialJetD2 u2 v2) i j k i = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [riemannVarOfJet]
  have hd1 := christoffelDerivVarOfJet_axial_parity
    (d := d) (a1 := a1) (b1 := b1) (g0 := g0) (f' := f') (f'' := f'') (g' := g') (g'' := g'')
    (r := r) (θ := θ) hu1 hv1 hu2 hv2 (xor4_false_same_outer (a := isPhi i) hjk)
  have hd2 := christoffelDerivVarOfJet_axial_parity
    (d := d) (a1 := a1) (b1 := b1) (g0 := g0) (f' := f') (f'' := f'') (g' := g') (g'' := g'')
    (r := r) (θ := θ) hu1 hv1 hu2 hv2 (xor4_false_same_mid (a := isPhi i) hjk)
  have hm : ∑ m, (christoffelVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
        (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) j k m *
        christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) i m i +
      christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) j k m *
        christoffelVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
          (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) i m i -
      (christoffelVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
          (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) i k m *
          christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) j m i +
        christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) i k m *
          christoffelVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
            (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) j m i)) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have ht1 : christoffelVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
          (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) j k m *
          christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) i m i +
        christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) j k m *
          christoffelVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
            (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) i m i = 0 := by
      cases hm_b : isPhi m
      · have hp1 : (isPhi j ^^ isPhi k ^^ isPhi m) = false := by
          rw [xor3_false_eq_r hjk, hm_b]
        have hp2 : (isPhi i ^^ isPhi m ^^ isPhi i) = false := by
          rw [xor3_eq_same_outer, hm_b]
        rw [christoffelVarOfJet_axial_parity hu1 hv1 hp1, zero_mul,
          christoffelVarOfJet_axial_parity hu1 hv1 hp2, mul_zero, add_zero]
      · have hp1 : (isPhi j ^^ isPhi k ^^ isPhi m) = true := by
          rw [xor3_false_eq_r hjk, hm_b]
        have hp2 : (isPhi i ^^ isPhi m ^^ isPhi i) = true := by
          rw [xor3_eq_same_outer, hm_b]
        rw [christoffelOfJetInv_wormhole_parity hp2, mul_zero,
          christoffelOfJetInv_wormhole_parity hp1, zero_mul, add_zero]
    have ht2 : christoffelVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
          (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) i k m *
          christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) j m i +
        christoffelOfJetInv (Matrix.diagonal d) (wormholeJetD1 g0 f' g' r θ) i k m *
          christoffelVarOfJet (Matrix.diagonal d) (Matrix.of (axialInv1 a1 b1))
            (wormholeJetD1 g0 f' g' r θ) (axialJetD1 u1 v1) j m i = 0 := by
      cases hikm : Bool.xor (Bool.xor (isPhi i) (isPhi k)) (isPhi m)
      · have hjmi : (isPhi j ^^ isPhi m ^^ isPhi i) = false := by
          rw [xor3_eq_of_eq23 hjk]; exact hikm
        rw [christoffelVarOfJet_axial_parity hu1 hv1 hikm, zero_mul,
          christoffelVarOfJet_axial_parity hu1 hv1 hjmi, mul_zero, add_zero]
      · have hjmi : (isPhi j ^^ isPhi m ^^ isPhi i) = true := by
          rw [xor3_eq_of_eq23 hjk]; exact hikm
        rw [christoffelOfJetInv_wormhole_parity hjmi, mul_zero,
          christoffelOfJetInv_wormhole_parity hikm, zero_mul, add_zero]
    rw [ht1, ht2, sub_self]
  rw [hd1, hd2, sub_self, zero_add, hm]

end Papers.arxiv_2605_03025
