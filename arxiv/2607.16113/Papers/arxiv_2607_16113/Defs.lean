module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Duncan, Ana Vargas, "Sharp L^4
   restriction estimates for surfaces of codimension two in R^5", arXiv:2607.16113,
   https://arxiv.org/abs/2607.16113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.LinearAlgebra.Matrix.QuadraticForm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions for Quadratic Codimension-2 Fourier Restriction in `ℝ^5`

Core definitions and APIs from Section 1 (and `[0, 1]^3` from Section 3) of Jennifer Duncan and
Ana Vargas, *Sharp $L^4$ restriction estimates for surfaces of codimension two in $\mathbb{R}^5$*
(`arXiv:2607.16113v1`).

## Main declarations

* `Papers.«arxiv-2607.16113».quadForm`, `Papers.«arxiv-2607.16113».quadSurfaceMap`,
  `Papers.«arxiv-2607.16113».quadSurface`: quadratic forms and 3-surfaces in `ℝ⁵`.
* `Papers.«arxiv-2607.16113».quadExtensionOp`, `Papers.«arxiv-2607.16113».HoldsQuadRestriction`,
  `Papers.«arxiv-2607.16113».holdsQuadRestriction_iff_integrableOn`: extension operator and
  `R_S^*(p → q)`.
* `Papers.«arxiv-2607.16113».IsIrreducibleQuadPair`,
  `Papers.«arxiv-2607.16113».AreEquivQuadPairs`,
  `Papers.«arxiv-2607.16113».areEquivQuadPairs_iff_quadForm`,
  `Papers.«arxiv-2607.16113».isIrreducibleQuadPair_iff_not_exists_omits`: irreducibility and pair
  equivalence.
* `Papers.«arxiv-2607.16113».SatisfiesCM`, `Papers.«arxiv-2607.16113».satisfiesCM_iff_annulus`,
  `Papers.«arxiv-2607.16113».SatisfiesD`, `Papers.«arxiv-2607.16113».restrictedMatrixRank`,
  `Papers.«arxiv-2607.16113».hyperplaneMaxRank`, `Papers.«arxiv-2607.16113».SatisfiesR`: `(CM)`,
  `(D)`, and `(R_{d'})`.
* `Papers.«arxiv-2607.16113».cmDiagMatA`, `Papers.«arxiv-2607.16113».cmDiagMatB`,
  `Papers.«arxiv-2607.16113».cmCrossMatA`, `Papers.«arxiv-2607.16113».cmCrossMatB`,
  `Papers.«arxiv-2607.16113».dr1CubicMatA`, `Papers.«arxiv-2607.16113».dr1CubicMatB`,
  `Papers.«arxiv-2607.16113».dr1DiagMatA`, `Papers.«arxiv-2607.16113».dr1DiagMatB`: normal-form
  symmetric matrices.

## Source correspondence

From `L4-estimates_archiv_submission.tex`:
* `\eqref{surface}`, `\eqref{operator}`, `\eqref{estimate}`: `quadForm`, `quadSurfaceMap`,
  `quadSurface`, `quadExtensionOp`, `HoldsQuadRestriction`.
* Line 235; `\eqref{equiv}`, `(2.5)` (L240–246): `IsIrreducibleQuadPair`,
  `isIrreducibleQuadPair_iff_not_exists_omits`, `AreEquivQuadPairs`,
  `areEquivQuadPairs_iff_quadForm`.
* `\eqref{CM}`, `\eqref{D}`, `\eqref{Rd}`: `SatisfiesCM`, `satisfiesCM_iff_annulus`, `SatisfiesD`,
  `hyperplaneMaxRank`, `SatisfiesR`.
* Normal forms (`\ref{classification}`, `\ref{linearDR1}`, `\ref{bilinearCM}`, `\ref{bilinearDR1}`):
  `cmDiagMatA`, `cmDiagMatB`, `cmCrossMatA`, `cmCrossMatB`,
  `dr1CubicMatA`, `dr1CubicMatB`, `dr1DiagMatA`, `dr1DiagMatB`.

## Formalization notes

* **Line 235**: The irreducibility gloss equates `LinearIndependent ℝ ![A, B] ∧ ker A ∩ ker B = {0}`
  with the absence of a linear coordinate change making both forms omit a common variable. For
  symmetric `A, B`, coordinate omission is equivalent to `ker A ∩ ker B = {0}` alone
  (`commonKer_eq_bot_iff_not_exists_gl_omits`), while linear independence is independent (`(1, 1)`
  witnesses `not_isIrreducibleQuadPair_one_one_and_not_exists_omits`).
* **Line 257 (`\eqref{CM}`)**: The displayed formula omits `< \infty`; `SatisfiesCM` includes `< ⊤`.
* **Line 355 (`\ref{basic}`(b))**: `(A, B) ≡ (A, λ • B)` requires `λ ≠ 0`, and `M₃ = I` is a typo
  for `M₁ = I`; `areEquivQuadPairs_smul_right` assumes `λ ≠ 0`.
-/

@[expose] public section

open scoped ENNReal FourierTransform Matrix Real

namespace Papers.arxiv_2607_16113
open MeasureTheory
noncomputable section
section QuadForm

/-- The real quadratic form `ξ ↦ ξᵀ A ξ` on `EuclideanSpace ℝ (Fin 3)`. -/
def quadForm (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dotProduct ξ.ofLp (A *ᵥ ξ.ofLp)

theorem quadForm_def (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm A ξ = dotProduct ξ.ofLp (A *ᵥ ξ.ofLp) := rfl
@[simp] theorem quadForm_zero (A : Matrix (Fin 3) (Fin 3) ℝ) : quadForm A 0 = 0 := by
  simp [quadForm]
@[simp] theorem quadForm_zero_mat (ξ : EuclideanSpace ℝ (Fin 3)) : quadForm 0 ξ = 0 := by
  simp [quadForm]
@[simp] theorem quadForm_neg (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm A (-ξ) = quadForm A ξ := by simp [quadForm, Matrix.mulVec_neg]
@[simp] theorem quadForm_neg_mat (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm (-A) ξ = -quadForm A ξ := by simp [quadForm, Matrix.neg_mulVec]
@[simp] theorem quadForm_smul (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : quadForm A (c • ξ) = c ^ 2 * quadForm A ξ := by
  simp only [quadForm, WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]; ring
@[simp] theorem quadForm_add_mat (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : quadForm (A + B) ξ = quadForm A ξ + quadForm B ξ := by
  simp [quadForm, Matrix.add_mulVec, dotProduct_add]
@[simp] theorem quadForm_sub_mat (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : quadForm (A - B) ξ = quadForm A ξ - quadForm B ξ := by
  simp [quadForm, Matrix.sub_mulVec, dotProduct_sub]
@[simp] theorem quadForm_smul_mat (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : quadForm (c • A) ξ = c * quadForm A ξ := by
  simp [quadForm, Matrix.smul_mulVec, dotProduct_smul]
@[simp] theorem quadForm_transpose (A : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : quadForm Aᵀ ξ = quadForm A ξ := by
  simp [quadForm, Matrix.dotProduct_transpose_mulVec]

/-- Pulling back `quadForm A` by `M` replaces `A` with `Mᵀ * A * M`. -/
theorem quadForm_mulVec (A M : Matrix (Fin 3) (Fin 3) ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm A (WithLp.toLp 2 (M *ᵥ ξ.ofLp)) = quadForm (Mᵀ * A * M) ξ := by
  simp only [quadForm, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.vecMul_transpose,
    Matrix.dotProduct_mulVec]
/-- `quadForm A` agrees with Mathlib's bilinear-to-quadratic map of `Matrix.toLinearMap₂' ℝ A`. -/
theorem quadForm_eq_toQuadraticMap (A : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm A ξ = LinearMap.BilinMap.toQuadraticMap (Matrix.toLinearMap₂' ℝ A) ξ.ofLp := by
  simp [quadForm, Matrix.toLinearMap₂'_apply']
/-- Double-sum expansion of `quadForm A ξ`. -/
theorem quadForm_eq_sum (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm A ξ = ∑ i : Fin 3, ∑ j : Fin 3, A i j * ξ i * ξ j := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ξ.ofLp i * (A i j * ξ.ofLp j) = A i j * ξ i * ξ j; ring
/-- Explicit 3-variable coordinate expansion of `quadForm A ξ`. -/
theorem quadForm_eq_coords (A : Matrix (Fin 3) (Fin 3) ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm A ξ = A 0 0 * ξ 0 ^ 2 + A 1 1 * ξ 1 ^ 2 + A 2 2 * ξ 2 ^ 2 +
      (A 0 1 + A 1 0) * ξ 0 * ξ 1 + (A 0 2 + A 2 0) * ξ 0 * ξ 2 +
      (A 1 2 + A 2 1) * ξ 1 * ξ 2 := by
  rw [quadForm_eq_sum]; simp only [Fin.sum_univ_three]; ring
/-- Line expansion of `quadForm A` for a symmetric matrix `A`. -/
theorem quadForm_add_smul_of_isSymm {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (ξ η : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : quadForm A (ξ + t • η) =
      quadForm A ξ + 2 * t * dotProduct η.ofLp (A *ᵥ ξ.ofLp) + t ^ 2 * quadForm A η := by
  simpa only [quadForm, WithLp.ofLp_add, WithLp.ofLp_smul] using
    hA.dotProduct_mulVec_add_smul ξ.ofLp η.ofLp t
/-- Two symmetric `3 × 3` real matrices with equal quadratic forms are equal. -/
theorem eq_of_isSymm_of_quadForm_eq {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ ξ : EuclideanSpace ℝ (Fin 3), quadForm A ξ = quadForm B ξ) : A = B := by
  ext i j
  have hpol (u v : EuclideanSpace ℝ (Fin 3)) :
      dotProduct v.ofLp (A *ᵥ u.ofLp) = dotProduct v.ofLp (B *ᵥ u.ofLp) := by
    have h1 := h (u + v)
    rw [← one_smul ℝ v, quadForm_add_smul_of_isSymm hA, quadForm_add_smul_of_isSymm hB,
      h u, h v] at h1; linarith
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
    hpol (WithLp.toLp 2 (Pi.single j 1)) (WithLp.toLp 2 (Pi.single i 1))
/-- `quadForm A` is `C^n`-smooth for every regularity order `n`. -/
theorem contDiff_quadForm {n : WithTop ℕ∞} (A : Matrix (Fin 3) (Fin 3) ℝ) :
    ContDiff ℝ n (quadForm A) := by
  rw [show quadForm A = fun ξ : EuclideanSpace ℝ (Fin 3) =>
      ∑ i : Fin 3, ∑ j : Fin 3, A i j * ξ i * ξ j from funext (quadForm_eq_sum A)]
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have hc (k : Fin 3) : ContDiff ℝ n (fun ξ : EuclideanSpace ℝ (Fin 3) => ξ k) :=
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul (hc i)).mul (hc j)
/-- `quadForm A` is differentiable everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem differentiable_quadForm (A : Matrix (Fin 3) (Fin 3) ℝ) : Differentiable ℝ (quadForm A) :=
  (contDiff_quadForm (n := 1) A).differentiable one_ne_zero
/-- `quadForm A` is continuous on `EuclideanSpace ℝ (Fin 3)`. -/
@[fun_prop] theorem continuous_quadForm (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (quadForm A) := (contDiff_quadForm (n := 0) A).continuous
end QuadForm

section QuadSurface
/-- The quadratic graph parametrization `ξ ↦ (ξ₁, ξ₂, ξ₃, Q_A(ξ), Q_B(ξ))` into `ℝ⁵`. -/
def quadSurfaceMap (A B : Matrix (Fin 3) (Fin 3) ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![ξ 0, ξ 1, ξ 2, quadForm A ξ, quadForm B ξ]
theorem quadSurfaceMap_def (A B : Matrix (Fin 3) (Fin 3) ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadSurfaceMap A B ξ = WithLp.toLp 2 ![ξ 0, ξ 1, ξ 2, quadForm A ξ, quadForm B ξ] := rfl
/-- The quadratic 3-surface `S = Σ(K) ⊂ ℝ⁵` associated to `(A, B)` and a domain `K ⊂ ℝ³`. -/
def quadSurface (A B : Matrix (Fin 3) (Fin 3) ℝ) (K : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 5)) := quadSurfaceMap A B '' K
theorem quadSurface_def (A B : Matrix (Fin 3) (Fin 3) ℝ) (K : Set (EuclideanSpace ℝ (Fin 3))) :
    quadSurface A B K = quadSurfaceMap A B '' K := rfl
theorem mem_quadSurface_iff {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 3))} {y : EuclideanSpace ℝ (Fin 5)} :
    y ∈ quadSurface A B K ↔ ∃ ξ ∈ K, quadSurfaceMap A B ξ = y := Iff.rfl
@[simp] theorem quadSurfaceMap_apply_zero (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : quadSurfaceMap A B ξ 0 = ξ 0 := rfl
@[simp] theorem quadSurfaceMap_apply_one (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : quadSurfaceMap A B ξ 1 = ξ 1 := rfl
@[simp] theorem quadSurfaceMap_apply_two (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : quadSurfaceMap A B ξ 2 = ξ 2 := rfl
@[simp] theorem quadSurfaceMap_apply_three (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : quadSurfaceMap A B ξ 3 = quadForm A ξ := rfl
@[simp] theorem quadSurfaceMap_apply_four (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (ξ : EuclideanSpace ℝ (Fin 3)) : quadSurfaceMap A B ξ 4 = quadForm B ξ := rfl
/-- The surface parametrization `quadSurfaceMap A B` is injective. -/
theorem quadSurfaceMap_injective (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    Function.Injective (quadSurfaceMap A B) := by
  intro ξ η h; ext i; fin_cases i
  · exact congrArg (fun v => v 0) h
  · exact congrArg (fun v => v 1) h
  · exact congrArg (fun v => v 2) h
/-- Explicit inner-product expansion against `quadSurfaceMap A B ξ`. -/
theorem inner_quadSurfaceMap (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) (ξ : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x (quadSurfaceMap A B ξ) =
      x 0 * ξ 0 + x 1 * ξ 1 + x 2 * ξ 2 + x 3 * quadForm A ξ + x 4 * quadForm B ξ := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_five, RCLike.inner_apply, conj_trivial, quadSurfaceMap_apply_zero,
    quadSurfaceMap_apply_one, quadSurfaceMap_apply_two, quadSurfaceMap_apply_three,
    quadSurfaceMap_apply_four]; ring
/-- `quadSurfaceMap A B` is `C^n`-smooth for every regularity order `n`. -/
theorem contDiff_quadSurfaceMap {n : WithTop ℕ∞} (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    ContDiff ℝ n (quadSurfaceMap A B) := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · exact (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  · exact (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  · exact (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  · exact contDiff_quadForm A
  · exact contDiff_quadForm B
/-- `quadSurfaceMap A B` is differentiable everywhere on `EuclideanSpace ℝ (Fin 3)`. -/
theorem differentiable_quadSurfaceMap (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    Differentiable ℝ (quadSurfaceMap A B) :=
  (contDiff_quadSurfaceMap (n := 1) A B).differentiable one_ne_zero
/-- `quadSurfaceMap A B` is continuous. -/
@[fun_prop] theorem continuous_quadSurfaceMap (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (quadSurfaceMap A B) := (contDiff_quadSurfaceMap (n := 0) A B).continuous
/-- `quadSurfaceMap A B` is Borel measurable. -/
@[fun_prop] theorem measurable_quadSurfaceMap (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    Measurable (quadSurfaceMap A B) := (continuous_quadSurfaceMap A B).measurable
/-- The quadratic surface `quadSurface A B K` is compact whenever `K` is compact. -/
theorem isCompact_quadSurface {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) :
    IsCompact (quadSurface A B K) := hK.image (continuous_quadSurfaceMap A B)

end QuadSurface

section ExtensionAndRestriction
/-- The Fourier extension operator `E_S` associated to `(A, B)` over `K ⊂ ℝ³`. -/
def quadExtensionOp (A B : Matrix (Fin 3) (Fin 3) ℝ) (K : Set (EuclideanSpace ℝ (Fin 3)))
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 5)) : ℂ :=
  ∫ ξ in K, Complex.exp (Complex.I * (inner ℝ x (quadSurfaceMap A B ξ) : ℂ)) * f ξ
theorem quadExtensionOp_def (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) : quadExtensionOp A B K f x =
      ∫ ξ in K, Complex.exp (Complex.I * (inner ℝ x (quadSurfaceMap A B ξ) : ℂ)) * f ξ := rfl
private theorem norm_exp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
private theorem continuous_exp_I_inner (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : Continuous (fun ξ : EuclideanSpace ℝ (Fin 3) =>
      Complex.exp (Complex.I * (inner ℝ x (quadSurfaceMap A B ξ) : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_const.inner (continuous_quadSurfaceMap A B))))
/-- The oscillatory integrand of `quadExtensionOp A B K f x` is integrable on `K` iff `f` is. -/
theorem integrableOn_quadExtensionOp_integrand_iff (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) : IntegrableOn (fun ξ =>
      Complex.exp (Complex.I * (inner ℝ x (quadSurfaceMap A B ξ) : ℂ)) * f ξ) K ↔
      IntegrableOn f K := by
  let φ : EuclideanSpace ℝ (Fin 3) → ℂ := fun ξ =>
    Complex.exp (Complex.I * (inner ℝ x (quadSurfaceMap A B ξ) : ℂ))
  have hφc : Continuous φ := continuous_exp_I_inner A B x
  refine ⟨fun hf => ?_, fun hf =>
    hf.bdd_mul (c := 1) hφc.aestronglyMeasurable (ae_of_all _ fun ξ => by simp)⟩
  exact (hf.bdd_mul (c := 1) (hφc.inv₀ fun ξ => Complex.exp_ne_zero _).aestronglyMeasurable
    (ae_of_all _ fun ξ => by simp [φ])).congr (ae_of_all _ fun ξ => by simp [φ])
@[simp] theorem quadExtensionOp_zero (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 5)) :
    quadExtensionOp A B K 0 x = 0 := by simp [quadExtensionOp]
@[simp] theorem quadExtensionOp_const_mul (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (c : ℂ) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) :
    quadExtensionOp A B K (fun ξ => c * f ξ) x = c * quadExtensionOp A B K f x := by
  simp only [quadExtensionOp, ← integral_const_mul]; congr 1 with ξ; ring
/-- Additivity of `quadExtensionOp` for `L¹(K)` functions. -/
theorem quadExtensionOp_add (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : IntegrableOn f K) (hg : IntegrableOn g K) (x : EuclideanSpace ℝ (Fin 5)) :
    quadExtensionOp A B K (f + g) x = quadExtensionOp A B K f x + quadExtensionOp A B K g x := by
  simp only [quadExtensionOp, Pi.add_apply, mul_add]
  exact integral_add ((integrableOn_quadExtensionOp_integrand_iff A B K f x).mpr hf)
    ((integrableOn_quadExtensionOp_integrand_iff A B K g x).mpr hg)
/-- `quadExtensionOp` depends only on the `volume.restrict K`-a.e. equivalence class of `f`. -/
theorem quadExtensionOp_congr_ae (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (h : f =ᵐ[volume.restrict K] g) (x : EuclideanSpace ℝ (Fin 5)) :
    quadExtensionOp A B K f x = quadExtensionOp A B K g x := by
  refine integral_congr_ae ?_; filter_upwards [h] with ξ hξ; simp [hξ]
/-- Pointwise `L¹(K)` bound `‖E_S f(x)‖ ≤ ∫ ξ in K, ‖f ξ‖`. -/
theorem norm_quadExtensionOp_le (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) : ‖quadExtensionOp A B K f x‖ ≤ ∫ ξ in K, ‖f ξ‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1 with ξ; rw [norm_mul, norm_exp_I_mul_real, one_mul]
/-- The extension operator `quadExtensionOp A B K f` is continuous on `ℝ⁵` when `f ∈ L¹(K)`. -/
theorem continuous_quadExtensionOp (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : IntegrableOn f K) : Continuous (quadExtensionOp A B K f) := by
  refine continuous_of_dominated (bound := fun ξ => ‖f ξ‖)
    (fun x => ((integrableOn_quadExtensionOp_integrand_iff A B K f x).mpr hf).aestronglyMeasurable)
    (fun x => ae_of_all _ fun ξ => by rw [norm_mul, norm_exp_I_mul_real, one_mul]) hf.norm
    (ae_of_all _ fun ξ => (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
      continuous_const)
/-- Expressing the phase of `quadExtensionOp` via Mathlib's `Real.fourierChar`. -/
theorem quadExtensionOp_eq_fourierChar (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (f : EuclideanSpace ℝ (Fin 3) → ℂ)
    (x : EuclideanSpace ℝ (Fin 5)) : quadExtensionOp A B K f x =
      ∫ ξ in K, (Real.fourierChar (inner ℝ x ((2 * π)⁻¹ • quadSurfaceMap A B ξ)) : ℂ) * f ξ := by
  simp only [quadExtensionOp]; congr 1 with ξ
  rw [mul_comm Complex.I, ← TauCeti.exp_inner_mul_I_eq_fourierChar]
/-- The adjoint restriction estimate `R_S^*(p → q)`: `‖E_S f‖_{L^q(ℝ⁵)} ≤ C ‖f‖_{L^p(K)}`. -/
def HoldsQuadRestriction (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (p q : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ,
    MemLp f p (volume.restrict K) →
    eLpNorm (quadExtensionOp A B K f) q volume ≤ ENNReal.ofReal C * eLpNorm f p (volume.restrict K)
theorem holdsQuadRestriction_def (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (p q : ℝ≥0∞) : HoldsQuadRestriction A B K p q ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, MemLp f p (volume.restrict K) →
        eLpNorm (quadExtensionOp A B K f) q volume ≤
          ENNReal.ofReal C * eLpNorm f p (volume.restrict K) := Iff.rfl
theorem holdsQuadRestriction_iff (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (p q : ℝ≥0∞) : HoldsQuadRestriction A B K p q ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, MemLp f p (volume.restrict K) →
        eLpNorm (quadExtensionOp A B K f) q volume ≤
          ENNReal.ofReal C * eLpNorm f p (volume.restrict K) := Iff.rfl
/-- For compact `K` and `1 ≤ p`, testing `HoldsQuadRestriction` against `MemLp f p` on `K` is
equivalent to testing against `IntegrableOn f K`. -/
theorem holdsQuadRestriction_iff_integrableOn {A B : Matrix (Fin 3) (Fin 3) ℝ}
    {K : Set (EuclideanSpace ℝ (Fin 3))} {p q : ℝ≥0∞} (hK : IsCompact K) (hp : 1 ≤ p) :
    HoldsQuadRestriction A B K p q ↔
      ∃ C : ℝ, 0 < C ∧ ∀ f : EuclideanSpace ℝ (Fin 3) → ℂ, IntegrableOn f K →
        eLpNorm (quadExtensionOp A B K f) q volume ≤
          ENNReal.ofReal C * eLpNorm f p (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  refine ⟨fun ⟨C, hC, hb⟩ => ⟨C, hC, fun f _ => ?_⟩, fun ⟨C, hC, hb⟩ =>
      ⟨C, hC, fun f hf => hb f (hf.integrable hp)⟩⟩
  by_cases hmem : MemLp f p (volume.restrict K)
  · exact hb f hmem
  · have htop : eLpNorm f p (volume.restrict K) = ⊤ := top_le_iff.mp (not_lt.mp hmem)
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']; exact le_top
end ExtensionAndRestriction

section IrreducibilityAndEquivalence
/-- A pair `(A, B)` of `3 × 3` real matrices is irreducible if `A` and `B` are linearly
independent and `ker(A) ∩ ker(B) = {0}`. -/
def IsIrreducibleQuadPair (A B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  LinearIndependent ℝ ![A, B] ∧ ∀ x : Fin 3 → ℝ, A *ᵥ x = 0 → B *ᵥ x = 0 → x = 0
theorem isIrreducibleQuadPair_def (A B : Matrix (Fin 3) (Fin 3) ℝ) : IsIrreducibleQuadPair A B ↔
    LinearIndependent ℝ ![A, B] ∧ ∀ x : Fin 3 → ℝ, A *ᵥ x = 0 → B *ᵥ x = 0 → x = 0 := Iff.rfl
private theorem isSymm_congr_gl {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (M : Matrix.GeneralLinearGroup (Fin 3) ℝ) : (M.1ᵀ * A * M.1).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA.eq, Matrix.mul_assoc]
private theorem gl_inv_mul_val {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (M⁻¹).1 * M.1 = 1 :=
  congrArg (fun X : Matrix.GeneralLinearGroup (Fin n) ℝ => X.1) (inv_mul_cancel M)
private theorem gl_mul_inv_val {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    M.1 * (M⁻¹).1 = 1 :=
  congrArg (fun X : Matrix.GeneralLinearGroup (Fin n) ℝ => X.1) (mul_inv_cancel M)
private theorem quadForm_omits_coord_iff_mulVec_single_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (M : Matrix.GeneralLinearGroup (Fin 3) ℝ) (i : Fin 3) :
    (∀ ξ η : EuclideanSpace ℝ (Fin 3), (∀ j : Fin 3, j ≠ i → ξ j = η j) →
      quadForm A (WithLp.toLp 2 (M.1 *ᵥ ξ.ofLp)) =
        quadForm A (WithLp.toLp 2 (M.1 *ᵥ η.ofLp))) ↔ A *ᵥ (M.1 *ᵥ Pi.single i 1) = 0 := by
  let B : Matrix (Fin 3) (Fin 3) ℝ := M.1ᵀ * A * M.1
  have hB : B.IsSymm := isSymm_congr_gl hA M
  simp_rw [quadForm_mulVec A M.1]
  constructor
  · intro homits
    have hdiag : B i i = 0 := by
      simpa [quadForm, dotProduct, Matrix.mulVec, Pi.single_apply] using
        (homits 0 (WithLp.toLp 2 (Pi.single i 1)) fun j hj => by simp [Pi.single_eq_of_ne hj]).symm
    have hrow (k : Fin 3) : B i k = 0 := by
      let ξ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single k 1)
      have heq := homits ξ (WithLp.toLp 2 (Pi.single k 1 + Pi.single i 1)) fun j hj => by
        simp [ξ, Pi.single_eq_of_ne hj]
      have hη : WithLp.toLp 2 (Pi.single k 1 + Pi.single i 1) =
          ξ + (1 : ℝ) • WithLp.toLp 2 (Pi.single i 1) := by ext j; dsimp [ξ]; simp
      rw [hη, quadForm_add_smul_of_isSymm hB] at heq
      have hself : quadForm B (WithLp.toLp 2 (Pi.single i 1)) = 0 := by
        simpa [quadForm, dotProduct, Matrix.mulVec, Pi.single_apply] using hdiag
      have hcross : dotProduct (Pi.single i 1) (B *ᵥ ξ.ofLp) = B i k := by
        simp [ξ, dotProduct, Matrix.mulVec, Pi.single_apply]
      linarith
    have hcol : B *ᵥ Pi.single i 1 = 0 := by
      ext k; simp [Matrix.mulVec, (hB.apply k i).symm, hrow k]
    have hMt : M.1ᵀ *ᵥ (A *ᵥ (M.1 *ᵥ Pi.single i 1)) = 0 := by
      have hcol' : (M.1ᵀ * (A * M.1)) *ᵥ Pi.single i 1 = 0 := by
        simpa [B, Matrix.mul_assoc] using hcol
      rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hcol'
    have hinv := congrArg (((M⁻¹).1)ᵀ *ᵥ ·) hMt
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, gl_mul_inv_val, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    exact hinv
  · intro hzero ξ η hagree
    have hdiff : η = ξ + (η i - ξ i) • WithLp.toLp 2 (Pi.single i 1) := by
      ext j; by_cases hj : j = i <;> simp [hj, hagree]
    have hcol : B *ᵥ Pi.single i 1 = 0 := by
      simp only [B, Matrix.mul_assoc]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
    rw [hdiff, quadForm_add_smul_of_isSymm hB,
      show dotProduct (Pi.single i (1 : ℝ)) (B *ᵥ ξ.ofLp) = 0 from by
        rw [hB.dotProduct_mulVec_comm, hcol, dotProduct_zero],
      show quadForm B (WithLp.toLp 2 (Pi.single i 1)) = 0 from by simp [quadForm, hcol]]
    ring

private theorem exists_gl_mulVec_single_zero_eq {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ∃ M : Matrix.GeneralLinearGroup (Fin 3) ℝ, M.1 *ᵥ Pi.single 0 1 = x := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  let E : Matrix (Fin 3) (Fin 3) ℝ :=
    if k = 0 then (Matrix.of ![x, Pi.single 1 1, Pi.single 2 1])ᵀ
    else if k = 1 then (Matrix.of ![x, Pi.single 0 1, Pi.single 2 1])ᵀ
    else (Matrix.of ![x, Pi.single 0 1, Pi.single 1 1])ᵀ
  have hdet : E.det ≠ 0 := by fin_cases k <;> (dsimp [E]; simpa [Matrix.det_fin_three] using hk)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero E hdet, ?_⟩
  fin_cases k <;> ext i <;> fin_cases i <;> simp [E, Matrix.mulVec]

/-- For symmetric `A, B`, triviality of `ker A ∩ ker B` is equivalent to the absence of
`M ∈ GL₃(ℝ)` making both `Q_A ∘ M` and `Q_B ∘ M` omit a common variable. -/
theorem commonKer_eq_bot_iff_not_exists_gl_omits
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (∀ x : Fin 3 → ℝ, A *ᵥ x = 0 → B *ᵥ x = 0 → x = 0) ↔
      ¬ ∃ (M : Matrix.GeneralLinearGroup (Fin 3) ℝ) (i : Fin 3),
        (∀ ξ η : EuclideanSpace ℝ (Fin 3), (∀ j : Fin 3, j ≠ i → ξ j = η j) →
          quadForm A (WithLp.toLp 2 (M.1 *ᵥ ξ.ofLp)) =
            quadForm A (WithLp.toLp 2 (M.1 *ᵥ η.ofLp))) ∧
        (∀ ξ η : EuclideanSpace ℝ (Fin 3), (∀ j : Fin 3, j ≠ i → ξ j = η j) →
          quadForm B (WithLp.toLp 2 (M.1 *ᵥ ξ.ofLp)) =
            quadForm B (WithLp.toLp 2 (M.1 *ᵥ η.ofLp))) := by
  simp_rw [quadForm_omits_coord_iff_mulVec_single_eq_zero hA,
    quadForm_omits_coord_iff_mulVec_single_eq_zero hB]
  refine ⟨fun hker ⟨M, i, hAi, hBi⟩ => ?_, fun hnot x hAx hBx => ?_⟩
  · have hv' := congrArg ((M⁻¹).1 *ᵥ ·) (hker _ hAi hBi)
    rw [Matrix.mulVec_mulVec, gl_inv_mul_val, Matrix.one_mulVec, Matrix.mulVec_zero] at hv'
    exact one_ne_zero (by simpa using congrFun hv' i : (1 : ℝ) = 0)
  · by_contra hx; obtain ⟨M, hM⟩ := exists_gl_mulVec_single_zero_eq hx
    exact hnot ⟨M, 0, by rwa [hM], by rwa [hM]⟩
/-- Characterization of `IsIrreducibleQuadPair` for symmetric matrices via linear independence
and absence of a coordinate change omitting a common variable. -/
theorem isIrreducibleQuadPair_iff_not_exists_omits
    {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    IsIrreducibleQuadPair A B ↔ LinearIndependent ℝ ![A, B] ∧
      ¬ ∃ (M : Matrix.GeneralLinearGroup (Fin 3) ℝ) (i : Fin 3),
        (∀ ξ η : EuclideanSpace ℝ (Fin 3), (∀ j : Fin 3, j ≠ i → ξ j = η j) →
          quadForm A (WithLp.toLp 2 (M.1 *ᵥ ξ.ofLp)) =
            quadForm A (WithLp.toLp 2 (M.1 *ᵥ η.ofLp))) ∧
        (∀ ξ η : EuclideanSpace ℝ (Fin 3), (∀ j : Fin 3, j ≠ i → ξ j = η j) →
          quadForm B (WithLp.toLp 2 (M.1 *ᵥ ξ.ofLp)) =
            quadForm B (WithLp.toLp 2 (M.1 *ᵥ η.ofLp))) := by
  rw [isIrreducibleQuadPair_def, commonKer_eq_bot_iff_not_exists_gl_omits hA hB]
/-- `(1, 1)` admits no linear coordinate change making both quadratic forms omit a common
variable, yet fails `IsIrreducibleQuadPair`. -/
theorem not_isIrreducibleQuadPair_one_one_and_not_exists_omits :
    ¬ IsIrreducibleQuadPair (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 ∧
      ¬ ∃ (M : Matrix.GeneralLinearGroup (Fin 3) ℝ) (i : Fin 3),
        (∀ ξ η : EuclideanSpace ℝ (Fin 3), (∀ j : Fin 3, j ≠ i → ξ j = η j) →
          quadForm (1 : Matrix (Fin 3) (Fin 3) ℝ) (WithLp.toLp 2 (M.1 *ᵥ ξ.ofLp)) =
            quadForm 1 (WithLp.toLp 2 (M.1 *ᵥ η.ofLp))) ∧
        (∀ ξ η : EuclideanSpace ℝ (Fin 3), (∀ j : Fin 3, j ≠ i → ξ j = η j) →
          quadForm (1 : Matrix (Fin 3) (Fin 3) ℝ) (WithLp.toLp 2 (M.1 *ᵥ ξ.ofLp)) =
            quadForm 1 (WithLp.toLp 2 (M.1 *ᵥ η.ofLp))) := by
  refine ⟨fun ⟨hli, _⟩ => Fin.zero_ne_one (hli.injective
    (rfl : (![(1 : Matrix (Fin 3) (Fin 3) ℝ), 1] : Fin 2 → _) 0 =
      (![(1 : Matrix (Fin 3) (Fin 3) ℝ), 1] : Fin 2 → _) 1)), ?_⟩
  rw [← commonKer_eq_bot_iff_not_exists_gl_omits Matrix.isSymm_one Matrix.isSymm_one]
  intro x hx _; simpa using hx
/-- Equivalence of matrix pairs `(A, B) ≡ (A', B')` under `GL₃(ℝ) × GL₂(ℝ)`. -/
def AreEquivQuadPairs (A B A' B' : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∃ (M₁ : Matrix.GeneralLinearGroup (Fin 3) ℝ) (M₂ : Matrix.GeneralLinearGroup (Fin 2) ℝ),
    A' = M₂.1 0 0 • (M₁.1ᵀ * A * M₁.1) + M₂.1 0 1 • (M₁.1ᵀ * B * M₁.1) ∧
    B' = M₂.1 1 0 • (M₁.1ᵀ * A * M₁.1) + M₂.1 1 1 • (M₁.1ᵀ * B * M₁.1)
theorem areEquivQuadPairs_def (A B A' B' : Matrix (Fin 3) (Fin 3) ℝ) :
    AreEquivQuadPairs A B A' B' ↔
      ∃ (M₁ : Matrix.GeneralLinearGroup (Fin 3) ℝ) (M₂ : Matrix.GeneralLinearGroup (Fin 2) ℝ),
        A' = M₂.1 0 0 • (M₁.1ᵀ * A * M₁.1) + M₂.1 0 1 • (M₁.1ᵀ * B * M₁.1) ∧
        B' = M₂.1 1 0 • (M₁.1ᵀ * A * M₁.1) + M₂.1 1 1 • (M₁.1ᵀ * B * M₁.1) := Iff.rfl
/-- For symmetric matrices, matrix-pair equivalence is equivalent to the pointwise quadratic-form
identity `(Q_{A'}(ξ), Q_{B'}(ξ))ᵀ = M₂ (Q_A(M₁ ξ), Q_B(M₁ ξ))ᵀ`. -/
theorem areEquivQuadPairs_iff_quadForm {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hA' : A'.IsSymm) (hB' : B'.IsSymm) :
    AreEquivQuadPairs A B A' B' ↔
      ∃ (M₁ : Matrix.GeneralLinearGroup (Fin 3) ℝ) (M₂ : Matrix.GeneralLinearGroup (Fin 2) ℝ),
        ∀ ξ : EuclideanSpace ℝ (Fin 3),
          ![quadForm A' ξ, quadForm B' ξ] =
            M₂.1 *ᵥ ![quadForm A (WithLp.toLp 2 (M₁.1 *ᵥ ξ.ofLp)),
              quadForm B (WithLp.toLp 2 (M₁.1 *ᵥ ξ.ofLp))] := by
  constructor
  · rintro ⟨M₁, M₂, hA'eq, hB'eq⟩; refine ⟨M₁, M₂, fun ξ => ?_⟩; ext i
    fin_cases i <;>
      simp [hA'eq, hB'eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, quadForm_mulVec]
  · rintro ⟨M₁, M₂, hq⟩; refine ⟨M₁, M₂, ?_, ?_⟩
    · refine eq_of_isSymm_of_quadForm_eq hA'
        (((isSymm_congr_gl hA M₁).smul _).add ((isSymm_congr_gl hB M₁).smul _)) fun ξ => ?_
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, quadForm_mulVec] using congrFun (hq ξ) 0
    · refine eq_of_isSymm_of_quadForm_eq hB'
        (((isSymm_congr_gl hA M₁).smul _).add ((isSymm_congr_gl hB M₁).smul _)) fun ξ => ?_
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, quadForm_mulVec] using congrFun (hq ξ) 1
/-- Reflexivity of `AreEquivQuadPairs`. -/
theorem areEquivQuadPairs_refl (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    AreEquivQuadPairs A B A B := ⟨1, 1, by simp, by simp⟩
/-- Symmetry of `AreEquivQuadPairs`. -/
theorem areEquivQuadPairs_symm {A B A' B' : Matrix (Fin 3) (Fin 3) ℝ}
    (h : AreEquivQuadPairs A B A' B') : AreEquivQuadPairs A' B' A B := by
  obtain ⟨M₁, M₂, hA', hB'⟩ := h
  have hl (X : Matrix (Fin 3) (Fin 3) ℝ) : (M₁⁻¹).1ᵀ * M₁.1ᵀ * X * M₁.1 * (M₁⁻¹).1 = X := by
    rw [← Matrix.transpose_mul, gl_mul_inv_val, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_assoc X, gl_mul_inv_val, Matrix.mul_one]
  have entry (i j : Fin 2) : (M₂⁻¹).1 i 0 * M₂.1 0 j + (M₂⁻¹).1 i 1 * M₂.1 1 j =
      if i = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using
      congrFun (congrFun (gl_inv_mul_val M₂) i) j
  refine ⟨M₁⁻¹, M₂⁻¹, ?_, ?_⟩ <;>
  · rw [hA', hB']
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, hl]
    first
    | (have e0 := entry 0 0; have e1 := entry 0 1
       simp only [↓reduceIte, Fin.reduceEq] at e0 e1
       calc A = (1 : ℝ) • A + (0 : ℝ) • B := by simp
         _ = _ := by rw [← e0, ← e1]; module)
    | (have e0 := entry 1 0; have e1 := entry 1 1
       simp only [↓reduceIte, Fin.reduceEq] at e0 e1
       calc B = (0 : ℝ) • A + (1 : ℝ) • B := by simp
         _ = _ := by rw [← e0, ← e1]; module)
/-- Transitivity of `AreEquivQuadPairs`. -/
theorem areEquivQuadPairs_trans {A B A' B' A'' B'' : Matrix (Fin 3) (Fin 3) ℝ}
    (h₁ : AreEquivQuadPairs A B A' B') (h₂ : AreEquivQuadPairs A' B' A'' B'') :
    AreEquivQuadPairs A B A'' B'' := by
  obtain ⟨M₁, M₂, hA', hB'⟩ := h₁; obtain ⟨N₁, N₂, hA'', hB''⟩ := h₂
  refine ⟨M₁ * N₁, N₂ * M₂, ?_, ?_⟩ <;>
  · first | rw [hA'', hA', hB'] | rw [hB'', hA', hB']
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, Matrix.mul_assoc,
      Matrix.mul_apply, Fin.sum_univ_two]; module
/-- Shear invariance: `(A, B) ≡ (A, B - c • A)`. -/
theorem areEquivQuadPairs_sub_smul (A B : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    AreEquivQuadPairs A B A (B - c • A) := by
  let M₂Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![-c, 1]]
  refine ⟨1, Matrix.GeneralLinearGroup.mkOfDetNeZero M₂Mat (by simp [M₂Mat, Matrix.det_fin_two]),
    by simp [M₂Mat], by simp [M₂Mat, sub_eq_add_neg, neg_smul, add_comm]⟩
/-- Scaling invariance: `(A, B) ≡ (A, λ • B)` whenever `λ ≠ 0`. -/
theorem areEquivQuadPairs_smul_right (A B : Matrix (Fin 3) (Fin 3) ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    AreEquivQuadPairs A B A (lam • B) := by
  let M₂Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, lam]]
  refine ⟨1, Matrix.GeneralLinearGroup.mkOfDetNeZero M₂Mat
    (by simp [M₂Mat, Matrix.det_fin_two, hlam]), by simp [M₂Mat], by simp [M₂Mat]⟩
/-- Swapping the two quadratic forms preserves equivalence: `(A, B) ≡ (B, A)`. -/
theorem areEquivQuadPairs_swap (A B : Matrix (Fin 3) (Fin 3) ℝ) : AreEquivQuadPairs A B B A := by
  let M₂Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  refine ⟨1, Matrix.GeneralLinearGroup.mkOfDetNeZero M₂Mat (by simp [M₂Mat, Matrix.det_fin_two]),
    by simp [M₂Mat], by simp [M₂Mat]⟩
end IrreducibilityAndEquivalence

section CurvatureConditions
/-- The Christ–Mockenhaupt `(CM)` condition: `∫_{S¹} |det(x₁ A + x₂ B)|^{-γ} dσ < ∞` for all
`0 < γ < 2 / 3`. -/
def SatisfiesCM (A B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 2 / 3 →
    ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (ENNReal.ofReal |(u.1 0 • A + u.1 1 • B).det|) ^ (-γ)
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) < ⊤
theorem satisfiesCM_def (A B : Matrix (Fin 3) (Fin 3) ℝ) : SatisfiesCM A B ↔
    ∀ γ : ℝ, 0 < γ → γ < 2 / 3 →
      ∫⁻ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (ENNReal.ofReal |(u.1 0 • A + u.1 1 • B).det|) ^ (-γ)
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) < ⊤ := Iff.rfl
private theorem ennreal_rpow_neg_antitone {a b : ℝ≥0∞} {γ : ℝ} (hγ : 0 ≤ γ) (hab : a ≤ b) :
    b ^ (-γ) ≤ a ^ (-γ) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]; exact ENNReal.rpow_le_rpow hab hγ
private theorem annulus_radial_bounds {γ : ℝ} (hγ0 : 0 < γ) :
    0 < (∫⁻ r in Set.Ioo (1 / 2 : ℝ) 1, ENNReal.ofReal r * (ENNReal.ofReal (r ^ 3)) ^ (-γ)) ∧
      (∫⁻ r in Set.Ioo (1 / 2 : ℝ) 1,
        ENNReal.ofReal r * (ENNReal.ofReal (r ^ 3)) ^ (-γ)) < ⊤ := by
  have h1 : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal r * (ENNReal.ofReal (r ^ 3)) ^ (-γ) := fun r hr => by
    have hr1 : r ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ (by linarith [hr.1]) hr.2.le 3
    have hpow : (1 : ℝ≥0∞) ≤ (ENNReal.ofReal (r ^ 3)) ^ (-γ) := by
      simpa using ennreal_rpow_neg_antitone hγ0.le (ENNReal.ofReal_le_ofReal hr1)
    exact (mul_one _).symm.trans_le (mul_le_mul' (ENNReal.ofReal_le_ofReal hr.1.le) hpow)
  have h2 : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1,
      ENNReal.ofReal r * (ENNReal.ofReal (r ^ 3)) ^ (-γ) ≤ (ENNReal.ofReal (1 / 8)) ^ (-γ) :=
    fun r hr => by
      have hr8 : (1 / 8 : ℝ) ≤ r ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num) hr.1.le 3; norm_num at h; exact h
      simpa using mul_le_mul' (ENNReal.ofReal_le_one.mpr hr.2.le)
        (ennreal_rpow_neg_antitone hγ0.le (ENNReal.ofReal_le_ofReal hr8))
  refine ⟨?_, ?_⟩
  · have hle := setLIntegral_mono' (μ := volume) measurableSet_Ioo h1
    simp only [setLIntegral_const, Real.volume_Ioo] at hle
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne') hle
  · have hle := setLIntegral_mono' (μ := volume) measurableSet_Ioo h2
    simp only [setLIntegral_const, Real.volume_Ioo] at hle
    refine hle.trans_lt (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
    rw [ENNReal.rpow_neg, ENNReal.inv_lt_top]
    exact ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by norm_num)) ENNReal.ofReal_ne_top
/-- Polar-coordinate equivalence between `SatisfiesCM` and the open annular Lebesgue integral
on `{y ∈ ℝ² : 1 / 2 < ‖y‖ < 1}`. -/
theorem satisfiesCM_iff_annulus (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    SatisfiesCM A B ↔
      ∀ γ : ℝ, 0 < γ → γ < 2 / 3 →
        ∫⁻ y in {y : EuclideanSpace ℝ (Fin 2) | 1 / 2 < ‖y‖ ∧ ‖y‖ < 1},
          (ENNReal.ofReal |(y 0 • A + y 1 • B).det|) ^ (-γ) < ⊤ := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {y | 1 / 2 < ‖y‖ ∧ ‖y‖ < 1}
  have hS : MeasurableSet S := ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet
  refine forall_congr' fun γ => forall_congr' fun hγ0 => forall_congr' fun _ => ?_
  let F : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun y =>
    (ENNReal.ofReal |(y 0 • A + y 1 • B).det|) ^ (-γ)
  have hFc : Continuous (fun y : EuclideanSpace ℝ (Fin 2) => |(y 0 • A + y 1 • B).det|) :=
    continuous_abs.comp (Continuous.matrix_det (continuous_matrix fun _ _ => by fun_prop))
  have hFm : Measurable F :=
    (ENNReal.continuous_ofReal.measurable.comp hFc.measurable).pow_const (-γ)
  rw [← lintegral_indicator hS,
    TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (hFm.indicator hS)]
  simp_rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 by simp, pow_one]
  let c : ℝ≥0∞ := ∫⁻ r in Set.Ioo (1 / 2 : ℝ) 1,
    ENNReal.ofReal r * (ENNReal.ofReal (r ^ 3)) ^ (-γ)
  have hinner (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
      (∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal r * S.indicator F (r • (u : EuclideanSpace ℝ (Fin 2)))) =
        c * F (u : EuclideanSpace ℝ (Fin 2)) := by
    have hsplit : Set.EqOn
        (fun r => ENNReal.ofReal r * S.indicator F (r • (u : EuclideanSpace ℝ (Fin 2))))
        ((Set.Ioo (1 / 2 : ℝ) 1).indicator fun r =>
          (ENNReal.ofReal r * (ENNReal.ofReal (r ^ 3)) ^ (-γ)) *
            F (u : EuclideanSpace ℝ (Fin 2))) (Set.Ioi 0) := fun r hr => by
      have hr0 : 0 < r := hr
      have hnorm : ‖r • (u : EuclideanSpace ℝ (Fin 2))‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
      have hmem : r • (u : EuclideanSpace ℝ (Fin 2)) ∈ S ↔ r ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
        simp [S, hnorm]
      dsimp only; by_cases hru : r ∈ Set.Ioo (1 / 2 : ℝ) 1
      · rw [Set.indicator_of_mem (hmem.mpr hru), Set.indicator_of_mem hru, mul_assoc]
        congr 1; dsimp only [F]
        have hm : (r • (u : EuclideanSpace ℝ (Fin 2))) 0 • A +
            (r • (u : EuclideanSpace ℝ (Fin 2))) 1 • B = r • (u.1 0 • A + u.1 1 • B) := by
          simp [PiLp.smul_apply, smul_add, smul_smul]
        rw [hm, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_of_pos (pow_pos hr0 3),
          ENNReal.ofReal_mul (pow_pos hr0 3).le,
          ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
      · rw [Set.indicator_of_notMem (mt hmem.mp hru), Set.indicator_of_notMem hru, mul_zero]
    have hsub : Set.Ioo (1 / 2 : ℝ) 1 ∩ Set.Ioi 0 = Set.Ioo (1 / 2 : ℝ) 1 :=
      Set.inter_eq_left.mpr fun r hr => hr.1.trans' (by norm_num)
    rw [setLIntegral_congr_fun measurableSet_Ioi hsplit,
      setLIntegral_indicator measurableSet_Ioo, hsub]
    exact lintegral_mul_const _ (by fun_prop)
  simp_rw [hinner]
  rw [lintegral_const_mul (f := fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 => F u.1)
    c (hFm.comp continuous_subtype_val.measurable)]
  obtain ⟨hc0, hc_top⟩ := annulus_radial_bounds hγ0
  refine ⟨fun h => ENNReal.mul_lt_top hc_top h, fun h => ?_⟩
  by_contra ha; rw [not_lt, top_le_iff] at ha; rw [ha, ENNReal.mul_top hc0.ne'] at h
  exact lt_irrefl ⊤ h
/-- Condition `(D)`: for every `w ≠ 0` in `ℝ³`, there exists `ξ ∈ ℝ³` such that
`det [A ξ, B ξ, w] ≠ 0`. -/
def SatisfiesD (A B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ w : Fin 3 → ℝ, w ≠ 0 → ∃ ξ : Fin 3 → ℝ, Matrix.det (Matrix.of ![A *ᵥ ξ, B *ᵥ ξ, w]) ≠ 0
theorem satisfiesD_def (A B : Matrix (Fin 3) (Fin 3) ℝ) : SatisfiesD A B ↔
    ∀ w : Fin 3 → ℝ, w ≠ 0 → ∃ ξ : Fin 3 → ℝ, Matrix.det (Matrix.of ![A *ᵥ ξ, B *ᵥ ξ, w]) ≠ 0 :=
  Iff.rfl
/-- Condition `(D)` expressed via linear independence of `A ξ`, `B ξ`, and `w`. -/
theorem satisfiesD_iff_linearIndependent (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    SatisfiesD A B ↔
      ∀ w : Fin 3 → ℝ, w ≠ 0 → ∃ ξ : Fin 3 → ℝ, LinearIndependent ℝ ![A *ᵥ ξ, B *ᵥ ξ, w] := by
  refine forall_congr' fun w => forall_congr' fun _ => exists_congr fun ξ => ?_
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_row_iff_isUnit.symm
/-- The linear map `H →ₗ[ℝ] Module.Dual ℝ H` associated to restricting `x, y ↦ x ⬝ᵥ M *ᵥ y` to
a subspace `H ⊂ ℝ³`. -/
def restrictedFormLin (M : Matrix (Fin 3) (Fin 3) ℝ) (H : Submodule ℝ (Fin 3 → ℝ)) :
    H →ₗ[ℝ] Module.Dual ℝ H where
  toFun y :=
    { toFun := fun x => dotProduct x.1 (M *ᵥ y.1)
      map_add' := fun _ _ => by simp [add_dotProduct]
      map_smul' := fun _ _ => by simp [smul_dotProduct] }
  map_add' _ _ := by ext x; simp [Matrix.mulVec_add, dotProduct_add]
  map_smul' _ _ := by ext x; simp [Matrix.mulVec_smul, dotProduct_smul]
/-- The basis-independent rank of a `3 × 3` matrix `M` restricted to a subspace `H ⊂ ℝ³`. -/
def restrictedMatrixRank (M : Matrix (Fin 3) (Fin 3) ℝ) (H : Submodule ℝ (Fin 3 → ℝ)) : ℕ :=
  Module.finrank ℝ (LinearMap.range (restrictedFormLin M H))
/-- `restrictedMatrixRank M H` is at most `finrank ℝ H`. -/
theorem restrictedMatrixRank_le_finrank (M : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Submodule ℝ (Fin 3 → ℝ)) : restrictedMatrixRank M H ≤ Module.finrank ℝ H :=
  (Submodule.finrank_le _).trans_eq Subspace.dual_finrank_eq
/-- The matrix `E_b` whose columns are the vectors of a basis `b` of `H ⊂ ℝ³`. -/
def basisColsMatrix {ι : Type*} {H : Submodule ℝ (Fin 3 → ℝ)} (b : Module.Basis ι ℝ H) :
    Matrix (Fin 3) ι ℝ := Matrix.of fun i j => (b j : Fin 3 → ℝ) i
private theorem basisColsMatrix_linearIndependent {ι : Type*} {H : Submodule ℝ (Fin 3 → ℝ)}
    (b : Module.Basis ι ℝ H) : LinearIndependent ℝ (basisColsMatrix b).col := by
  have hcol : (basisColsMatrix b).col = fun j => (b j : Fin 3 → ℝ) := by
    ext j i; simp [basisColsMatrix]
  rw [hcol]; exact b.linearIndependent.map' H.subtype (Submodule.ker_subtype H)
private theorem basisColsMatrix_span {ι : Type*} {H : Submodule ℝ (Fin 3 → ℝ)}
    (b : Module.Basis ι ℝ H) : Submodule.span ℝ (Set.range (basisColsMatrix b).col) = H := by
  have hcol : (basisColsMatrix b).col = fun j => (b j : Fin 3 → ℝ) := by
    ext j i; simp [basisColsMatrix]
  rw [hcol, show (fun j => (b j : Fin 3 → ℝ)) = H.subtype ∘ b from rfl, Set.range_comp,
    ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
/-- In any basis `b` of `H`, `(E_bᵀ * M * E_b).rank` equals `restrictedMatrixRank M H`. -/
theorem restrictedMatrixRank_eq_rank_basisCols {ι : Type*} [Fintype ι]
    (M : Matrix (Fin 3) (Fin 3) ℝ) {H : Submodule ℝ (Fin 3 → ℝ)}
    (b : Module.Basis ι ℝ H) :
    restrictedMatrixRank M H = ((basisColsMatrix b)ᵀ * M * basisColsMatrix b).rank := by
  classical
  have hmat : (basisColsMatrix b)ᵀ * M * basisColsMatrix b =
      LinearMap.toMatrix b b.dualBasis (restrictedFormLin M H) := by
    ext i j; rw [LinearMap.toMatrix_apply, b.dualBasis_repr]
    simp only [basisColsMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      restrictedFormLin, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hmat, LinearMap.rank_toMatrix]; rfl
/-- For any matrix `E` whose columns form a basis of `H`, `(Eᵀ * M * E).rank` equals
`restrictedMatrixRank M H`. -/
theorem restrictedMatrixRank_eq_rank_matrix {ι : Type*} [Fintype ι]
    (M : Matrix (Fin 3) (Fin 3) ℝ) {H : Submodule ℝ (Fin 3 → ℝ)}
    {E : Matrix (Fin 3) ι ℝ} (hli : LinearIndependent ℝ E.col)
    (hspan : Submodule.span ℝ (Set.range E.col) = H) :
    restrictedMatrixRank M H = (Eᵀ * M * E).rank := by
  let b : Module.Basis ι ℝ H := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)
  have hE : basisColsMatrix b = E := by ext i j; simp [basisColsMatrix, b, Module.Basis.span_apply]
  rw [← hE]; exact restrictedMatrixRank_eq_rank_basisCols M b
/-- Basis independence: `(E₁ᵀ * M * E₁).rank = (E₂ᵀ * M * E₂).rank` for any two bases of `H`. -/
theorem rank_basis_matrix_eq_of_span {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix (Fin 3) (Fin 3) ℝ) {H : Submodule ℝ (Fin 3 → ℝ)}
    {E₁ : Matrix (Fin 3) ι₁ ℝ} {E₂ : Matrix (Fin 3) ι₂ ℝ}
    (hli₁ : LinearIndependent ℝ E₁.col) (hspan₁ : Submodule.span ℝ (Set.range E₁.col) = H)
    (hli₂ : LinearIndependent ℝ E₂.col) (hspan₂ : Submodule.span ℝ (Set.range E₂.col) = H) :
    (E₁ᵀ * M * E₁).rank = (E₂ᵀ * M * E₂).rank := by
  rw [← restrictedMatrixRank_eq_rank_matrix M hli₁ hspan₁,
    ← restrictedMatrixRank_eq_rank_matrix M hli₂ hspan₂]
/-- Maximum rank `max_{λ₁, λ₂ ∈ ℝ} rank (E_Hᵀ (λ₁ A + λ₂ B) E_H)` on a subspace `H ⊂ ℝ³`. -/
def hyperplaneMaxRank (A B : Matrix (Fin 3) (Fin 3) ℝ) (H : Submodule ℝ (Fin 3 → ℝ)) : ℕ :=
  sSup {r : ℕ | ∃ lam₁ lam₂ : ℝ, restrictedMatrixRank (lam₁ • A + lam₂ • B) H = r}
private theorem hyperplaneMaxRank_set_nonempty (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Submodule ℝ (Fin 3 → ℝ)) :
    {r : ℕ | ∃ lam₁ lam₂ : ℝ, restrictedMatrixRank (lam₁ • A + lam₂ • B) H = r}.Nonempty :=
  ⟨restrictedMatrixRank 0 H, 0, 0, by simp⟩
private theorem hyperplaneMaxRank_set_bddAbove (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Submodule ℝ (Fin 3 → ℝ)) :
    BddAbove {r : ℕ | ∃ lam₁ lam₂ : ℝ, restrictedMatrixRank (lam₁ • A + lam₂ • B) H = r} :=
  ⟨Module.finrank ℝ H, fun _ ⟨_, _, hr⟩ => hr ▸ restrictedMatrixRank_le_finrank _ H⟩
/-- `hyperplaneMaxRank A B H` is at most `finrank ℝ H`. -/
theorem hyperplaneMaxRank_le_finrank (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Submodule ℝ (Fin 3 → ℝ)) : hyperplaneMaxRank A B H ≤ Module.finrank ℝ H :=
  csSup_le (hyperplaneMaxRank_set_nonempty A B H) fun _ ⟨_, _, hr⟩ =>
    hr ▸ restrictedMatrixRank_le_finrank _ H
/-- Characterization of `hyperplaneMaxRank A B H = r` without `sSup`. -/
theorem hyperplaneMaxRank_eq_iff (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Submodule ℝ (Fin 3 → ℝ)) (r : ℕ) : hyperplaneMaxRank A B H = r ↔
      (∃ lam₁ lam₂ : ℝ, restrictedMatrixRank (lam₁ • A + lam₂ • B) H = r) ∧
      (∀ lam₁ lam₂ : ℝ, restrictedMatrixRank (lam₁ • A + lam₂ • B) H ≤ r) := by
  have hne := hyperplaneMaxRank_set_nonempty A B H
  have hbdd := hyperplaneMaxRank_set_bddAbove A B H
  refine ⟨fun hr => ?_, fun ⟨⟨l₁, l₂, hl⟩, hm⟩ =>
      le_antisymm (csSup_le hne fun _ ⟨a, b, hs⟩ => hs ▸ hm a b) (le_csSup hbdd ⟨l₁, l₂, hl⟩)⟩
  have hmem : hyperplaneMaxRank A B H ∈ _ := Nat.sSup_mem hne hbdd
  rw [hr] at hmem; exact ⟨hmem, fun l₁ l₂ => hr ▸ le_csSup hbdd ⟨l₁, l₂, rfl⟩⟩
theorem le_hyperplaneMaxRank_iff (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Submodule ℝ (Fin 3 → ℝ)) (r : ℕ) : r ≤ hyperplaneMaxRank A B H ↔
      ∃ lam₁ lam₂ : ℝ, r ≤ restrictedMatrixRank (lam₁ • A + lam₂ • B) H := by
  have hne := hyperplaneMaxRank_set_nonempty A B H
  have hbdd := hyperplaneMaxRank_set_bddAbove A B H
  exact ⟨fun hr => let ⟨l₁, l₂, hl⟩ := Nat.sSup_mem hne hbdd; ⟨l₁, l₂, hl ▸ hr⟩,
    fun ⟨l₁, l₂, hl⟩ => hl.trans (le_csSup hbdd ⟨l₁, l₂, rfl⟩)⟩
theorem hyperplaneMaxRank_le_iff (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Submodule ℝ (Fin 3 → ℝ)) (r : ℕ) : hyperplaneMaxRank A B H ≤ r ↔
      ∀ lam₁ lam₂ : ℝ, restrictedMatrixRank (lam₁ • A + lam₂ • B) H ≤ r :=
  ⟨fun hr l₁ l₂ => (le_csSup (hyperplaneMaxRank_set_bddAbove A B H) ⟨l₁, l₂, rfl⟩).trans hr,
    fun h => csSup_le (hyperplaneMaxRank_set_nonempty A B H) fun _ ⟨a, b, hs⟩ => hs ▸ h a b⟩
/-- Matrix characterization of `hyperplaneMaxRank A B H = r` via any basis matrix `E` of `H`. -/
theorem hyperplaneMaxRank_eq_iff_matrix {ι : Type*} [Fintype ι]
    (A B : Matrix (Fin 3) (Fin 3) ℝ) {H : Submodule ℝ (Fin 3 → ℝ)}
    {E : Matrix (Fin 3) ι ℝ} (hli : LinearIndependent ℝ E.col)
    (hspan : Submodule.span ℝ (Set.range E.col) = H) (r : ℕ) :
    hyperplaneMaxRank A B H = r ↔
      (∃ lam₁ lam₂ : ℝ, (Eᵀ * (lam₁ • A + lam₂ • B) * E).rank = r) ∧
      (∀ lam₁ lam₂ : ℝ, (Eᵀ * (lam₁ • A + lam₂ • B) * E).rank ≤ r) := by
  simp_rw [hyperplaneMaxRank_eq_iff, restrictedMatrixRank_eq_rank_matrix _ hli hspan]
/-- Condition `(R_{d'})`: the minimum over hyperplanes `H ⊂ ℝ³` (`finrank H = 2`) of
`hyperplaneMaxRank A B H` equals `d'`. -/
def SatisfiesR (d' : ℕ) (A B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∃ H : Submodule ℝ (Fin 3 → ℝ), Module.finrank ℝ H = 2 ∧ hyperplaneMaxRank A B H = d') ∧
  (∀ H : Submodule ℝ (Fin 3 → ℝ), Module.finrank ℝ H = 2 → d' ≤ hyperplaneMaxRank A B H)
theorem satisfiesR_def (d' : ℕ) (A B : Matrix (Fin 3) (Fin 3) ℝ) : SatisfiesR d' A B ↔
    (∃ H : Submodule ℝ (Fin 3 → ℝ), Module.finrank ℝ H = 2 ∧ hyperplaneMaxRank A B H = d') ∧
    (∀ H : Submodule ℝ (Fin 3 → ℝ), Module.finrank ℝ H = 2 →
      d' ≤ hyperplaneMaxRank A B H) := Iff.rfl
/-- Matrix-basis characterization of `SatisfiesR d' A B` via `3 × 2` matrices `E` whose columns
are linearly independent. -/
theorem satisfiesR_iff_matrix (d' : ℕ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    SatisfiesR d' A B ↔
      (∃ E : Matrix (Fin 3) (Fin 2) ℝ, LinearIndependent ℝ E.col ∧
        (∃ lam₁ lam₂ : ℝ, (Eᵀ * (lam₁ • A + lam₂ • B) * E).rank = d') ∧
        (∀ lam₁ lam₂ : ℝ, (Eᵀ * (lam₁ • A + lam₂ • B) * E).rank ≤ d')) ∧
      (∀ E : Matrix (Fin 3) (Fin 2) ℝ, LinearIndependent ℝ E.col →
        ∃ lam₁ lam₂ : ℝ, d' ≤ (Eᵀ * (lam₁ • A + lam₂ • B) * E).rank) := by
  have hsp {E : Matrix (Fin 3) (Fin 2) ℝ} (hli : LinearIndependent ℝ E.col) :
      Module.finrank ℝ (Submodule.span ℝ (Set.range E.col)) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  constructor
  · rintro ⟨⟨H, hfin, hr⟩, hmin⟩; refine ⟨?_, fun E hli => ?_⟩
    · let b := Module.finBasisOfFinrankEq ℝ H hfin
      exact ⟨basisColsMatrix b, basisColsMatrix_linearIndependent b,
        (hyperplaneMaxRank_eq_iff_matrix A B (basisColsMatrix_linearIndependent b)
          (basisColsMatrix_span b) d').mp hr⟩
    · obtain ⟨l₁, l₂, hl⟩ := (le_hyperplaneMaxRank_iff A B _ d').mp (hmin _ (hsp hli))
      exact ⟨l₁, l₂, by rwa [← restrictedMatrixRank_eq_rank_matrix _ hli rfl]⟩
  · rintro ⟨⟨E, hli, hmax⟩, hmin⟩; refine ⟨?_, fun H hfin => ?_⟩
    · exact ⟨_, hsp hli, (hyperplaneMaxRank_eq_iff_matrix A B hli rfl d').mpr hmax⟩
    · let b := Module.finBasisOfFinrankEq ℝ H hfin
      obtain ⟨l₁, l₂, hl⟩ := hmin (basisColsMatrix b) (basisColsMatrix_linearIndependent b)
      rw [le_hyperplaneMaxRank_iff]
      exact ⟨l₁, l₂, by rwa [restrictedMatrixRank_eq_rank_matrix _
        (basisColsMatrix_linearIndependent b) (basisColsMatrix_span b)]⟩
/-- `SatisfiesR d' A B` is equivalent to `sInf` of `hyperplaneMaxRank A B H` over hyperplanes `H`
being equal to `d'`. -/
theorem satisfiesR_iff_sInf (d' : ℕ) (A B : Matrix (Fin 3) (Fin 3) ℝ) : SatisfiesR d' A B ↔
    sInf {r : ℕ | ∃ H : Submodule ℝ (Fin 3 → ℝ),
      Module.finrank ℝ H = 2 ∧ hyperplaneMaxRank A B H = r} = d' := by
  have hne : {r : ℕ | ∃ H : Submodule ℝ (Fin 3 → ℝ),
      Module.finrank ℝ H = 2 ∧ hyperplaneMaxRank A B H = r}.Nonempty := by
    let E₀ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    have hli : LinearIndependent ℝ E₀.col := by
      rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
      · simpa [E₀, Matrix.col] using congrFun hc 0
      · simpa [E₀, Matrix.col] using congrFun hc 1
    exact ⟨hyperplaneMaxRank A B _, _, by rw [finrank_span_eq_card hli, Fintype.card_fin], rfl⟩
  refine ⟨fun ⟨⟨H, hfin, hr⟩, hmin⟩ => le_antisymm (Nat.sInf_le ⟨H, hfin, hr⟩)
      (le_csInf hne fun _ ⟨K, hK, hKr⟩ => hKr ▸ hmin K hK), fun hs => ⟨?_, fun H hfin => ?_⟩⟩
  · have hmem := Nat.sInf_mem hne; rwa [hs] at hmem
  · rw [← hs]; exact Nat.sInf_le ⟨H, hfin, rfl⟩
end CurvatureConditions

section NormalForms
/-- First diagonal `(CM)` normal form matrix `diag(0, 1, s₁)` representing `ξ₂² + s₁ ξ₃²`. -/
def cmDiagMatA (s₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 1, s₁]
/-- Second diagonal `(CM)` normal form matrix `diag(1, s₂, 0)` representing `ξ₁² + s₂ ξ₂²`. -/
def cmDiagMatB (s₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, s₂, 0]
/-- First cross `(CM)` normal form matrix representing `ξ₂ ξ₃`. -/
def cmCrossMatA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![0, 0, 1 / 2], ![0, 1 / 2, 0]]
/-- Second cross `(CM)` normal form matrix representing `ξ₁² + ξ₂² - ξ₃²`. -/
def cmCrossMatB : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
/-- First `(D) + (R₁)` cubic normal form matrix representing `ξ₁ ξ₂`. -/
def dr1CubicMatA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1 / 2, 0], ![1 / 2, 0, 0], ![0, 0, 0]]
/-- Second `(D) + (R₁)` cubic normal form matrix representing `ξ₁ ξ₃ + ξ₂²`. -/
def dr1CubicMatB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 1 / 2], ![0, 1, 0], ![1 / 2, 0, 0]]
/-- First `(D) + (R₁)` diagonal normal form matrix representing `ξ₁ ξ₂`. -/
def dr1DiagMatA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1 / 2, 0], ![1 / 2, 0, 0], ![0, 0, 0]]
/-- Second `(D) + (R₁)` diagonal normal form matrix representing `ξ₁² + s ξ₃²`. -/
def dr1DiagMatB (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, s]

theorem cmDiagMatA_isSymm (s₁ : ℝ) : (cmDiagMatA s₁).IsSymm := Matrix.isSymm_diagonal _
theorem cmDiagMatB_isSymm (s₂ : ℝ) : (cmDiagMatB s₂).IsSymm := Matrix.isSymm_diagonal _
theorem cmCrossMatA_isSymm : cmCrossMatA.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem cmCrossMatB_isSymm : cmCrossMatB.IsSymm := Matrix.isSymm_diagonal _
theorem dr1CubicMatA_isSymm : dr1CubicMatA.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem dr1CubicMatB_isSymm : dr1CubicMatB.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem dr1DiagMatA_isSymm : dr1DiagMatA.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem dr1DiagMatB_isSymm (s : ℝ) : (dr1DiagMatB s).IsSymm := Matrix.isSymm_diagonal _
theorem cmDiagMatA_def (s₁ : ℝ) : cmDiagMatA s₁ = Matrix.diagonal ![0, 1, s₁] := rfl
theorem cmDiagMatB_def (s₂ : ℝ) : cmDiagMatB s₂ = Matrix.diagonal ![1, s₂, 0] := rfl
theorem cmCrossMatA_def :
    cmCrossMatA = Matrix.of ![![0, 0, 0], ![0, 0, 1 / 2], ![0, 1 / 2, 0]] := rfl
theorem cmCrossMatB_def : cmCrossMatB = Matrix.diagonal ![1, 1, -1] := rfl
theorem dr1CubicMatA_def :
    dr1CubicMatA = Matrix.of ![![0, 1 / 2, 0], ![1 / 2, 0, 0], ![0, 0, 0]] := rfl
theorem dr1CubicMatB_def :
    dr1CubicMatB = Matrix.of ![![0, 0, 1 / 2], ![0, 1, 0], ![1 / 2, 0, 0]] := rfl
theorem dr1DiagMatA_def :
    dr1DiagMatA = Matrix.of ![![0, 1 / 2, 0], ![1 / 2, 0, 0], ![0, 0, 0]] := rfl
theorem dr1DiagMatB_def (s : ℝ) : dr1DiagMatB s = Matrix.diagonal ![1, 0, s] := rfl
@[simp] theorem quadForm_cmDiagMatA (s₁ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm (cmDiagMatA s₁) ξ = ξ 1 ^ 2 + s₁ * ξ 2 ^ 2 := by
  rw [quadForm_eq_coords]; simp [cmDiagMatA]
@[simp] theorem quadForm_cmDiagMatB (s₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm (cmDiagMatB s₂) ξ = ξ 0 ^ 2 + s₂ * ξ 1 ^ 2 := by
  rw [quadForm_eq_coords]; simp [cmDiagMatB]
@[simp] theorem quadForm_cmCrossMatA (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm cmCrossMatA ξ = ξ 1 * ξ 2 := by rw [quadForm_eq_coords]; norm_num [cmCrossMatA]
@[simp] theorem quadForm_cmCrossMatB (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm cmCrossMatB ξ = ξ 0 ^ 2 + ξ 1 ^ 2 - ξ 2 ^ 2 := by
  rw [quadForm_eq_coords]; simp [cmCrossMatB, sub_eq_add_neg]
@[simp] theorem quadForm_dr1CubicMatA (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm dr1CubicMatA ξ = ξ 0 * ξ 1 := by rw [quadForm_eq_coords]; norm_num [dr1CubicMatA]
@[simp] theorem quadForm_dr1CubicMatB (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm dr1CubicMatB ξ = ξ 0 * ξ 2 + ξ 1 ^ 2 := by
  rw [quadForm_eq_coords]; norm_num [dr1CubicMatB]; ring
@[simp] theorem quadForm_dr1DiagMatA (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm dr1DiagMatA ξ = ξ 0 * ξ 1 := by rw [quadForm_eq_coords]; norm_num [dr1DiagMatA]
@[simp] theorem quadForm_dr1DiagMatB (s : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    quadForm (dr1DiagMatB s) ξ = ξ 0 ^ 2 + s * ξ 2 ^ 2 := by
  rw [quadForm_eq_coords]; simp [dr1DiagMatB]
end NormalForms

end
end Papers.arxiv_2607_16113
