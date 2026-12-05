module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Goncalo Oliveira, "Critical points of point charge potentials along lines", arXiv:2609.00336,
https://arxiv.org/abs/2609.00336. Original paper copyright (c) 2026 Goncalo Oliveira, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2609_00336/README.md. -/

public import PaperLib.LinearAlgebra.Matrix.SymmetricEigenPoly
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Calculus.Morse.Index

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Point-Charge Potentials, Line Restrictions, Haar Systems, and Collinear Planar Potentials

Foundational definitions and analytic, PDE, and Hessian properties for `arXiv:2609.00336`:
1. Planar coordinates `Papers.arxiv_2609_00336.pt2` and
   `Papers.arxiv_2609_00336.complexEquivPlane`.
2. Higher-dimensional potential `Papers.arxiv_2609_00336.pointChargePotential` on
   `Papers.arxiv_2609_00336.pointChargeDomain`, orthogonal projection onto affine lines via
   `Submodule.starProjection` and `Metric.infDist`, profile coordinates `(a_j, |b_j|)` with
   Pythagoras identity, and canonical profile reduction
   (`Papers.arxiv_2609_00336.combineProfiles`, `Papers.arxiv_2609_00336.reducedCharges`,
   `Papers.arxiv_2609_00336.reducedA`, `Papers.arxiv_2609_00336.reducedB`,
   `Papers.arxiv_2609_00336.reducedZeta`) with line restriction and derivative.
3. The 1D Haar family (`Papers.arxiv_2609_00336.haarDomain`,
   `Papers.arxiv_2609_00336.haarEvenBasis`, `Papers.arxiv_2609_00336.haarOddBasis`) and
   evaluation matrix `Papers.arxiv_2609_00336.haarEvalMatrix`.
4. Collinear planar potential `Papers.arxiv_2609_00336.collinearPotential` on
   `Papers.arxiv_2609_00336.collinearDomain`, connectivity, analyticity, non-constancy,
   first/second partials, Weinstein PDE, on-axis Hessian relation, charge derivatives, and 2D
   saddle characterization `Papers.arxiv_2609_00336.IsSaddlePoint` via `Matrix.hessianMatrix`.

## Main declarations

- **Planar coordinates**: `Papers.arxiv_2609_00336.pt2`,
  `Papers.arxiv_2609_00336.norm_pt2_sq`, `Papers.arxiv_2609_00336.complexEquivPlane`.
- **Higher-dimensional potentials & line restrictions**:
  `Papers.arxiv_2609_00336.pointChargeDomain`,
  `Papers.arxiv_2609_00336.pointChargePotential`,
  `Papers.arxiv_2609_00336.pointChargePotential_eq_sum_div`,
  `Papers.arxiv_2609_00336.lineProfileCoord`,
  `Papers.arxiv_2609_00336.lineProfileDist`, `Papers.arxiv_2609_00336.norm_sub_line_sq`,
  `Papers.arxiv_2609_00336.exists_affineIsometryEquiv_of_finrank_eq_one`,
  `Papers.arxiv_2609_00336.combineProfiles`, `Papers.arxiv_2609_00336.reducedCharges`,
  `Papers.arxiv_2609_00336.reducedCount`, `Papers.arxiv_2609_00336.reducedA`,
  `Papers.arxiv_2609_00336.reducedB`, `Papers.arxiv_2609_00336.reducedZeta`,
  `Papers.arxiv_2609_00336.pointChargePotential_line_unreduced_eq`,
  `Papers.arxiv_2609_00336.pointChargePotential_line_eq`,
  `Papers.arxiv_2609_00336.hasDerivAt_pointChargePotential_line`.
- **1D Haar family**: `Papers.arxiv_2609_00336.haarDomain`,
  `Papers.arxiv_2609_00336.haarEvenBasis`, `Papers.arxiv_2609_00336.haarOddBasis`,
  `Papers.arxiv_2609_00336.haarEvalMatrix`.
- **Planar collinear potential & saddles**: `Papers.arxiv_2609_00336.collinearDomain`,
  `Papers.arxiv_2609_00336.isOpen_collinearDomain`,
  `Papers.arxiv_2609_00336.isPathConnected_collinearDomain`,
  `Papers.arxiv_2609_00336.isPreconnected_collinearDomain`,
  `Papers.arxiv_2609_00336.collinearPotential`,
  `Papers.arxiv_2609_00336.collinearPotential_eq_sum_div`,
  `Papers.arxiv_2609_00336.collinearPotential_even_snd`,
  `Papers.arxiv_2609_00336.analyticOnNhd_collinearPotential`,
  `Papers.arxiv_2609_00336.contDiffOn_collinearPotential`,
  `Papers.arxiv_2609_00336.not_eventuallyEq_const_collinearPotential`,
  `Papers.arxiv_2609_00336.collinearPartialA`, `Papers.arxiv_2609_00336.collinearPartialB`,
  `Papers.arxiv_2609_00336.collinearPartialAA`,
  `Papers.arxiv_2609_00336.collinearPartialAB`,
  `Papers.arxiv_2609_00336.collinearPartialBB`,
  `Papers.arxiv_2609_00336.fderiv_collinearPotential_apply`,
  `Papers.arxiv_2609_00336.weinsteinPDE_collinearPotential`,
  `Papers.arxiv_2609_00336.axis_hessian_relation_collinearPotential`,
  `Papers.arxiv_2609_00336.hasFDerivAt_fderiv_collinearPotential_charge`,
  `Papers.arxiv_2609_00336.IsSaddlePoint`,
  `Papers.arxiv_2609_00336.isSaddlePoint_iff_det_hessian_neg`,
  `Papers.arxiv_2609_00336.collinearPotential_isSaddlePoint_of_isNondegenerateCriticalPoint`,
  `Papers.arxiv_2609_00336.det_fderiv_gradient_eq_det_hessianMatrix`,
  `Papers.arxiv_2609_00336.sign_det_fderiv_gradient_collinearPotential`.

## Source correspondence

Corresponds to `line_restriction.tex`:
Section 1,
Section 2,
Section 3, and
Section 4.

## Formalization Notes

None. -/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00336

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff Matrix

/-! ### 1. Planar coordinates and isometric equivalence with `ℂ` -/

section PlanarCoordinates

/-- Canonical point `!₂[a, b]` in `EuclideanSpace ℝ (Fin 2)`. -/
def pt2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a, b]
theorem pt2_def (a b : ℝ) : pt2 a b = !₂[a, b] := rfl
@[simp, grind =] theorem pt2_zero (a b : ℝ) : pt2 a b 0 = a := rfl
@[simp, grind =] theorem pt2_one (a b : ℝ) : pt2 a b 1 = b := rfl
@[simp] theorem pt2_inj {a₁ b₁ a₂ b₂ : ℝ} : pt2 a₁ b₁ = pt2 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩,
   fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
@[simp] theorem pt2_eta (z : EuclideanSpace ℝ (Fin 2)) : pt2 (z 0) (z 1) = z := by
  ext i; fin_cases i <;> rfl
@[simp] theorem pt2_zero_zero : pt2 0 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp] theorem pt2_add (a₁ b₁ a₂ b₂ : ℝ) :
    pt2 a₁ b₁ + pt2 a₂ b₂ = pt2 (a₁ + a₂) (b₁ + b₂) := by ext i; fin_cases i <;> rfl
@[simp] theorem pt2_sub (a₁ b₁ a₂ b₂ : ℝ) :
    pt2 a₁ b₁ - pt2 a₂ b₂ = pt2 (a₁ - a₂) (b₁ - b₂) := by ext i; fin_cases i <;> rfl
@[simp] theorem pt2_neg (a b : ℝ) : -pt2 a b = pt2 (-a) (-b) := by ext i; fin_cases i <;> rfl
@[simp] theorem pt2_smul (c a b : ℝ) : c • pt2 a b = pt2 (c * a) (c * b) := by
  ext i; fin_cases i <;> rfl

/-- Squared Euclidean norm of `pt2 a b`. -/
theorem norm_pt2_sq (a b : ℝ) : ‖pt2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Real inner product of two vectors in `pt2` coordinates. -/
theorem inner_pt2 (a₁ b₁ a₂ b₂ : ℝ) : ⟪pt2 a₁ b₁, pt2 a₂ b₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` sending `z ↦ pt2 z.re z.im`. -/
def complexEquivPlane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := pt2 z.re z.im
  invFun v := ⟨v 0, v 1⟩
  left_inv z := Complex.ext (by simp) (by simp)
  right_inv v := by simp
  map_add' z w := by simp
  map_smul' r z := by simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖pt2 z.re z.im‖ ^ 2 = ‖z‖ ^ 2
    rw [norm_pt2_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

@[simp, grind =] theorem complexEquivPlane_apply (z : ℂ) :
    complexEquivPlane z = pt2 z.re z.im := rfl
@[simp, grind =] theorem complexEquivPlane_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    complexEquivPlane.symm v = ⟨v 0, v 1⟩ := rfl

end PlanarCoordinates

/-! ### 2. Higher-dimensional point-charge potential and affine line restriction -/

section PointChargeAndLine

/-- Potential generated by `n` point charges at `A j ∈ ℝ^d` with strengths `ζ j` and
exponent `p`. -/
def pointChargePotential {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d))
    (ζ : Fin n → ℝ) (p : ℝ) (X : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ j, ζ j * ‖X - A j‖ ^ (-p)
theorem pointChargePotential_def {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d))
    (ζ : Fin n → ℝ) (p : ℝ) (X : EuclideanSpace ℝ (Fin d)) :
    pointChargePotential A ζ p X = ∑ j, ζ j * ‖X - A j‖ ^ (-p) := rfl
/-- Regular domain of `pointChargePotential` away from all charge locations `A j`. -/
def pointChargeDomain {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) := {X | ∀ j, X ≠ A j}
theorem pointChargeDomain_def {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    pointChargeDomain A = {X | ∀ j, X ≠ A j} := rfl
@[simp, grind =] theorem mem_pointChargeDomain_iff {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d))
    (X : EuclideanSpace ℝ (Fin d)) : X ∈ pointChargeDomain A ↔ ∀ j, X ≠ A j := Iff.rfl
/-- The regular domain `pointChargeDomain A` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_pointChargeDomain {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsOpen (pointChargeDomain A) := by
  rw [show pointChargeDomain A = ⋂ j : Fin n, {X | X ≠ A j} from by ext X; simp]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_ne
/-- On `pointChargeDomain A`, `pointChargePotential` equals `∑ j, ζ j / ‖X - A j‖ ^ p`. -/
theorem pointChargePotential_eq_sum_div {d n : ℕ} (A : Fin n → EuclideanSpace ℝ (Fin d))
    (ζ : Fin n → ℝ) (p : ℝ) {X : EuclideanSpace ℝ (Fin d)} (hX : ∀ j, X ≠ A j) :
    pointChargePotential A ζ p X = ∑ j, ζ j / ‖X - A j‖ ^ p := by
  rw [pointChargePotential_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_neg (norm_pos_iff.mpr (sub_ne_zero.mpr (hX j))).le, div_eq_mul_inv]

/-- Coordinate `a_j` of the projection of `X` onto `L` under `γ : ℝ ≃ᵃⁱ[ℝ] L`. -/
def lineProfileCoord {d : ℕ} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L]
    (γ : ℝ ≃ᵃⁱ[ℝ] L) (X : EuclideanSpace ℝ (Fin d)) : ℝ :=
  γ.symm (L.direction.orthogonalProjectionOnto (X -ᵥ (γ 0 : EuclideanSpace ℝ (Fin d))) +ᵥ γ 0)

theorem lineProfileCoord_def {d : ℕ} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L]
    (γ : ℝ ≃ᵃⁱ[ℝ] L) (X : EuclideanSpace ℝ (Fin d)) :
    lineProfileCoord γ X =
      γ.symm (L.direction.orthogonalProjectionOnto
        (X -ᵥ (γ 0 : EuclideanSpace ℝ (Fin d))) +ᵥ γ 0) := rfl

/-- Evaluation of `γ` at `lineProfileCoord γ X` gives the orthogonal projection
`(γ 0 : ℝ^d) + L.direction.starProjection (X - (γ 0 : ℝ^d))` onto `L`. -/
theorem coe_apply_lineProfileCoord {d : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L]
    (γ : ℝ ≃ᵃⁱ[ℝ] L) (X : EuclideanSpace ℝ (Fin d)) :
    (γ (lineProfileCoord γ X) : EuclideanSpace ℝ (Fin d)) =
      (γ 0 : EuclideanSpace ℝ (Fin d)) +
        L.direction.starProjection (X - (γ 0 : EuclideanSpace ℝ (Fin d))) := by
  rw [lineProfileCoord_def, γ.apply_symm_apply, AffineSubspace.coe_vadd,
    Submodule.coe_orthogonalProjectionOnto_apply, vsub_eq_sub, vadd_eq_add, add_comm]

/-- Perpendicular distance `|b_j|` from `X` to a nonempty affine subspace `L`, equal to
`Metric.infDist X L` (`lineProfileDist_eq_infDist`). -/
def lineProfileDist {d : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Nonempty L]
    (X : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖(X - (Classical.arbitrary L : EuclideanSpace ℝ (Fin d))) -
    L.direction.starProjection (X - (Classical.arbitrary L : EuclideanSpace ℝ (Fin d)))‖

theorem lineProfileDist_def {d : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Nonempty L]
    (X : EuclideanSpace ℝ (Fin d)) :
    lineProfileDist L X =
      ‖(X - (Classical.arbitrary L : EuclideanSpace ℝ (Fin d))) -
        L.direction.starProjection
          (X - (Classical.arbitrary L : EuclideanSpace ℝ (Fin d)))‖ := rfl

/-- The perpendicular distance `lineProfileDist L X` is nonnegative. -/
theorem lineProfileDist_nonneg {d : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    [Nonempty L] (X : EuclideanSpace ℝ (Fin d)) : 0 ≤ lineProfileDist L X :=
  norm_nonneg _

/-- For any basepoint `p₀ : L`, `lineProfileDist L X` equals the norm of the orthogonal residual
`(X - p₀) - L.direction.starProjection (X - p₀)`. -/
theorem lineProfileDist_eq_norm_sub_starProjection {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Nonempty L]
    (X : EuclideanSpace ℝ (Fin d)) (p₀ : L) :
    lineProfileDist L X =
      ‖(X - (p₀ : EuclideanSpace ℝ (Fin d))) -
        L.direction.starProjection (X - (p₀ : EuclideanSpace ℝ (Fin d)))‖ := by
  rw [lineProfileDist_def]
  set c : L := Classical.arbitrary L
  have hc : L.direction.starProjection ((p₀ : EuclideanSpace ℝ (Fin d)) - c) =
      (p₀ : EuclideanSpace ℝ (Fin d)) - c :=
    Submodule.starProjection_eq_self_iff.mpr (L.vsub_mem_direction p₀.2 c.2)
  have hsplit : X - (c : EuclideanSpace ℝ (Fin d)) =
      (X - (p₀ : EuclideanSpace ℝ (Fin d))) + ((p₀ : EuclideanSpace ℝ (Fin d)) - c) := by abel
  congr 1
  rw [hsplit, map_add, hc]
  abel

/-- `lineProfileDist L X` coincides with `Metric.infDist X L`. -/
theorem lineProfileDist_eq_infDist {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Nonempty L]
    (X : EuclideanSpace ℝ (Fin d)) :
    lineProfileDist L X = Metric.infDist X (L : Set (EuclideanSpace ℝ (Fin d))) := by
  let p₀ : L := Classical.arbitrary L
  rw [lineProfileDist_eq_norm_sub_starProjection L X p₀, Metric.infDist_eq_iInf,
    Submodule.starProjection_minimal]
  let e : L.direction ≃ L :=
    { toFun v := v +ᵥ p₀
      invFun q := q -ᵥ p₀
      left_inv v := vadd_vsub v p₀
      right_inv q := vsub_vadd q p₀ }
  refine e.iInf_congr fun v ↦ ?_
  change dist X ((v +ᵥ p₀ : L) : EuclideanSpace ℝ (Fin d)) = _
  rw [AffineSubspace.coe_vadd, vadd_eq_add, dist_eq_norm]
  exact congrArg norm (by abel)

private lemma coe_affineEquiv_line_apply {d : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L]
    (γ : ℝ ≃ᵃⁱ[ℝ] L) (x : ℝ) :
    (γ x : EuclideanSpace ℝ (Fin d)) =
      (γ 0 : EuclideanSpace ℝ (Fin d)) +
        x • ((γ.linearIsometryEquiv 1 : L.direction) : EuclideanSpace ℝ (Fin d)) := by
  have h1 : γ x = (x • γ.linearIsometryEquiv (1 : ℝ)) +ᵥ γ 0 := by
    conv_lhs => rw [show (x : ℝ) = x • (1 : ℝ) +ᵥ (0 : ℝ) by simp, γ.map_vadd]
    congr 1; exact map_smul γ.linearIsometryEquiv x 1
  rw [h1, AffineSubspace.coe_vadd, vadd_eq_add, add_comm]; rfl

/-- `lineProfileCoord γ X` equals `⟪X - γ 0, γ.linearIsometryEquiv 1⟫_ℝ`. -/
theorem lineProfileCoord_eq_inner {d : ℕ} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    [Nonempty L] (γ : ℝ ≃ᵃⁱ[ℝ] L) (X : EuclideanSpace ℝ (Fin d)) :
    lineProfileCoord γ X =
      ⟪X - (γ 0 : EuclideanSpace ℝ (Fin d)),
        ((γ.linearIsometryEquiv 1 : L.direction) : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  set u : EuclideanSpace ℝ (Fin d) :=
    ((γ.linearIsometryEquiv 1 : L.direction) : EuclideanSpace ℝ (Fin d))
  have hu : ‖u‖ = 1 := by
    change ‖γ.linearIsometryEquiv (1 : ℝ)‖ = 1; rw [γ.linearIsometryEquiv.norm_map, norm_one]
  have horth :
      ⟪(X - (γ 0 : EuclideanSpace ℝ (Fin d))) -
        L.direction.starProjection (X - (γ 0 : EuclideanSpace ℝ (Fin d))), u⟫_ℝ = 0 :=
    L.direction.starProjection_inner_eq_zero _ _ (γ.linearIsometryEquiv 1).2
  have hproj :
      L.direction.starProjection (X - (γ 0 : EuclideanSpace ℝ (Fin d))) =
        lineProfileCoord γ X • u := by
    have h1 := coe_apply_lineProfileCoord γ X
    rw [coe_affineEquiv_line_apply γ (lineProfileCoord γ X)] at h1
    exact add_left_cancel h1.symm
  have hsub : X - (γ 0 : EuclideanSpace ℝ (Fin d)) =
      ((X - (γ 0 : EuclideanSpace ℝ (Fin d))) -
        L.direction.starProjection (X - (γ 0 : EuclideanSpace ℝ (Fin d)))) +
        lineProfileCoord γ X • u := by
    rw [← hproj, sub_add_cancel]
  rw [hsub, inner_add_left, horth, zero_add, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one]

/-- **Pythagoras identity along an affine line**:
`‖(γ x : ℝ^d) - X‖ ^ 2 = (x - lineProfileCoord γ X) ^ 2 + (lineProfileDist L X) ^ 2`. -/
theorem norm_sub_line_sq {d : ℕ} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L]
    (γ : ℝ ≃ᵃⁱ[ℝ] L) (X : EuclideanSpace ℝ (Fin d)) (x : ℝ) :
    ‖(γ x : EuclideanSpace ℝ (Fin d)) - X‖ ^ 2 =
      (x - lineProfileCoord γ X) ^ 2 + (lineProfileDist L X) ^ 2 := by
  set u : EuclideanSpace ℝ (Fin d) :=
    ((γ.linearIsometryEquiv 1 : L.direction) : EuclideanSpace ℝ (Fin d))
  have hu : ‖u‖ = 1 := by
    change ‖γ.linearIsometryEquiv (1 : ℝ)‖ = 1; rw [γ.linearIsometryEquiv.norm_map, norm_one]
  set pX : EuclideanSpace ℝ (Fin d) :=
    (γ 0 : EuclideanSpace ℝ (Fin d)) +
      L.direction.starProjection (X - (γ 0 : EuclideanSpace ℝ (Fin d)))
  have htan : (γ x : EuclideanSpace ℝ (Fin d)) - pX = (x - lineProfileCoord γ X) • u := by
    dsimp only [pX]
    rw [← coe_apply_lineProfileCoord γ X, coe_affineEquiv_line_apply γ x,
      coe_affineEquiv_line_apply γ (lineProfileCoord γ X)]
    module
  have hres : pX - X =
      -((X - (γ 0 : EuclideanSpace ℝ (Fin d))) -
        L.direction.starProjection (X - (γ 0 : EuclideanSpace ℝ (Fin d)))) := by
    dsimp only [pX]; abel
  have hinner0 : ⟪(γ x : EuclideanSpace ℝ (Fin d)) - pX, pX - X⟫_ℝ = 0 := by
    rw [hres, inner_neg_right, real_inner_comm, L.direction.starProjection_inner_eq_zero _ _
      (htan ▸ L.direction.smul_mem _ (γ.linearIsometryEquiv 1).2), neg_zero]
  have hsum : (γ x : EuclideanSpace ℝ (Fin d)) - X =
      ((γ x : EuclideanSpace ℝ (Fin d)) - pX) + (pX - X) := by abel
  rw [hsum, norm_add_sq_real, hinner0, mul_zero, add_zero, htan, norm_smul, Real.norm_eq_abs,
    hu, mul_one, sq_abs, hres, norm_neg, ← lineProfileDist_eq_norm_sub_starProjection L X (γ 0)]

/-- Construct an isometric parametrization `ℝ ≃ᵃⁱ[ℝ] L` from a basepoint `p₀` and spanning unit
direction vector `u`. -/
def lineIsometryEquiv {d : ℕ} (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Nonempty L]
    (p₀ : L) (u : L.direction) (hu_norm : ‖u‖ = 1)
    (hspan : ∀ w : L.direction, ∃ c : ℝ, c • u = w) : ℝ ≃ᵃⁱ[ℝ] L :=
  let hu_coe : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := hu_norm
  let lin : ℝ ≃ₗᵢ[ℝ] L.direction :=
    { toFun t := t • u
      invFun w := ⟪(w : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ
      left_inv t := by
        change ⟪t • (u : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ = t
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_coe, one_pow, mul_one]
      right_inv w := by
        obtain ⟨c, rfl⟩ := hspan w
        change ⟪c • (u : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ • u = c • u
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu_coe, one_pow, mul_one]
      map_add' t₁ t₂ := add_smul t₁ t₂ u
      map_smul' r t := mul_smul r t u
      norm_map' t := by change ‖t • u‖ = ‖t‖; rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs] }
  { toAffineEquiv :=
      { toFun t := (t • u) +ᵥ p₀
        invFun y :=
          ⟪((y -ᵥ p₀ : L.direction) : EuclideanSpace ℝ (Fin d)), (u : EuclideanSpace ℝ (Fin d))⟫_ℝ
        left_inv t := by simp only [vadd_vsub]; exact lin.left_inv t
        right_inv y := by
          have hy := lin.right_inv (y -ᵥ p₀)
          change ⟪((y -ᵥ p₀ : L.direction) : EuclideanSpace ℝ (Fin d)),
            (u : EuclideanSpace ℝ (Fin d))⟫_ℝ • u +ᵥ p₀ = y
          rw [show ⟪((y -ᵥ p₀ : L.direction) : EuclideanSpace ℝ (Fin d)),
            (u : EuclideanSpace ℝ (Fin d))⟫_ℝ • u = y -ᵥ p₀ from hy, vsub_vadd]
        linear := lin.toLinearEquiv
        map_vadd' p x := by
          simp only [Equiv.coe_fn_mk, lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            vadd_eq_add, add_smul, vadd_vadd] }
    norm_map t := by change ‖lin t‖ = ‖t‖; exact lin.norm_map t }

/-- Every nonempty affine line `L` (`Module.finrank ℝ L.direction = 1`) admits an isometric
parametrization `γ : ℝ ≃ᵃⁱ[ℝ] L`. -/
theorem exists_affineIsometryEquiv_of_finrank_eq_one {d : ℕ}
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) [Nonempty L]
    (hL : Module.finrank ℝ L.direction = 1) : Nonempty (ℝ ≃ᵃⁱ[ℝ] L) := by
  obtain ⟨v, hv0, hv_span⟩ := finrank_eq_one_iff'.mp hL
  have hv_pos : 0 < ‖(v : EuclideanSpace ℝ (Fin d))‖ :=
    norm_pos_iff.mpr fun h ↦ hv0 (Subtype.ext h)
  let u : L.direction := ‖(v : EuclideanSpace ℝ (Fin d))‖⁻¹ • v
  refine ⟨lineIsometryEquiv L (Classical.arbitrary L) u (by
    change ‖(‖(v : EuclideanSpace ℝ (Fin d))‖⁻¹ • (v : EuclideanSpace ℝ (Fin d)))‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne'])
    fun w ↦ ?_⟩
  obtain ⟨c, hc⟩ := hv_span w; refine ⟨c * ‖(v : EuclideanSpace ℝ (Fin d))‖, ?_⟩
  dsimp only [u]; rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one, hc]

/-- Sum of charge coefficients sharing the same reduced profile `(a_j, |b_j|) = w`. -/
def combineProfiles {n : ℕ} (a b ζ : Fin n → ℝ) (w : ℝ × ℝ) : ℝ := by
  classical exact ∑ j : Fin n, if (a j, |b j|) = w then ζ j else 0
theorem combineProfiles_def {n : ℕ} (a b ζ : Fin n → ℝ) (w : ℝ × ℝ) :
    combineProfiles a b ζ w =
      by classical exact ∑ j : Fin n, if (a j, |b j|) = w then ζ j else 0 := rfl
/-- Canonical finite set of distinct reduced pairs `(a_j, |b_j|)` with nonzero combined charge. -/
def reducedCharges {n : ℕ} (a b ζ : Fin n → ℝ) : Finset (ℝ × ℝ) := by
  classical
  exact (Finset.univ.image fun j : Fin n ↦ (a j, |b j|)).filter
    fun w ↦ combineProfiles a b ζ w ≠ 0
theorem reducedCharges_def {n : ℕ} (a b ζ : Fin n → ℝ) :
    reducedCharges a b ζ = by
      classical
      exact (Finset.univ.image fun j : Fin n ↦ (a j, |b j|)).filter
        fun w ↦ combineProfiles a b ζ w ≠ 0 := rfl
/-- Number `N` of distinct nonzero reduced profiles. -/
def reducedCount {n : ℕ} (a b ζ : Fin n → ℝ) : ℕ := (reducedCharges a b ζ).card
theorem reducedCount_def {n : ℕ} (a b ζ : Fin n → ℝ) :
    reducedCount a b ζ = (reducedCharges a b ζ).card := rfl
/-- The reduced profile count satisfies `reducedCount a b ζ ≤ n`. -/
theorem reducedCount_le {n : ℕ} (a b ζ : Fin n → ℝ) : reducedCount a b ζ ≤ n := by
  classical
  rw [reducedCount_def, reducedCharges_def]
  exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans_eq (Fintype.card_fin n))
/-- Canonical enumeration of `reducedCharges a b ζ` by `Fin (reducedCount a b ζ)`. -/
def reducedEquiv {n : ℕ} (a b ζ : Fin n → ℝ) :
    Fin (reducedCount a b ζ) ≃ reducedCharges a b ζ :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (reducedCharges a b ζ))).symm
/-- Reduced coordinate `a_k`. -/
def reducedA {n : ℕ} (a b ζ : Fin n → ℝ) (k : Fin (reducedCount a b ζ)) : ℝ :=
  (reducedEquiv a b ζ k : ℝ × ℝ).1
/-- Reduced nonnegative transverse distance `b_k`. -/
def reducedB {n : ℕ} (a b ζ : Fin n → ℝ) (k : Fin (reducedCount a b ζ)) : ℝ :=
  (reducedEquiv a b ζ k : ℝ × ℝ).2
/-- Reduced nonzero charge strength `ζ_k`. -/
def reducedZeta {n : ℕ} (a b ζ : Fin n → ℝ) (k : Fin (reducedCount a b ζ)) : ℝ :=
  combineProfiles a b ζ (reducedEquiv a b ζ k : ℝ × ℝ)
theorem reducedA_def {n : ℕ} (a b ζ : Fin n → ℝ) (k : Fin (reducedCount a b ζ)) :
    reducedA a b ζ k = (reducedEquiv a b ζ k : ℝ × ℝ).1 := rfl
theorem reducedB_def {n : ℕ} (a b ζ : Fin n → ℝ) (k : Fin (reducedCount a b ζ)) :
    reducedB a b ζ k = (reducedEquiv a b ζ k : ℝ × ℝ).2 := rfl
theorem reducedZeta_def {n : ℕ} (a b ζ : Fin n → ℝ) (k : Fin (reducedCount a b ζ)) :
    reducedZeta a b ζ k = combineProfiles a b ζ (reducedEquiv a b ζ k : ℝ × ℝ) := rfl

/-- Every reduced transverse distance `reducedB a b ζ k` is nonnegative. -/
theorem reducedB_nonneg {n : ℕ} (a b ζ : Fin n → ℝ) (k : Fin (reducedCount a b ζ)) :
    0 ≤ reducedB a b ζ k := by
  classical
  let w : ℝ × ℝ := (reducedEquiv a b ζ k : ℝ × ℝ)
  have hw : w ∈ reducedCharges a b ζ := (reducedEquiv a b ζ k).2
  rw [reducedCharges_def, Finset.mem_filter, Finset.mem_image] at hw
  obtain ⟨⟨j, _, hj⟩, _⟩ := hw
  change 0 ≤ w.2; rw [← hj]; exact abs_nonneg (b j)

/-- Every reduced charge coefficient `reducedZeta a b ζ k` is nonzero. -/
theorem reducedZeta_ne_zero {n : ℕ} (a b ζ : Fin n → ℝ) (k : Fin (reducedCount a b ζ)) :
    reducedZeta a b ζ k ≠ 0 := by
  classical
  let w : ℝ × ℝ := (reducedEquiv a b ζ k : ℝ × ℝ)
  have hw : w ∈ reducedCharges a b ζ := (reducedEquiv a b ζ k).2
  rw [reducedCharges_def, Finset.mem_filter] at hw; exact hw.2

/-- The reduced profile pairs `(reducedA k, reducedB k)` are pairwise distinct. -/
theorem reducedPair_pairwise_ne {n : ℕ} (a b ζ : Fin n → ℝ) :
    Pairwise fun j k ↦
      (reducedA a b ζ j, reducedB a b ζ j) ≠ (reducedA a b ζ k, reducedB a b ζ k) := by
  intro j k hjk heq
  apply hjk ((reducedEquiv a b ζ).injective (Subtype.ext ?_))
  exact Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)

/-- Every reduced profile `(reducedA k, reducedB k)` occurs as `(a j, |b j|)` for some `j`. -/
theorem exists_index_eq_reduced {n : ℕ} (a b ζ : Fin n → ℝ) (k : Fin (reducedCount a b ζ)) :
    ∃ j : Fin n, a j = reducedA a b ζ k ∧ |b j| = reducedB a b ζ k := by
  classical
  let w : ℝ × ℝ := (reducedEquiv a b ζ k : ℝ × ℝ)
  have hw : w ∈ reducedCharges a b ζ := (reducedEquiv a b ζ k).2
  rw [reducedCharges_def, Finset.mem_filter, Finset.mem_image] at hw
  obtain ⟨⟨j, _, hj⟩, _⟩ := hw
  exact ⟨j, by simpa [reducedA_def, w] using congrArg Prod.fst hj,
    by simpa [reducedB_def, w] using congrArg Prod.snd hj⟩

/-- Grouping charges by `(a_j, |b_j|)` preserves weighted sums over `f : ℝ × ℝ → ℝ`. -/
theorem sum_reduced_mul_eq {n : ℕ} (a b ζ : Fin n → ℝ) (f : ℝ × ℝ → ℝ) :
    (∑ k : Fin (reducedCount a b ζ),
        reducedZeta a b ζ k * f (reducedA a b ζ k, reducedB a b ζ k)) =
      ∑ j : Fin n, ζ j * f (a j, |b j|) := by
  classical
  let S₀ : Finset (ℝ × ℝ) := Finset.univ.image fun j : Fin n ↦ (a j, |b j|)
  have h1 : (∑ k : Fin (reducedCount a b ζ),
        reducedZeta a b ζ k * f (reducedA a b ζ k, reducedB a b ζ k)) =
      ∑ w ∈ reducedCharges a b ζ, combineProfiles a b ζ w * f w := by
    simp_rw [reducedZeta_def, show ∀ k, (reducedA a b ζ k, reducedB a b ζ k) =
      (reducedEquiv a b ζ k : ℝ × ℝ) from fun k ↦ by ext <;> rfl]
    rw [← Finset.sum_coe_sort (reducedCharges a b ζ)]
    exact Fintype.sum_equiv (reducedEquiv a b ζ) _
      (fun w : reducedCharges a b ζ ↦ combineProfiles a b ζ w * f w) fun _ ↦ rfl
  have h2 : ∑ w ∈ reducedCharges a b ζ, combineProfiles a b ζ w * f w =
      ∑ w ∈ S₀, combineProfiles a b ζ w * f w := by
    rw [reducedCharges_def]; exact Finset.sum_filter_of_ne fun w _ hw ↦ left_ne_zero_of_mul hw
  have h3 : ∑ w ∈ S₀, combineProfiles a b ζ w * f w = ∑ j : Fin n, ζ j * f (a j, |b j|) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S₀)
      (g := fun j : Fin n ↦ (a j, |b j|))
      (fun j _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (fun j ↦ ζ j * f (a j, |b j|))]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [combineProfiles_def, Finset.sum_mul, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs with h <;> simp [h]
  exact h1.trans (h2.trans h3)

private lemma sq_rpow_half {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : (r ^ 2) ^ (s / 2) = r ^ s := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]

/-- Unreduced restriction of `pointChargePotential` along an affine line `L` with isometric
parametrization `γ : ℝ ≃ᵃⁱ[ℝ] L` in terms of the individual profile parameters `(a_j, |b_j|)`. -/
theorem pointChargePotential_line_unreduced_eq {d n : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L]
    (γ : ℝ ≃ᵃⁱ[ℝ] L) (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) (p x : ℝ) :
    pointChargePotential A ζ p (γ x : EuclideanSpace ℝ (Fin d)) =
      ∑ j : Fin n,
        ζ j * ((x - lineProfileCoord γ (A j)) ^ 2 + (lineProfileDist L (A j)) ^ 2) ^ (-p / 2) := by
  rw [pointChargePotential_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← norm_sub_line_sq γ (A j) x, sq_rpow_half (norm_nonneg _)]

/-- Restriction of `pointChargePotential` along an affine line `L` with isometric parametrization
`γ : ℝ ≃ᵃⁱ[ℝ] L` expressed in terms of the canonical reduced profiles. -/
theorem pointChargePotential_line_eq {d n : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L]
    (γ : ℝ ≃ᵃⁱ[ℝ] L) (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) (p x : ℝ) :
    let a : Fin n → ℝ := fun j ↦ lineProfileCoord γ (A j)
    let b : Fin n → ℝ := fun j ↦ lineProfileDist L (A j)
    pointChargePotential A ζ p (γ x : EuclideanSpace ℝ (Fin d)) =
      ∑ k : Fin (reducedCount a b ζ),
        reducedZeta a b ζ k * ((x - reducedA a b ζ k) ^ 2 + (reducedB a b ζ k) ^ 2) ^ (-p / 2) := by
  intro a b
  rw [pointChargePotential_line_unreduced_eq]
  have hsum : (∑ j : Fin n,
        ζ j * ((x - lineProfileCoord γ (A j)) ^ 2 + (lineProfileDist L (A j)) ^ 2) ^ (-p / 2)) =
      ∑ j : Fin n, ζ j * ((x - a j) ^ 2 + |b j| ^ 2) ^ (-p / 2) :=
    Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [a, b]
      rw [abs_of_nonneg (lineProfileDist_nonneg L (A j))]
  rw [hsum]
  exact (sum_reduced_mul_eq a b ζ fun w : ℝ × ℝ ↦ ((x - w.1) ^ 2 + w.2 ^ 2) ^ (-p / 2)).symm

/-- On the line-restriction domain, `0 < (x - reducedA k) ^ 2 + (reducedB k) ^ 2`. -/
theorem pos_sq_add_sq_reduced_of_mem_domain {d n : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L]
    (γ : ℝ ≃ᵃⁱ[ℝ] L) (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) {x : ℝ}
    (hx : (γ x : EuclideanSpace ℝ (Fin d)) ∈ pointChargeDomain A) :
    let a : Fin n → ℝ := fun j ↦ lineProfileCoord γ (A j)
    let b : Fin n → ℝ := fun j ↦ lineProfileDist L (A j)
    ∀ k : Fin (reducedCount a b ζ), 0 < (x - reducedA a b ζ k) ^ 2 + (reducedB a b ζ k) ^ 2 := by
  intro a b k; obtain ⟨j, haj, hbj⟩ := exists_index_eq_reduced a b ζ k
  rw [← haj, ← hbj, abs_of_nonneg (lineProfileDist_nonneg L (A j)), ← norm_sub_line_sq γ (A j) x]
  exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hx j))) 2

/-- Derivative of the line restriction of `pointChargePotential` on its regular domain. -/
theorem hasDerivAt_pointChargePotential_line {d n : ℕ}
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} [Nonempty L]
    (γ : ℝ ≃ᵃⁱ[ℝ] L) (A : Fin n → EuclideanSpace ℝ (Fin d)) (ζ : Fin n → ℝ) (p : ℝ) {x : ℝ}
    (hx : (γ x : EuclideanSpace ℝ (Fin d)) ∈ pointChargeDomain A) :
    let a : Fin n → ℝ := fun j ↦ lineProfileCoord γ (A j)
    let b : Fin n → ℝ := fun j ↦ lineProfileDist L (A j)
    HasDerivAt (fun t ↦ pointChargePotential A ζ p (γ t : EuclideanSpace ℝ (Fin d)))
      (-p * ∑ k : Fin (reducedCount a b ζ),
        reducedZeta a b ζ k * (x - reducedA a b ζ k) *
          ((x - reducedA a b ζ k) ^ 2 + (reducedB a b ζ k) ^ 2) ^ (-(p + 2) / 2)) x := by
  intro a b
  rw [show (fun t ↦ pointChargePotential A ζ p (γ t : EuclideanSpace ℝ (Fin d))) =
      fun t ↦ ∑ k : Fin (reducedCount a b ζ), reducedZeta a b ζ k *
        ((t - reducedA a b ζ k) ^ 2 + (reducedB a b ζ k) ^ 2) ^ (-p / 2) from
      funext fun t ↦ pointChargePotential_line_eq γ A ζ p t]
  have hterm : ∀ k : Fin (reducedCount a b ζ),
      HasDerivAt (fun t ↦ reducedZeta a b ζ k *
          ((t - reducedA a b ζ k) ^ 2 + (reducedB a b ζ k) ^ 2) ^ (-p / 2))
        (-p * (reducedZeta a b ζ k * (x - reducedA a b ζ k) *
          ((x - reducedA a b ζ k) ^ 2 + (reducedB a b ζ k) ^ 2) ^ (-(p + 2) / 2))) x := fun k ↦ by
    have hR := pos_sq_add_sq_reduced_of_mem_domain γ A ζ hx k
    have hquad : HasDerivAt (fun t ↦ (t - reducedA a b ζ k) ^ 2 + (reducedB a b ζ k) ^ 2)
        (2 * (x - reducedA a b ζ k)) x := by
      simpa using (((hasDerivAt_id x).sub_const (reducedA a b ζ k)).pow 2).add_const
        ((reducedB a b ζ k) ^ 2)
    refine (((Real.hasDerivAt_rpow_const (p := -p / 2) (Or.inl hR.ne')).comp x hquad).const_mul
      (reducedZeta a b ζ k)).congr_deriv ?_
    rw [show -p / 2 - 1 = -(p + 2) / 2 by ring]; ring
  simpa [Finset.mul_sum] using HasDerivAt.fun_sum fun k _ ↦ hterm k

end PointChargeAndLine

/-! ### 3. 1D Haar family and evaluation matrix -/

section HaarFamily

/-- Regular domain `ℝ \ {a_j | b_j = 0}` for the 1D Haar family. -/
def haarDomain {N : ℕ} (a b : Fin N → ℝ) : Set ℝ := {x | ∀ j, b j = 0 → x ≠ a j}
theorem haarDomain_def {N : ℕ} (a b : Fin N → ℝ) :
    haarDomain a b = {x | ∀ j, b j = 0 → x ≠ a j} := rfl
@[simp, grind =] theorem mem_haarDomain_iff {N : ℕ} (a b : Fin N → ℝ) (x : ℝ) :
    x ∈ haarDomain a b ↔ ∀ j, b j = 0 → x ≠ a j := Iff.rfl
theorem pos_sq_add_sq_of_mem_haarDomain {N : ℕ} {a b : Fin N → ℝ} {x : ℝ}
    (hx : x ∈ haarDomain a b) (j : Fin N) : 0 < (x - a j) ^ 2 + (b j) ^ 2 := by
  by_cases hb : b j = 0
  · linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (hx j hb)), sq_nonneg (b j)]
  · linarith [sq_pos_of_ne_zero hb, sq_nonneg (x - a j)]
/-- First Haar basis function `((x - a) ^ 2 + b ^ 2) ^ (-(p + 2) / 2)`. -/
def haarEvenBasis (p a b x : ℝ) : ℝ := ((x - a) ^ 2 + b ^ 2) ^ (-(p + 2) / 2)
theorem haarEvenBasis_def (p a b x : ℝ) :
    haarEvenBasis p a b x = ((x - a) ^ 2 + b ^ 2) ^ (-(p + 2) / 2) := rfl
/-- Second Haar basis function `(x - a) * ((x - a) ^ 2 + b ^ 2) ^ (-(p + 2) / 2)`. -/
def haarOddBasis (p a b x : ℝ) : ℝ := (x - a) * ((x - a) ^ 2 + b ^ 2) ^ (-(p + 2) / 2)
theorem haarOddBasis_def (p a b x : ℝ) :
    haarOddBasis p a b x = (x - a) * ((x - a) ^ 2 + b ^ 2) ^ (-(p + 2) / 2) := rfl
theorem haarOddBasis_eq_mul_haarEvenBasis (p a b x : ℝ) :
    haarOddBasis p a b x = (x - a) * haarEvenBasis p a b x := rfl
@[simp] theorem haarEvenBasis_neg_snd (p a b x : ℝ) :
    haarEvenBasis p a (-b) x = haarEvenBasis p a b x := by simp [haarEvenBasis_def]
@[simp] theorem haarOddBasis_neg_snd (p a b x : ℝ) :
    haarOddBasis p a (-b) x = haarOddBasis p a b x := by simp [haarOddBasis_def]

/-- `2N × 2N` evaluation matrix of the Haar family at `x : Fin (2 * N) → ℝ`. -/
def haarEvalMatrix {N : ℕ} (p : ℝ) (a b : Fin N → ℝ) (x : Fin (2 * N) → ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun r k ↦
    let j : Fin N := ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    if k.1 % 2 = 0 then haarEvenBasis p (a j) (b j) (x r)
    else haarOddBasis p (a j) (b j) (x r)
theorem haarEvalMatrix_def {N : ℕ} (p : ℝ) (a b : Fin N → ℝ) (x : Fin (2 * N) → ℝ) :
    haarEvalMatrix p a b x = Matrix.of fun r k ↦
      let j : Fin N := ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
      if k.1 % 2 = 0 then haarEvenBasis p (a j) (b j) (x r)
      else haarOddBasis p (a j) (b j) (x r) := rfl
@[simp] theorem haarEvalMatrix_apply_even {N : ℕ} (p : ℝ) (a b : Fin N → ℝ)
    (x : Fin (2 * N) → ℝ) (r : Fin (2 * N)) (j : Fin N) :
    haarEvalMatrix p a b x r ⟨2 * j.1, by omega⟩ = haarEvenBasis p (a j) (b j) (x r) := by
  simp [haarEvalMatrix_def, Nat.mul_mod_right]
@[simp] theorem haarEvalMatrix_apply_odd {N : ℕ} (p : ℝ) (a b : Fin N → ℝ)
    (x : Fin (2 * N) → ℝ) (r : Fin (2 * N)) (j : Fin N) :
    haarEvalMatrix p a b x r ⟨2 * j.1 + 1, by omega⟩ = haarOddBasis p (a j) (b j) (x r) := by
  simp [haarEvalMatrix_def, show (2 * j.1 + 1) / 2 = j.1 by omega,
    show (2 * j.1 + 1) % 2 = 1 by omega]

/-- Characterization of `q ∈ ker (haarEvalMatrix p a b x)ᵀ` in terms of paired column sums. -/
theorem haarEvalMatrix_transpose_mulVec_eq_zero_iff {N : ℕ} (p : ℝ) (a b : Fin N → ℝ)
    (x : Fin (2 * N) → ℝ) (q : Fin (2 * N) → ℝ) :
    (haarEvalMatrix p a b x)ᵀ *ᵥ q = 0 ↔
      ∀ j : Fin N,
        (∑ r : Fin (2 * N), q r * haarEvenBasis p (a j) (b j) (x r) = 0) ∧
        (∑ r : Fin (2 * N), q r * haarOddBasis p (a j) (b j) (x r) = 0) := by
  constructor
  · intro hq j
    have he := congrFun hq ⟨2 * j.1, by omega⟩; have ho := congrFun hq ⟨2 * j.1 + 1, by omega⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      haarEvalMatrix_apply_even, haarEvalMatrix_apply_odd] at he ho
    exact ⟨by simpa [mul_comm] using he, by simpa [mul_comm] using ho⟩
  · intro hq; ext k; let j : Fin N := ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    rcases Nat.mod_two_eq_zero_or_one k.1 with hk | hk
    · rw [show k = ⟨2 * j.1, by omega⟩ from Fin.ext (by simp [j]; omega)]
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using (hq j).1
    · rw [show k = ⟨2 * j.1 + 1, by omega⟩ from Fin.ext (by simp [j]; omega)]
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using (hq j).2

end HaarFamily

/-! ### 4. Planar collinear potential, domain connectivity, analyticity, PDE, and saddles -/

section CollinearPotential

/-- Regular planar domain `ℝ² \ {(x r, 0)}` for collinear point charges. -/
def collinearDomain {m : ℕ} (x : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∀ r, z ≠ pt2 (x r) 0}
theorem collinearDomain_def {m : ℕ} (x : Fin m → ℝ) :
    collinearDomain x = {z | ∀ r, z ≠ pt2 (x r) 0} := rfl
@[simp, grind =] theorem mem_collinearDomain_iff {m : ℕ} (x : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : z ∈ collinearDomain x ↔ ∀ r, z ≠ pt2 (x r) 0 := Iff.rfl
theorem collinearDomain_eq_pointChargeDomain {m : ℕ} (x : Fin m → ℝ) :
    collinearDomain x = pointChargeDomain (fun r ↦ pt2 (x r) 0) := rfl
/-- `collinearDomain x` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_collinearDomain {m : ℕ} (x : Fin m → ℝ) : IsOpen (collinearDomain x) :=
  isOpen_pointChargeDomain (fun r ↦ pt2 (x r) 0)
/-- `collinearDomain x` is path-connected in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPathConnected_collinearDomain {m : ℕ} (x : Fin m → ℝ) :
    IsPathConnected (collinearDomain x) := by
  have hcompl : collinearDomain x = (Set.range fun r : Fin m ↦ pt2 (x r) 0)ᶜ := by
    ext z; simp [collinearDomain_def, eq_comm]
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  rw [hcompl]; exact (Set.toFinite _).countable.isPathConnected_compl_of_one_lt_rank hrank
/-- `collinearDomain x` is preconnected in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isPreconnected_collinearDomain {m : ℕ} (x : Fin m → ℝ) :
    IsPreconnected (collinearDomain x) :=
  (isPathConnected_collinearDomain x).isConnected.isPreconnected

theorem mem_collinearDomain_pt2_iff {m : ℕ} (x : Fin m → ℝ) (a b : ℝ) :
    pt2 a b ∈ collinearDomain x ↔ (b = 0 → ∀ r, a ≠ x r) := by
  simp only [mem_collinearDomain_iff, ne_eq, pt2_inj, not_and]
  exact ⟨fun h hb r ha ↦ h r ha hb, fun h r ha hb ↦ h hb r ha⟩
theorem pt2_neg_snd_mem_collinearDomain_iff {m : ℕ} (x : Fin m → ℝ) (a b : ℝ) :
    pt2 a (-b) ∈ collinearDomain x ↔ pt2 a b ∈ collinearDomain x := by simp

theorem forall_mem_haarDomain_iff_forall_pt2_mem_collinearDomain {N M : ℕ}
    (a b : Fin N → ℝ) (x : Fin M → ℝ) :
    (∀ r : Fin M, x r ∈ haarDomain a b) ↔ (∀ j : Fin N, pt2 (a j) (b j) ∈ collinearDomain x) := by
  simp only [mem_haarDomain_iff, mem_collinearDomain_pt2_iff]
  exact ⟨fun h j hb r ha ↦ (h r j hb) ha.symm, fun h r j hb hx ↦ (h j hb r) hx.symm⟩

/-- Auxiliary collinear planar potential `U(z) = ∑ r, q r * ‖z - pt2 (x r) 0‖ ^ (-p)`. -/
def collinearPotential {m : ℕ} (q x : Fin m → ℝ) (p : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ := ∑ r, q r * ‖z - pt2 (x r) 0‖ ^ (-p)
theorem collinearPotential_def {m : ℕ} (q x : Fin m → ℝ) (p : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    collinearPotential q x p z = ∑ r, q r * ‖z - pt2 (x r) 0‖ ^ (-p) := rfl
theorem collinearPotential_eq_pointChargePotential {m : ℕ} (q x : Fin m → ℝ) (p : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    collinearPotential q x p z = pointChargePotential (fun r ↦ pt2 (x r) 0) q p z := rfl

theorem collinearPotential_eq_sum_div {m : ℕ} (q x : Fin m → ℝ) (p : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x) :
    collinearPotential q x p z = ∑ r, q r / ‖z - pt2 (x r) 0‖ ^ p :=
  pointChargePotential_eq_sum_div (fun r ↦ pt2 (x r) 0) q p hz

theorem collinearPotential_pt2 {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) :
    collinearPotential q x p (pt2 a b) = ∑ r, q r * ((a - x r) ^ 2 + b ^ 2) ^ (-p / 2) := by
  rw [collinearPotential_def]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsq : ‖pt2 a b - pt2 (x r) 0‖ ^ 2 = (a - x r) ^ 2 + b ^ 2 := by
    rw [pt2_sub, sub_zero, norm_pt2_sq]
  rw [← hsq, sq_rpow_half (norm_nonneg _)]

theorem collinearPotential_even_snd {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) :
    collinearPotential q x p (pt2 a (-b)) = collinearPotential q x p (pt2 a b) := by
  simp [collinearPotential_pt2]

private lemma norm_sub_pt2_sq_eq (xr : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z - pt2 xr 0‖ ^ 2 = (z 0 - xr) ^ 2 + (z 1) ^ 2 := by
  conv_lhs => rw [← pt2_eta z, pt2_sub, sub_zero, norm_pt2_sq]

private lemma norm_sub_pt2_rpow_eq (xr s : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z - pt2 xr 0‖ ^ s = ((z 0 - xr) ^ 2 + (z 1) ^ 2) ^ (s / 2) := by
  rw [← norm_sub_pt2_sq_eq xr z, sq_rpow_half (norm_nonneg _)]

private lemma rpow_neg_add_two_div_two {u p : ℝ} (hu : 0 < u) :
    u ^ (-(p + 2) / 2) = u * u ^ (-(p + 4) / 2) := by
  conv_lhs => rw [show -(p + 2) / 2 = 1 + -(p + 4) / 2 by ring, Real.rpow_add hu, Real.rpow_one]

private lemma analyticAt_sq_add_sq (xr : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    AnalyticAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 - xr) ^ 2 + (w 1) ^ 2) z :=
  (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt z |>.sub
    analyticAt_const).pow 2).add
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).analyticAt z |>.pow 2)

private lemma analyticAt_norm_sub_pt2_rpow {xr s : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ≠ pt2 xr 0) :
    AnalyticAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((w 0 - xr) ^ 2 + (w 1) ^ 2) ^ s) z := by
  have hR_an := analyticAt_sq_add_sq xr z
  have hR_pos : 0 < (z 0 - xr) ^ 2 + (z 1) ^ 2 := by
    rw [← norm_sub_pt2_sq_eq]; exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) 2
  have hev : (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((w 0 - xr) ^ 2 + (w 1) ^ 2) ^ s) =ᶠ[𝓝 z]
      fun w ↦ Real.exp (Real.log ((w 0 - xr) ^ 2 + (w 1) ^ 2) * s) :=
    (hR_an.continuousAt.eventually (isOpen_Ioi.mem_nhds hR_pos)).mono fun _ hw ↦
      Real.rpow_def_of_pos hw s
  have hlog : AnalyticAt ℝ
      (Real.log ∘ fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 - xr) ^ 2 + (w 1) ^ 2) z :=
    AnalyticAt.comp (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 - xr) ^ 2 + (w 1) ^ 2)
      (analyticAt_log hR_pos) hR_an
  exact (hlog.mul (analyticAt_const (v := s))).rexp'.congr hev.symm

/-- `collinearPotential q x p` is real-analytic on `collinearDomain x`. -/
theorem analyticOnNhd_collinearPotential {m : ℕ} (q x : Fin m → ℝ) (p : ℝ) :
    AnalyticOnNhd ℝ (collinearPotential q x p) (collinearDomain x) := fun z hz ↦ by
  change AnalyticAt ℝ (fun w ↦ ∑ r : Fin m, q r * ‖w - pt2 (x r) 0‖ ^ (-p)) z
  exact Finset.analyticAt_fun_sum Finset.univ fun r _ ↦ by
    rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ q r * ‖w - pt2 (x r) 0‖ ^ (-p)) =
        fun w ↦ q r * ((w 0 - x r) ^ 2 + (w 1) ^ 2) ^ (-p / 2) from
      funext fun w ↦ by rw [norm_sub_pt2_rpow_eq]]
    exact analyticAt_const.mul (analyticAt_norm_sub_pt2_rpow (hz r))

/-- `collinearPotential q x p` is `C^n` on `collinearDomain x`. -/
theorem contDiffOn_collinearPotential {m : ℕ} (q x : Fin m → ℝ) (p : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (collinearPotential q x p) (collinearDomain x) :=
  (analyticOnNhd_collinearPotential q x p).contDiffOn_of_completeSpace

/-- `collinearPotential q x p` is `C^n` at every `z ∈ collinearDomain x`. -/
theorem contDiffAt_collinearPotential {m : ℕ} (q x : Fin m → ℝ) (p : ℝ) (n : WithTop ℕ∞)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x) :
    ContDiffAt ℝ n (collinearPotential q x p) z :=
  (analyticOnNhd_collinearPotential q x p z hz).contDiffAt

/-- Non-constancy of `collinearPotential` near any point of `collinearDomain x` when `m > 0`,
charge locations `x` are pairwise distinct, all charges `q r ≠ 0`, and `p > 0`. -/
theorem not_eventuallyEq_const_collinearPotential {m : ℕ} (hm : 0 < m)
    {q x : Fin m → ℝ} {p : ℝ} (hx : Pairwise fun r s ↦ x r ≠ x s)
    (hq : ∀ r, q r ≠ 0) (hp : 0 < p) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hz₀ : z₀ ∈ collinearDomain x) (c : ℝ) :
    ¬ (collinearPotential q x p =ᶠ[𝓝 z₀] fun _ ↦ c) := by
  intro hconst
  have heq_on :=
    (analyticOnNhd_collinearPotential q x p).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (isPreconnected_collinearDomain x) hz₀ hconst
  let r₀ : Fin m := ⟨0, hm⟩
  let M : ℝ := ∑ r ∈ Finset.univ.erase r₀, |q r| * ((x r₀ - x r) ^ 2) ^ (-p / 2)
  have hM : 0 ≤ M := Finset.sum_nonneg fun r _ ↦
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _)
  let B : ℝ := (|c| + M + 1) / |q r₀|
  let t : ℝ := (B + 1) ^ (-1 / p)
  have ht : 0 < t := Real.rpow_pos_of_pos (by
    have hB : 0 < B := div_pos (by linarith [abs_nonneg c, hM]) (abs_pos.mpr (hq r₀))
    linarith) _
  have hval := heq_on ((mem_collinearDomain_pt2_iff x (x r₀) t).mpr fun ht0 ↦ absurd ht0 ht.ne')
  let rest : ℝ := ∑ r ∈ Finset.univ.erase r₀, q r * ((x r₀ - x r) ^ 2 + t ^ 2) ^ (-p / 2)
  have hrest : |rest| ≤ M := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun r hr ↦ by
      have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr (hx (Finset.mem_erase.mp hr).1.symm))
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hpos (by linarith [sq_nonneg t]) (by linarith)) (abs_nonneg _))
  have hmain : collinearPotential q x p (pt2 (x r₀) t) = q r₀ * t ^ (-p) + rest := by
    rw [collinearPotential_pt2, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
    congr 1; simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [sq_rpow_half ht.le]
  have htp : t ^ (-p) = B + 1 := by
    have hB : 0 < B := div_pos (by linarith [abs_nonneg c, hM]) (abs_pos.mpr (hq r₀))
    rw [← Real.rpow_mul (by linarith), show (-1 / p) * (-p) = 1 by field_simp [hp.ne'],
      Real.rpow_one]
  have hbig : |c| + M < |q r₀ * t ^ (-p)| := by
    have hB : 0 < B := div_pos (by linarith [abs_nonneg c, hM]) (abs_pos.mpr (hq r₀))
    rw [abs_mul, htp, abs_of_pos (by linarith : 0 < B + 1)]
    have hmul : |q r₀| * (B + 1) = |c| + M + 1 + |q r₀| := by
      simp only [B]; field_simp [(abs_pos.mpr (hq r₀)).ne']
    linarith [abs_pos.mpr (hq r₀)]
  have hsmall : |q r₀ * t ^ (-p)| ≤ |c| + M := by
    rw [show q r₀ * t ^ (-p) = c - rest by linarith [hmain, hval]]
    calc |c - rest| ≤ |c| + |rest| := abs_sub c rest
      _ ≤ |c| + M := by gcongr
  linarith

/-! #### First and second partial derivatives, Weinstein PDE, and on-axis relation -/

/-- First partial derivative `∂_a U(a, b)` of `collinearPotential q x p`. -/
def collinearPartialA {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) : ℝ :=
  p * ∑ r, q r * (x r - a) * ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 2) / 2)
/-- First partial derivative `∂_b U(a, b)` of `collinearPotential q x p`. -/
def collinearPartialB {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) : ℝ :=
  -p * b * ∑ r, q r * ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 2) / 2)
theorem collinearPartialA_def {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) :
    collinearPartialA q x p a b =
      p * ∑ r, q r * (x r - a) * ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 2) / 2) := rfl
theorem collinearPartialB_def {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) :
    collinearPartialB q x p a b =
      -p * b * ∑ r, q r * ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 2) / 2) := rfl
@[simp] theorem collinearPartialB_zero {m : ℕ} (q x : Fin m → ℝ) (p a : ℝ) :
    collinearPartialB q x p a 0 = 0 := by simp [collinearPartialB_def]
@[simp] theorem collinearPartialA_neg_snd {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) :
    collinearPartialA q x p a (-b) = collinearPartialA q x p a b := by simp [collinearPartialA_def]
@[simp] theorem collinearPartialB_neg_snd {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) :
    collinearPartialB q x p a (-b) = -collinearPartialB q x p a b := by
  simp [collinearPartialB_def]

/-- Second partial derivative `∂_a^2 U(a, b)` of `collinearPotential q x p`. -/
def collinearPartialAA {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) : ℝ :=
  p * ∑ r, q r * ((p + 1) * (a - x r) ^ 2 - b ^ 2) * ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 4) / 2)
/-- Mixed second partial derivative `∂_a ∂_b U(a, b)` of `collinearPotential q x p`. -/
def collinearPartialAB {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) : ℝ :=
  p * (p + 2) * b * ∑ r, q r * (a - x r) * ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 4) / 2)
/-- Second partial derivative `∂_b^2 U(a, b)` of `collinearPotential q x p`. -/
def collinearPartialBB {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) : ℝ :=
  p * ∑ r, q r * ((p + 1) * b ^ 2 - (a - x r) ^ 2) * ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 4) / 2)
theorem collinearPartialAA_def {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) :
    collinearPartialAA q x p a b = p * ∑ r, q r * ((p + 1) * (a - x r) ^ 2 - b ^ 2) *
      ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 4) / 2) := rfl
theorem collinearPartialAB_def {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) :
    collinearPartialAB q x p a b =
      p * (p + 2) * b * ∑ r, q r * (a - x r) * ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 4) / 2) := rfl
theorem collinearPartialBB_def {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ) :
    collinearPartialBB q x p a b = p * ∑ r, q r * ((p + 1) * b ^ 2 - (a - x r) ^ 2) *
      ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 4) / 2) := rfl
@[simp] theorem collinearPartialAB_zero {m : ℕ} (q x : Fin m → ℝ) (p a : ℝ) :
    collinearPartialAB q x p a 0 = 0 := by simp [collinearPartialAB_def]

theorem collinearPartialAA_zero {m : ℕ} (q x : Fin m → ℝ) (p a : ℝ)
    (hz : pt2 a 0 ∈ collinearDomain x) :
    collinearPartialAA q x p a 0 =
      p * (p + 1) * ∑ r, q r * ((a - x r) ^ 2) ^ (-(p + 2) / 2) := by
  have ha : ∀ r, a ≠ x r := (mem_collinearDomain_pt2_iff x a 0).mp hz rfl
  rw [collinearPartialAA_def]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [rpow_neg_add_two_div_two (sq_pos_of_ne_zero (sub_ne_zero.mpr (ha r)))]; ring

theorem collinearPartialBB_zero {m : ℕ} (q x : Fin m → ℝ) (p a : ℝ)
    (hz : pt2 a 0 ∈ collinearDomain x) :
    collinearPartialBB q x p a 0 = -p * ∑ r, q r * ((a - x r) ^ 2) ^ (-(p + 2) / 2) := by
  have ha : ∀ r, a ≠ x r := (mem_collinearDomain_pt2_iff x a 0).mp hz rfl
  rw [collinearPartialBB_def]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, zero_sub, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [rpow_neg_add_two_div_two (sq_pos_of_ne_zero (sub_ne_zero.mpr (ha r)))]; ring

private lemma hasFDerivAt_sq_add_sq_rpow {xr s : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ≠ pt2 xr 0) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ((w 0 - xr) ^ 2 + (w 1) ^ 2) ^ s)
      ((2 * s * (z 0 - xr) * ((z 0 - xr) ^ 2 + (z 1) ^ 2) ^ (s - 1)) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (2 * s * (z 1) * ((z 0 - xr) ^ 2 + (z 1) ^ 2) ^ (s - 1)) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hpos : 0 < (z 0 - xr) ^ 2 + (z 1) ^ 2 := by
    rw [← norm_sub_pt2_sq_eq]; exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) 2
  have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0 - xr) ^ 2)
      ((2 * (z 0 - xr)) • p0) z := by
    simpa [p0, pow_one, mul_comm, smul_smul] using ((p0.hasFDerivAt (x := z)).sub_const xr).pow 2
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1) ^ 2) ((2 * z 1) • p1) z := by
    simpa [p1, pow_one, mul_comm, smul_smul] using (p1.hasFDerivAt (x := z)).pow 2
  refine ((Real.hasDerivAt_rpow_const (p := s) (Or.inl hpos.ne')).comp_hasFDerivAt z
    (h0.add h1)).congr_fderiv ?_
  ext v; simp only [smul_apply, add_apply, smul_eq_mul, p0, p1]; ring

/-- Explicit Fréchet derivative of `collinearPotential q x p` on `collinearDomain x`. -/
theorem hasFDerivAt_collinearPotential {m : ℕ} (q x : Fin m → ℝ) (p : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x) :
    HasFDerivAt (collinearPotential q x p)
      (collinearPartialA q x p (z 0) (z 1) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        collinearPartialB q x p (z 0) (z 1) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  rw [show collinearPotential q x p =
      fun w ↦ ∑ r : Fin m, q r * ((w 0 - x r) ^ 2 + (w 1) ^ 2) ^ (-p / 2) from
    funext fun w ↦ Finset.sum_congr rfl fun r _ ↦ by rw [norm_sub_pt2_rpow_eq]]
  have hterm : ∀ r : Fin m,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
          q r * ((w 0 - x r) ^ 2 + (w 1) ^ 2) ^ (-p / 2))
        ((p * q r * (x r - z 0) * ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) • p0 +
          (-p * z 1 * q r * ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) • p1) z := fun r ↦ by
    refine ((hasFDerivAt_sq_add_sq_rpow (hz r)).const_mul (q r)).congr_fderiv ?_
    ext v; simp only [smul_apply, add_apply, smul_eq_mul, p0, p1]
    rw [show -p / 2 - 1 = -(p + 2) / 2 by ring]; ring
  refine (HasFDerivAt.fun_sum fun r _ ↦ hterm r).congr_fderiv ?_
  ext v; simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, collinearPartialA_def,
    collinearPartialB_def, p0, p1]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Formula for `fderiv ℝ (collinearPotential q x p) z v` on `collinearDomain x`. -/
theorem fderiv_collinearPotential_apply {m : ℕ} (q x : Fin m → ℝ) (p : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (collinearPotential q x p) z v =
      collinearPartialA q x p (z 0) (z 1) * v 0 + collinearPartialB q x p (z 0) (z 1) * v 1 := by
  rw [(hasFDerivAt_collinearPotential q x p hz).fderiv]; simp

/-- Partial `a`-derivative of `a ↦ collinearPotential q x p (pt2 a b)`. -/
theorem hasDerivAt_collinearPotential_fst {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ)
    (hz : pt2 a b ∈ collinearDomain x) :
    HasDerivAt (fun t ↦ collinearPotential q x p (pt2 t b)) (collinearPartialA q x p a b) a := by
  have hpt : HasDerivAt (fun t ↦ pt2 t b) (pt2 1 0) a := by
    rw [show (fun t : ℝ ↦ pt2 t b) = fun t ↦ t • pt2 1 0 + pt2 0 b by ext t i; fin_cases i <;> simp]
    simpa using ((hasDerivAt_id a).smul_const (pt2 1 0)).add_const (pt2 0 b)
  refine ((hasFDerivAt_collinearPotential q x p hz).comp_hasDerivAt a hpt).congr_deriv ?_; simp

/-- Partial `b`-derivative of `b ↦ collinearPotential q x p (pt2 a b)`. -/
theorem hasDerivAt_collinearPotential_snd {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ)
    (hz : pt2 a b ∈ collinearDomain x) :
    HasDerivAt (fun t ↦ collinearPotential q x p (pt2 a t)) (collinearPartialB q x p a b) b := by
  have hpt : HasDerivAt (fun t ↦ pt2 a t) (pt2 0 1) b := by
    rw [show (fun t : ℝ ↦ pt2 a t) = fun t ↦ t • pt2 0 1 + pt2 a 0 by ext t i; fin_cases i <;> simp]
    simpa using ((hasDerivAt_id b).smul_const (pt2 0 1)).add_const (pt2 a 0)
  refine ((hasFDerivAt_collinearPotential q x p hz).comp_hasDerivAt b hpt).congr_deriv ?_; simp

/-- Critical-point characterization for `collinearPotential q x p` on `collinearDomain x`. -/
theorem fderiv_collinearPotential_eq_zero_iff {m : ℕ} (q x : Fin m → ℝ) (p : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x) :
    fderiv ℝ (collinearPotential q x p) z = 0 ↔
      collinearPartialA q x p (z 0) (z 1) = 0 ∧ collinearPartialB q x p (z 0) (z 1) = 0 := by
  constructor
  · intro h0
    have h0' := fderiv_collinearPotential_apply q x p hz (pt2 1 0)
    have h1' := fderiv_collinearPotential_apply q x p hz (pt2 0 1)
    rw [h0, zero_apply, pt2_zero, pt2_one, mul_one, mul_zero, add_zero] at h0'
    rw [h0, zero_apply, pt2_zero, pt2_one, mul_zero, zero_add, mul_one] at h1'
    exact ⟨h0'.symm, h1'.symm⟩
  · rintro ⟨ha, hb⟩; ext v; rw [fderiv_collinearPotential_apply q x p hz v, ha, hb]; simp

theorem fderiv_collinearPotential_pt2_neg_snd_eq_zero_iff {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ)
    (hz : pt2 a b ∈ collinearDomain x) :
    fderiv ℝ (collinearPotential q x p) (pt2 a (-b)) = 0 ↔
      fderiv ℝ (collinearPotential q x p) (pt2 a b) = 0 := by
  rw [fderiv_collinearPotential_eq_zero_iff q x p
      ((pt2_neg_snd_mem_collinearDomain_iff x a b).mpr hz),
    fderiv_collinearPotential_eq_zero_iff q x p hz]; simp

/-- Explicit Fréchet derivative of `fderiv ℝ (collinearPotential q x p)` on `collinearDomain x`. -/
theorem hasFDerivAt_fderiv_collinearPotential {m : ℕ} (q x : Fin m → ℝ) (p : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x) :
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    HasFDerivAt (fderiv ℝ (collinearPotential q x p))
      (((collinearPartialAA q x p (z 0) (z 1) • p0 +
            collinearPartialAB q x p (z 0) (z 1) • p1).smulRight p0) +
        ((collinearPartialAB q x p (z 0) (z 1) • p0 +
            collinearPartialBB q x p (z 0) (z 1) • p1).smulRight p1)) z := by
  intro p0 p1
  have hpos_r : ∀ r : Fin m, 0 < (z 0 - x r) ^ 2 + (z 1) ^ 2 := fun r ↦ by
    rw [← norm_sub_pt2_sq_eq]; exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz r))) 2
  have hA : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ collinearPartialA q x p (w 0) (w 1))
      (collinearPartialAA q x p (z 0) (z 1) • p0 +
        collinearPartialAB q x p (z 0) (z 1) • p1) z := by
    have hterm : ∀ r : Fin m, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
        q r * (x r - w 0) * ((w 0 - x r) ^ 2 + (w 1) ^ 2) ^ (-(p + 2) / 2))
        ((q r * ((p + 1) * (z 0 - x r) ^ 2 - (z 1) ^ 2) *
            ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 4) / 2)) • p0 +
          ((p + 2) * z 1 * q r * (z 0 - x r) *
            ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 4) / 2)) • p1) z := fun r ↦ by
      have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ q r * (x r - w 0))
          ((-q r) • p0) z := by
        simpa [p0] using ((hasFDerivAt_const (x r) z).sub p0.hasFDerivAt).const_mul (q r)
      refine (hlin.mul (hasFDerivAt_sq_add_sq_rpow (s := -(p + 2) / 2) (hz r))).congr_fderiv ?_
      ext v; simp only [add_apply, smul_apply, smul_eq_mul, p0, p1]
      rw [show -(p + 2) / 2 - 1 = -(p + 4) / 2 by ring, rpow_neg_add_two_div_two (hpos_r r)]; ring
    refine ((HasFDerivAt.fun_sum fun r _ ↦ hterm r).const_mul p).congr_fderiv ?_
    ext v; simp only [collinearPartialAA_def, collinearPartialAB_def, smul_apply, sum_apply,
      add_apply, smul_eq_mul, p0, p1]
    rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hB : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ collinearPartialB q x p (w 0) (w 1))
      (collinearPartialAB q x p (z 0) (z 1) • p0 +
        collinearPartialBB q x p (z 0) (z 1) • p1) z := by
    have hsum_fd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦
          ∑ r : Fin m, q r * ((w 0 - x r) ^ 2 + (w 1) ^ 2) ^ (-(p + 2) / 2))
        (∑ r : Fin m, ((-(p + 2) * q r * (z 0 - x r) *
              ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 4) / 2)) • p0 +
            (-(p + 2) * z 1 * q r *
              ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 4) / 2)) • p1)) z :=
      HasFDerivAt.fun_sum fun r _ ↦ by
        refine ((hasFDerivAt_sq_add_sq_rpow (s := -(p + 2) / 2) (hz r)).const_mul
          (q r)).congr_fderiv ?_
        ext v; simp only [smul_apply, add_apply, smul_eq_mul, p0, p1]
        rw [show -(p + 2) / 2 - 1 = -(p + 4) / 2 by ring]; ring
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ -p * w 1) ((-p) • p1) z :=
      (p1.hasFDerivAt (x := z)).const_mul (-p)
    refine (hlin.mul hsum_fd).congr_fderiv ?_
    ext v
    have hsplit : ∑ r : Fin m, q r * ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2) =
        ∑ r : Fin m, q r * ((z 0 - x r) ^ 2 + (z 1) ^ 2) *
          ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 4) / 2) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [rpow_neg_add_two_div_two (hpos_r r)]; ring
    simp only [collinearPartialAB_def, collinearPartialBB_def, add_apply, smul_apply, sum_apply,
      smul_eq_mul, p0, p1]
    rw [hsplit, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, add_assoc,
      ← Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ by ring
  exact ((hA.smul_const p0).add (hB.smul_const p1)).congr_of_eventuallyEq
    (Filter.eventually_of_mem ((isOpen_collinearDomain x).mem_nhds hz) fun w hw ↦
      (hasFDerivAt_collinearPotential q x p hw).fderiv)

/-- `(0, 0)` Hessian entry `∂_a^2 U(a, b)` of `collinearPotential q x p`. -/
theorem hessianMatrix_collinearPotential_00 {m : ℕ} (q x : Fin m → ℝ) (p : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x) :
    Matrix.hessianMatrix (collinearPotential q x p) z 0 0 =
      collinearPartialAA q x p (z 0) (z 1) := by
  rw [Matrix.hessianMatrix_apply, (hasFDerivAt_fderiv_collinearPotential q x p hz).fderiv]; simp

/-- `(0, 1)` Hessian entry `∂_a ∂_b U(a, b)` of `collinearPotential q x p`. -/
theorem hessianMatrix_collinearPotential_01 {m : ℕ} (q x : Fin m → ℝ) (p : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x) :
    Matrix.hessianMatrix (collinearPotential q x p) z 0 1 =
      collinearPartialAB q x p (z 0) (z 1) := by
  rw [Matrix.hessianMatrix_apply, (hasFDerivAt_fderiv_collinearPotential q x p hz).fderiv]; simp

/-- `(1, 0)` Hessian entry `∂_b ∂_a U(a, b)` of `collinearPotential q x p`. -/
theorem hessianMatrix_collinearPotential_10 {m : ℕ} (q x : Fin m → ℝ) (p : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x) :
    Matrix.hessianMatrix (collinearPotential q x p) z 1 0 =
      collinearPartialAB q x p (z 0) (z 1) := by
  rw [Matrix.hessianMatrix_apply, (hasFDerivAt_fderiv_collinearPotential q x p hz).fderiv]; simp

/-- `(1, 1)` Hessian entry `∂_b^2 U(a, b)` of `collinearPotential q x p`. -/
theorem hessianMatrix_collinearPotential_11 {m : ℕ} (q x : Fin m → ℝ) (p : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x) :
    Matrix.hessianMatrix (collinearPotential q x p) z 1 1 =
      collinearPartialBB q x p (z 0) (z 1) := by
  rw [Matrix.hessianMatrix_apply, (hasFDerivAt_fderiv_collinearPotential q x p hz).fderiv]; simp

/-- **Weinstein PDE** off-axis: `U_{aa} + U_{bb} + (p / b) U_b = 0`. -/
theorem weinsteinPDE_collinearPotential {m : ℕ} (q x : Fin m → ℝ) (p a b : ℝ)
    (hb : b ≠ 0) (hz : pt2 a b ∈ collinearDomain x) :
    Matrix.hessianMatrix (collinearPotential q x p) (pt2 a b) 0 0 +
      Matrix.hessianMatrix (collinearPotential q x p) (pt2 a b) 1 1 +
      (p / b) * fderiv ℝ (collinearPotential q x p) (pt2 a b) (pt2 0 1) = 0 := by
  rw [hessianMatrix_collinearPotential_00 q x p hz, hessianMatrix_collinearPotential_11 q x p hz,
    fderiv_collinearPotential_apply q x p hz (pt2 0 1)]
  simp only [pt2_zero, pt2_one, mul_zero, zero_add, mul_one,
    collinearPartialAA_def, collinearPartialBB_def, collinearPartialB_def]
  have hsplit : ∀ r : Fin m, q r * ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 2) / 2) =
      q r * ((a - x r) ^ 2 + b ^ 2) * ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 4) / 2) := fun r ↦ by
    rw [rpow_neg_add_two_div_two (by positivity)]; ring
  rw [show (p / b) * (-p * b * ∑ r, q r * ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 2) / 2)) =
      -(p ^ 2) * ∑ r, q r * ((a - x r) ^ 2 + b ^ 2) ^ (-(p + 2) / 2) by field_simp [hb]]
  simp_rw [hsplit, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun r _ ↦ by ring

/-- **On-axis Hessian relation**: `U_{aa}(a, 0) + (p + 1) * U_{bb}(a, 0) = 0`. -/
theorem axis_hessian_relation_collinearPotential {m : ℕ} (q x : Fin m → ℝ) (p a : ℝ)
    (hz : pt2 a 0 ∈ collinearDomain x) :
    Matrix.hessianMatrix (collinearPotential q x p) (pt2 a 0) 0 0 +
      (p + 1) * Matrix.hessianMatrix (collinearPotential q x p) (pt2 a 0) 1 1 = 0 := by
  rw [hessianMatrix_collinearPotential_00 q x p hz, hessianMatrix_collinearPotential_11 q x p hz]
  simp only [pt2_zero, pt2_one]
  rw [collinearPartialAA_zero q x p a hz, collinearPartialBB_zero q x p a hz]; ring

/-- Linear map `q ↦ fderiv ℝ (collinearPotential q x p) z` on `collinearDomain x`. -/
def collinearPotentialFDerivLM {m : ℕ} (x : Fin m → ℝ) (p : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : (Fin m → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun q := collinearPartialA q x p (z 0) (z 1) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        collinearPartialB q x p (z 0) (z 1) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      map_add' q₁ q₂ := by
        ext v; simp only [collinearPartialA_def, collinearPartialB_def, Pi.add_apply, add_mul,
          Finset.sum_add_distrib, add_apply, smul_apply, smul_eq_mul]; ring
      map_smul' c q := by
        ext v; simp only [collinearPartialA_def, collinearPartialB_def, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, smul_apply, add_apply]; simp_rw [mul_assoc, ← Finset.mul_sum]; ring }
theorem collinearPotentialFDerivLM_apply {m : ℕ} (x : Fin m → ℝ) (p : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (q : Fin m → ℝ) :
    collinearPotentialFDerivLM x p z q =
      collinearPartialA q x p (z 0) (z 1) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        collinearPartialB q x p (z 0) (z 1) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := rfl

/-- Evaluation of `collinearPotentialFDerivLM` on the `r`-th unit charge vector `Pi.single r 1`. -/
theorem collinearPotentialFDerivLM_single {m : ℕ} (x : Fin m → ℝ) (p : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (r : Fin m) :
    collinearPotentialFDerivLM x p z (Pi.single r 1) =
      (p * (x r - z 0) * ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) •
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (-p * z 1 * ((z 0 - x r) ^ 2 + (z 1) ^ 2) ^ (-(p + 2) / 2)) •
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
  classical
  rw [collinearPotentialFDerivLM_apply, collinearPartialA_def, collinearPartialB_def]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, mul_assoc]

/-- Explicit derivative of `q ↦ fderiv ℝ (collinearPotential q x p) z` with respect to `q`. -/
theorem hasFDerivAt_fderiv_collinearPotential_charge {m : ℕ} (x : Fin m → ℝ) (p : ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x) (q : Fin m → ℝ) :
    HasFDerivAt (fun q' : Fin m → ℝ ↦ fderiv ℝ (collinearPotential q' x p) z)
      (collinearPotentialFDerivLM x p z) q := by
  have heq : (fun q' : Fin m → ℝ ↦ fderiv ℝ (collinearPotential q' x p) z) =
      collinearPotentialFDerivLM x p z := by
    ext q' v
    rw [(hasFDerivAt_collinearPotential q' x p hz).fderiv, collinearPotentialFDerivLM_apply]
  rw [heq]; exact (collinearPotentialFDerivLM x p z).hasFDerivAt

/-! #### Saddles in 2D and sign of the Hessian determinant -/

/-- A critical point `z` of `f : ℝ² → ℝ` is a **saddle point** when it is nondegenerate of Morse
index `1`. -/
def IsSaddlePoint (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  TauCeti.IsNondegenerateCriticalPoint f z ∧ TauCeti.morseIndex f z = 1

theorem isSaddlePoint_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    IsSaddlePoint f z ↔
      TauCeti.IsNondegenerateCriticalPoint f z ∧ TauCeti.morseIndex f z = 1 := Iff.rfl

private lemma sndFDeriv_apply_pt2 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f z) (w v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ f) z w v =
      v 0 * (Matrix.hessianMatrix f z 0 0 * w 0 + Matrix.hessianMatrix f z 0 1 * w 1) +
        v 1 * (Matrix.hessianMatrix f z 0 1 * w 0 + Matrix.hessianMatrix f z 1 1 * w 1) := by
  have hsym : Matrix.hessianMatrix f z 1 0 = Matrix.hessianMatrix f z 0 1 := by
    rw [Matrix.hessianMatrix_apply, Matrix.hessianMatrix_apply]
    exact hf.isSymmSndFDerivAt (by simp) _ _
  have hw : w = w 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      w 1 • EuclideanSpace.single (1 : Fin 2) 1 := by ext i; fin_cases i <;> simp
  have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      v 1 • EuclideanSpace.single (1 : Fin 2) 1 := by ext i; fin_cases i <;> simp
  conv_lhs => rw [hw, hv]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← Matrix.hessianMatrix_apply]
  rw [hsym]; ring

private lemma hessianQuadraticForm_pt2_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f z) (u v : ℝ) :
    TauCeti.hessianQuadraticForm f z (pt2 u v) =
      Matrix.hessianMatrix f z 0 0 * u ^ 2 + 2 * Matrix.hessianMatrix f z 0 1 * u * v +
        Matrix.hessianMatrix f z 1 1 * v ^ 2 := by
  rw [TauCeti.hessianQuadraticForm_apply, sndFDeriv_apply_pt2 hf]
  simp only [pt2_zero, pt2_one]; ring

private lemma det_hessianMatrix_fin2_symm {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f z) :
    (Matrix.hessianMatrix f z).det =
      Matrix.hessianMatrix f z 0 0 * Matrix.hessianMatrix f z 1 1 -
        (Matrix.hessianMatrix f z 0 1) ^ 2 := by
  have hsym : Matrix.hessianMatrix f z 1 0 = Matrix.hessianMatrix f z 0 1 := by
    rw [Matrix.hessianMatrix_apply, Matrix.hessianMatrix_apply]
    exact hf.isSymmSndFDerivAt (by simp) _ _
  rw [Matrix.det_fin_two, hsym, sq]

private lemma det_hessianMatrix_ne_zero_of_isNondegenerate {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hnd : TauCeti.IsNondegenerateCriticalPoint f z) :
    (Matrix.hessianMatrix f z).det ≠ 0 := by
  intro hdet; rw [det_hessianMatrix_fin2_symm hnd.contDiffAt] at hdet
  have hsep : ∀ w : EuclideanSpace ℝ (Fin 2),
      (Matrix.hessianMatrix f z 0 0 * w 0 + Matrix.hessianMatrix f z 0 1 * w 1 = 0 ∧
        Matrix.hessianMatrix f z 0 1 * w 0 + Matrix.hessianMatrix f z 1 1 * w 1 = 0) → w = 0 := by
    intro w ⟨hw0, hw1⟩
    have hrad : w ∈ (fderiv ℝ (fderiv ℝ f) z).toBilinForm.ker := by
      rw [LinearMap.mem_ker]; ext v; change fderiv ℝ (fderiv ℝ f) z w v = 0
      rw [sndFDeriv_apply_pt2 hnd.contDiffAt, hw0, hw1, mul_zero, mul_zero, add_zero]
    rwa [LinearMap.separatingLeft_iff_ker_eq_bot.mp hnd.separatingLeft, Submodule.mem_bot] at hrad
  by_cases h00 : Matrix.hessianMatrix f z 0 0 = 0
  · rw [h00, zero_mul, zero_sub, neg_eq_zero, sq_eq_zero_iff] at hdet
    have hw := hsep (pt2 1 0) ⟨by simp only [pt2_zero, pt2_one, h00, hdet, zero_mul, mul_zero,
      add_zero], by simp only [pt2_zero, pt2_one, hdet, mul_one, mul_zero, zero_add]⟩
    simpa using congrArg (· 0) hw
  · have hw := hsep (pt2 (-Matrix.hessianMatrix f z 0 1) (Matrix.hessianMatrix f z 0 0))
      ⟨by simp only [pt2_zero, pt2_one]; ring, by simp only [pt2_zero, pt2_one]; linarith [hdet]⟩
    exact h00 (by simpa using congrArg (· 1) hw)

private lemma exists_pos_neg_hessian_of_det_neg {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f z)
    (hdet : (Matrix.hessianMatrix f z).det < 0) :
    (∃ u, 0 < TauCeti.hessianQuadraticForm f z u) ∧
      (∃ u, TauCeti.hessianQuadraticForm f z u < 0) := by
  rw [det_hessianMatrix_fin2_symm hf] at hdet
  set a := Matrix.hessianMatrix f z 0 0
  set c := Matrix.hessianMatrix f z 0 1
  set d := Matrix.hessianMatrix f z 1 1
  have hq : TauCeti.hessianQuadraticForm f z (pt2 (-c) a) = a * (a * d - c ^ 2) := by
    rw [hessianQuadraticForm_pt2_eq hf]; ring
  rcases lt_trichotomy a 0 with ha | ha | ha
  · exact ⟨⟨pt2 (-c) a, hq ▸ mul_pos_of_neg_of_neg ha hdet⟩,
      ⟨pt2 1 0, by rw [hessianQuadraticForm_pt2_eq hf]; simpa [a] using ha⟩⟩
  · have hc : c ≠ 0 := fun hc0 ↦ by rw [ha, hc0] at hdet; norm_num at hdet
    refine ⟨⟨pt2 ((1 - d) / (2 * c)) 1, ?_⟩, ⟨pt2 ((-1 - d) / (2 * c)) 1, ?_⟩⟩
    · rw [hessianQuadraticForm_pt2_eq hf, show Matrix.hessianMatrix f z 0 0 = 0 from ha,
        show 0 * ((1 - d) / (2 * c)) ^ 2 + 2 * c * ((1 - d) / (2 * c)) * 1 + d * 1 ^ 2 = 1 by
          field_simp [hc]; ring]; exact zero_lt_one
    · rw [hessianQuadraticForm_pt2_eq hf, show Matrix.hessianMatrix f z 0 0 = 0 from ha,
        show 0 * ((-1 - d) / (2 * c)) ^ 2 + 2 * c * ((-1 - d) / (2 * c)) * 1 + d * 1 ^ 2 = -1 by
          field_simp [hc]; ring]; linarith
  · exact ⟨⟨pt2 1 0, by rw [hessianQuadraticForm_pt2_eq hf]; simpa [a] using ha⟩,
      ⟨pt2 (-c) a, hq ▸ mul_neg_of_pos_of_neg ha hdet⟩⟩

/-- Characterization of 2D saddle points: at a `C²` critical point, `IsSaddlePoint f z` holds if
and only if `det (Matrix.hessianMatrix f z) < 0`. -/
theorem isSaddlePoint_iff_det_hessian_neg {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f z) (hcrit : fderiv ℝ f z = 0) :
    IsSaddlePoint f z ↔ (Matrix.hessianMatrix f z).det < 0 := by
  let Q := TauCeti.hessianQuadraticForm f z
  constructor
  · rintro ⟨hnd, hidx⟩
    have hdet_ne := det_hessianMatrix_ne_zero_of_isNondegenerate hnd
    have hsum : sigPos Q + TauCeti.morseIndex f z = 2 := by
      simpa [Q, finrank_euclideanSpace_fin] using
        hnd.sigPos_hessianQuadraticForm_add_morseIndex_eq_finrank
    have hneg_exists : ∃ u, Q u < 0 := by
      by_contra h; push Not at h
      have h0 := (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q).mp h
      rw [← TauCeti.morseIndex_def] at h0; omega
    have hpos_exists : ∃ u, 0 < Q u := by
      by_contra h; push Not at h; have := (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero Q).mp h
      omega
    rw [det_hessianMatrix_fin2_symm hf]
    set a := Matrix.hessianMatrix f z 0 0
    set c := Matrix.hessianMatrix f z 0 1
    set d := Matrix.hessianMatrix f z 1 1
    have hdiag (u : EuclideanSpace ℝ (Fin 2)) :
        a * Q u = (a * u 0 + c * u 1) ^ 2 + (a * d - c ^ 2) * (u 1) ^ 2 := by
      have hQ := hessianQuadraticForm_pt2_eq hf (u 0) (u 1); rw [pt2_eta] at hQ; rw [hQ]; ring
    rcases lt_trichotomy a 0 with ha | ha | ha
    · by_contra hge; push Not at hge; obtain ⟨u, hu⟩ := hpos_exists
      have hle : (-a) * Q u ≤ 0 := by
        rw [neg_mul, hdiag u]; nlinarith [sq_nonneg (a * u 0 + c * u 1), sq_nonneg (u 1)]
      linarith [mul_pos (neg_pos.mpr ha) hu]
    · rw [ha, zero_mul, zero_sub]
      have hc : c ≠ 0 := fun hc0 ↦ by
        rw [det_hessianMatrix_fin2_symm hf, show Matrix.hessianMatrix f z 0 0 = 0 from ha,
          show Matrix.hessianMatrix f z 0 1 = 0 from hc0] at hdet_ne; simp at hdet_ne
      exact neg_lt_zero.mpr (sq_pos_of_ne_zero hc)
    · by_contra hge; push Not at hge; obtain ⟨u, hu⟩ := hneg_exists
      have hge' : 0 ≤ a * Q u := by
        rw [hdiag u]; nlinarith [sq_nonneg (a * u 0 + c * u 1), sq_nonneg (u 1)]
      linarith [mul_neg_of_pos_of_neg ha hu]
  · intro hdet
    have hdet' := hdet; rw [det_hessianMatrix_fin2_symm hf] at hdet'
    have hnd_Q : Q.Nondegenerate := by
      rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticMap.radical_eq_ker_associated,
        TauCeti.associated_hessianQuadraticForm hf, LinearMap.ker_eq_bot']
      intro w hw
      have h0 : Matrix.hessianMatrix f z 0 0 * w 0 + Matrix.hessianMatrix f z 0 1 * w 1 = 0 := by
        have h := LinearMap.congr_fun hw (EuclideanSpace.single (0 : Fin 2) 1)
        change fderiv ℝ (fderiv ℝ f) z w (EuclideanSpace.single 0 1) = 0 at h
        rw [sndFDeriv_apply_pt2 hf] at h; simpa using h
      have h1 : Matrix.hessianMatrix f z 0 1 * w 0 + Matrix.hessianMatrix f z 1 1 * w 1 = 0 := by
        have h := LinearMap.congr_fun hw (EuclideanSpace.single (1 : Fin 2) 1)
        change fderiv ℝ (fderiv ℝ f) z w (EuclideanSpace.single 1 1) = 0 at h
        rw [sndFDeriv_apply_pt2 hf] at h; simpa using h
      have hw0 : w 0 = 0 := (mul_eq_zero.mp (by
        linear_combination Matrix.hessianMatrix f z 1 1 * h0 -
          Matrix.hessianMatrix f z 0 1 * h1)).resolve_left hdet'.ne
      have hw1 : w 1 = 0 := (mul_eq_zero.mp (by
        linear_combination Matrix.hessianMatrix f z 0 0 * h1 -
          Matrix.hessianMatrix f z 0 1 * h0)).resolve_left hdet'.ne
      ext i; fin_cases i <;> simp [hw0, hw1]
    have hnd : TauCeti.IsNondegenerateCriticalPoint f z :=
      TauCeti.isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate.mpr
        ⟨hf, hcrit, hnd_Q⟩
    obtain ⟨⟨up, hup⟩, ⟨un, hun⟩⟩ := exists_pos_neg_hessian_of_det_neg hf hdet
    have hsigNeg_ne : sigNeg Q ≠ 0 := fun h0 ↦
      absurd ((QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero Q).mpr h0 un) (not_le.mpr hun)
    have hsigPos_ne : sigPos Q ≠ 0 := fun h0 ↦
      absurd ((QuadraticForm.forall_nonpos_iff_sigPos_eq_zero Q).mpr h0 up) (not_le.mpr hup)
    have hsum : sigPos Q + TauCeti.morseIndex f z = 2 := by
      simpa [Q, finrank_euclideanSpace_fin] using
        hnd.sigPos_hessianQuadraticForm_add_morseIndex_eq_finrank
    have hsig_eq : TauCeti.morseIndex f z = sigNeg Q := TauCeti.morseIndex_def
    refine ⟨hnd, ?_⟩; rw [hsig_eq] at hsum ⊢; omega

/-- At any nondegenerate critical point of `collinearPotential q x p` (`p > 0`) in
`collinearDomain x`, the Hessian determinant is strictly negative. -/
theorem det_hessianMatrix_collinearPotential_neg {m : ℕ} {q x : Fin m → ℝ} {p : ℝ}
    (hp : 0 < p) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x)
    (hnd : TauCeti.IsNondegenerateCriticalPoint (collinearPotential q x p) z) :
    (Matrix.hessianMatrix (collinearPotential q x p) z).det < 0 := by
  have hdet_ne := det_hessianMatrix_ne_zero_of_isNondegenerate hnd
  have hz_pt : pt2 (z 0) (z 1) ∈ collinearDomain x := by simpa using hz
  by_cases hb : z 1 = 0
  · have h01 : Matrix.hessianMatrix (collinearPotential q x p) z 0 1 = 0 := by
      rw [hessianMatrix_collinearPotential_01 q x p hz, hb, collinearPartialAB_zero]
    have h10 : Matrix.hessianMatrix (collinearPotential q x p) z 1 0 = 0 := by
      rw [hessianMatrix_collinearPotential_10 q x p hz, hb, collinearPartialAB_zero]
    have hrel := axis_hessian_relation_collinearPotential q x p (z 0) (hb ▸ hz_pt)
    rw [show pt2 (z 0) 0 = z by rw [← hb, pt2_eta]] at hrel
    have hdet_eq : (Matrix.hessianMatrix (collinearPotential q x p) z).det =
        -(p + 1) * (Matrix.hessianMatrix (collinearPotential q x p) z 1 1) ^ 2 := by
      rw [Matrix.det_fin_two, show Matrix.hessianMatrix (collinearPotential q x p) z 0 0 =
        -(p + 1) * Matrix.hessianMatrix (collinearPotential q x p) z 1 1 by linarith,
        h01, h10]; ring
    have h11_ne : Matrix.hessianMatrix (collinearPotential q x p) z 1 1 ≠ 0 := fun h11 ↦ by
      rw [hdet_eq, h11] at hdet_ne; simp at hdet_ne
    rw [hdet_eq]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by linarith)) (sq_pos_of_ne_zero h11_ne)
  · have hpde := weinsteinPDE_collinearPotential q x p (z 0) (z 1) hb hz_pt
    rw [pt2_eta, show fderiv ℝ (collinearPotential q x p) z (pt2 0 1) = 0 by
      rw [hnd.fderiv_eq_zero, zero_apply], mul_zero, add_zero] at hpde
    have hdet_le : (Matrix.hessianMatrix (collinearPotential q x p) z).det ≤ 0 := by
      rw [det_hessianMatrix_fin2_symm hnd.contDiffAt,
        show Matrix.hessianMatrix (collinearPotential q x p) z 1 1 =
          -Matrix.hessianMatrix (collinearPotential q x p) z 0 0 by linarith]
      nlinarith [sq_nonneg (Matrix.hessianMatrix (collinearPotential q x p) z 0 0),
        sq_nonneg (Matrix.hessianMatrix (collinearPotential q x p) z 0 1)]
    exact lt_of_le_of_ne hdet_le hdet_ne

/-- Every nondegenerate critical point of `collinearPotential q x p` (`p > 0`) in
`collinearDomain x` is a saddle point (Morse index `1`). -/
theorem collinearPotential_isSaddlePoint_of_isNondegenerateCriticalPoint {m : ℕ}
    {q x : Fin m → ℝ} {p : ℝ} (hp : 0 < p) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ collinearDomain x)
    (hnd : TauCeti.IsNondegenerateCriticalPoint (collinearPotential q x p) z) :
    IsSaddlePoint (collinearPotential q x p) z :=
  (isSaddlePoint_iff_det_hessian_neg hnd.contDiffAt hnd.fderiv_eq_zero).mpr
    (det_hessianMatrix_collinearPotential_neg hp hz hnd)

/-- For any `C²` function `f : EuclideanSpace ℝ (Fin 2) → ℝ` at `z`,
`(fderiv ℝ (gradient f) z).det = (Matrix.hessianMatrix f z).det`. -/
theorem det_fderiv_gradient_eq_det_hessianMatrix {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f z) :
    (fderiv ℝ (gradient f) z).det = (Matrix.hessianMatrix f z).det := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hgd := ((hf.gradient_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearEquiv.toContinuousLinearMap
  have hfd_eq : L.comp (fderiv ℝ (gradient f) z) = fderiv ℝ (fderiv ℝ f) z :=
    (by rw [← toDual_comp_gradient (𝕜 := ℝ) (F := EuclideanSpace ℝ (Fin 2)) (f := f)]
        exact L.hasFDerivAt.comp z hgd :
      HasFDerivAt (fderiv ℝ f) (L.comp (fderiv ℝ (gradient f) z)) z).fderiv.symm
  have hmat : LinearMap.toMatrix b b (fderiv ℝ (gradient f) z).toLinearMap =
      Matrix.hessianMatrix f z := by
    ext i j; rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_apply]
    change ⟪EuclideanSpace.single i (1 : ℝ),
        (fderiv ℝ (gradient f) z) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
      Matrix.hessianMatrix f z i j
    rw [show ⟪EuclideanSpace.single i (1 : ℝ),
        (fderiv ℝ (gradient f) z) (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
        L ((fderiv ℝ (gradient f) z) (EuclideanSpace.single j (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ)) by simp [L, toDual_apply_apply, real_inner_comm]]
    change (L.comp (fderiv ℝ (gradient f) z)) (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) = Matrix.hessianMatrix f z i j
    rw [hfd_eq, Matrix.hessianMatrix_apply]; exact hf.isSymmSndFDerivAt (by simp) _ _
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, hmat]

/-- At any nondegenerate critical point of `collinearPotential q x p` (`p > 0`) in
`collinearDomain x`, `(fderiv ℝ (gradient (collinearPotential q x p)) z).det < 0`. -/
theorem det_fderiv_gradient_collinearPotential_neg {m : ℕ} {q x : Fin m → ℝ} {p : ℝ}
    (hp : 0 < p) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x)
    (hnd : TauCeti.IsNondegenerateCriticalPoint (collinearPotential q x p) z) :
    (fderiv ℝ (gradient (collinearPotential q x p)) z).det < 0 := by
  rw [det_fderiv_gradient_eq_det_hessianMatrix hnd.contDiffAt]
  exact det_hessianMatrix_collinearPotential_neg hp hz hnd

/-- Sign of `(fderiv ℝ (gradient (collinearPotential q x p)) z).det` at any nondegenerate critical
point in `collinearDomain x`, for `PoincareHopf.vectorFieldIndex_model_of_hasFDerivAt`. -/
theorem sign_det_fderiv_gradient_collinearPotential {m : ℕ} {q x : Fin m → ℝ} {p : ℝ}
    (hp : 0 < p) {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ collinearDomain x)
    (hnd : TauCeti.IsNondegenerateCriticalPoint (collinearPotential q x p) z) :
    SignType.sign (fderiv ℝ (gradient (collinearPotential q x p)) z).det = -1 :=
  sign_neg (det_fderiv_gradient_collinearPotential_neg hp hz hnd)

end CollinearPotential
end Papers.arxiv_2609_00336
