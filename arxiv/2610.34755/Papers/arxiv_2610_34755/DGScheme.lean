module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, "A High-Order
   Geometric-Compatible DGSEM with Subcell Limiting for the GPR System", arXiv:2610.34755,
   https://arxiv.org/abs/2610.34755. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux
public import Papers.arxiv_2610_34755.FV

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# High-Order Nodal Geometric-Compatible DGSEM (`GC-DG`)

This module formalizes the high-order nodal geometric-compatible discontinuous Galerkin spectral
element method in Lean under standard Lean axioms:
* affine Cartesian elements `CartesianElement2D`, reference-to-physical and inverse affine mappings
  `physMap` and `invPhysMap`, geometric scaling factors `lambdaX`, `lambdaY`, `jac`, `faceJacX`,
  `faceJacY`, and Gauss–Lobatto–Legendre (LGL) subcell quadrature masses `subcellMass`;
* tensor-product polynomial space membership `InRefTensorPolySpace` and `InElementPolySpace`
  bridged to two-dimensional Lagrange nodal expansions on both the reference square and physical
  Cartesian elements (`inRefTensorPolySpace_iff_nodalExpansion2D`,
  `inElementPolySpace_iff_physNodalExpansion`);
* LGL diagonal-norm summation-by-parts (SBP) stiffness and skew-symmetric matrices `sbpStiffness`
  and `sbpSkew` with the algebraic SBP identities `sbp_identities_gll` and module-valued
  skew-symmetric double-sum cancellation `sum_sbpSkew_symm_eq_zero`;
* scalar SBP flux-differencing lift `scalarSBPLift` and its quadrature endpoint balance
  `scalarSBPLift_balance`;
* the two-dimensional strong-form `GC-DG` operator `gcdgSpatialOp` and semidiscrete right-hand side
  `gcdgRHS`, volume and face density contractions, density simultaneous approximation term
  `gcdgDensitySAT`, the nodal determinant companion law `thm_GC_DG_compatibility`, conservative
  `Y`-block DGSEM balance, constant-state preservation, and oriented element-face boundary mass
  fluxes (`RectFace2D`, `elementOutwardMassFlux`, `gcdg_sbp_mass_telescope`).

## Main declarations

* `Papers.arxiv_2610_34755.CartesianElement2D`, `Papers.arxiv_2610_34755.InRefTensorPolySpace`,
  `Papers.arxiv_2610_34755.InElementPolySpace`,
  `Papers.arxiv_2610_34755.inRefTensorPolySpace_iff_nodalExpansion2D`,
  `Papers.arxiv_2610_34755.inElementPolySpace_iff_physNodalExpansion`,
  `Papers.arxiv_2610_34755.sbpStiffness`, `Papers.arxiv_2610_34755.sbpSkew`,
  `Papers.arxiv_2610_34755.sbp_identities_gll`:
  affine Cartesian element geometry, reference and physical nodal polynomial spaces, and LGL SBP
  operators.
* `Papers.arxiv_2610_34755.scalarSBPLift`, `Papers.arxiv_2610_34755.scalarSBPLift_balance`,
  `Papers.arxiv_2610_34755.ElementFaceTraces`, `Papers.arxiv_2610_34755.gcdgSpatialOp`,
  `Papers.arxiv_2610_34755.gcdgRHS`, `Papers.arxiv_2610_34755.thm_GC_DG_compatibility`:
  strong-form 2D GC-DG scheme, determinant companion law, and free-stream preservation.
* `Papers.arxiv_2610_34755.RectFace2D`, `Papers.arxiv_2610_34755.elementOutwardMassFlux`,
  `Papers.arxiv_2610_34755.gcdg_sbp_mass_telescope`:
  oriented element-face traces, boundary mass flux, and 1D SBP volume-mass telescoping.

## Source correspondence

* Sections 4.1–4.2 of `arXiv:2610.34755` (`\label{sec:DG-SBP}`,
  `\eqref{eq:J-map}`, `\eqref{eq:J-DG-space}`, `\eqref{eq:J-nodal}`, `\eqref{eq:J-SBP}`,
  `\eqref{eq:SC-subcell-mass}`, `\eqref{eq:G-scalar-SBP-lift}`, `\eqref{eq:G-scalar-SBP-balance}`,
  `\eqref{eq:GC-DGSEM}`, `\eqref{eq:GC-DG-volume-density-contraction}`–`\eqref{eq:GC-DG-density}`,
  Theorem 4.1 `\label{thm:GC-DG-compatibility}`) and oriented face-trace infrastructure for Section
  4.5 (`\eqref{eq:global-DG-element-mass}`–`\eqref{eq:global-DG-SBP-telescope}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_34755

open Matrix NumericalAnalysis.DiscontinuousGalerkin NumericalAnalysis.SummationByParts
open scoped Polynomial

/-! ### 1. Affine Cartesian Elements, Nodal Polynomial Space, and LGL SBP Operators -/

section NodalSpaceAndSBP

/-- Affine two-dimensional Cartesian mesh element `K = [x_K - h_{K,x}/2, x_K + h_{K,x}/2] ×
[y_K - h_{K,y}/2, y_K + h_{K,y}/2]` centered at `(xK, yK)` with side lengths `(hx, hy)`. -/
@[ext]
structure CartesianElement2D where
  /-- Element center `x`-coordinate `x_K`. -/
  xK : ℝ
  /-- Element center `y`-coordinate `y_K`. -/
  yK : ℝ
  /-- Element width `h_{K,x}` in the `x`-direction. -/
  hx : ℝ
  /-- Element height `h_{K,y}` in the `y`-direction. -/
  hy : ℝ

namespace CartesianElement2D

/-- Reference-to-physical affine element mapping
`\Phi_K(\xi_1, \xi_2) = (x_K + \frac{h_{K,x}}{2}\xi_1, y_K + \frac{h_{K,y}}{2}\xi_2)`
from `[-1, 1]^2` to `K`. -/
noncomputable def physMap (K : CartesianElement2D) (ξ₁ ξ₂ : ℝ) : ℝ × ℝ :=
  (K.xK + K.hx / 2 * ξ₁, K.yK + K.hy / 2 * ξ₂)

/-- Definitional equation for `CartesianElement2D.physMap`. -/
theorem physMap_def (K : CartesianElement2D) (ξ₁ ξ₂ : ℝ) :
    K.physMap ξ₁ ξ₂ = (K.xK + K.hx / 2 * ξ₁, K.yK + K.hy / 2 * ξ₂) := rfl

@[simp] theorem physMap_fst (K : CartesianElement2D) (ξ₁ ξ₂ : ℝ) :
    (K.physMap ξ₁ ξ₂).1 = K.xK + K.hx / 2 * ξ₁ := rfl

@[simp] theorem physMap_snd (K : CartesianElement2D) (ξ₁ ξ₂ : ℝ) :
    (K.physMap ξ₁ ξ₂).2 = K.yK + K.hy / 2 * ξ₂ := rfl

/-- Physical-to-reference inverse affine element mapping
`\Phi_K^{-1}(x, y) = (2 (x - x_K) / h_{K,x}, 2 (y - y_K) / h_{K,y})` from `K` to `[-1, 1]^2`. -/
noncomputable def invPhysMap (K : CartesianElement2D) (x : ℝ × ℝ) : ℝ × ℝ :=
  (2 * (x.1 - K.xK) / K.hx, 2 * (x.2 - K.yK) / K.hy)

/-- Definitional equation for `CartesianElement2D.invPhysMap`. -/
theorem invPhysMap_def (K : CartesianElement2D) (x : ℝ × ℝ) :
    K.invPhysMap x = (2 * (x.1 - K.xK) / K.hx, 2 * (x.2 - K.yK) / K.hy) := rfl

/-- First coordinate of `CartesianElement2D.invPhysMap`. -/
theorem invPhysMap_fst (K : CartesianElement2D) (x : ℝ × ℝ) :
    (K.invPhysMap x).1 = 2 * (x.1 - K.xK) / K.hx := rfl

/-- Second coordinate of `CartesianElement2D.invPhysMap`. -/
theorem invPhysMap_snd (K : CartesianElement2D) (x : ℝ × ℝ) :
    (K.invPhysMap x).2 = 2 * (x.2 - K.yK) / K.hy := rfl

/-- Left inverse identity `\Phi_K^{-1}(\Phi_K(\xi_1, \xi_2)) = (\xi_1, \xi_2)` for `hx ≠ 0` and
`hy ≠ 0`. -/
@[simp] theorem invPhysMap_physMap {K : CartesianElement2D} (hhx : K.hx ≠ 0) (hhy : K.hy ≠ 0)
    (ξ₁ ξ₂ : ℝ) : K.invPhysMap (K.physMap ξ₁ ξ₂) = (ξ₁, ξ₂) := by
  ext
  · rw [invPhysMap_fst, physMap_fst]; field_simp [hhx]; ring
  · rw [invPhysMap_snd, physMap_snd]; field_simp [hhy]; ring

/-- Right inverse identity `\Phi_K(\Phi_K^{-1}(x)_1, \Phi_K^{-1}(x)_2) = x` for `hx ≠ 0` and
`hy ≠ 0`. -/
@[simp] theorem physMap_invPhysMap {K : CartesianElement2D} (hhx : K.hx ≠ 0) (hhy : K.hy ≠ 0)
    (x : ℝ × ℝ) : K.physMap (K.invPhysMap x).1 (K.invPhysMap x).2 = x := by
  ext
  · rw [physMap_fst, invPhysMap_fst]; field_simp [hhx]; ring
  · rw [physMap_snd, invPhysMap_snd]; field_simp [hhy]; ring

/-- Bridge expressing `CartesianElement2D.physMap` in terms of `affineFromRef`. -/
theorem physMap_eq_affineFromRef (K : CartesianElement2D) (ξ₁ ξ₂ : ℝ) :
    K.physMap ξ₁ ξ₂ =
      (affineFromRef (K.xK - K.hx / 2) (K.xK + K.hx / 2) ξ₁,
        affineFromRef (K.yK - K.hy / 2) (K.yK + K.hy / 2) ξ₂) := by
  ext <;> simp only [physMap_fst, physMap_snd, affineFromRef_apply] <;> ring

/-- Inverse reference-to-physical derivative scale `\lambda_{K,x} = 2 / h_{K,x}`. -/
noncomputable def lambdaX (K : CartesianElement2D) : ℝ := 2 / K.hx

/-- Definitional equation for `CartesianElement2D.lambdaX`. -/
theorem lambdaX_def (K : CartesianElement2D) : K.lambdaX = 2 / K.hx := rfl

/-- Inverse reference-to-physical derivative scale `\lambda_{K,y} = 2 / h_{K,y}`. -/
noncomputable def lambdaY (K : CartesianElement2D) : ℝ := 2 / K.hy

/-- Definitional equation for `CartesianElement2D.lambdaY`. -/
theorem lambdaY_def (K : CartesianElement2D) : K.lambdaY = 2 / K.hy := rfl

/-- Element area Jacobian `J_K = h_{K,x} h_{K,y} / 4`. -/
noncomputable def jac (K : CartesianElement2D) : ℝ := K.hx * K.hy / 4

/-- Definitional equation for `CartesianElement2D.jac`. -/
theorem jac_def (K : CartesianElement2D) : K.jac = K.hx * K.hy / 4 := rfl

/-- Vertical-face Jacobian `J_f = h_{K,y} / 2` (faces normal to `\pm e_1`). -/
noncomputable def faceJacX (K : CartesianElement2D) : ℝ := K.hy / 2

/-- Definitional equation for `CartesianElement2D.faceJacX`. -/
theorem faceJacX_def (K : CartesianElement2D) : K.faceJacX = K.hy / 2 := rfl

/-- Horizontal-face Jacobian `J_f = h_{K,x} / 2` (faces normal to `\pm e_2`). -/
noncomputable def faceJacY (K : CartesianElement2D) : ℝ := K.hx / 2

/-- Definitional equation for `CartesianElement2D.faceJacY`. -/
theorem faceJacY_def (K : CartesianElement2D) : K.faceJacY = K.hx / 2 := rfl

/-- Metric identity `J_K \lambda_{K,x} = h_{K,y} / 2 = J_{f,x}` whenever `h_{K,x} ≠ 0`. -/
theorem jac_mul_lambdaX {K : CartesianElement2D} (hhx : K.hx ≠ 0) :
    K.jac * K.lambdaX = K.faceJacX := by
  rw [jac_def, lambdaX_def, faceJacX_def]; field_simp [hhx]; ring

/-- Metric identity `J_K \lambda_{K,y} = h_{K,x} / 2 = J_{f,y}` whenever `h_{K,y} ≠ 0`. -/
theorem jac_mul_lambdaY {K : CartesianElement2D} (hhy : K.hy ≠ 0) :
    K.jac * K.lambdaY = K.faceJacY := by
  rw [jac_def, lambdaY_def, faceJacY_def]; field_simp [hhy]; ring

/-- Algebraic LGL subcell quadrature mass `m_{ij}^K = J_K \omega_i \omega_j`. -/
noncomputable def subcellMass (K : CartesianElement2D) (N : ℕ) (i j : Fin (N + 1)) : ℝ :=
  K.jac * gllRefWeights N i * gllRefWeights N j

/-- Definitional equation for `CartesianElement2D.subcellMass`. -/
theorem subcellMass_def (K : CartesianElement2D) (N : ℕ) (i j : Fin (N + 1)) :
    K.subcellMass N i j = K.jac * gllRefWeights N i * gllRefWeights N j := rfl

/-- Bridge identifying `K.subcellMass N i j` with the diagonal entry of the 2D lumped GLL mass
matrix `massMatrix2D K.hx K.hy (gllRefWeights N)`. -/
theorem subcellMass_eq_massMatrix2D (K : CartesianElement2D) (N : ℕ) (i j : Fin (N + 1)) :
    K.subcellMass N i j = massMatrix2D K.hx K.hy (gllRefWeights N) (i, j) (i, j) := by
  simp only [subcellMass_def, jac_def, massMatrix2D_apply, ↓reduceIte]
  ring

/-- Strict positivity of every subcell quadrature mass `m_{ij}^K > 0` for `0 < hx`, `0 < hy`, and
`1 ≤ N`. -/
theorem subcellMass_pos {K : CartesianElement2D} {N : ℕ} (hhx : 0 < K.hx) (hhy : 0 < K.hy)
    (hN : 1 ≤ N) (i j : Fin (N + 1)) :
    0 < K.subcellMass N i j := by
  rw [subcellMass_def, jac_def]
  have hjac : 0 < K.hx * K.hy / 4 := div_pos (mul_pos hhx hhy) (by norm_num)
  exact mul_pos (mul_pos hjac (gllRefWeights_pos hN i)) (gllRefWeights_pos hN j)

/-- Exact partition of element area by LGL subcell masses:
`\sum_{i,j=0}^N m_{ij}^K = h_{K,x} h_{K,y}` for `1 ≤ N`. -/
theorem sum_subcellMass (K : CartesianElement2D) {N : ℕ} (hN : 1 ≤ N) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), K.subcellMass N i j) = K.hx * K.hy := by
  simp_rw [subcellMass_def, ← Finset.mul_sum, sum_gllRefWeights hN]
  have hrow : (∑ i : Fin (N + 1), K.jac * gllRefWeights N i * 2) =
      K.jac * (∑ i : Fin (N + 1), gllRefWeights N i) * 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hrow, sum_gllRefWeights hN, jac_def]
  ring

end CartesianElement2D

/-- Membership in the reference tensor-product polynomial space
`\mathbb{Q}_N(\widehat K) = \mathbb{P}_N([-1, 1]) \otimes \mathbb{P}_N([-1, 1])`, represented by
bivariate polynomials of degree at most `N` in each reference coordinate. -/
def InRefTensorPolySpace (N : ℕ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∃ a : Fin (N + 1) → Fin (N + 1) → ℝ, ∀ ξ₁ ξ₂ : ℝ,
    v ξ₁ ξ₂ = ∑ r : Fin (N + 1), ∑ s : Fin (N + 1), a r s * ξ₁ ^ (r : ℕ) * ξ₂ ^ (s : ℕ)

/-- Definitional characterization of `InRefTensorPolySpace`. -/
theorem inRefTensorPolySpace_iff (N : ℕ) (v : ℝ → ℝ → ℝ) :
    InRefTensorPolySpace N v ↔
      ∃ a : Fin (N + 1) → Fin (N + 1) → ℝ, ∀ ξ₁ ξ₂ : ℝ,
        v ξ₁ ξ₂ = ∑ r : Fin (N + 1), ∑ s : Fin (N + 1), a r s * ξ₁ ^ (r : ℕ) * ξ₂ ^ (s : ℕ) :=
  Iff.rfl

/-- Elementwise polynomial space membership `(v|_K \circ \Phi_K) \in \mathbb{Q}_N(\widehat K)`
characterizing the discontinuous Galerkin polynomial space on element `K`. -/
def InElementPolySpace (K : CartesianElement2D) (N : ℕ) (v : ℝ × ℝ → ℝ) : Prop :=
  InRefTensorPolySpace N (fun ξ₁ ξ₂ ↦ v (K.physMap ξ₁ ξ₂))

/-- Definitional characterization of `InElementPolySpace`. -/
theorem inElementPolySpace_iff (K : CartesianElement2D) (N : ℕ) (v : ℝ × ℝ → ℝ) :
    InElementPolySpace K N v ↔ InRefTensorPolySpace N (fun ξ₁ ξ₂ ↦ v (K.physMap ξ₁ ξ₂)) :=
  Iff.rfl

/-- **Reference nodal LGL basis equivalence**: a bivariate function `v` belongs to
`\mathbb{Q}_N(\widehat K)` if and only if it equals the 2D tensor-product Lagrange expansion
`nodalExpansion2D (gllRefNodes N) (gllRefNodes N) c` of its LGL nodal values. -/
theorem inRefTensorPolySpace_iff_nodalExpansion2D (N : ℕ) (v : ℝ → ℝ → ℝ) :
    InRefTensorPolySpace N v ↔
      ∃ c : Fin (N + 1) × Fin (N + 1) → ℝ,
        v = nodalExpansion2D (gllRefNodes N) (gllRefNodes N) c := by
  have hinj := injective_gllRefNodes N
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun ij ↦ v (gllRefNodes N ij.1) (gllRefNodes N ij.2), ?_⟩
    ext ξ₁ ξ₂
    have h1D : ∀ (r : Fin (N + 1)) (ξ : ℝ),
        ξ ^ (r : ℕ) =
          ∑ i : Fin (N + 1),
            gllRefNodes N i ^ (r : ℕ) *
              (Lagrange.basis Finset.univ (gllRefNodes N) i).eval ξ := by
      intro r ξ
      let p : ℝ[X] := Polynomial.X ^ (r : ℕ)
      have hdeg : p.degree < (Finset.univ : Finset (Fin (N + 1))).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt (Polynomial.degree_X_pow_le (r : ℕ)) (WithBot.coe_lt_coe.mpr r.isLt)
      have hinterp := congrArg (fun q : ℝ[X] ↦ q.eval ξ)
        (Lagrange.eq_interpolate hinj.injOn hdeg)
      simpa [p, Lagrange.interpolate_apply, Polynomial.eval_finsetSum] using hinterp
    rw [nodalExpansion2D_apply]
    simp_rw [ha, tensorLagrange2D_apply]
    have hLHS :
        (∑ r : Fin (N + 1), ∑ s : Fin (N + 1), a r s * ξ₁ ^ (r : ℕ) * ξ₂ ^ (s : ℕ)) =
          ∑ rs : Fin (N + 1) × Fin (N + 1), ∑ ij : Fin (N + 1) × Fin (N + 1),
            a rs.1 rs.2 * gllRefNodes N ij.1 ^ (rs.1 : ℕ) * gllRefNodes N ij.2 ^ (rs.2 : ℕ) *
              ((Lagrange.basis Finset.univ (gllRefNodes N) ij.1).eval ξ₁ *
                (Lagrange.basis Finset.univ (gllRefNodes N) ij.2).eval ξ₂) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [h1D r ξ₁, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h1D s ξ₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hLHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_mul]
  · rintro ⟨c, rfl⟩
    have hbasis_eval : ∀ (i : Fin (N + 1)) (ξ : ℝ),
        (Lagrange.basis Finset.univ (gllRefNodes N) i).eval ξ =
          ∑ r : Fin (N + 1),
            (Lagrange.basis Finset.univ (gllRefNodes N) i).coeff (r : ℕ) * ξ ^ (r : ℕ) := by
      intro i ξ
      have hd := Lagrange.degree_basis hinj.injOn (Finset.mem_univ i)
      rw [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hd
      have hnd : (Lagrange.basis Finset.univ (gllRefNodes N) i).natDegree ≤ N :=
        Polynomial.natDegree_le_iff_degree_le.mpr hd.le
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hnd), ← Fin.sum_univ_eq_sum_range]
    refine ⟨fun r s ↦ ∑ ij : Fin (N + 1) × Fin (N + 1),
      c ij * (Lagrange.basis Finset.univ (gllRefNodes N) ij.1).coeff (r : ℕ) *
        (Lagrange.basis Finset.univ (gllRefNodes N) ij.2).coeff (s : ℕ), fun ξ₁ ξ₂ ↦ ?_⟩
    rw [nodalExpansion2D_apply]
    simp_rw [tensorLagrange2D_apply, hbasis_eval, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun ij _ ↦ by ring

/-- **Physical-element nodal LGL basis equivalence**: on any non-degenerate affine Cartesian element
`K` (`hx ≠ 0`, `hy ≠ 0`), a function `v : ℝ × ℝ → ℝ` belongs to `InElementPolySpace K N` if and only
if it equals the pullback of a 2D tensor-product Lagrange expansion along `K.invPhysMap`. -/
theorem inElementPolySpace_iff_physNodalExpansion {K : CartesianElement2D} (hhx : K.hx ≠ 0)
    (hhy : K.hy ≠ 0) (N : ℕ) (v : ℝ × ℝ → ℝ) :
    InElementPolySpace K N v ↔
      ∃ c : Fin (N + 1) × Fin (N + 1) → ℝ, ∀ x : ℝ × ℝ,
        v x = nodalExpansion2D (gllRefNodes N) (gllRefNodes N) c
          (K.invPhysMap x).1 (K.invPhysMap x).2 := by
  rw [inElementPolySpace_iff, inRefTensorPolySpace_iff_nodalExpansion2D]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun x ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
  · have hx := congrFun (congrFun hc (K.invPhysMap x).1) (K.invPhysMap x).2
    simpa [K.physMap_invPhysMap hhx hhy x] using hx
  · ext ξ₁ ξ₂
    simpa [K.invPhysMap_physMap hhx hhy ξ₁ ξ₂] using hc (K.physMap ξ₁ ξ₂)

/-- First Cartesian unit basis vector `e_1 = (1, 0, 0)^T` in three-component space. -/
def cartesianBasisVec1 : Fin 3 → ℝ := ![1, 0, 0]

/-- Definitional equation for `cartesianBasisVec1`. -/
theorem cartesianBasisVec1_def : cartesianBasisVec1 = ![1, 0, 0] := rfl

@[simp] theorem cartesianBasisVec1_zero : cartesianBasisVec1 0 = 1 := rfl
@[simp] theorem cartesianBasisVec1_one : cartesianBasisVec1 1 = 0 := rfl
@[simp] theorem cartesianBasisVec1_two : cartesianBasisVec1 2 = 0 := rfl

/-- Componentwise evaluation of `cartesianBasisVec1`. -/
theorem cartesianBasisVec1_apply (k : Fin 3) :
    cartesianBasisVec1 k = if k = 0 then 1 else 0 := by
  fin_cases k <;> rfl

/-- Second Cartesian unit basis vector `e_2 = (0, 1, 0)^T` in three-component space. -/
def cartesianBasisVec2 : Fin 3 → ℝ := ![0, 1, 0]

/-- Definitional equation for `cartesianBasisVec2`. -/
theorem cartesianBasisVec2_def : cartesianBasisVec2 = ![0, 1, 0] := rfl

@[simp] theorem cartesianBasisVec2_zero : cartesianBasisVec2 0 = 0 := rfl
@[simp] theorem cartesianBasisVec2_one : cartesianBasisVec2 1 = 1 := rfl
@[simp] theorem cartesianBasisVec2_two : cartesianBasisVec2 2 = 0 := rfl

/-- Componentwise evaluation of `cartesianBasisVec2`. -/
theorem cartesianBasisVec2_apply (k : Fin 3) :
    cartesianBasisVec2 k = if k = 1 then 1 else 0 := by
  fin_cases k <;> rfl

/-- One-dimensional LGL SBP stiffness matrix `Q = M D^{\mathrm{SBP}}` on `Fin (N + 1)`. -/
noncomputable def sbpStiffness (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  stiffnessMatrix (gllRefWeights N) (gllDiffMatrix N)

/-- Definitional equation for `sbpStiffness`. -/
theorem sbpStiffness_def (N : ℕ) :
    sbpStiffness N = stiffnessMatrix (gllRefWeights N) (gllDiffMatrix N) := rfl

/-- Entrywise evaluation `(sbpStiffness N)_{im} = \omega_i D^{\mathrm{SBP}}_{im}`. -/
@[simp]
theorem sbpStiffness_apply (N : ℕ) (i m : Fin (N + 1)) :
    sbpStiffness N i m = gllRefWeights N i * gllDiffMatrix N i m :=
  stiffnessMatrix_apply (gllRefWeights N) (gllDiffMatrix N) i m

/-- Skew-symmetric part `S_{\mathrm{SBP}} = Q - Q^T` of the LGL SBP stiffness matrix. -/
noncomputable def sbpSkew (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  sbpStiffness N - (sbpStiffness N)ᵀ

/-- Definitional equation for `sbpSkew`. -/
theorem sbpSkew_def (N : ℕ) : sbpSkew N = sbpStiffness N - (sbpStiffness N)ᵀ := rfl

/-- Entrywise evaluation `(sbpSkew N)_{im} = Q_{im} - Q_{mi}`. -/
@[simp]
theorem sbpSkew_apply (N : ℕ) (i m : Fin (N + 1)) :
    sbpSkew N i m = sbpStiffness N i m - sbpStiffness N m i := by
  rw [sbpSkew_def, Matrix.sub_apply, Matrix.transpose_apply]

/-- Skew-symmetry `(S_{\mathrm{SBP}})^T = -S_{\mathrm{SBP}}` of `sbpSkew N`. -/
theorem sbpSkew_transpose (N : ℕ) : (sbpSkew N)ᵀ = -sbpSkew N := by
  ext i m
  simp [sbpSkew_apply]

/-- Entrywise antisymmetry `sbpSkew N m i = -sbpSkew N i m`. -/
theorem sbpSkew_swap (N : ℕ) (i m : Fin (N + 1)) :
    sbpSkew N m i = -sbpSkew N i m := by
  simp [sbpSkew_apply]

/-- Diagonal entries of `sbpSkew N` vanish identically. -/
theorem sbpSkew_diag (N : ℕ) (i : Fin (N + 1)) : sbpSkew N i i = 0 := by
  simp [sbpSkew_apply]

/-- **Diagonal-norm LGL SBP identities**: for every polynomial degree `1 ≤ N`:
1. `Q + Q^T = B_{\mathrm{SBP}}` (`sbpBoundaryOp (N + 1)`);
2. `D^{\mathrm{SBP}} \mathbf{1} = 0`;
3. `Q \mathbf{1} = 0`;
4. `2 Q = S_{\mathrm{SBP}} + B_{\mathrm{SBP}}`;
5. `(S_{\mathrm{SBP}})^T = -S_{\mathrm{SBP}}`. -/
theorem sbp_identities_gll {N : ℕ} (hN : 1 ≤ N) :
    sbpStiffness N + (sbpStiffness N)ᵀ = sbpBoundaryOp (N + 1) ∧
    gllDiffMatrix N *ᵥ 1 = 0 ∧
    sbpStiffness N *ᵥ 1 = 0 ∧
    (2 : ℝ) • sbpStiffness N = sbpSkew N + sbpBoundaryOp (N + 1) ∧
    (sbpSkew N)ᵀ = -sbpSkew N := by
  have hfsbp := isFSBPOperator_gll hN
  have h1 := const_mem_polySubmodule N (1 : ℝ)
  have hsbp : sbpStiffness N + (sbpStiffness N)ᵀ = sbpBoundaryOp (N + 1) := by
    rw [sbpStiffness_def]
    exact gll_sbp_identity hN
  have hD1 : gllDiffMatrix N *ᵥ 1 = 0 := hfsbp.mulVec_one_eq_zero h1
  have hQ1 : sbpStiffness N *ᵥ 1 = 0 := by
    rw [sbpStiffness_def]
    exact hfsbp.stiffness_mulVec_one_eq_zero h1
  have h2Q : (2 : ℝ) • sbpStiffness N = sbpSkew N + sbpBoundaryOp (N + 1) := by
    rw [← hsbp, sbpSkew_def]
    ext i m
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
      smul_eq_mul]
    ring
  exact ⟨hsbp, hD1, hQ1, h2Q, sbpSkew_transpose N⟩

/-- Zero row-sum identity `\sum_m Q_{im} = 0` for `sbpStiffness N` (valid for all `N : ℕ`). -/
theorem sum_sbpStiffness_row (N : ℕ) (i : Fin (N + 1)) :
    ∑ m : Fin (N + 1), sbpStiffness N i m = 0 := by
  simp_rw [sbpStiffness_apply, ← Finset.mul_sum, sum_gllDiffMatrix_row N i, mul_zero]

/-- Skew-symmetric double-sum cancellation over any real vector space `E`: whenever `\Phi` is
symmetric (`\Phi l m = \Phi m l`), `\sum_{l,m} (S_{\mathrm{SBP}})_{lm} \bullet \Phi(l, m) = 0`. -/
theorem sum_sbpSkew_symm_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (N : ℕ)
    (Φ : Fin (N + 1) → Fin (N + 1) → E) (hsym : ∀ l m, Φ l m = Φ m l) :
    (∑ l : Fin (N + 1), ∑ m : Fin (N + 1), sbpSkew N l m • Φ l m) = 0 := by
  let S := ∑ l : Fin (N + 1), ∑ m : Fin (N + 1), sbpSkew N l m • Φ l m
  have hneg : S = -S := by
    dsimp [S]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sbpSkew_swap N l m, hsym m l, neg_smul]
  have h2 : (2 : ℝ) • S = 0 := by
    rw [two_smul]
    nth_rw 2 [hneg]
    exact add_neg_cancel S
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end NodalSpaceAndSBP

/-! ### 2. Scalar SBP Lift and Strong-Form Two-Dimensional `GC-DG` Scheme -/

section StrongFormGCDG

/-- One-dimensional SBP flux-differencing lift of a scalar nondissipative fluctuation
`\mathcal{D}_0^-(u_L, u_R) = f^\star(u_L, u_R) - f(u_L)` on the `(N + 1)` reference LGL nodes:
`\mathcal{L}_i^H[\mathcal{D}_0^-] =
  2 \sum_{m=0}^N D^{\mathrm{SBP}}_{im} (f^\star(u_i, u_m) - f(u_i))`. -/
noncomputable def scalarSBPLift (N : ℕ) (f : ℝ → ℝ) (fStar : ℝ → ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  2 * ∑ m : Fin (N + 1), gllDiffMatrix N i m * (fStar (u i) (u m) - f (u i))

/-- Definitional equation for `scalarSBPLift`. -/
theorem scalarSBPLift_def (N : ℕ) (f : ℝ → ℝ) (fStar : ℝ → ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    scalarSBPLift N f fStar u i =
      2 * ∑ m : Fin (N + 1), gllDiffMatrix N i m * (fStar (u i) (u m) - f (u i)) := rfl

/-- Two-point simplification of `scalarSBPLift`: since `D^{\mathrm{SBP}} \mathbf{1} = 0`, the
subtracted diagonal flux `-f(u_i)` drops out and
`\mathcal{L}_i^H[\mathcal{D}_0^-] = 2 \sum_{m=0}^N D^{\mathrm{SBP}}_{im} f^\star(u_i, u_m)`. -/
theorem scalarSBPLift_eq_two_point (N : ℕ) (f : ℝ → ℝ) (fStar : ℝ → ℝ → ℝ)
    (u : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    scalarSBPLift N f fStar u i =
      2 * ∑ m : Fin (N + 1), gllDiffMatrix N i m * fStar (u i) (u m) := by
  rw [scalarSBPLift_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_gllDiffMatrix_row N i, zero_mul,
    sub_zero]

/-- Action of `sbpBoundaryOp (N + 1)` on a module-valued family `g i m`. -/
theorem sum_sbpBoundaryOp_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (hN : 1 ≤ N) (g : Fin (N + 1) → Fin (N + 1) → E) (i : Fin (N + 1)) :
    (∑ m : Fin (N + 1), sbpBoundaryOp (N + 1) i m • g i m) =
      -(if i = 0 then g 0 0 else 0) +
        (if i = Fin.last N then g (Fin.last N) (Fin.last N) else 0) := by
  have h2N : 2 ≤ N + 1 := by omega
  have h0_ne_last : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h; have hv := congrArg Fin.val h; simp at hv; omega
  rw [Finset.sum_eq_single i]
  · by_cases hi0 : i = 0
    · subst hi0
      have h00 : sbpBoundaryOp (N + 1) 0 0 = -1 := sbpBoundaryOp_apply_zero_zero h2N
      rw [h00]; simp [h0_ne_last]
    · by_cases hiN : i = Fin.last N
      · subst hiN
        have hNN : sbpBoundaryOp (N + 1) (Fin.last N) (Fin.last N) = 1 :=
          sbpBoundaryOp_apply_last_last h2N
        rw [hNN]; simp [h0_ne_last.symm]
      · have hi0' : 0 < i.1 := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
        have hiN' : i.1 < N := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) fun h ↦ hiN (Fin.ext h)
        rw [sbpBoundaryOp_apply_interior h2N hi0' (by simpa using hiN')]; simp [hi0, hiN]
  · intro m _ hmi; rw [sbpBoundaryOp_apply_of_ne h2N hmi.symm, zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private theorem sum_two_mul_sbpStiffness_symm {α : Type*} {N : ℕ} (hN : 1 ≤ N)
    {f : α → ℝ} {fStar : α → α → ℝ} (hsym : ∀ a b, fStar a b = fStar b a)
    (hcons : ∀ a, fStar a a = f a) (u : Fin (N + 1) → α) :
    2 * (∑ i : Fin (N + 1), ∑ m : Fin (N + 1), sbpStiffness N i m * fStar (u i) (u m)) =
      f (u (Fin.last N)) - f (u 0) := by
  have hsbp := (sbp_identities_gll hN).1
  have hswap : (∑ i : Fin (N + 1), ∑ m : Fin (N + 1), sbpStiffness N i m * fStar (u i) (u m)) =
      ∑ i : Fin (N + 1), ∑ m : Fin (N + 1), sbpStiffness N m i * fStar (u i) (u m) := by
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ by rw [hsym (u m) (u i)]
  have hsumB : 2 * (∑ i : Fin (N + 1), ∑ m : Fin (N + 1), sbpStiffness N i m * fStar (u i) (u m)) =
      ∑ i : Fin (N + 1), ∑ m : Fin (N + 1), sbpBoundaryOp (N + 1) i m * fStar (u i) (u m) := by
    have htwo : 2 * (∑ i : Fin (N + 1), ∑ m : Fin (N + 1),
          sbpStiffness N i m * fStar (u i) (u m)) =
        (∑ i : Fin (N + 1), ∑ m : Fin (N + 1), sbpStiffness N i m * fStar (u i) (u m)) +
          (∑ i : Fin (N + 1), ∑ m : Fin (N + 1), sbpStiffness N m i * fStar (u i) (u m)) := by
      linarith
    rw [htwo, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have him := congr_fun (congr_fun hsbp i) m
    simp only [Matrix.add_apply, Matrix.transpose_apply] at him; rw [← add_mul, him]
  rw [hsumB]
  have hrow : ∀ i : Fin (N + 1),
      (∑ m : Fin (N + 1), sbpBoundaryOp (N + 1) i m * fStar (u i) (u m)) =
        -(if i = 0 then f (u 0) else 0) + (if i = Fin.last N then f (u (Fin.last N)) else 0) :=
    fun i ↦ by simpa [smul_eq_mul, hcons] using
      sum_sbpBoundaryOp_smul hN (fun a b ↦ fStar (u a) (u b)) i
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_neg_distrib]; simp [sub_eq_add_neg, add_comm]

/-- **Quadrature telescoping balance of `scalarSBPLift`**: for `1 ≤ N`, any symmetric consistent
two-point flux `fStar` satisfies `\sum_i \omega_i \mathcal{L}_i^H[\mathcal{D}_0^-] =
f(u_N) - f(u_0)`. -/
theorem scalarSBPLift_balance {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} {fStar : ℝ → ℝ → ℝ}
    (hsym : ∀ a b, fStar a b = fStar b a) (hcons : ∀ a, fStar a a = f a)
    (u : Fin (N + 1) → ℝ) :
    (∑ i : Fin (N + 1), gllRefWeights N i * scalarSBPLift N f fStar u i) =
      f (u (Fin.last N)) - f (u 0) := by
  have hrew : (∑ i : Fin (N + 1), gllRefWeights N i * scalarSBPLift N f fStar u i) =
      2 * ∑ i : Fin (N + 1), ∑ m : Fin (N + 1), sbpStiffness N i m * fStar (u i) (u m) := by
    simp_rw [scalarSBPLift_eq_two_point]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [sbpStiffness_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hrew, sum_two_mul_sbpStiffness_symm hN hsym hcons u]

/-- Equal-state consistency of `centralYFlux`: `F_Y^0(U, U; n) = f_Y(U; n)`. -/
@[simp] theorem centralYFlux_self (C : GPRClosure) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    centralYFlux C U U n = C.physFluxY U n := by
  rw [centralYFlux_def, ← two_smul ℝ (C.physFluxY U n), smul_smul]; norm_num

/-- Equal-state consistency of `centralMassFlux`: `F_\rho^0(U, U; n) = f_\rho(U; n)`. -/
@[simp] theorem centralMassFlux_self (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    centralMassFlux ρ₀ U U n = physMassFlux ρ₀ U n := by
  rw [centralMassFlux_def, arithAvg_def]; ring

/-- Equal-state consistency of `targetDetFlux`: `h_G^t(U, U; n) = h(U; n)`. -/
@[simp] theorem targetDetFlux_self (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    targetDetFlux ρ₀ U U n = physDetFlux U.A (recoveredVelocity ρ₀ U) n := by
  rw [targetDetFlux_def, arithAvg_def]; ring

/-- Equal-state vanishing of `baselineFluctAMinus`. -/
@[simp] theorem baselineFluctAMinus_self (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctAMinus ρ₀ U U n = 0 := by
  rw [baselineFluctAMinus_def, sub_self, smul_zero, sub_self, Matrix.mulVec_zero]
  ext i k; simp [vecOuter_apply]

/-- Equal-state vanishing of `baselineFluctAPlus`. -/
@[simp] theorem baselineFluctAPlus_self (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctAPlus ρ₀ U U n = 0 := by
  rw [baselineFluctAPlus_def, sub_self, smul_zero, sub_self, Matrix.mulVec_zero]
  ext i k; simp [vecOuter_apply]

/-- Equal-state vanishing of `projResidualL`. -/
theorem projResidualL_self (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    projResidualL ρ₀ U U n = 0 := by
  rw [projResidualL_def, targetDetFlux_self, baselineDetCandL_def, baselineFluctAMinus_self,
    frobeniusInner_zero_right, add_zero, sub_self]

/-- Equal-state vanishing of `projResidualR`. -/
@[simp] theorem projResidualR_self (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    projResidualR ρ₀ U U n = 0 := by
  rw [projResidualR_def, targetDetFlux_self, baselineDetCandR_def, baselineFluctAPlus_self,
    frobeniusInner_zero_right, sub_zero, sub_self]

/-- Equal-state vanishing of `gcFluctAMinus`. -/
@[simp] theorem gcFluctAMinus_self (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcFluctAMinus ρ₀ U U n = 0 := by
  rw [gcFluctAMinus_def, baselineFluctAMinus_self, projResidualL_self, zero_smul, add_zero]

/-- Equal-state vanishing of `gcFluctAPlus`. -/
@[simp] theorem gcFluctAPlus_self (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcFluctAPlus ρ₀ U U n = 0 := by
  rw [gcFluctAPlus_def, baselineFluctAPlus_self, projResidualR_self, zero_smul, add_zero]

/-- Equal-state vanishing of `baselineFluctJMinus`. -/
@[simp] theorem baselineFluctJMinus_self (C : GPRClosure) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctJMinus C U U n = 0 := by
  rw [baselineFluctJMinus_def, sub_self, smul_zero, sub_self, dotProduct_zero, sub_self, add_zero,
    mul_zero, zero_smul, add_zero]

/-- Equal-state vanishing of `baselineFluctJPlus`. -/
@[simp] theorem baselineFluctJPlus_self (C : GPRClosure) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    baselineFluctJPlus C U U n = 0 := by
  rw [baselineFluctJPlus_def, sub_self, smul_zero, sub_self, dotProduct_zero, sub_self, add_zero,
    mul_zero, zero_smul, add_zero]

/-- Equal-state vanishing of `projLFDistortionMinus`. -/
@[simp] theorem projLFDistortionMinus_self (lf : ℝ) (U : ReducedGPRState) :
    projLFDistortionMinus lf U U = 0 := by rw [projLFDistortionMinus_def, lfProjGammaL_eq]; simp

/-- Equal-state vanishing of `projLFDistortionPlus`. -/
@[simp] theorem projLFDistortionPlus_self (lf : ℝ) (U : ReducedGPRState) :
    projLFDistortionPlus lf U U = 0 := by rw [projLFDistortionPlus_def, lfProjGammaR_eq]; simp

/-- Equal-state vanishing of `gcVolumePairMinus`. -/
@[simp] theorem gcVolumePairMinus_self (C : GPRClosure) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcVolumePairMinus C U U n = 0 := by rw [gcVolumePairMinus_def]; simp; rfl

/-- Equal-state vanishing of `gcVolumePairPlus`. -/
@[simp] theorem gcVolumePairPlus_self (C : GPRClosure) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcVolumePairPlus C U U n = 0 := by rw [gcVolumePairPlus_def]; simp; rfl

/-- Equal-state vanishing of `gcfvFluctMinus`. -/
@[simp] theorem gcfvFluctMinus_self (C : GPRClosure) (lf : ℝ) (U : ReducedGPRState)
    (n : Fin 3 → ℝ) : gcfvFluctMinus C lf U U n = 0 := by rw [gcfvFluctMinus_def]; simp; rfl

/-- Equal-state vanishing of `gcfvFluctPlus`. -/
@[simp] theorem gcfvFluctPlus_self (C : GPRClosure) (lf : ℝ) (U : ReducedGPRState)
    (n : Fin 3 → ℝ) : gcfvFluctPlus C lf U U n = 0 := by rw [gcfvFluctPlus_def]; simp; rfl

/-- Equal-state consistency of `gcfvYFlux`: `\widehat F_Y(U, U; n) = f_Y(U; n)`. -/
@[simp] theorem gcfvYFlux_self (C : GPRClosure) (lf : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcfvYFlux C lf U U n = C.physFluxY U n := by
  rw [gcfvYFlux_def, centralYFlux_self, sub_self, smul_zero, sub_zero]

/-- Equal-state consistency of `gcfvDensityFlux`: `\widehat F_\rho(U, U; n) = f_\rho(U; n)`. -/
@[simp] theorem gcfvDensityFlux_self (ρ₀ lf : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcfvDensityFlux ρ₀ lf U U n = physMassFlux ρ₀ U n := by
  rw [gcfvDensityFlux_def, centralMassFlux_self, sub_self, mul_zero, sub_zero]

/-- The central `Y`-block flux `F_Y^0(·, ·; n)` coincides with `arithmeticMeanFlux` of the
physical `Y`-flux `C.physFluxY · n`. -/
theorem centralYFlux_eq_arithmeticMeanFlux (C : GPRClosure) (n : Fin 3 → ℝ) :
    (fun UL UR ↦ centralYFlux C UL UR n) =
      arithmeticMeanFlux (fun U ↦ C.physFluxY U n) := by
  funext UL UR
  rw [centralYFlux_def, arithmeticMeanFlux_apply, one_div]

/-- Consistency of `centralYFlux` on any state set `Ω` in the sense of `IsConsistentFlux`. -/
theorem isConsistentFlux_centralYFlux (Ω : Set ReducedGPRState) (C : GPRClosure)
    (n : Fin 3 → ℝ) :
    IsConsistentFlux Ω (fun U ↦ C.physFluxY U n) (fun UL UR ↦ centralYFlux C UL UR n) := by
  rw [centralYFlux_eq_arithmeticMeanFlux]
  exact isConsistentFlux_arithmeticMeanFlux Ω (fun U ↦ C.physFluxY U n)

/-- Symmetry of `centralYFlux` on any state set `Ω` in the sense of `IsSymmetricFlux`. -/
theorem isSymmetricFlux_centralYFlux (Ω : Set ReducedGPRState) (C : GPRClosure)
    (n : Fin 3 → ℝ) :
    IsSymmetricFlux Ω (fun UL UR ↦ centralYFlux C UL UR n) := by
  rw [centralYFlux_eq_arithmeticMeanFlux]
  exact isSymmetricFlux_arithmeticMeanFlux Ω (fun U ↦ C.physFluxY U n)

/-- The central mass flux `F_\rho^0(·, ·; n)` coincides with `arithmeticMeanFlux` of the
physical normal mass flux `physMassFlux ρ₀ · n`. -/
theorem centralMassFlux_eq_arithmeticMeanFlux (ρ₀ : ℝ) (n : Fin 3 → ℝ) :
    (fun UL UR ↦ centralMassFlux ρ₀ UL UR n) =
      arithmeticMeanFlux (fun U ↦ physMassFlux ρ₀ U n) := by
  funext UL UR
  rw [centralMassFlux_def, arithAvg_def, arithmeticMeanFlux_apply, smul_eq_mul, one_div]

/-- Consistency of `centralMassFlux` on any state set `Ω` in the sense of `IsConsistentFlux`. -/
theorem isConsistentFlux_centralMassFlux (Ω : Set ReducedGPRState) (ρ₀ : ℝ) (n : Fin 3 → ℝ) :
    IsConsistentFlux Ω (fun U ↦ physMassFlux ρ₀ U n)
      (fun UL UR ↦ centralMassFlux ρ₀ UL UR n) := by
  rw [centralMassFlux_eq_arithmeticMeanFlux]
  exact isConsistentFlux_arithmeticMeanFlux Ω (fun U ↦ physMassFlux ρ₀ U n)

/-- Symmetry of `centralMassFlux` on any state set `Ω` in the sense of `IsSymmetricFlux`. -/
theorem isSymmetricFlux_centralMassFlux (Ω : Set ReducedGPRState) (ρ₀ : ℝ) (n : Fin 3 → ℝ) :
    IsSymmetricFlux Ω (fun UL UR ↦ centralMassFlux ρ₀ UL UR n) := by
  rw [centralMassFlux_eq_arithmeticMeanFlux]
  exact isSymmetricFlux_arithmeticMeanFlux Ω (fun U ↦ physMassFlux ρ₀ U n)

/-- Consistency of `gcfvYFlux` on any state set `Ω` in the sense of `IsConsistentFlux`. -/
theorem isConsistentFlux_gcfvYFlux (Ω : Set ReducedGPRState) (C : GPRClosure) (lf : ℝ)
    (n : Fin 3 → ℝ) :
    IsConsistentFlux Ω (fun U ↦ C.physFluxY U n) (fun UL UR ↦ gcfvYFlux C lf UL UR n) :=
  fun U _ ↦ gcfvYFlux_self C lf U n

/-- Consistency of `gcfvDensityFlux` on any state set `Ω` in the sense of `IsConsistentFlux`. -/
theorem isConsistentFlux_gcfvDensityFlux (Ω : Set ReducedGPRState) (ρ₀ lf : ℝ)
    (n : Fin 3 → ℝ) :
    IsConsistentFlux Ω (fun U ↦ physMassFlux ρ₀ U n)
      (fun UL UR ↦ gcfvDensityFlux ρ₀ lf UL UR n) :=
  fun U _ ↦ gcfvDensityFlux_self ρ₀ lf U n

/-- External element-face nodal states `U^{K,\mathrm{ext}}` and Lax–Friedrichs dissipation
coefficients `\ell_f = a_f / 2` along the four faces of a degree-`N` LGL element. -/
@[ext]
structure ElementFaceTraces (N : ℕ) where
  /-- External reduced GPR states on the left face (`\xi_1 = -1`). -/
  uLeft : Fin (N + 1) → ReducedGPRState
  /-- External reduced GPR states on the right face (`\xi_1 = +1`). -/
  uRight : Fin (N + 1) → ReducedGPRState
  /-- External reduced GPR states on the bottom face (`\xi_2 = -1`). -/
  uBottom : Fin (N + 1) → ReducedGPRState
  /-- External reduced GPR states on the top face (`\xi_2 = +1`). -/
  uTop : Fin (N + 1) → ReducedGPRState
  /-- Lax–Friedrichs half-wave-speed on the left face. -/
  lfLeft : Fin (N + 1) → ℝ
  /-- Lax–Friedrichs half-wave-speed on the right face. -/
  lfRight : Fin (N + 1) → ℝ
  /-- Lax–Friedrichs half-wave-speed on the bottom face. -/
  lfBottom : Fin (N + 1) → ℝ
  /-- Lax–Friedrichs half-wave-speed on the top face. -/
  lfTop : Fin (N + 1) → ℝ

/-- Spatial operator of the strong-form two-dimensional `GC-DG` scheme at tensor-product LGL node
`(i, j)` (excluding the algebraic relaxation source `S_U`), with additive Kronecker boundary
simultaneous approximation terms. -/
noncomputable def gcdgSpatialOp (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (i j : Fin (N + 1)) : ReducedGPRState :=
  -((2 * K.lambdaX) • (∑ m : Fin (N + 1),
        gllDiffMatrix N i m • gcVolumePairMinus C (U i j) (U m j) cartesianBasisVec1) +
    (2 * K.lambdaY) • (∑ m : Fin (N + 1),
        gllDiffMatrix N j m • gcVolumePairMinus C (U i j) (U i m) cartesianBasisVec2) +
    (K.lambdaX / gllRefWeights N i) •
      ((if i = 0 then gcfvFluctMinus C (tr.lfLeft j) (U 0 j) (tr.uLeft j) (-cartesianBasisVec1)
        else 0) +
       (if i = Fin.last N then
          gcfvFluctMinus C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1
        else 0)) +
    (K.lambdaY / gllRefWeights N j) •
      ((if j = 0 then gcfvFluctMinus C (tr.lfBottom i) (U i 0) (tr.uBottom i) (-cartesianBasisVec2)
        else 0) +
       (if j = Fin.last N then
          gcfvFluctMinus C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2
        else 0)))

/-- Definitional equation for `gcdgSpatialOp`. -/
theorem gcdgSpatialOp_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (i j : Fin (N + 1)) :
    gcdgSpatialOp C K N tr U i j =
      -((2 * K.lambdaX) • (∑ m : Fin (N + 1),
            gllDiffMatrix N i m • gcVolumePairMinus C (U i j) (U m j) cartesianBasisVec1) +
        (2 * K.lambdaY) • (∑ m : Fin (N + 1),
            gllDiffMatrix N j m • gcVolumePairMinus C (U i j) (U i m) cartesianBasisVec2) +
        (K.lambdaX / gllRefWeights N i) •
          ((if i = 0 then gcfvFluctMinus C (tr.lfLeft j) (U 0 j) (tr.uLeft j) (-cartesianBasisVec1)
            else 0) +
           (if i = Fin.last N then
              gcfvFluctMinus C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1
            else 0)) +
        (K.lambdaY / gllRefWeights N j) •
          ((if j = 0 then
              gcfvFluctMinus C (tr.lfBottom i) (U i 0) (tr.uBottom i) (-cartesianBasisVec2)
            else 0) +
           (if j = Fin.last N then
              gcfvFluctMinus C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2
            else 0))) := rfl

/-- Complete semidiscrete right-hand side of the two-dimensional strong-form `GC-DG` scheme at LGL
node `(i, j)`. -/
noncomputable def gcdgRHS (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (i j : Fin (N + 1)) : ReducedGPRState :=
  gcdgSpatialOp C K N tr U i j + C.sourceU (U i j)

/-- Definitional equation for `gcdgRHS`. -/
theorem gcdgRHS_def (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (i j : Fin (N + 1)) :
    gcdgRHS C K N tr U i j = gcdgSpatialOp C K N tr U i j + C.sourceU (U i j) := rfl

/-- **Volume density contraction identity**: contracting `gcFluctAMinus` against `ρ₀` times the
receiving cofactor reproduces `centralMassFlux - physMassFlux`. -/
theorem gcdg_volume_density_contraction (ρ₀ : ℝ) {UL : ReducedGPRState} (UR : ReducedGPRState)
    (hUL : UL.A.det ≠ 0) (n : Fin 3 → ℝ) :
    ρ₀ * frobeniusInner UL.A.cofactor (gcFluctAMinus ρ₀ UL UR n) =
      centralMassFlux ρ₀ UL UR n - physMassFlux ρ₀ UL n := by
  rw [gcFluctAMinus_def, frobeniusInner_add_right, frobeniusInner_smul_right,
    frobeniusInner_cofactor_cofactorProjector hUL, mul_one, projResidualL_def,
    baselineDetCandL_def, centralMassFlux_eq_rho0_mul_targetDetFlux,
    physMassFlux_eq_rho0_mul_physDetFlux]; ring

/-- **Face density contraction identity**: contracting `(gcfvFluctMinus ...).A` against `C.ρ₀`
times the receiving cofactor reproduces `gcfvDensityFlux - physMassFlux`. -/
theorem gcdg_face_density_contraction (C : GPRClosure) (lf : ℝ) {UL : ReducedGPRState}
    (UR : ReducedGPRState) (hUL : UL.A.det ≠ 0) (n : Fin 3 → ℝ) :
    C.ρ₀ * frobeniusInner UL.A.cofactor (gcfvFluctMinus C lf UL UR n).A =
      gcfvDensityFlux C.ρ₀ lf UL UR n - physMassFlux C.ρ₀ UL n := by
  rw [gcfvFluctMinus_def]; dsimp only
  rw [frobeniusInner_add_right, mul_add, gcdg_volume_density_contraction C.ρ₀ UR hUL n]
  have hLF : frobeniusInner UL.A.cofactor (projLFDistortionMinus lf UL UR) =
      -lf * (UR.A.det - UL.A.det) := by
    rw [projLFDistortionMinus_def, frobeniusInner_smul_right, frobeniusInner_add_right,
      frobeniusInner_smul_right, frobeniusInner_cofactor_cofactorProjector hUL, mul_one,
      lfProjGammaL_eq]; ring
  rw [hLF, gcfvDensityFlux_def, recoveredDensity_def, recoveredDensity_def]; ring

/-- Nodal density simultaneous approximation term `\mathcal{B}_{\rho,ij}^K` on element `K`. -/
noncomputable def gcdgDensitySAT (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (i j : Fin (N + 1)) : ℝ :=
  (K.lambdaX / gllRefWeights N i) *
      ((if i = 0 then gcfvDensityFlux ρ₀ (tr.lfLeft j) (U 0 j) (tr.uLeft j) (-cartesianBasisVec1) -
          physMassFlux ρ₀ (U 0 j) (-cartesianBasisVec1) else 0) +
       (if i = Fin.last N then
          gcfvDensityFlux ρ₀ (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1 -
            physMassFlux ρ₀ (U (Fin.last N) j) cartesianBasisVec1 else 0)) +
    (K.lambdaY / gllRefWeights N j) *
      ((if j = 0 then gcfvDensityFlux ρ₀ (tr.lfBottom i) (U i 0) (tr.uBottom i)
          (-cartesianBasisVec2) - physMassFlux ρ₀ (U i 0) (-cartesianBasisVec2) else 0) +
       (if j = Fin.last N then
          gcfvDensityFlux ρ₀ (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2 -
            physMassFlux ρ₀ (U i (Fin.last N)) cartesianBasisVec2 else 0))

/-- Definitional equation for `gcdgDensitySAT`. -/
theorem gcdgDensitySAT_def (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (i j : Fin (N + 1)) :
    gcdgDensitySAT ρ₀ K N tr U i j =
      (K.lambdaX / gllRefWeights N i) *
          ((if i = 0 then
              gcfvDensityFlux ρ₀ (tr.lfLeft j) (U 0 j) (tr.uLeft j) (-cartesianBasisVec1) -
                physMassFlux ρ₀ (U 0 j) (-cartesianBasisVec1) else 0) +
           (if i = Fin.last N then
              gcfvDensityFlux ρ₀ (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j)
                cartesianBasisVec1 - physMassFlux ρ₀ (U (Fin.last N) j) cartesianBasisVec1
            else 0)) +
        (K.lambdaY / gllRefWeights N j) *
          ((if j = 0 then
              gcfvDensityFlux ρ₀ (tr.lfBottom i) (U i 0) (tr.uBottom i) (-cartesianBasisVec2) -
                physMassFlux ρ₀ (U i 0) (-cartesianBasisVec2) else 0) +
           (if j = Fin.last N then
              gcfvDensityFlux ρ₀ (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2 -
                physMassFlux ρ₀ (U i (Fin.last N)) cartesianBasisVec2 else 0)) := rfl

/-- Spatial density operator induced at node `(i, j)` by the strong-form `GC-DG` scheme. -/
noncomputable def gcdgDensitySpatialOp (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (i j : Fin (N + 1)) : ℝ :=
  -(2 * K.lambdaX * (∑ m : Fin (N + 1),
        gllDiffMatrix N i m * centralMassFlux ρ₀ (U i j) (U m j) cartesianBasisVec1) +
    2 * K.lambdaY * (∑ m : Fin (N + 1),
        gllDiffMatrix N j m * centralMassFlux ρ₀ (U i j) (U i m) cartesianBasisVec2) +
    gcdgDensitySAT ρ₀ K N tr U i j)

/-- Definitional equation for `gcdgDensitySpatialOp`. -/
theorem gcdgDensitySpatialOp_def (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (i j : Fin (N + 1)) :
    gcdgDensitySpatialOp ρ₀ K N tr U i j =
      -(2 * K.lambdaX * (∑ m : Fin (N + 1),
            gllDiffMatrix N i m * centralMassFlux ρ₀ (U i j) (U m j) cartesianBasisVec1) +
        2 * K.lambdaY * (∑ m : Fin (N + 1),
            gllDiffMatrix N j m * centralMassFlux ρ₀ (U i j) (U i m) cartesianBasisVec2) +
        gcdgDensitySAT ρ₀ K N tr U i j) := rfl

/-- Exact algebraic cofactor contraction of `gcdgSpatialOp` at node `(i, j)` when
`(U i j).A.det ≠ 0`. -/
theorem gcdgSpatialOp_A_contraction (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (i j : Fin (N + 1)) (hdet : (U i j).A.det ≠ 0) :
    C.ρ₀ * frobeniusInner (U i j).A.cofactor (gcdgSpatialOp C K N tr U i j).A =
      gcdgDensitySpatialOp C.ρ₀ K N tr U i j := by
  have h1D : ∀ (lam : ℝ) (k : Fin (N + 1)) (u : Fin (N + 1) → ReducedGPRState) (n : Fin 3 → ℝ),
      C.ρ₀ * (2 * lam * ∑ m : Fin (N + 1), gllDiffMatrix N k m *
        frobeniusInner (U i j).A.cofactor (gcVolumePairMinus C (U i j) (u m) n).A) =
      2 * lam * ∑ m : Fin (N + 1), gllDiffMatrix N k m * centralMassFlux C.ρ₀ (U i j) (u m) n := by
    intro lam k u n
    have hpull : C.ρ₀ * (2 * lam * ∑ m : Fin (N + 1), gllDiffMatrix N k m *
          frobeniusInner (U i j).A.cofactor (gcVolumePairMinus C (U i j) (u m) n).A) =
        2 * lam * ∑ m : Fin (N + 1), gllDiffMatrix N k m *
          (C.ρ₀ * frobeniusInner (U i j).A.cofactor (gcVolumePairMinus C (U i j) (u m) n).A) := by
      rw [← mul_assoc, mul_comm C.ρ₀ (2 * lam), mul_assoc, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hterm : ∀ m : Fin (N + 1), C.ρ₀ * frobeniusInner (U i j).A.cofactor
        (gcVolumePairMinus C (U i j) (u m) n).A =
        centralMassFlux C.ρ₀ (U i j) (u m) n - physMassFlux C.ρ₀ (U i j) n := fun m ↦ by
      rw [gcVolumePairMinus_def]; exact gcdg_volume_density_contraction C.ρ₀ (u m) hdet n
    rw [hpull]
    simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_gllDiffMatrix_row N k,
      zero_mul, sub_zero]
  rw [gcdgSpatialOp_def, gcdgDensitySpatialOp_def, gcdgDensitySAT_def]
  simp only [ReducedGPRState.neg_A, ReducedGPRState.add_A, ReducedGPRState.smul_A,
    ReducedGPRState.sum_A, frobeniusInner_neg_right, frobeniusInner_add_right,
    frobeniusInner_smul_right, frobeniusInner_sum_right, mul_neg]
  congr 1
  have hx := h1D K.lambdaX i (fun m ↦ U m j) cartesianBasisVec1
  have hy := h1D K.lambdaY j (fun m ↦ U i m) cartesianBasisVec2
  have hfxL : C.ρ₀ * frobeniusInner (U i j).A.cofactor
      (if i = 0 then gcfvFluctMinus C (tr.lfLeft j) (U 0 j) (tr.uLeft j) (-cartesianBasisVec1)
       else 0).A =
      if i = 0 then gcfvDensityFlux C.ρ₀ (tr.lfLeft j) (U 0 j) (tr.uLeft j) (-cartesianBasisVec1) -
        physMassFlux C.ρ₀ (U 0 j) (-cartesianBasisVec1) else 0 := by
    by_cases hi : i = 0
    · subst hi; simpa using gcdg_face_density_contraction C (tr.lfLeft j) (tr.uLeft j) hdet
        (-cartesianBasisVec1)
    · simp [hi]
  have hfxR : C.ρ₀ * frobeniusInner (U i j).A.cofactor
      (if i = Fin.last N then
        gcfvFluctMinus C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1
       else 0).A =
      if i = Fin.last N then
        gcfvDensityFlux C.ρ₀ (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1 -
          physMassFlux C.ρ₀ (U (Fin.last N) j) cartesianBasisVec1 else 0 := by
    by_cases hi : i = Fin.last N
    · subst hi; simpa using gcdg_face_density_contraction C (tr.lfRight j) (tr.uRight j) hdet
        cartesianBasisVec1
    · simp [hi]
  have hfyB : C.ρ₀ * frobeniusInner (U i j).A.cofactor
      (if j = 0 then gcfvFluctMinus C (tr.lfBottom i) (U i 0) (tr.uBottom i) (-cartesianBasisVec2)
       else 0).A =
      if j = 0 then
        gcfvDensityFlux C.ρ₀ (tr.lfBottom i) (U i 0) (tr.uBottom i) (-cartesianBasisVec2) -
          physMassFlux C.ρ₀ (U i 0) (-cartesianBasisVec2) else 0 := by
    by_cases hj : j = 0
    · subst hj; simpa using gcdg_face_density_contraction C (tr.lfBottom i) (tr.uBottom i) hdet
        (-cartesianBasisVec2)
    · simp [hj]
  have hfyT : C.ρ₀ * frobeniusInner (U i j).A.cofactor
      (if j = Fin.last N then
        gcfvFluctMinus C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2
       else 0).A =
      if j = Fin.last N then
        gcfvDensityFlux C.ρ₀ (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2 -
          physMassFlux C.ρ₀ (U i (Fin.last N)) cartesianBasisVec2 else 0 := by
    by_cases hj : j = Fin.last N
    · subst hj; simpa using gcdg_face_density_contraction C (tr.lfTop i) (tr.uTop i) hdet
        cartesianBasisVec2
    · simp [hj]
  linear_combination hx + hy + (K.lambdaX / gllRefWeights N i) * (hfxL + hfxR) +
    (K.lambdaY / gllRefWeights N j) * (hfyB + hfyT)

/-- Cofactor contraction of the full right-hand side `gcdgRHS` under an isochoric source
`w : S_A = 0`. -/
theorem gcdgRHS_A_contraction {C : GPRClosure} (hiso : IsIsochoricSource C.sourceA)
    (K : CartesianElement2D) (N : ℕ) (tr : ElementFaceTraces N)
    (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) (i j : Fin (N + 1))
    (hdet : (U i j).A.det ≠ 0) :
    C.ρ₀ * frobeniusInner (U i j).A.cofactor (gcdgRHS C K N tr U i j).A =
      gcdgDensitySpatialOp C.ρ₀ K N tr U i j := by
  rw [gcdgRHS_def, ReducedGPRState.add_A, GPRClosure.sourceU_A, frobeniusInner_add_right,
    hiso (U i j), add_zero]
  exact gcdgSpatialOp_A_contraction C K N tr U i j hdet

/-- Standard split-form DGSEM conservative `Y`-block expression for `(gcdgRHS C K N tr U i j).Y`,
using `D^{\mathrm{SBP}} \mathbf{1} = 0` to eliminate `-f_Y(U_{ij})` from the volume sums and
expressing the face simultaneous approximation terms via `gcfvYFlux - physFluxY`. -/
theorem gcdgRHS_Y_eq (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (i j : Fin (N + 1)) :
    (gcdgRHS C K N tr U i j).Y =
      -((2 * K.lambdaX) • (∑ m : Fin (N + 1),
            gllDiffMatrix N i m • centralYFlux C (U i j) (U m j) cartesianBasisVec1) +
        (2 * K.lambdaY) • (∑ m : Fin (N + 1),
            gllDiffMatrix N j m • centralYFlux C (U i j) (U i m) cartesianBasisVec2) +
        (K.lambdaX / gllRefWeights N i) •
          ((if i = 0 then gcfvYFlux C (tr.lfLeft j) (U 0 j) (tr.uLeft j) (-cartesianBasisVec1) -
              C.physFluxY (U 0 j) (-cartesianBasisVec1) else 0) +
           (if i = Fin.last N then
              gcfvYFlux C (tr.lfRight j) (U (Fin.last N) j) (tr.uRight j) cartesianBasisVec1 -
                C.physFluxY (U (Fin.last N) j) cartesianBasisVec1 else 0)) +
        (K.lambdaY / gllRefWeights N j) •
          ((if j = 0 then gcfvYFlux C (tr.lfBottom i) (U i 0) (tr.uBottom i) (-cartesianBasisVec2) -
              C.physFluxY (U i 0) (-cartesianBasisVec2) else 0) +
           (if j = Fin.last N then
              gcfvYFlux C (tr.lfTop i) (U i (Fin.last N)) (tr.uTop i) cartesianBasisVec2 -
                C.physFluxY (U i (Fin.last N)) cartesianBasisVec2 else 0))) := by
  rw [gcdgRHS_def, GPRClosure.sourceU_def, ReducedGPRState.add_Y, add_zero, gcdgSpatialOp_def]
  simp only [ReducedGPRState.neg_Y, ReducedGPRState.add_Y, ReducedGPRState.smul_Y,
    ReducedGPRState.sum_Y]
  congr 1
  have h1D : ∀ (k : Fin (N + 1)) (u : Fin (N + 1) → ReducedGPRState) (n : Fin 3 → ℝ),
      (∑ m : Fin (N + 1), gllDiffMatrix N k m • (gcVolumePairMinus C (U i j) (u m) n).Y) =
      ∑ m : Fin (N + 1), gllDiffMatrix N k m • centralYFlux C (U i j) (u m) n := by
    intro k u n
    have hterm : ∀ m : Fin (N + 1),
        gllDiffMatrix N k m • (gcVolumePairMinus C (U i j) (u m) n).Y =
          gllDiffMatrix N k m • centralYFlux C (U i j) (u m) n -
            gllDiffMatrix N k m • C.physFluxY (U i j) n := fun m ↦ by
      rw [gcVolumePairMinus_def, smul_sub]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_gllDiffMatrix_row N k,
      zero_smul, sub_zero]
  rw [h1D i (fun m ↦ U m j) cartesianBasisVec1, h1D j (fun m ↦ U i m) cartesianBasisVec2]
  congr 1
  · congr 1; congr 2 <;> (split_ifs <;> simp [gcfvFluctMinus_Y_eq])
  · congr 2 <;> (split_ifs <;> simp [gcfvFluctMinus_Y_eq])

/-- **GC-DG determinant companion law**: on an affine Cartesian element `K`, under the isochoric
source condition `w : S_A = 0` (`IsIsochoricSource C.sourceA`) and nonsingular nodal distortion
`\det A_{ij}^K(t) ≠ 0`, any nodal trajectory `t ↦ U t` whose distortion block satisfies the
high-order `GC-DG` ODE `dA_{ij}^K/dt = (gcdgRHS C K N (tr t) (U t) i j).A` at `t` induces the
exact nodal discrete density conservation law
`d\rho_{ij}^K/dt + 2 \lambda_{K,x} \sum_m D^{\mathrm{SBP}}_{im} F_\rho^0(U_{ij}^K, U_{mj}^K; e_1) +
2 \lambda_{K,y} \sum_m D^{\mathrm{SBP}}_{jm} F_\rho^0(U_{ij}^K, U_{im}^K; e_2) +
\mathcal{B}_{\rho,ij}^K = 0`
in both `HasDerivAt` and `deriv` forms, together with the exact algebraic contraction identity. -/
theorem thm_GC_DG_compatibility {C : GPRClosure} (hiso : IsIsochoricSource C.sourceA)
    (K : CartesianElement2D) (N : ℕ) (tr : ℝ → ElementFaceTraces N)
    (U : ℝ → Fin (N + 1) → Fin (N + 1) → ReducedGPRState) {t : ℝ} (i j : Fin (N + 1))
    (hdet : (U t i j).A.det ≠ 0)
    (hA_deriv : ∀ r s : Fin 3,
      HasDerivAt (fun τ ↦ (U τ i j).A r s) ((gcdgRHS C K N (tr t) (U t) i j).A r s) t) :
    HasDerivAt (fun τ ↦ recoveredDensity C.ρ₀ (U τ i j))
      (gcdgDensitySpatialOp C.ρ₀ K N (tr t) (U t) i j) t ∧
    deriv (fun τ ↦ recoveredDensity C.ρ₀ (U τ i j)) t +
        2 * K.lambdaX * (∑ m : Fin (N + 1),
            gllDiffMatrix N i m * centralMassFlux C.ρ₀ (U t i j) (U t m j) cartesianBasisVec1) +
        2 * K.lambdaY * (∑ m : Fin (N + 1),
            gllDiffMatrix N j m * centralMassFlux C.ρ₀ (U t i j) (U t i m) cartesianBasisVec2) +
        gcdgDensitySAT C.ρ₀ K N (tr t) (U t) i j = 0 ∧
    C.ρ₀ * frobeniusInner (U t i j).A.cofactor (gcdgRHS C K N (tr t) (U t) i j).A =
      gcdgDensitySpatialOp C.ρ₀ K N (tr t) (U t) i j := by
  have hcontr := gcdgRHS_A_contraction hiso K N (tr t) (U t) i j hdet
  have hdet_deriv : HasDerivAt (fun τ ↦ (U τ i j).A.det)
      (frobeniusInner (U t i j).A.cofactor (gcdgRHS C K N (tr t) (U t) i j).A) t :=
    hasDerivAt_det hA_deriv
  have hρ_deriv : HasDerivAt (fun τ ↦ recoveredDensity C.ρ₀ (U τ i j))
      (gcdgDensitySpatialOp C.ρ₀ K N (tr t) (U t) i j) t := by
    have hmul := hdet_deriv.const_mul C.ρ₀; rw [hcontr] at hmul; exact hmul
  refine ⟨hρ_deriv, ?_, hcontr⟩
  rw [hρ_deriv.deriv, gcdgDensitySpatialOp_def]; ring

/-- Constant-state vanishing of the strong-form `GC-DG` spatial operator `gcdgSpatialOp`. -/
theorem gcdgSpatialOp_const_state (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (U₀ : ReducedGPRState) (hU : ∀ p q, U p q = U₀)
    (hL : ∀ q, tr.uLeft q = U₀) (hR : ∀ q, tr.uRight q = U₀)
    (hB : ∀ p, tr.uBottom p = U₀) (hT : ∀ p, tr.uTop p = U₀)
    (i j : Fin (N + 1)) :
    gcdgSpatialOp C K N tr U i j = 0 := by
  rw [gcdgSpatialOp_def]; simp [hU, hL, hR, hB, hT]

/-- Constant-state preservation of `gcdgRHS` in the absence of relaxation sources
(`S_U(U₀) = 0`). -/
theorem gcdgRHS_const_state (C : GPRClosure) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (U₀ : ReducedGPRState) (hU : ∀ p q, U p q = U₀)
    (hL : ∀ q, tr.uLeft q = U₀) (hR : ∀ q, tr.uRight q = U₀)
    (hB : ∀ p, tr.uBottom p = U₀) (hT : ∀ p, tr.uTop p = U₀)
    (hsrc : C.sourceU U₀ = 0) (i j : Fin (N + 1)) :
    gcdgRHS C K N tr U i j = 0 := by
  rw [gcdgRHS_def, gcdgSpatialOp_const_state C K N tr U U₀ hU hL hR hB hT i j, hU i j, hsrc,
    add_zero]

end StrongFormGCDG

/-! ### 3. Oriented Element Faces and Outward Boundary Mass Flux -/

section OrientedElementFaces

/-- Orientation identity `\widehat F_Y(U_L, U_R; -n) = -\widehat F_Y(U_R, U_L; n)`. -/
theorem gcfvYFlux_neg_normal_eq (C : GPRClosure) (lf : ℝ) (UL UR : ReducedGPRState)
    (n : Fin 3 → ℝ) : gcfvYFlux C lf UL UR (-n) = -gcfvYFlux C lf UR UL n := by
  rw [gcfvYFlux_def, gcfvYFlux_def, centralYFlux_neg_normal, centralYFlux_swap]
  ext <;> simp <;> ring

/-- Orientation identity `\widehat F_\rho(U_L, U_R; -n) = -\widehat F_\rho(U_R, U_L; n)`. -/
theorem gcfvDensityFlux_neg_normal_eq (ρ₀ lf : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    gcfvDensityFlux ρ₀ lf UL UR (-n) = -gcfvDensityFlux ρ₀ lf UR UL n := by
  rw [gcfvDensityFlux_def, gcfvDensityFlux_def, centralMassFlux_eq_rho0_mul_targetDetFlux,
    centralMassFlux_eq_rho0_mul_targetDetFlux, targetDetFlux_neg_normal, targetDetFlux_swap]
  ring

/-- Oddness `f_\rho(U; -n) = -f_\rho(U; n)` of the physical normal mass flux. -/
@[simp]
theorem physMassFlux_neg_normal (ρ₀ : ℝ) (U : ReducedGPRState) (n : Fin 3 → ℝ) :
    physMassFlux ρ₀ U (-n) = -physMassFlux ρ₀ U n := by
  rw [physMassFlux_def, physMassFlux_def, dotProduct_neg, mul_neg]

/-- Oddness `centralMassFlux ρ₀ UL UR (-n) = -centralMassFlux ρ₀ UL UR n`. -/
@[simp]
theorem centralMassFlux_neg_normal (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    centralMassFlux ρ₀ UL UR (-n) = -centralMassFlux ρ₀ UL UR n := by
  rw [centralMassFlux_def, centralMassFlux_def, arithAvg_def, arithAvg_def,
    physMassFlux_neg_normal, physMassFlux_neg_normal]; ring

/-- Symmetry `centralMassFlux ρ₀ UR UL n = centralMassFlux ρ₀ UL UR n`. -/
theorem centralMassFlux_swap (ρ₀ : ℝ) (UL UR : ReducedGPRState) (n : Fin 3 → ℝ) :
    centralMassFlux ρ₀ UR UL n = centralMassFlux ρ₀ UL UR n := by
  rw [centralMassFlux_def, centralMassFlux_def, arithAvg_def, arithAvg_def, add_comm]

/-- The four oriented boundary sides of a two-dimensional Cartesian element. -/
inductive RectFace2D where
  /-- Left vertical face (`\xi_1 = -1`, outward normal `-e_1`). -/
  | left
  /-- Right vertical face (`\xi_1 = +1`, outward normal `+e_1`). -/
  | right
  /-- Bottom horizontal face (`\xi_2 = -1`, outward normal `-e_2`). -/
  | bottom
  /-- Top horizontal face (`\xi_2 = +1`, outward normal `+e_2`). -/
  | top
  deriving DecidableEq, Repr

namespace RectFace2D

/-- Canonical `Fintype` enumeration of `RectFace2D`. -/
instance : Fintype RectFace2D where
  elems := {.left, .right, .bottom, .top}
  complete x := by cases x <;> simp

/-- Outward unit normal vector on side `s : RectFace2D`. -/
def outwardNormal : RectFace2D → (Fin 3 → ℝ)
  | .left => -cartesianBasisVec1
  | .right => cartesianBasisVec1
  | .bottom => -cartesianBasisVec2
  | .top => cartesianBasisVec2

/-- Definitional equation for `RectFace2D.outwardNormal`. -/
theorem outwardNormal_def (s : RectFace2D) :
    s.outwardNormal =
      match s with
      | .left => -cartesianBasisVec1
      | .right => cartesianBasisVec1
      | .bottom => -cartesianBasisVec2
      | .top => cartesianBasisVec2 := rfl

end RectFace2D

/-- Face Jacobian `J_f` on side `s : RectFace2D` of a Cartesian element `K`. -/
noncomputable def CartesianElement2D.faceJac (K : CartesianElement2D) : RectFace2D → ℝ
  | .left => K.faceJacX
  | .right => K.faceJacX
  | .bottom => K.faceJacY
  | .top => K.faceJacY

/-- Definitional equation for `CartesianElement2D.faceJac`. -/
theorem CartesianElement2D.faceJac_def (K : CartesianElement2D) (s : RectFace2D) :
    K.faceJac s =
      match s with
      | .left => K.faceJacX
      | .right => K.faceJacX
      | .bottom => K.faceJacY
      | .top => K.faceJacY := rfl

/-- Interior nodal trace of `U` along face `s : RectFace2D` at 1D face node `q : Fin (N + 1)`. -/
def nodalFaceTrace {N : ℕ} (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) :
    RectFace2D → Fin (N + 1) → ReducedGPRState
  | .left, q => U 0 q
  | .right, q => U (Fin.last N) q
  | .bottom, q => U q 0
  | .top, q => U q (Fin.last N)

/-- Definitional equation for `nodalFaceTrace`. -/
theorem nodalFaceTrace_def {N : ℕ} (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState)
    (s : RectFace2D) (q : Fin (N + 1)) :
    nodalFaceTrace U s q =
      match s with
      | .left => U 0 q
      | .right => U (Fin.last N) q
      | .bottom => U q 0
      | .top => U q (Fin.last N) := by cases s <;> rfl

/-- External face state on side `s : RectFace2D` at 1D face node `q : Fin (N + 1)`. -/
def ElementFaceTraces.extState {N : ℕ} (tr : ElementFaceTraces N) :
    RectFace2D → Fin (N + 1) → ReducedGPRState
  | .left, q => tr.uLeft q
  | .right, q => tr.uRight q
  | .bottom, q => tr.uBottom q
  | .top, q => tr.uTop q

/-- Definitional equation for `ElementFaceTraces.extState`. -/
theorem ElementFaceTraces.extState_def {N : ℕ} (tr : ElementFaceTraces N)
    (s : RectFace2D) (q : Fin (N + 1)) :
    tr.extState s q =
      match s with
      | .left => tr.uLeft q
      | .right => tr.uRight q
      | .bottom => tr.uBottom q
      | .top => tr.uTop q := by cases s <;> rfl

/-- Face LF dissipation speed on side `s : RectFace2D` at 1D face node `q : Fin (N + 1)`. -/
def ElementFaceTraces.faceLF {N : ℕ} (tr : ElementFaceTraces N) : RectFace2D → Fin (N + 1) → ℝ
  | .left, q => tr.lfLeft q
  | .right, q => tr.lfRight q
  | .bottom, q => tr.lfBottom q
  | .top, q => tr.lfTop q

/-- Definitional equation for `ElementFaceTraces.faceLF`. -/
theorem ElementFaceTraces.faceLF_def {N : ℕ} (tr : ElementFaceTraces N)
    (s : RectFace2D) (q : Fin (N + 1)) :
    tr.faceLF s q =
      match s with
      | .left => tr.lfLeft q
      | .right => tr.lfRight q
      | .bottom => tr.lfBottom q
      | .top => tr.lfTop q := by cases s <;> rfl

/-- Total outward boundary mass flux `\sum_{f \subset \partial K} J_f \sum_{q=0}^N \omega_q
\widehat F_{\rho,fq}^{K,\mathrm{out}}` of element `K`. -/
noncomputable def elementOutwardMassFlux (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) : ℝ :=
  ∑ s : RectFace2D, K.faceJac s * ∑ q : Fin (N + 1), gllRefWeights N q *
    gcfvDensityFlux ρ₀ (tr.faceLF s q) (nodalFaceTrace U s q) (tr.extState s q) s.outwardNormal

/-- Definitional equation for `elementOutwardMassFlux`. -/
theorem elementOutwardMassFlux_def (ρ₀ : ℝ) (K : CartesianElement2D) (N : ℕ)
    (tr : ElementFaceTraces N) (U : Fin (N + 1) → Fin (N + 1) → ReducedGPRState) :
    elementOutwardMassFlux ρ₀ K N tr U =
      ∑ s : RectFace2D, K.faceJac s * ∑ q : Fin (N + 1), gllRefWeights N q *
        gcfvDensityFlux ρ₀ (tr.faceLF s q) (nodalFaceTrace U s q) (tr.extState s q)
          s.outwardNormal := rfl

/-- **SBP volume-mass telescoping identity**: for `1 ≤ N`, twice the stiffness-weighted symmetric
central mass flux sum telescopes to `f_\rho(u_N; n) - f_\rho(u_0; n)`. -/
theorem gcdg_sbp_mass_telescope (ρ₀ : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (u : Fin (N + 1) → ReducedGPRState) (n : Fin 3 → ℝ) :
    2 * (∑ i : Fin (N + 1), ∑ m : Fin (N + 1),
        sbpStiffness N i m * centralMassFlux ρ₀ (u i) (u m) n) =
      physMassFlux ρ₀ (u (Fin.last N)) n - physMassFlux ρ₀ (u 0) n :=
  sum_two_mul_sbpStiffness_symm hN (fun a b ↦ centralMassFlux_swap ρ₀ b a n)
    (fun a ↦ centralMassFlux_self ρ₀ a n) u

end OrientedElementFaces

end Papers.arxiv_2610_34755
