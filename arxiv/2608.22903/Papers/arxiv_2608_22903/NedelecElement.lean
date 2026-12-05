module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, "A Fully Matrix-Free Three-Grid
   Preconditioner for the Time-Harmonic Maxwell Equations at Extreme Scale", arXiv:2608.22903
   (v1), https://arxiv.org/abs/2608.22903v1. Original paper copyright (c) 2026 Shubin Fu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lowest-Order N\'ed\'elec Discretization on Reference and Physical Hexahedra

This module formalizes the lowest-order first-family N\'ed\'elec hexahedral finite element space,
its twelve canonical oriented edge degrees of freedom, Ciarlet unisolvence, covariant Piola
moment invariance, and edge-average coordinate scaling under standard Lean axioms.

## Main declarations

* Reference cube and 1D nodal polynomials: `CubeEdge`, `card_cubeEdge`, `refCube`, `signNode`,
  `lagrange1D`, `lagrange1D_signNode`, `lagrange1D_zero_add_one`, `hasDerivAt_lagrange1D`.
* Tensor-product polynomial spaces and lowest-order N\'ed\'elec space: `MemQPoly`,
  `nedelecLocalSubmodule`, `refEdgeCurve`, `refEdgeMoment`, `refNedelecScaledBasis`,
  `refNedelecDualBasis`, `refEdgeMoment_refNedelecDualBasis`, `nedelecDofEquiv`,
  `finrank_nedelecLocalSubmodule`.
* Covariant Piola map and edge-average coordinates: `covariantPiola`, `affineEdgeLength`,
  `affineEdgeMoment`, `affineEdgeMoment_eq_arcLength_integral`,
  `affineEdgeMoment_covariantPiola`, `cubeScaledBasis`, `cubeScaledBasis_comp_affine`,
  `sum_edgeAverage_coords_eq`.

## Source correspondence

Corresponds to `maxwell3g.tex`, Sections 2.4--2.5:
* `\label{eq:nedelec-local-space}`: `MemQPoly`, `nedelecLocalSubmodule`,
  `finrank_nedelecLocalSubmodule`.
* `\label{eq:nedelec-edge-dof}`: `refEdgeCurve`, `refEdgeMoment`, `refNedelecScaledBasis`,
  `refNedelecDualBasis`, `refEdgeMoment_refNedelecDualBasis`, `nedelecDofEquiv`.
* `\label{eq:nedelec-covariant-map}`: `covariantPiola`, `affineEdgeLength`, `affineEdgeMoment`,
  `affineEdgeMoment_eq_arcLength_integral`, `affineEdgeMoment_covariantPiola`.
* `\label{eq:edge-average-coordinates}`: `cubeScaledBasis`, `cubeScaledBasis_comp_affine`,
  `sum_edgeAverage_coords_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_22903

open Electromagnetism Matrix MeasureTheory Set
open scoped Matrix

/-! ### Reference Cube, Edge Indexing, and One-Dimensional Nodal Basis -/

section ReferenceCubeAndLagrange1D

/-- Index type for the twelve oriented edges of a hexahedral cell: `e = (r, α, β)` consists of
edge direction `r : Fin 3` and transverse vertex bits `α, β : Fin 2`. -/
abbrev CubeEdge : Type := Fin 3 × Fin 2 × Fin 2

/-- A hexahedral cell has twelve canonical oriented edges. -/
theorem card_cubeEdge : Fintype.card CubeEdge = 12 := by decide

/-- Open reference cube $\widehat{K} = (-1, 1)^3 \subseteq \mathbb{R}^3$. -/
def refCube : Set Vec3R := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (-1 : ℝ) 1

lemma refCube_def : refCube = Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (-1 : ℝ) 1 := rfl

@[simp, grind =]
lemma mem_refCube_iff {x : Vec3R} : x ∈ refCube ↔ ∀ i : Fin 3, -1 < x i ∧ x i < 1 := by
  simp [refCube]

/-- The origin belongs to the open reference cube $\widehat{K}$. -/
theorem zero_mem_refCube : (0 : Vec3R) ∈ refCube := by
  simp [mem_refCube_iff]

/-- Nonemptiness of the open reference cube $\widehat{K}$. -/
theorem refCube_nonempty : refCube.Nonempty := ⟨0, zero_mem_refCube⟩

/-- Endpoint sign coordinates $\{-1, +1\}$ indexed by `Fin 2`. -/
def signNode (β : Fin 2) : ℝ := if β = 0 then -1 else 1

lemma signNode_def (β : Fin 2) : signNode β = if β = 0 then -1 else 1 := rfl

@[simp, grind =] lemma signNode_zero : signNode 0 = -1 := rfl
@[simp, grind =] lemma signNode_one : signNode 1 = 1 := rfl
@[simp] lemma signNode_sq (β : Fin 2) : signNode β ^ 2 = 1 := by fin_cases β <;> norm_num

/-- One-dimensional affine Lagrange nodal functions $L_0(t) = (1 - t)/2$ and
$L_1(t) = (1 + t)/2$ on $[-1, 1]$. -/
noncomputable def lagrange1D (α : Fin 2) (t : ℝ) : ℝ :=
  if α = 0 then (1 - t) / 2 else (1 + t) / 2

lemma lagrange1D_def (α : Fin 2) (t : ℝ) :
    lagrange1D α t = if α = 0 then (1 - t) / 2 else (1 + t) / 2 := rfl

@[simp, grind =] lemma lagrange1D_zero (t : ℝ) : lagrange1D 0 t = (1 - t) / 2 := rfl
@[simp, grind =] lemma lagrange1D_one (t : ℝ) : lagrange1D 1 t = (1 + t) / 2 := rfl

/-- Kronecker delta property $L_\alpha(\xi_\beta) = \delta_{\alpha\beta}$ at $\xi_\beta = \pm 1$. -/
@[simp]
theorem lagrange1D_signNode (α β : Fin 2) :
    lagrange1D α (signNode β) = if α = β then 1 else 0 := by
  fin_cases α <;> fin_cases β <;> norm_num [lagrange1D, signNode]

/-- Partition of unity $L_0(t) + L_1(t) = 1$. -/
theorem lagrange1D_zero_add_one (t : ℝ) : lagrange1D 0 t + lagrange1D 1 t = 1 := by
  simp only [lagrange1D_zero, lagrange1D_one]; ring

/-- First-moment reconstruction $(-1) L_0(t) + 1 \cdot L_1(t) = t$. -/
theorem signNode_mul_lagrange1D_sum (t : ℝ) :
    signNode 0 * lagrange1D 0 t + signNode 1 * lagrange1D 1 t = t := by
  simp only [signNode_zero, signNode_one, lagrange1D_zero, lagrange1D_one]; ring

private lemma pow_eq_sum_lagrange1D {k : ℕ} (hk : k ≤ 1) (t : ℝ) :
    t ^ k = ∑ α : Fin 2, signNode α ^ k * lagrange1D α t := by
  interval_cases k
  · simp [Fin.sum_univ_two, lagrange1D]; ring
  · simp [Fin.sum_univ_two, signNode, lagrange1D]; ring

/-- Exact derivative $L_0'(t) = -1/2$, $L_1'(t) = 1/2$. -/
theorem hasDerivAt_lagrange1D (α : Fin 2) (t : ℝ) :
    HasDerivAt (lagrange1D α) (if α = 0 then -1 / 2 else 1 / 2) t := by
  fin_cases α
  · have h : HasDerivAt (fun x : ℝ ↦ (1 - x) / 2) (-1 / 2) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const (2 : ℝ)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [lagrange1D_zero])
  · have h : HasDerivAt (fun x : ℝ ↦ (1 + x) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div_const (2 : ℝ)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [lagrange1D_one])

/-- Integral of each 1D Lagrange basis function over $[-1, 1]$ equals $1$. -/
@[simp]
theorem integral_lagrange1D (α : Fin 2) : ∫ s in (-1 : ℝ)..1, lagrange1D α s = 1 := by
  fin_cases α
  · have hderiv : ∀ s ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (t - t ^ 2 / 2) / 2) ((1 - s) / 2) s := fun s _ ↦ by
      have h1 := ((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).div_const 2
      exact h1.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - s) / 2) volume (-1) 1 :=
      ((continuous_const.sub continuous_id).div_const 2).intervalIntegrable _ _
    simp only [Fin.zero_eta, lagrange1D_zero]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num
  · have hderiv : ∀ s ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (t + t ^ 2 / 2) / 2) ((1 + s) / 2) s := fun s _ ↦ by
      have h1 := ((hasDerivAt_id s).add ((hasDerivAt_pow 2 s).div_const 2)).div_const 2
      exact h1.congr_deriv (by ring)
    have hint : IntervalIntegrable (fun s : ℝ ↦ (1 + s) / 2) volume (-1) 1 :=
      ((continuous_const.add continuous_id).div_const 2).intervalIntegrable _ _
    simp only [Fin.mk_one, lagrange1D_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; norm_num

end ReferenceCubeAndLagrange1D

/-! ### Tensor-Product Polynomial Spaces $Q_{a,b,c}$ and Reference N\'ed\'elec Element -/

section NedelecReferenceSpace

/-- Tensor-product polynomial space predicate $p \in Q_{a,b,c}$: $p$ is the evaluation of a
three-variable real polynomial of coordinatewise degrees at most $(a, b, c)$. -/
def MemQPoly (a b c : ℕ) (p : Vec3R → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin 3) ℝ,
    P.degreeOf 0 ≤ a ∧ P.degreeOf 1 ≤ b ∧ P.degreeOf 2 ≤ c ∧
      ∀ x : Vec3R, p x = MvPolynomial.eval x P

lemma memQPoly_def (a b c : ℕ) (p : Vec3R → ℝ) :
    MemQPoly a b c p ↔
      ∃ P : MvPolynomial (Fin 3) ℝ,
        P.degreeOf 0 ≤ a ∧ P.degreeOf 1 ≤ b ∧ P.degreeOf 2 ≤ c ∧
          ∀ x : Vec3R, p x = MvPolynomial.eval x P := Iff.rfl

@[simp, grind =]
lemma memQPoly_iff {a b c : ℕ} {p : Vec3R → ℝ} :
    MemQPoly a b c p ↔
      ∃ P : MvPolynomial (Fin 3) ℝ,
        P.degreeOf 0 ≤ a ∧ P.degreeOf 1 ≤ b ∧ P.degreeOf 2 ≤ c ∧
          ∀ x : Vec3R, p x = MvPolynomial.eval x P := Iff.rfl

/-- The zero function belongs to $Q_{a,b,c}$ for all degree bounds $(a, b, c)$. -/
theorem memQPoly_zero (a b c : ℕ) : MemQPoly a b c 0 :=
  ⟨0, by simp, by simp, by simp, fun _ ↦ by simp⟩

/-- Every constant scalar function belongs to $Q_{a,b,c}$. -/
theorem memQPoly_const (a b c : ℕ) (k : ℝ) : MemQPoly a b c (fun _ ↦ k) :=
  ⟨MvPolynomial.C k, by simp, by simp, by simp, fun _ ↦ by simp⟩

/-- Closure of $Q_{a,b,c}$ under pointwise addition. -/
theorem MemQPoly.add {a b c : ℕ} {p q : Vec3R → ℝ}
    (hp : MemQPoly a b c p) (hq : MemQPoly a b c q) : MemQPoly a b c (p + q) := by
  rcases hp with ⟨P, hP0, hP1, hP2, hPeval⟩
  rcases hq with ⟨Q, hQ0, hQ1, hQ2, hQeval⟩
  refine ⟨P + Q,
    (MvPolynomial.degreeOf_add_le 0 P Q).trans (max_le hP0 hQ0),
    (MvPolynomial.degreeOf_add_le 1 P Q).trans (max_le hP1 hQ1),
    (MvPolynomial.degreeOf_add_le 2 P Q).trans (max_le hP2 hQ2),
    fun x ↦ ?_⟩
  simp [Pi.add_apply, hPeval x, hQeval x]

/-- Closure of $Q_{a,b,c}$ under real scalar multiplication. -/
theorem MemQPoly.smul {a b c : ℕ} (r : ℝ) {p : Vec3R → ℝ} (hp : MemQPoly a b c p) :
    MemQPoly a b c (r • p) := by
  rcases hp with ⟨P, hP0, hP1, hP2, hPeval⟩
  refine ⟨MvPolynomial.C r * P, ?_, ?_, ?_, fun x ↦ ?_⟩
  · exact (MvPolynomial.degreeOf_mul_le 0 _ P).trans (by simpa using hP0)
  · exact (MvPolynomial.degreeOf_mul_le 1 _ P).trans (by simpa using hP1)
  · exact (MvPolynomial.degreeOf_mul_le 2 _ P).trans (by simpa using hP2)
  · simp [Pi.smul_apply, hPeval x]

private noncomputable def lagrangeMvPoly (α : Fin 2) (j : Fin 3) : MvPolynomial (Fin 3) ℝ :=
  if α = 0 then
    MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.C 1 + MvPolynomial.C (-1) * MvPolynomial.X j)
  else MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.C 1 + MvPolynomial.X j)

private lemma eval_lagrangeMvPoly (α : Fin 2) (j : Fin 3) (x : Vec3R) :
    MvPolynomial.eval x (lagrangeMvPoly α j) = lagrange1D α (x j) := by
  fin_cases α <;> simp [lagrangeMvPoly, lagrange1D] <;> ring

private lemma degreeOf_lagrangeMvPoly_le (α : Fin 2) (i j : Fin 3) :
    (lagrangeMvPoly α j).degreeOf i ≤ if i = j then 1 else 0 := by
  fin_cases α
  · simp only [Fin.zero_eta, lagrangeMvPoly, ↓reduceIte]
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    simp [MvPolynomial.degreeOf_X]
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    have hdef : lagrangeMvPoly 1 j =
        MvPolynomial.C (1 / 2 : ℝ) * (MvPolynomial.C 1 + MvPolynomial.X j) := by
      simp [lagrangeMvPoly, hne]
    simp only [Fin.mk_one, hdef]
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, zero_add]
    refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le (by simp) ?_)
    simp [MvPolynomial.degreeOf_X]

/-- Lowest-order first-family N\'ed\'elec reference polynomial space
$\widehat{V} = Q_{0,1,1} e_x \oplus Q_{1,0,1} e_y \oplus Q_{1,1,0} e_z$. -/
def nedelecLocalSubmodule : Submodule ℝ (Vec3R → Vec3R) where
  carrier := {v |
    MemQPoly 0 1 1 (fun x ↦ v x 0) ∧
    MemQPoly 1 0 1 (fun x ↦ v x 1) ∧
    MemQPoly 1 1 0 (fun x ↦ v x 2)}
  zero_mem' := ⟨memQPoly_zero 0 1 1, memQPoly_zero 1 0 1, memQPoly_zero 1 1 0⟩
  add_mem' hu hv := ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, hu.2.2.add hv.2.2⟩
  smul_mem' r _ hv := ⟨hv.1.smul r, hv.2.1.smul r, hv.2.2.smul r⟩

@[simp, grind =]
lemma mem_nedelecLocalSubmodule {v : Vec3R → Vec3R} :
    v ∈ nedelecLocalSubmodule ↔
      MemQPoly 0 1 1 (fun x ↦ v x 0) ∧
      MemQPoly 1 0 1 (fun x ↦ v x 1) ∧
      MemQPoly 1 1 0 (fun x ↦ v x 2) := Iff.rfl

/-- Parametrization $\gamma_e : [-1, 1] \to \mathbb{R}^3$ of reference edge $e = (r, \alpha, \beta)$
oriented along the positive $e_r$ axis. -/
def refEdgeCurve (e : CubeEdge) (s : ℝ) : Vec3R :=
  ![![s, signNode e.2.1, signNode e.2.2],
    ![signNode e.2.1, s, signNode e.2.2],
    ![signNode e.2.1, signNode e.2.2, s]] e.1

lemma refEdgeCurve_def (e : CubeEdge) (s : ℝ) :
    refEdgeCurve e s =
      ![![s, signNode e.2.1, signNode e.2.2],
        ![signNode e.2.1, s, signNode e.2.2],
        ![signNode e.2.1, signNode e.2.2, s]] e.1 := rfl

@[simp, grind =] lemma refEdgeCurve_zero (α β : Fin 2) (s : ℝ) :
    refEdgeCurve (0, α, β) s = ![s, signNode α, signNode β] := rfl
@[simp, grind =] lemma refEdgeCurve_one (α β : Fin 2) (s : ℝ) :
    refEdgeCurve (1, α, β) s = ![signNode α, s, signNode β] := rfl
@[simp, grind =] lemma refEdgeCurve_two (α β : Fin 2) (s : ℝ) :
    refEdgeCurve (2, α, β) s = ![signNode α, signNode β, s] := rfl

/-- Canonical oriented edge degree of freedom
$\ell_e(v) = \int_{-1}^1 v(\gamma_e(s)) \cdot e_r \, ds$ on the reference cube. -/
noncomputable def refEdgeMoment (e : CubeEdge) (v : Vec3R → Vec3R) : ℝ :=
  ∫ s in (-1 : ℝ)..1, v (refEdgeCurve e s) ⬝ᵥ stdBasisR e.1

lemma refEdgeMoment_def (e : CubeEdge) (v : Vec3R → Vec3R) :
    refEdgeMoment e v = ∫ s in (-1 : ℝ)..1, v (refEdgeCurve e s) ⬝ᵥ stdBasisR e.1 := rfl

@[simp] lemma refEdgeMoment_zero (e : CubeEdge) : refEdgeMoment e 0 = 0 := by simp [refEdgeMoment]

lemma refEdgeMoment_smul (e : CubeEdge) (c : ℝ) (v : Vec3R → Vec3R) :
    refEdgeMoment e (c • v) = c * refEdgeMoment e v := by
  simp [refEdgeMoment, dotProduct_comm]

/-- Dimensionless scaled reference edge basis functions $\widehat{\phi}_e$ given by the cyclic
tensor-product families $L_\alpha(\widehat{y}) L_\beta(\widehat{z}) e_x$,
$L_\alpha(\widehat{x}) L_\beta(\widehat{z}) e_y$, and
$L_\alpha(\widehat{x}) L_\beta(\widehat{y}) e_z$. -/
noncomputable def refNedelecScaledBasis (e : CubeEdge) (xh : Vec3R) : Vec3R :=
  ![(lagrange1D e.2.1 (xh 1) * lagrange1D e.2.2 (xh 2)) • stdBasisR 0,
    (lagrange1D e.2.1 (xh 0) * lagrange1D e.2.2 (xh 2)) • stdBasisR 1,
    (lagrange1D e.2.1 (xh 0) * lagrange1D e.2.2 (xh 1)) • stdBasisR 2] e.1

lemma refNedelecScaledBasis_def (e : CubeEdge) (xh : Vec3R) :
    refNedelecScaledBasis e xh =
      ![(lagrange1D e.2.1 (xh 1) * lagrange1D e.2.2 (xh 2)) • stdBasisR 0,
        (lagrange1D e.2.1 (xh 0) * lagrange1D e.2.2 (xh 2)) • stdBasisR 1,
        (lagrange1D e.2.1 (xh 0) * lagrange1D e.2.2 (xh 1)) • stdBasisR 2] e.1 := rfl

@[simp, grind =] lemma refNedelecScaledBasis_zero (α β : Fin 2) (xh : Vec3R) :
    refNedelecScaledBasis (0, α, β) xh =
      (lagrange1D α (xh 1) * lagrange1D β (xh 2)) • stdBasisR 0 := rfl
@[simp, grind =] lemma refNedelecScaledBasis_one (α β : Fin 2) (xh : Vec3R) :
    refNedelecScaledBasis (1, α, β) xh =
      (lagrange1D α (xh 0) * lagrange1D β (xh 2)) • stdBasisR 1 := rfl
@[simp, grind =] lemma refNedelecScaledBasis_two (α β : Fin 2) (xh : Vec3R) :
    refNedelecScaledBasis (2, α, β) xh =
      (lagrange1D α (xh 0) * lagrange1D β (xh 1)) • stdBasisR 2 := rfl

/-- Canonical reference basis $\widehat{\psi}_e = \frac{1}{2} \widehat{\phi}_e$ dual to the
oriented edge moments $\ell_e$. -/
noncomputable def refNedelecDualBasis (e : CubeEdge) (xh : Vec3R) : Vec3R :=
  (1 / 2 : ℝ) • refNedelecScaledBasis e xh

lemma refNedelecDualBasis_def (e : CubeEdge) (xh : Vec3R) :
    refNedelecDualBasis e xh = (1 / 2 : ℝ) • refNedelecScaledBasis e xh := rfl

@[simp]
lemma two_smul_refNedelecDualBasis (e : CubeEdge) (xh : Vec3R) :
    (2 : ℝ) • refNedelecDualBasis e xh = refNedelecScaledBasis e xh := by
  rw [refNedelecDualBasis, smul_smul]; norm_num

private lemma memQPoly_lagrange_prod_011 (α β : Fin 2) :
    MemQPoly 0 1 1 (fun x : Vec3R ↦ lagrange1D α (x 1) * lagrange1D β (x 2)) := by
  refine ⟨lagrangeMvPoly α 1 * lagrangeMvPoly β 2, ?_, ?_, ?_, fun x ↦ ?_⟩
  · exact (MvPolynomial.degreeOf_mul_le 0 _ _).trans
      (add_le_add (degreeOf_lagrangeMvPoly_le α 0 1) (degreeOf_lagrangeMvPoly_le β 0 2))
  · exact (MvPolynomial.degreeOf_mul_le 1 _ _).trans
      ((add_le_add (degreeOf_lagrangeMvPoly_le α 1 1) (degreeOf_lagrangeMvPoly_le β 1 2)).trans
        (by decide))
  · exact (MvPolynomial.degreeOf_mul_le 2 _ _).trans
      ((add_le_add (degreeOf_lagrangeMvPoly_le α 2 1) (degreeOf_lagrangeMvPoly_le β 2 2)).trans
        (by decide))
  · simp [eval_lagrangeMvPoly]

private lemma memQPoly_lagrange_prod_101 (α β : Fin 2) :
    MemQPoly 1 0 1 (fun x : Vec3R ↦ lagrange1D α (x 0) * lagrange1D β (x 2)) := by
  refine ⟨lagrangeMvPoly α 0 * lagrangeMvPoly β 2, ?_, ?_, ?_, fun x ↦ ?_⟩
  · exact (MvPolynomial.degreeOf_mul_le 0 _ _).trans
      ((add_le_add (degreeOf_lagrangeMvPoly_le α 0 0) (degreeOf_lagrangeMvPoly_le β 0 2)).trans
        (by decide))
  · exact (MvPolynomial.degreeOf_mul_le 1 _ _).trans
      (add_le_add (degreeOf_lagrangeMvPoly_le α 1 0) (degreeOf_lagrangeMvPoly_le β 1 2))
  · exact (MvPolynomial.degreeOf_mul_le 2 _ _).trans
      ((add_le_add (degreeOf_lagrangeMvPoly_le α 2 0) (degreeOf_lagrangeMvPoly_le β 2 2)).trans
        (by decide))
  · simp [eval_lagrangeMvPoly]

private lemma memQPoly_lagrange_prod_110 (α β : Fin 2) :
    MemQPoly 1 1 0 (fun x : Vec3R ↦ lagrange1D α (x 0) * lagrange1D β (x 1)) := by
  refine ⟨lagrangeMvPoly α 0 * lagrangeMvPoly β 1, ?_, ?_, ?_, fun x ↦ ?_⟩
  · exact (MvPolynomial.degreeOf_mul_le 0 _ _).trans
      ((add_le_add (degreeOf_lagrangeMvPoly_le α 0 0) (degreeOf_lagrangeMvPoly_le β 0 1)).trans
        (by decide))
  · exact (MvPolynomial.degreeOf_mul_le 1 _ _).trans
      ((add_le_add (degreeOf_lagrangeMvPoly_le α 1 0) (degreeOf_lagrangeMvPoly_le β 1 1)).trans
        (by decide))
  · exact (MvPolynomial.degreeOf_mul_le 2 _ _).trans
      (add_le_add (degreeOf_lagrangeMvPoly_le α 2 0) (degreeOf_lagrangeMvPoly_le β 2 1))
  · simp [eval_lagrangeMvPoly]

/-- Every scaled reference basis function belongs to `nedelecLocalSubmodule`. -/
theorem refNedelecScaledBasis_mem_nedelecLocalSubmodule (e : CubeEdge) :
    refNedelecScaledBasis e ∈ nedelecLocalSubmodule := by
  rcases e with ⟨r, α, β⟩
  fin_cases r
  · exact ⟨by simpa [refNedelecScaledBasis] using memQPoly_lagrange_prod_011 α β,
      by simpa [refNedelecScaledBasis] using memQPoly_zero 1 0 1,
      by simpa [refNedelecScaledBasis] using memQPoly_zero 1 1 0⟩
  · exact ⟨by simpa [refNedelecScaledBasis] using memQPoly_zero 0 1 1,
      by simpa [refNedelecScaledBasis] using memQPoly_lagrange_prod_101 α β,
      by simpa [refNedelecScaledBasis] using memQPoly_zero 1 1 0⟩
  · exact ⟨by simpa [refNedelecScaledBasis] using memQPoly_zero 0 1 1,
      by simpa [refNedelecScaledBasis] using memQPoly_zero 1 0 1,
      by simpa [refNedelecScaledBasis] using memQPoly_lagrange_prod_110 α β⟩

/-- Every dual reference basis function belongs to `nedelecLocalSubmodule`. -/
theorem refNedelecDualBasis_mem_nedelecLocalSubmodule (e : CubeEdge) :
    refNedelecDualBasis e ∈ nedelecLocalSubmodule :=
  nedelecLocalSubmodule.smul_mem (1 / 2 : ℝ) (refNedelecScaledBasis_mem_nedelecLocalSubmodule e)

private lemma dotProduct_stdBasisR (v : Vec3R) (r : Fin 3) : v ⬝ᵥ stdBasisR r = v r := by
  fin_cases r <;> simp [dotProduct]

/-- Edge moment evaluation on the scaled reference basis: $\ell_{e'}(\widehat{\phi}_e) =
2 \delta_{e, e'}$. -/
theorem refEdgeMoment_refNedelecScaledBasis (e e' : CubeEdge) :
    refEdgeMoment e' (refNedelecScaledBasis e) = if e = e' then 2 else 0 := by
  rcases e with ⟨r, α, β⟩; rcases e' with ⟨r', α', β'⟩
  rw [refEdgeMoment]
  simp only [dotProduct_stdBasisR]
  fin_cases r <;> fin_cases r' <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, refNedelecScaledBasis_zero,
      refNedelecScaledBasis_one, refNedelecScaledBasis_two, refEdgeCurve_zero, refEdgeCurve_one,
      refEdgeCurve_two, Pi.smul_apply, stdBasisR_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, lagrange1D_signNode, Prod.mk.injEq]
  all_goals try (simp; done)
  all_goals fin_cases α <;> fin_cases α' <;> fin_cases β <;> fin_cases β' <;> norm_num

/-- Kronecker duality $\ell_{e'}(\widehat{\psi}_e) = \delta_{e, e'}$ on the reference cube. -/
@[simp]
theorem refEdgeMoment_refNedelecDualBasis (e e' : CubeEdge) :
    refEdgeMoment e' (refNedelecDualBasis e) = if e = e' then 1 else 0 := by
  change refEdgeMoment e' ((1 / 2 : ℝ) • refNedelecScaledBasis e) = _
  rw [refEdgeMoment_smul, refEdgeMoment_refNedelecScaledBasis]
  split_ifs <;> norm_num

private lemma memQPoly_011_eq_sum_lagrange {p : Vec3R → ℝ} (hp : MemQPoly 0 1 1 p) :
    ∀ x : Vec3R,
      p x = ∑ α : Fin 2, ∑ β : Fin 2,
        p (refEdgeCurve (0, α, β) 0) * (lagrange1D α (x 1) * lagrange1D β (x 2)) ∧
      ∀ α β : Fin 2, ∀ s : ℝ, p (refEdgeCurve (0, α, β) s) = p (refEdgeCurve (0, α, β) 0) := by
  rcases hp with ⟨P, hP0, hP1, hP2, hPeval⟩
  have hconst : ∀ y z s : ℝ,
      MvPolynomial.eval ![s, y, z] P = MvPolynomial.eval ![0, y, z] P := fun y z s ↦ by
    simp only [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m 0 = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 0 hm).trans hP0)
    simp [Fin.prod_univ_three, hm0]
  have hexp : ∀ x : Vec3R,
      MvPolynomial.eval x P = ∑ α : Fin 2, ∑ β : Fin 2,
        MvPolynomial.eval ![0, signNode α, signNode β] P *
          (lagrange1D α (x 1) * lagrange1D β (x 2)) := fun x ↦ by
    have h1 : ∀ m ∈ P.support,
        (∏ i : Fin 3, x i ^ m i) =
          ∑ α : Fin 2, ∑ β : Fin 2,
            (signNode α ^ m 1 * signNode β ^ m 2) *
              (lagrange1D α (x 1) * lagrange1D β (x 2)) := fun m hm ↦ by
      have hm0 : m 0 = 0 :=
        Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 0 hm).trans hP0)
      have hm1 : m 1 ≤ 1 := (MvPolynomial.monomial_le_degreeOf 1 hm).trans hP1
      have hm2 : m 2 ≤ 1 := (MvPolynomial.monomial_le_degreeOf 2 hm).trans hP2
      rw [Fin.prod_univ_three, hm0, pow_zero, one_mul,
        pow_eq_sum_lagrange1D hm1 (x 1), pow_eq_sum_lagrange1D hm2 (x 2)]
      simp [Fin.sum_univ_two]; ring
    rw [MvPolynomial.eval_eq', Finset.sum_congr rfl fun m hm ↦ by rw [h1 m hm]]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [MvPolynomial.eval_eq', Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m 0 = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.monomial_le_degreeOf 0 hm).trans hP0)
    simp [Fin.prod_univ_three, hm0]; ring
  intro x
  refine ⟨?_, fun α β s ↦ ?_⟩
  · rw [hPeval x, hexp x]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hPeval (refEdgeCurve (0, α, β) 0), refEdgeCurve_zero]
  · rw [hPeval, hPeval, refEdgeCurve_zero, refEdgeCurve_zero, hconst]

private lemma memQPoly_101_swap {p : Vec3R → ℝ} (hp : MemQPoly 1 0 1 p) :
    MemQPoly 0 1 1 (fun x ↦ p ![x 1, x 0, x 2]) := by
  rcases hp with ⟨P, hP0, hP1, hP2, hPeval⟩
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  refine ⟨MvPolynomial.rename σ P, ?_, ?_, ?_, fun x ↦ ?_⟩
  · simpa [σ] using (MvPolynomial.degreeOf_rename_of_injective (p := P) σ.injective 1).trans_le hP1
  · simpa [σ] using (MvPolynomial.degreeOf_rename_of_injective (p := P) σ.injective 0).trans_le hP0
  · have h := MvPolynomial.degreeOf_rename_of_injective (p := P) σ.injective 2
    have hs : σ 2 = 2 := by decide
    rw [hs] at h
    exact h.trans_le hP2
  · change p ![x 1, x 0, x 2] = MvPolynomial.eval x (MvPolynomial.rename σ P)
    rw [MvPolynomial.eval_rename, hPeval ![x 1, x 0, x 2]]
    have hvec : ![x 1, x 0, x 2] = x ∘ σ := by
      ext i; fin_cases i <;> rfl
    rw [hvec]

private lemma memQPoly_110_swap {p : Vec3R → ℝ} (hp : MemQPoly 1 1 0 p) :
    MemQPoly 0 1 1 (fun x ↦ p ![x 2, x 1, x 0]) := by
  rcases hp with ⟨P, hP0, hP1, hP2, hPeval⟩
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  refine ⟨MvPolynomial.rename σ P, ?_, ?_, ?_, fun x ↦ ?_⟩
  · simpa [σ] using (MvPolynomial.degreeOf_rename_of_injective (p := P) σ.injective 2).trans_le hP2
  · have h := MvPolynomial.degreeOf_rename_of_injective (p := P) σ.injective 1
    have hs : σ 1 = 1 := by decide
    rw [hs] at h
    exact h.trans_le hP1
  · simpa [σ] using (MvPolynomial.degreeOf_rename_of_injective (p := P) σ.injective 0).trans_le hP0
  · change p ![x 2, x 1, x 0] = MvPolynomial.eval x (MvPolynomial.rename σ P)
    rw [MvPolynomial.eval_rename, hPeval ![x 2, x 1, x 0]]
    have hvec : ![x 2, x 1, x 0] = x ∘ σ := by
      ext i; fin_cases i <;> rfl
    rw [hvec]

/-- Exact basis expansion of every field $v \in \widehat{V}$ in terms of its twelve canonical
edge moments: $v = \sum_e \ell_e(v) \widehat{\psi}_e$. -/
theorem nedelec_basis_expansion {v : Vec3R → Vec3R} (hv : v ∈ nedelecLocalSubmodule) :
    v = ∑ e : CubeEdge, refEdgeMoment e v • refNedelecDualBasis e := by
  rcases hv with ⟨hv0, hv1, hv2⟩
  have h0 := memQPoly_011_eq_sum_lagrange hv0
  have h1 := memQPoly_011_eq_sum_lagrange (memQPoly_101_swap hv1)
  have h2 := memQPoly_011_eq_sum_lagrange (memQPoly_110_swap hv2)
  have hmom0 : ∀ α β : Fin 2, refEdgeMoment (0, α, β) v = 2 * v (refEdgeCurve (0, α, β) 0) 0 := by
    intro α β
    have hc : ∀ s : ℝ, v (refEdgeCurve (0, α, β) s) ⬝ᵥ stdBasisR 0 =
        v (refEdgeCurve (0, α, β) 0) 0 := fun s ↦ by
      rw [dotProduct_stdBasisR, (h0 0).2 α β s]
    simp only [refEdgeMoment, hc, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hmom1 : ∀ α β : Fin 2, refEdgeMoment (1, α, β) v = 2 * v (refEdgeCurve (1, α, β) 0) 1 := by
    intro α β
    have hc : ∀ s : ℝ, v (refEdgeCurve (1, α, β) s) ⬝ᵥ stdBasisR 1 =
        v (refEdgeCurve (1, α, β) 0) 1 := fun s ↦ by
      rw [dotProduct_stdBasisR]
      simpa [refEdgeCurve] using (h1 0).2 α β s
    simp only [refEdgeMoment, hc, intervalIntegral.integral_const, smul_eq_mul]; ring
  have hmom2 : ∀ α β : Fin 2, refEdgeMoment (2, α, β) v = 2 * v (refEdgeCurve (2, α, β) 0) 2 := by
    intro α β
    have hc : ∀ s : ℝ, v (refEdgeCurve (2, α, β) s) ⬝ᵥ stdBasisR 2 =
        v (refEdgeCurve (2, α, β) 0) 2 := fun s ↦ by
      rw [dotProduct_stdBasisR]
      have hs := (h2 0).2 β α s
      have heq1 : (![signNode α, signNode β, s] : Vec3R) =
          ![(![s, signNode β, signNode α] : Vec3R) 2,
            (![s, signNode β, signNode α] : Vec3R) 1,
            (![s, signNode β, signNode α] : Vec3R) 0] := by ext i; fin_cases i <;> rfl
      have heq0 : (![signNode α, signNode β, (0 : ℝ)] : Vec3R) =
          ![(![(0 : ℝ), signNode β, signNode α] : Vec3R) 2,
            (![(0 : ℝ), signNode β, signNode α] : Vec3R) 1,
            (![(0 : ℝ), signNode β, signNode α] : Vec3R) 0] := by ext i; fin_cases i <;> rfl
      rw [refEdgeCurve_two, refEdgeCurve_two, heq1, heq0]; exact hs
    simp only [refEdgeMoment, hc, intervalIntegral.integral_const, smul_eq_mul]; ring
  ext x i
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
    refNedelecDualBasis, refNedelecScaledBasis_zero, refNedelecScaledBasis_one,
    refNedelecScaledBasis_two, stdBasisR_apply, smul_eq_mul, hmom0, hmom1, hmom2]
  fin_cases i
  · have hx := (h0 x).1
    simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, mul_one]
    rw [hx]; simp [Fin.sum_univ_two]; ring
  · have hx := (h1 ![x 1, x 0, x 2]).1
    have hxx : (![(![x 1, x 0, x 2] : Vec3R) 1, (![x 1, x 0, x 2] : Vec3R) 0,
        (![x 1, x 0, x 2] : Vec3R) 2] : Vec3R) = x := by ext j; fin_cases j <;> rfl
    rw [hxx] at hx
    simp only [Fin.mk_one, Fin.isValue, Fin.one_eq_zero_iff, ↓reduceIte, mul_one]
    rw [hx]; simp [Fin.sum_univ_two, refEdgeCurve]; ring
  · have hx := (h2 ![x 2, x 1, x 0]).1
    have hxx : (![(![x 2, x 1, x 0] : Vec3R) 2, (![x 2, x 1, x 0] : Vec3R) 1,
        (![x 2, x 1, x 0] : Vec3R) 0] : Vec3R) = x := by ext j; fin_cases j <;> rfl
    rw [hxx] at hx
    simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte, mul_one]
    rw [hx]; simp [Fin.sum_univ_two, refEdgeCurve]; ring

private lemma refEdgeMoment_add_on_nedelec (e : CubeEdge)
    {u v : Vec3R → Vec3R} (hu : u ∈ nedelecLocalSubmodule) (hv : v ∈ nedelecLocalSubmodule) :
    refEdgeMoment e (u + v) = refEdgeMoment e u + refEdgeMoment e v := by
  have hint : ∀ w ∈ nedelecLocalSubmodule,
      IntervalIntegrable (fun s : ℝ ↦ w (refEdgeCurve e s) ⬝ᵥ stdBasisR e.1) volume (-1) 1 := by
    intro w hw
    rw [nedelec_basis_expansion hw]
    have hfn : (fun s : ℝ ↦
        (∑ e' : CubeEdge, refEdgeMoment e' w • refNedelecDualBasis e') (refEdgeCurve e s) ⬝ᵥ
          stdBasisR e.1) =
        fun s : ℝ ↦ ∑ e' : CubeEdge, refEdgeMoment e' w *
          (refNedelecDualBasis e' (refEdgeCurve e s) ⬝ᵥ stdBasisR e.1) := by
      ext s; simp [Finset.sum_apply, dotProduct_stdBasisR]
    rw [hfn]
    have hcont : ∀ e' : CubeEdge,
        IntervalIntegrable (fun s : ℝ ↦
          refEdgeMoment e' w *
            (refNedelecDualBasis e' (refEdgeCurve e s) ⬝ᵥ stdBasisR e.1)) volume (-1) 1 := by
      intro e'
      rcases e' with ⟨r', α', β'⟩; rcases e with ⟨r, α, β⟩
      fin_cases r' <;> fin_cases r <;> simp only [refNedelecDualBasis, dotProduct_stdBasisR]
      · simp [intervalIntegrable_const]
      · simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul, refNedelecScaledBasis_zero]
        simp [intervalIntegrable_const]
      · simp only [Fin.zero_eta, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
          refNedelecScaledBasis_zero]
        simp [intervalIntegrable_const]
      · simp only [Fin.mk_one, Fin.zero_eta, Pi.smul_apply, smul_eq_mul, refNedelecScaledBasis_one]
        simp [intervalIntegrable_const]
      · simp [intervalIntegrable_const]
      · simp only [Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
          refNedelecScaledBasis_one]
        simp [intervalIntegrable_const]
      · simp only [Fin.reduceFinMk, Fin.zero_eta, Pi.smul_apply, smul_eq_mul,
          refNedelecScaledBasis_two]
        simp [intervalIntegrable_const]
      · simp only [Fin.reduceFinMk, Fin.mk_one, Pi.smul_apply, smul_eq_mul,
          refNedelecScaledBasis_two]
        simp [intervalIntegrable_const]
      · simp [intervalIntegrable_const]
    have hsum : ∀ S : Finset CubeEdge,
        IntervalIntegrable (fun s : ℝ ↦ ∑ e' ∈ S,
          refEdgeMoment e' w *
            (refNedelecDualBasis e' (refEdgeCurve e s) ⬝ᵥ stdBasisR e.1)) volume (-1) 1 := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp [intervalIntegrable_const]
      | cons a s has ih =>
        simpa only [Finset.sum_cons] using (hcont a).add ih
    exact hsum Finset.univ
  rw [refEdgeMoment, refEdgeMoment, refEdgeMoment]
  have hadd : (fun s : ℝ ↦ (u + v) (refEdgeCurve e s) ⬝ᵥ stdBasisR e.1) =
      fun s : ℝ ↦ u (refEdgeCurve e s) ⬝ᵥ stdBasisR e.1 +
        v (refEdgeCurve e s) ⬝ᵥ stdBasisR e.1 := by ext s; simp [add_dotProduct]
  rw [hadd, intervalIntegral.integral_add (hint u hu) (hint v hv)]

/-- **Ciarlet unisolvence** for the lowest-order first-family N\'ed\'elec reference element: the
twelve oriented edge moments define a linear isomorphism $\widehat{V} \simeq \mathbb{R}^{12}$. -/
noncomputable def nedelecDofEquiv : nedelecLocalSubmodule ≃ₗ[ℝ] (CubeEdge → ℝ) where
  toFun v e := refEdgeMoment e v.1
  map_add' u v := by ext e; exact refEdgeMoment_add_on_nedelec e u.2 v.2
  map_smul' r v := by ext e; exact refEdgeMoment_smul e r v.1
  invFun c := ⟨∑ e : CubeEdge, c e • refNedelecDualBasis e,
    Submodule.sum_mem _ fun e _ ↦
      nedelecLocalSubmodule.smul_mem (c e) (refNedelecDualBasis_mem_nedelecLocalSubmodule e)⟩
  left_inv v := by ext x i; exact congr_fun (congr_fun (nedelec_basis_expansion v.2).symm x) i
  right_inv c := by
    ext e'
    have hmem : ∀ S : Finset CubeEdge,
        (∑ e ∈ S, c e • refNedelecDualBasis e) ∈ nedelecLocalSubmodule ∧
        refEdgeMoment e' (∑ e ∈ S, c e • refNedelecDualBasis e) =
          ∑ e ∈ S, c e * refEdgeMoment e' (refNedelecDualBasis e) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s _ ih =>
        have h1 : c a • refNedelecDualBasis a ∈ nedelecLocalSubmodule :=
          nedelecLocalSubmodule.smul_mem (c a) (refNedelecDualBasis_mem_nedelecLocalSubmodule a)
        rw [Finset.sum_cons, Finset.sum_cons]
        refine ⟨nedelecLocalSubmodule.add_mem h1 ih.1, ?_⟩
        rw [refEdgeMoment_add_on_nedelec e' h1 ih.1, refEdgeMoment_smul, ih.2]
    change refEdgeMoment e' (∑ e : CubeEdge, c e • refNedelecDualBasis e) = c e'
    rw [(hmem Finset.univ).2]; simp [refEdgeMoment_refNedelecDualBasis]

@[simp, grind =]
lemma nedelecDofEquiv_apply (v : nedelecLocalSubmodule) (e : CubeEdge) :
    nedelecDofEquiv v e = refEdgeMoment e v.1 := rfl

@[simp, grind =]
lemma nedelecDofEquiv_symm_coe (c : CubeEdge → ℝ) :
    (nedelecDofEquiv.symm c : Vec3R → Vec3R) = ∑ e : CubeEdge, c e • refNedelecDualBasis e := rfl

/-- The lowest-order N\'ed\'elec local space on a hexahedron has dimension $12$. -/
@[simp]
theorem finrank_nedelecLocalSubmodule : Module.finrank ℝ nedelecLocalSubmodule = 12 := by
  rw [nedelecDofEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, card_cubeEdge]

end NedelecReferenceSpace

/-! ### Covariant Piola Transformation and Edge-Average Coordinates -/

section CovariantPiolaAndEdgeCoordinates

/-- Covariant Piola transformation $\psi(x) = J_K^{-T} \widehat{\psi}(J_K^{-1}(x - x_0))$ for an
affine hexahedral map $F_K(\widehat{x}) = x_0 + J_K \widehat{x}$. -/
noncomputable def covariantPiola (J_K : Mat3R) (x₀ : Vec3R) (v : Vec3R → Vec3R) (x : Vec3R) :
    Vec3R :=
  (J_K⁻¹)ᵀ *ᵥ v (J_K⁻¹ *ᵥ (x - x₀))

lemma covariantPiola_def (J_K : Mat3R) (x₀ : Vec3R) (v : Vec3R → Vec3R) (x : Vec3R) :
    covariantPiola J_K x₀ v x = (J_K⁻¹)ᵀ *ᵥ v (J_K⁻¹ *ᵥ (x - x₀)) := rfl

@[simp]
lemma covariantPiola_comp_affine {J_K : Mat3R} (hJ : IsUnit J_K) (x₀ : Vec3R)
    (v : Vec3R → Vec3R) (xh : Vec3R) :
    covariantPiola J_K x₀ v (x₀ + J_K *ᵥ xh) = (J_K⁻¹)ᵀ *ᵥ v xh := by
  have hdet : IsUnit J_K.det := (Matrix.isUnit_iff_isUnit_det J_K).mp hJ
  rw [covariantPiola_def, add_sub_cancel_left, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Euclidean length $|e| = 2 \|J_K e_r\|_2$ of physical edge $F_K(\gamma_e([-1, 1]))$. -/
noncomputable def affineEdgeLength (J_K : Mat3R) (e : CubeEdge) : ℝ :=
  2 * euclidNormR (J_K *ᵥ stdBasisR e.1)

lemma affineEdgeLength_def (J_K : Mat3R) (e : CubeEdge) :
    affineEdgeLength J_K e = 2 * euclidNormR (J_K *ᵥ stdBasisR e.1) := rfl

/-- Positivity of `affineEdgeLength` for any invertible Jacobian `J_K`. -/
theorem affineEdgeLength_pos {J_K : Mat3R} (hJ : IsUnit J_K) (e : CubeEdge) :
    0 < affineEdgeLength J_K e := by
  have hdet : IsUnit J_K.det := (Matrix.isUnit_iff_isUnit_det J_K).mp hJ
  have hne : J_K *ᵥ stdBasisR e.1 ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun y ↦ J_K⁻¹ *ᵥ y) h0
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec] at h1
    have h2 := congr_fun h1 e.1
    simp at h2
  exact mul_pos two_pos (euclidNormR_pos hne)

/-- Physical oriented edge moment $\ell_e(w) = \int_e w \cdot t_e \, ds =
\int_{-1}^1 w(x_0 + J_K \gamma_e(s)) \cdot (J_K e_r) \, ds$. -/
noncomputable def affineEdgeMoment (J_K : Mat3R) (x₀ : Vec3R) (e : CubeEdge)
    (w : Vec3R → Vec3R) : ℝ :=
  ∫ s in (-1 : ℝ)..1, w (x₀ + J_K *ᵥ refEdgeCurve e s) ⬝ᵥ (J_K *ᵥ stdBasisR e.1)

lemma affineEdgeMoment_def (J_K : Mat3R) (x₀ : Vec3R) (e : CubeEdge) (w : Vec3R → Vec3R) :
    affineEdgeMoment J_K x₀ e w =
      ∫ s in (-1 : ℝ)..1, w (x₀ + J_K *ᵥ refEdgeCurve e s) ⬝ᵥ (J_K *ᵥ stdBasisR e.1) := rfl

/-- Equivalence between `affineEdgeMoment` and the unit-tangent arc-length integral
$\int_{-|e|/2}^{|e|/2} w(\widetilde{\gamma}_e(\sigma)) \cdot t_e \, d\sigma$ with unit tangent
$t_e = (J_K e_r) / \|J_K e_r\|_2$. -/
theorem affineEdgeMoment_eq_arcLength_integral {J_K : Mat3R} (hJ : IsUnit J_K) (x₀ : Vec3R)
    (e : CubeEdge) (w : Vec3R → Vec3R) :
    ∫ σ in (-affineEdgeLength J_K e / 2)..(affineEdgeLength J_K e / 2),
      w (x₀ + J_K *ᵥ refEdgeCurve e (σ / (affineEdgeLength J_K e / 2))) ⬝ᵥ
        unitRadialNormal (J_K *ᵥ stdBasisR e.1) =
      affineEdgeMoment J_K x₀ e w := by
  set L : ℝ := euclidNormR (J_K *ᵥ stdBasisR e.1)
  have hL_eq : affineEdgeLength J_K e / 2 = L := by simp [affineEdgeLength, L]
  have hL_pos : 0 < L := by
    have h := affineEdgeLength_pos hJ e
    linarith [affineEdgeLength_def J_K e]
  rw [hL_eq]
  have hneg : -affineEdgeLength J_K e / 2 = -L := by linarith [hL_eq]
  rw [hneg]
  have hcomp := intervalIntegral.integral_comp_div
    (fun s ↦ w (x₀ + J_K *ᵥ refEdgeCurve e s) ⬝ᵥ unitRadialNormal (J_K *ᵥ stdBasisR e.1))
    hL_pos.ne' (a := -L) (b := L)
  rw [hcomp]
  have hb1 : -L / L = (-1 : ℝ) := by field_simp [hL_pos.ne']
  have hb2 : L / L = (1 : ℝ) := div_self hL_pos.ne'
  rw [hb1, hb2, smul_eq_mul, ← intervalIntegral.integral_const_mul, affineEdgeMoment]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [dotProduct_comm, ← smul_eq_mul, ← smul_dotProduct, euclidNormR_smul_unitRadialNormal,
    dotProduct_comm]

/-- **Covariant Piola moment preservation**: for every invertible Jacobian $J_K$, the covariant
Piola map preserves all twelve canonical oriented edge moments. -/
theorem affineEdgeMoment_covariantPiola {J_K : Mat3R} (hJ : IsUnit J_K) (x₀ : Vec3R)
    (e : CubeEdge) (v : Vec3R → Vec3R) :
    affineEdgeMoment J_K x₀ e (covariantPiola J_K x₀ v) = refEdgeMoment e v := by
  have hdet : IsUnit J_K.det := (Matrix.isUnit_iff_isUnit_det J_K).mp hJ
  rw [affineEdgeMoment, refEdgeMoment]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [covariantPiola_comp_affine hJ, dotProduct_comm, Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, dotProduct_comm]

/-- Edge length on a uniform cube of mesh size $h > 0$ equals $h$. -/
@[simp]
theorem affineEdgeLength_cube {h : ℝ} (hh : 0 ≤ h) (e : CubeEdge) :
    affineEdgeLength ((h / 2 : ℝ) • (1 : Mat3R)) e = h := by
  have hnorm : euclidNormR (stdBasisR e.1) = 1 := by
    rcases e with ⟨r, _, _⟩
    fin_cases r <;> simp [euclidNormR_def, normSqR_eq_sum_sq]
  rw [affineEdgeLength, Matrix.smul_mulVec, Matrix.one_mulVec,
    euclidNormR_smul_nonneg (by positivity), hnorm]
  ring

/-- Physical edge-average basis function $\phi_e = h \psi_e = h (J_K^{-T} \widehat{\psi}_e \circ
F_K^{-1})$ on a cubic cell of edge length $h$ centered at $x_0$. -/
noncomputable def cubeScaledBasis (h : ℝ) (x₀ : Vec3R) (e : CubeEdge) : Vec3R → Vec3R :=
  h • covariantPiola ((h / 2 : ℝ) • (1 : Mat3R)) x₀ (refNedelecDualBasis e)

lemma cubeScaledBasis_def (h : ℝ) (x₀ : Vec3R) (e : CubeEdge) :
    cubeScaledBasis h x₀ e =
      h • covariantPiola ((h / 2 : ℝ) • (1 : Mat3R)) x₀ (refNedelecDualBasis e) := rfl

/-- Equivalence with `(h / 2) • covariantPiola ((h / 2) • 1) x₀ (refNedelecScaledBasis e)`. -/
theorem cubeScaledBasis_eq_half_smul_scaled (h : ℝ) (x₀ : Vec3R) (e : CubeEdge) :
    cubeScaledBasis h x₀ e =
      (h / 2 : ℝ) • covariantPiola ((h / 2 : ℝ) • (1 : Mat3R)) x₀ (refNedelecScaledBasis e) := by
  ext x i
  simp [cubeScaledBasis, covariantPiola, refNedelecDualBasis, Matrix.mulVec_smul]; ring

private lemma inv_half_smul_one {h : ℝ} (hh : h ≠ 0) :
    (((h / 2 : ℝ) • (1 : Mat3R))⁻¹) = (2 / h : ℝ) • (1 : Mat3R) := by
  have hmul : ((h / 2 : ℝ) • (1 : Mat3R)) * ((2 / h : ℝ) • (1 : Mat3R)) = 1 := by
    rw [smul_mul_smul, one_mul, show (h / 2) * (2 / h) = (1 : ℝ) by field_simp [hh], one_smul]
  exact Matrix.inv_eq_right_inv hmul

/-- Dimensionless pullback identity $\phi_e \circ F_K = 2 \widehat{\psi}_e = \widehat{\phi}_e$ on
a cubic cell of side $h \ne 0$. -/
theorem cubeScaledBasis_comp_affine {h : ℝ} (hh : h ≠ 0) (x₀ : Vec3R) (e : CubeEdge)
    (xh : Vec3R) :
    cubeScaledBasis h x₀ e (x₀ + ((h / 2 : ℝ) • (1 : Mat3R)) *ᵥ xh) =
      refNedelecScaledBasis e xh := by
  have hunit : IsUnit ((h / 2 : ℝ) • (1 : Mat3R)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : ((h / 2 : ℝ) • (1 : Mat3R)).det = (h / 2) ^ 3 := by simp
    rw [hdet]; exact IsUnit.pow 3 (Ne.isUnit (div_ne_zero hh two_ne_zero))
  rw [cubeScaledBasis, Pi.smul_apply, covariantPiola_comp_affine hunit, inv_half_smul_one hh,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    refNedelecDualBasis, smul_smul, smul_smul]
  have hc : h * (2 / h) * (1 / 2) = (1 : ℝ) := by field_simp [hh]
  rw [hc, one_smul]

/-- Explicit pointwise formula for `cubeScaledBasis h x₀ e x` for $h \ne 0$. -/
theorem cubeScaledBasis_apply {h : ℝ} (hh : h ≠ 0) (x₀ : Vec3R) (e : CubeEdge) (x : Vec3R) :
    cubeScaledBasis h x₀ e x = refNedelecScaledBasis e ((2 / h : ℝ) • (x - x₀)) := by
  rw [cubeScaledBasis, Pi.smul_apply, covariantPiola, inv_half_smul_one hh,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, refNedelecDualBasis, smul_smul, smul_smul]
  have hc : h * (2 / h) * (1 / 2) = (1 : ℝ) := by field_simp [hh]
  rw [hc, one_smul]

/-- **Edge-average coordinate invariance**: rescaling each dual basis vector $\psi_e$ by the
nonzero edge length $|e|$ and each moment $\ell_e(E)$ by $|e|^{-1}$ leaves the finite element
field unchanged: $\sum_e (|e|^{-1} \ell_e) (|e| \psi_e) = \sum_e \ell_e \psi_e$. -/
theorem sum_edgeAverage_coords_eq {ι V : Type*} [Fintype ι] {𝕜 : Type*} [Field 𝕜]
    [AddCommMonoid V] [Module 𝕜 V] (len : ι → 𝕜) (hlen : ∀ e, len e ≠ 0)
    (l : ι → 𝕜) (ψ : ι → V) :
    (∑ e : ι, ((len e)⁻¹ * l e) • (len e • ψ e)) = ∑ e : ι, l e • ψ e := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [smul_smul, mul_assoc, mul_comm (l e) (len e), ← mul_assoc, inv_mul_cancel₀ (hlen e), one_mul]

/-- Complex-field specialization of `sum_edgeAverage_coords_eq` for real positive edge lengths
$|e|$ and complex edge moments $\ell_e(E)$. -/
theorem sum_edgeAverage_coords_complex_eq {ι : Type*} [Fintype ι]
    (len : ι → ℝ) (hlen : ∀ e, len e ≠ 0) (l : ι → ℂ) (ψ : ι → Vec3R → Vec3C) :
    (∑ e : ι, (((len e)⁻¹ : ℝ) * l e) • ((len e : ℂ) • ψ e)) = ∑ e : ι, l e • ψ e := by
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have he : (len e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlen e)
  rw [Complex.ofReal_inv, smul_smul, mul_assoc, mul_comm (l e) (len e : ℂ), ← mul_assoc,
    inv_mul_cancel₀ he, one_mul]

end CovariantPiolaAndEdgeCoordinates

end Papers.arxiv_2608_22903
