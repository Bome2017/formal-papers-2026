module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiguang Yu, "Optimization Workshop Notes for Mathematical Programming with Equilibrium Constraints
Algorithms: Penalty Interior-Point, Implicit-Programming, and Piecewise SQP", arXiv:2604.15690
(v1, 2026-04-17), https://arxiv.org/abs/2604.15690v1. Original paper copyright (c) 2026 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Optimization.Complementarity.MonotoneLCP
public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Foundational MPEC Problem Classes, Merit Functions, and Complementarity Geometry
Foundational problem types, feasibility predicates, index partitions, merit functions, and
intended-domain witnesses for Mathematical Programs with Equilibrium Constraints (MPECs) in
Jiguang Yu's workshop notes (`ch6ed2.tex`, `arXiv:2604.15690v1`):

1. **Euclidean $\ell_2$ norm (`euclidNorm`)**: finite-dimensional Euclidean norm via
   `WithLp.toLp 2`, dot-product identity, scaling, continuity, and Fréchet / gradient chain rules.
2. **General complementarity-constrained MPEC (`MPECProgram`)**: polyhedral `upperSet`,
   `IsFeasible`, `feasibleSet`, complementarity index sets (`alphaSet`, `betaSet`, `gammaSet`),
   `IsStrictlyComplementary`, `avgCompProduct`, `IsInteriorComp`, `IsCentral`, `phi`,
   `penaltyMerit`.
3. **Monotone-LCP MPEC (`LCPMPECProblem`)**: `upperSet`, affine `residual`, unsquared $\ell_2$
   measure `phi`, `IsFeasible`, and `feasibleSet`.
4. **VI-constrained MPEC (`VIMPECProblem`)**: parametric `solSet`, `IsFeasible`, `feasibleSet`.
5. **KKT-constrained MPEC (`KKTMPECProblem`)**: `kktEqResidual`, `IsFeasible`, `feasibleSet`,
   `degenerateSet` ($I_0$), `activePosSet` ($I_+$), and `inactiveSet` ($I_-$).
6. **Non-degenerate intended-domain witnesses**: `compProblem1Program`, `compProblem2LCP`,
   `compProblem3VI`, and `kktPiecewiseWitnessProblem`.

## Main declarations

- `euclidNorm`, `euclidNorm_sq`, `euclidNorm_nonneg`, `euclidNorm_eq_zero_iff`,
  `euclidNorm_eq_sqrt_dotProduct`, `euclidNorm_smul`, `euclidNorm_add_le`,
  `abs_dotProduct_le_euclidNorm_mul`, `continuous_euclidNorm`, `hasFDerivAt_euclidNorm_sq`,
  `fderiv_euclidNorm_sq_apply`, `hasFDerivAt_euclidNorm_sq_comp`,
  `fderiv_euclidNorm_sq_comp_apply`, `hasGradientAt_euclidNorm_sq_toLp`,
  `hasGradientAt_euclidNorm_sq_comp`, `inner_gradient_euclidNorm_sq_comp`.
- `MPECProgram`, `MPECProgram.upperSet`, `MPECProgram.isConvexPolyhedron_upperSet`,
  `MPECProgram.isClosed_upperSet`, `MPECProgram.convex_upperSet`, `MPECProgram.IsFeasible`,
  `MPECProgram.feasibleSet`, `MPECProgram.phi`, `MPECProgram.penaltyMerit`, `alphaSet`, `betaSet`,
  `gammaSet`, `IsStrictlyComplementary`, `isStrictlyComplementary_iff_betaSet_eq_empty`,
  `avgCompProduct`, `IsInteriorComp`, `IsCentral`.
- `LCPMPECProblem`, `LCPMPECProblem.upperSet`, `LCPMPECProblem.isConvexPolyhedron_upperSet`,
  `LCPMPECProblem.residual`, `LCPMPECProblem.phi`, `LCPMPECProblem.IsFeasible`,
  `LCPMPECProblem.feasibleSet`.
- `VIMPECProblem`, `VIMPECProblem.solSet`, `VIMPECProblem.IsFeasible`,
  `VIMPECProblem.feasibleSet`.
- `KKTMPECProblem`, `KKTMPECProblem.kktEqResidual`, `KKTMPECProblem.IsFeasible`,
  `KKTMPECProblem.feasibleSet`, `KKTMPECProblem.degenerateSet`, `KKTMPECProblem.activePosSet`,
  `KKTMPECProblem.inactiveSet`.
- `compProblem1Program`, `compProblem1Program_witness`, `compProblem2LCP`,
  `compProblem2LCP_witness`, `compProblem3VI`, `compProblem3VI_solSet`, `compProblem3VI_witness`,
  `kktPiecewiseWitnessProblem`, `kktPiecewiseWitness_feasible_and_sets`.

## Source correspondence

Anchored to `ch6ed2.tex` (`arXiv:2604.15690v1`):
- `\label{eq:gen-mpec}` (Sections 1–3): `MPECProgram`, `upperSet`, `IsFeasible`, `feasibleSet`,
  `alphaSet`, `betaSet`, `gammaSet`, `IsStrictlyComplementary`, `avgCompProduct`, `IsInteriorComp`,
  `IsCentral`, `MPECProgram.phi`, `MPECProgram.penaltyMerit`.
- `\label{eq:lcp-mpec}` (Section 4): `LCPMPECProblem`, `upperSet`, `residual`, `phi`, `IsFeasible`.
- `\label{eq:vi-mpec}` (Section 5): `VIMPECProblem`, `solSet`, `IsFeasible`, `feasibleSet`.
- `\label{eq:kkt-mpec}` (Section 6): `KKTMPECProblem`, `kktEqResidual`, `IsFeasible`,
  `degenerateSet`, `activePosSet`, `inactiveSet`.
- Section 7.2 Computational Problems 1–3 & KKT witness: `compProblem1Program_witness`,
  `compProblem2LCP_witness`, `compProblem3VI_witness`, `kktPiecewiseWitness_feasible_and_sets`.

## Formalization Notes

None.
-/
@[expose] public section
open Matrix Set
open scoped Gradient RealInnerProductSpace
namespace Papers.arxiv_2604_15690

/-! ### 1. Euclidean $\ell_2$ Norm and Calculus Rules -/
section EuclidNorm

/-- Euclidean $\ell_2$ norm on finite coordinate vectors `ι → ℝ`, computed via `WithLp.toLp 2`
(distinct from Mathlib's default $\ell^\infty$ product norm on `ι → ℝ`). -/
noncomputable def euclidNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := ‖WithLp.toLp 2 v‖
theorem euclidNorm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNorm v = ‖WithLp.toLp 2 v‖ := rfl
@[simp, grind =] theorem euclidNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNorm v ^ 2 = v ⬝ᵥ v := by
  rw [euclidNorm_def, EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
/-- The Euclidean $\ell_2$ norm is always nonnegative. -/
theorem euclidNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ euclidNorm v := norm_nonneg _
@[simp, grind =] theorem euclidNorm_zero {ι : Type*} [Fintype ι] :
    euclidNorm (0 : ι → ℝ) = 0 := by rw [euclidNorm_def]; simp
/-- The Euclidean $\ell_2$ norm vanishes if and only if the vector is zero. -/
theorem euclidNorm_eq_zero_iff {ι : Type*} [Fintype ι] {v : ι → ℝ} :
    euclidNorm v = 0 ↔ v = 0 := by
  rw [euclidNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ by subst h; rfl⟩
/-- The Euclidean $\ell_2$ norm equals `Real.sqrt (v ⬝ᵥ v)`. -/
theorem euclidNorm_eq_sqrt_dotProduct {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNorm v = Real.sqrt (v ⬝ᵥ v) := by
  rw [← euclidNorm_sq, Real.sqrt_sq (euclidNorm_nonneg v)]
/-- Positive homogeneity / scaling of the Euclidean $\ell_2$ norm. -/
theorem euclidNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (v : ι → ℝ) :
    euclidNorm (c • v) = |c| * euclidNorm v := by
  rw [euclidNorm_def, euclidNorm_def]
  change ‖c • WithLp.toLp 2 v‖ = |c| * ‖WithLp.toLp 2 v‖
  rw [norm_smul, Real.norm_eq_abs]
@[simp] theorem euclidNorm_neg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    euclidNorm (-v) = euclidNorm v := by simpa using euclidNorm_smul (-1 : ℝ) v
/-- Triangle inequality for the Euclidean $\ell_2$ norm. -/
theorem euclidNorm_add_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    euclidNorm (u + v) ≤ euclidNorm u + euclidNorm v := by
  simpa [euclidNorm_def] using norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)
/-- Cauchy–Schwarz inequality for `dotProduct` and `euclidNorm`. -/
theorem abs_dotProduct_le_euclidNorm_mul {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ euclidNorm u * euclidNorm v := by
  have hinner : inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = u ⬝ᵥ v := by
    rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
  simpa [euclidNorm_def, hinner] using abs_real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)
@[continuity, fun_prop] theorem continuous_euclidNorm {ι : Type*} [Fintype ι] :
    Continuous (euclidNorm (ι := ι)) := (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).norm

/-- Fréchet derivative of the squared Euclidean norm `w ↦ euclidNorm w ^ 2` at `v : ι → ℝ`. -/
theorem hasFDerivAt_euclidNorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    HasFDerivAt (fun w : ι → ℝ ↦ euclidNorm w ^ 2)
      (2 • ((innerSL ℝ (WithLp.toLp 2 v)).comp
        ((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι))) v := by
  change HasFDerivAt
    (fun w ↦ ‖((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι) w‖ ^ 2) _ v
  exact (((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).hasFDerivAt).norm_sq
/-- Directional evaluation `fderiv ℝ (fun w ↦ euclidNorm w ^ 2) v dv = 2 * (v ⬝ᵥ dv)`. -/
theorem fderiv_euclidNorm_sq_apply {ι : Type*} [Fintype ι] (v dv : ι → ℝ) :
    fderiv ℝ (fun w : ι → ℝ ↦ euclidNorm w ^ 2) v dv = 2 * (v ⬝ᵥ dv) := by
  rw [(hasFDerivAt_euclidNorm_sq v).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
/-- Chain rule for the Fréchet derivative of `y ↦ euclidNorm (F y) ^ 2`. -/
theorem hasFDerivAt_euclidNorm_sq_comp {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {F : E → (ι → ℝ)} {F' : E →L[ℝ] (ι → ℝ)} {x : E} (hF : HasFDerivAt F F' x) :
    HasFDerivAt (fun y ↦ euclidNorm (F y) ^ 2)
      (2 • ((innerSL ℝ (WithLp.toLp 2 (F x))).comp
        (((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).comp F'))) x := by
  change HasFDerivAt ((fun w : ι → ℝ ↦ euclidNorm w ^ 2) ∘ F) _ x
  simpa only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc] using
    (hasFDerivAt_euclidNorm_sq (F x)).comp x hF
/-- Directional evaluation `fderiv ℝ (fun y ↦ euclidNorm (F y) ^ 2) x dx = 2 * (F x ⬝ᵥ F' dx)`. -/
theorem fderiv_euclidNorm_sq_comp_apply {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {F : E → (ι → ℝ)} {F' : E →L[ℝ] (ι → ℝ)} {x : E} (hF : HasFDerivAt F F' x)
    (dx : E) : fderiv ℝ (fun y ↦ euclidNorm (F y) ^ 2) x dx = 2 * (F x ⬝ᵥ F' dx) := by
  rw [(hasFDerivAt_euclidNorm_sq_comp hF).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
/-- On `EuclideanSpace ℝ ι`, `w ↦ euclidNorm w.ofLp ^ 2` has gradient `(2 : ℝ) • v` at `v`. -/
theorem hasGradientAt_euclidNorm_sq_toLp {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    HasGradientAt (fun w : EuclideanSpace ℝ ι ↦ euclidNorm w.ofLp ^ 2) ((2 : ℝ) • v) v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (fun w : EuclideanSpace ℝ ι ↦ ‖w‖ ^ 2) _ v
  refine (hasFDerivAt_id v).norm_sq.congr_fderiv ?_
  ext z; simp [two_smul, InnerProductSpace.toDual_apply_apply]
/-- Gradient chain rule for `y ↦ euclidNorm (F y) ^ 2` on a real Hilbert space `E`. -/
theorem hasGradientAt_euclidNorm_sq_comp {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] {F : E → (ι → ℝ)} {F' : E →L[ℝ] (ι → ℝ)}
    {x : E} (hF : HasFDerivAt F F' x) :
    HasGradientAt (fun y ↦ euclidNorm (F y) ^ 2)
      ((InnerProductSpace.toDual ℝ E).symm
        (2 • ((innerSL ℝ (WithLp.toLp 2 (F x))).comp
          (((EuclideanSpace.equiv ι ℝ).symm : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι).comp F')))) x := by
  rw [hasGradientAt_iff_hasFDerivAt, LinearIsometryEquiv.apply_symm_apply]
  exact hasFDerivAt_euclidNorm_sq_comp hF
/-- Inner product of `gradient (fun y ↦ euclidNorm (F y) ^ 2) x` with `dx` equals
`2 * (F x ⬝ᵥ F' dx)`. -/
theorem inner_gradient_euclidNorm_sq_comp {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ι] {F : E → (ι → ℝ)} {F' : E →L[ℝ] (ι → ℝ)}
    {x : E} (hF : HasFDerivAt F F' x) (dx : E) :
    inner ℝ (gradient (fun y ↦ euclidNorm (F y) ^ 2) x) dx = 2 * (F x ⬝ᵥ F' dx) := by
  rw [(hasGradientAt_euclidNorm_sq_comp hF).gradient]
  simp only [InnerProductSpace.toDual_symm_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]

end EuclidNorm

/-! ### 2. General Complementarity-Constrained MPEC -/

private lemma isConvexPolyhedron_mulVec_le {n k : ℕ} (G : Matrix (Fin k) (Fin n) ℝ)
    (a : Fin k → ℝ) :
    TauCeti.IsConvexPolyhedron {x : Fin n → ℝ | ∀ j, (G *ᵥ x) j ≤ a j} := by
  let lin (j : Fin k) : (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin n, G j i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
  let g (j : Fin k) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    (lin j).toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin n → ℝ) (a j)
  have hg : ∀ j x, g j x ≤ 0 ↔ (G *ᵥ x) j ≤ a j := fun j x ↦ by
    have hval : lin j x = (G *ᵥ x) j := by simp [lin, mulVec, dotProduct]
    simp [g, hval]
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1; ext x; simp [hg]

/-- A general complementarity-constrained MPEC in upper-level variable `x : Fin n → ℝ`,
complementarity variables `y w : Fin m → ℝ`, and free variables `z : Fin l → ℝ`, with `k`
upper-level linear inequality constraints `(upperMat *ᵥ x) j ≤ upperRhs j`. -/
@[ext]
structure MPECProgram (n m l k : ℕ) where
  /-- Objective function `f(x, y, w, z)`. -/
  obj : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → (Fin l → ℝ) → ℝ
  /-- Lower-level equality residual `F(x, y, w, z)`. -/
  eqMap : (Fin n → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → (Fin l → ℝ) → (Fin (m + l) → ℝ)
  /-- Upper-level polyhedral constraint matrix `G`. -/
  upperMat : Matrix (Fin k) (Fin n) ℝ
  /-- Upper-level polyhedral constraint right-hand side `a`. -/
  upperRhs : Fin k → ℝ

namespace MPECProgram
section Basic
variable {n m l k : ℕ} (P : MPECProgram n m l k)

/-- The upper-level polyhedral feasible set `{x | ∀ j, (P.upperMat *ᵥ x) j ≤ P.upperRhs j}`. -/
def upperSet : Set (Fin n → ℝ) := {x | ∀ j, (P.upperMat *ᵥ x) j ≤ P.upperRhs j}
theorem upperSet_def : P.upperSet = {x | ∀ j, (P.upperMat *ᵥ x) j ≤ P.upperRhs j} := rfl
@[simp, grind =] theorem mem_upperSet_iff {x : Fin n → ℝ} :
    x ∈ P.upperSet ↔ ∀ j, (P.upperMat *ᵥ x) j ≤ P.upperRhs j := Iff.rfl
/-- The upper-level set `P.upperSet` is a convex polyhedron. -/
theorem isConvexPolyhedron_upperSet : TauCeti.IsConvexPolyhedron P.upperSet :=
  isConvexPolyhedron_mulVec_le P.upperMat P.upperRhs
/-- The upper-level set `P.upperSet` is closed. -/
theorem isClosed_upperSet : IsClosed P.upperSet := P.isConvexPolyhedron_upperSet.isClosed
/-- The upper-level set `P.upperSet` is convex over `ℝ`. -/
theorem convex_upperSet : Convex ℝ P.upperSet := P.isConvexPolyhedron_upperSet.convex

/-- Feasibility predicate for `MPECProgram`: `x ∈ P.upperSet`, `P.eqMap x y w z = 0`, `y ≥ 0`,
`w ≥ 0`, and `y ⬝ᵥ w = 0`. -/
def IsFeasible (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : Prop :=
  x ∈ P.upperSet ∧ P.eqMap x y w z = 0 ∧ (∀ i, 0 ≤ y i) ∧ (∀ i, 0 ≤ w i) ∧ y ⬝ᵥ w = 0
theorem isFeasible_def (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : P.IsFeasible x y w z ↔
    x ∈ P.upperSet ∧ P.eqMap x y w z = 0 ∧ (∀ i, 0 ≤ y i) ∧ (∀ i, 0 ≤ w i) ∧ y ⬝ᵥ w = 0 := Iff.rfl
@[simp, grind =] theorem isFeasible_iff {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} :
    P.IsFeasible x y w z ↔ x ∈ P.upperSet ∧ P.eqMap x y w z = 0 ∧ (∀ i, 0 ≤ y i) ∧
      (∀ i, 0 ≤ w i) ∧ y ⬝ᵥ w = 0 := Iff.rfl

/-- Componentwise characterization of `MPECProgram.IsFeasible`. -/
theorem isFeasible_iff_mul_eq_zero {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ} :
    P.IsFeasible x y w z ↔
      x ∈ P.upperSet ∧ P.eqMap x y w z = 0 ∧ (∀ i, 0 ≤ y i) ∧ (∀ i, 0 ≤ w i) ∧
        ∀ i, y i * w i = 0 := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i ↦ ?_⟩, ?_⟩
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (h.2.2.1 j) (h.2.2.2.1 j)).mp
      h.2.2.2.2 i (Finset.mem_univ i)
  · rintro ⟨hx, hF, hy, hw, hmul⟩; exact ⟨hx, hF, hy, hw, Finset.sum_eq_zero fun i _ ↦ hmul i⟩

/-- Feasible region of `P` inside `(Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)`. -/
def feasibleSet : Set ((Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)) :=
  {u | P.IsFeasible u.1 u.2.1 u.2.2.1 u.2.2.2}
theorem feasibleSet_def : P.feasibleSet = {u | P.IsFeasible u.1 u.2.1 u.2.2.1 u.2.2.2} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff
    {u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) × (Fin l → ℝ)} :
    u ∈ P.feasibleSet ↔ P.IsFeasible u.1 u.2.1 u.2.2.1 u.2.2.2 := Iff.rfl

/-- Infeasibility residual `ϕ(x, y, w, z) = euclidNorm (F(x, y, w, z)) ^ 2 + y ⬝ᵥ w`. -/
noncomputable def phi (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : ℝ :=
  euclidNorm (P.eqMap x y w z) ^ 2 + y ⬝ᵥ w
theorem phi_def : P.phi = fun x y w z ↦ euclidNorm (P.eqMap x y w z) ^ 2 + y ⬝ᵥ w := rfl
@[simp, grind =] theorem phi_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    P.phi x y w z = euclidNorm (P.eqMap x y w z) ^ 2 + y ⬝ᵥ w := rfl
/-- Dot-product form `P.phi x y w z = P.eqMap x y w z ⬝ᵥ P.eqMap x y w z + y ⬝ᵥ w`. -/
theorem phi_eq_dotProduct_add_dotProduct (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    P.phi x y w z = P.eqMap x y w z ⬝ᵥ P.eqMap x y w z + y ⬝ᵥ w := by
  rw [phi_apply, euclidNorm_sq]
/-- Nonnegativity of `MPECProgram.phi` whenever `y ≥ 0` and `w ≥ 0`. -/
theorem phi_nonneg {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) : 0 ≤ P.phi x y w z := by
  rw [phi_apply]; have hdot : 0 ≤ y ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hw i)
  positivity
/-- Vanishing characterization for `MPECProgram.phi` when `y ≥ 0` and `w ≥ 0`. -/
theorem phi_eq_zero_iff {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) :
    P.phi x y w z = 0 ↔ P.eqMap x y w z = 0 ∧ y ⬝ᵥ w = 0 := by
  rw [phi_apply]; have hdot_nn : 0 ≤ y ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hw i)
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) hdot_nn, sq_eq_zero_iff, euclidNorm_eq_zero_iff]
/-- Feasibility characterization via `upperSet` and `phi = 0` when `y ≥ 0` and `w ≥ 0`. -/
theorem isFeasible_iff_mem_upperSet_and_phi_eq_zero
    {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) :
    P.IsFeasible x y w z ↔ x ∈ P.upperSet ∧ P.phi x y w z = 0 := by
  rw [isFeasible_iff, P.phi_eq_zero_iff hy hw]
  exact ⟨fun ⟨hx, hF, _, _, hdot⟩ ↦ ⟨hx, hF, hdot⟩, fun ⟨hx, hF, hdot⟩ ↦ ⟨hx, hF, hy, hw, hdot⟩⟩

/-- Penalty merit function `P_α(x, y, w, z) = f(x, y, w, z) + α * ϕ(x, y, w, z)`. -/
noncomputable def penaltyMerit (α : ℝ)
    (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) : ℝ :=
  P.obj x y w z + α * P.phi x y w z
theorem penaltyMerit_def (α : ℝ) :
    P.penaltyMerit α = fun x y w z ↦ P.obj x y w z + α * P.phi x y w z := rfl
@[simp, grind =] theorem penaltyMerit_apply (α : ℝ)
    (x : Fin n → ℝ) (y w : Fin m → ℝ) (z : Fin l → ℝ) :
    P.penaltyMerit α x y w z = P.obj x y w z + α * P.phi x y w z := rfl
end Basic

section FeasibleProjections
variable {n m l k : ℕ} {P : MPECProgram n m l k} {x : Fin n → ℝ} {y w : Fin m → ℝ} {z : Fin l → ℝ}
theorem IsFeasible.mem_upperSet (h : P.IsFeasible x y w z) : x ∈ P.upperSet := h.1
theorem IsFeasible.eqMap_eq_zero (h : P.IsFeasible x y w z) : P.eqMap x y w z = 0 := h.2.1
theorem IsFeasible.y_nonneg (h : P.IsFeasible x y w z) (i : Fin m) : 0 ≤ y i := h.2.2.1 i
theorem IsFeasible.w_nonneg (h : P.IsFeasible x y w z) (i : Fin m) : 0 ≤ w i := h.2.2.2.1 i
theorem IsFeasible.dotProduct_eq_zero (h : P.IsFeasible x y w z) : y ⬝ᵥ w = 0 := h.2.2.2.2
/-- At any feasible point, complementarity holds coordinatewise: `y i * w i = 0`. -/
theorem IsFeasible.mul_eq_zero (h : P.IsFeasible x y w z) (i : Fin m) : y i * w i = 0 :=
  (P.isFeasible_iff_mul_eq_zero.mp h).2.2.2.2 i
/-- Every feasible point of `P` has `P.phi x y w z = 0`. -/
theorem IsFeasible.phi_eq_zero (h : P.IsFeasible x y w z) : P.phi x y w z = 0 :=
  (P.phi_eq_zero_iff h.y_nonneg h.w_nonneg).mpr ⟨h.eqMap_eq_zero, h.dotProduct_eq_zero⟩
/-- At any feasible point, `penaltyMerit` agrees with the objective `P.obj`. -/
theorem penaltyMerit_eq_obj_of_isFeasible (α : ℝ) (h : P.IsFeasible x y w z) :
    P.penaltyMerit α x y w z = P.obj x y w z := by
  rw [penaltyMerit_apply, h.phi_eq_zero, mul_zero, add_zero]
end FeasibleProjections
end MPECProgram

section ComplementarityIndexSets

/-- Active `y`-index set `α = {i | 0 < y i ∧ w i = 0}`. -/
noncomputable def alphaSet {m : ℕ} (y w : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ 0 < y i ∧ w i = 0
theorem alphaSet_def {m : ℕ} (y w : Fin m → ℝ) :
    alphaSet y w = Finset.univ.filter fun i ↦ 0 < y i ∧ w i = 0 := rfl
@[simp, grind =] theorem mem_alphaSet_iff {m : ℕ} {y w : Fin m → ℝ} {i : Fin m} :
    i ∈ alphaSet y w ↔ 0 < y i ∧ w i = 0 := by simp [alphaSet_def]
/-- Degenerate (bi-active) index set `β = {i | y i = 0 ∧ w i = 0}`. -/
noncomputable def betaSet {m : ℕ} (y w : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ y i = 0 ∧ w i = 0
theorem betaSet_def {m : ℕ} (y w : Fin m → ℝ) :
    betaSet y w = Finset.univ.filter fun i ↦ y i = 0 ∧ w i = 0 := rfl
@[simp, grind =] theorem mem_betaSet_iff {m : ℕ} {y w : Fin m → ℝ} {i : Fin m} :
    i ∈ betaSet y w ↔ y i = 0 ∧ w i = 0 := by simp [betaSet_def]
/-- Active `w`-index set `γ = {i | y i = 0 ∧ 0 < w i}`. -/
noncomputable def gammaSet {m : ℕ} (y w : Fin m → ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ y i = 0 ∧ 0 < w i
theorem gammaSet_def {m : ℕ} (y w : Fin m → ℝ) :
    gammaSet y w = Finset.univ.filter fun i ↦ y i = 0 ∧ 0 < w i := rfl
@[simp, grind =] theorem mem_gammaSet_iff {m : ℕ} {y w : Fin m → ℝ} {i : Fin m} :
    i ∈ gammaSet y w ↔ y i = 0 ∧ 0 < w i := by simp [gammaSet_def]

/-- `alphaSet y w` and `betaSet y w` are disjoint. -/
theorem disjoint_alphaSet_betaSet {m : ℕ} (y w : Fin m → ℝ) :
    Disjoint (alphaSet y w) (betaSet y w) :=
  Finset.disjoint_left.mpr fun _ hα hβ ↦
    (mem_alphaSet_iff.mp hα).1.ne' (mem_betaSet_iff.mp hβ).1
/-- `alphaSet y w` and `gammaSet y w` are disjoint. -/
theorem disjoint_alphaSet_gammaSet {m : ℕ} (y w : Fin m → ℝ) :
    Disjoint (alphaSet y w) (gammaSet y w) :=
  Finset.disjoint_left.mpr fun _ hα hγ ↦
    (mem_alphaSet_iff.mp hα).1.ne' (mem_gammaSet_iff.mp hγ).1
/-- `betaSet y w` and `gammaSet y w` are disjoint. -/
theorem disjoint_betaSet_gammaSet {m : ℕ} (y w : Fin m → ℝ) :
    Disjoint (betaSet y w) (gammaSet y w) :=
  Finset.disjoint_left.mpr fun _ hβ hγ ↦
    (mem_gammaSet_iff.mp hγ).2.ne' (mem_betaSet_iff.mp hβ).2

/-- Whenever `y ≥ 0`, `w ≥ 0`, and `y ⬝ᵥ w = 0`, the three index sets `alphaSet`, `betaSet`, and
`gammaSet` cover `Finset.univ`. -/
theorem alphaSet_union_betaSet_union_gammaSet_eq_univ {m : ℕ} {y w : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) (hdot : y ⬝ᵥ w = 0) :
    alphaSet y w ∪ betaSet y w ∪ gammaSet y w = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_alphaSet_iff, mem_betaSet_iff, mem_gammaSet_iff,
    Finset.mem_univ, iff_true]
  have hmul : y i * w i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hy j) (hw j)).mp hdot i
      (Finset.mem_univ i)
  rcases (hy i).eq_or_lt with hy0 | hypos
  · rcases (hw i).eq_or_lt with hw0 | hwpos
    · exact Or.inl (Or.inr ⟨hy0.symm, hw0.symm⟩)
    · exact Or.inr ⟨hy0.symm, hwpos⟩
  · exact Or.inl (Or.inl ⟨hypos, (mul_eq_zero.mp hmul).resolve_left hypos.ne'⟩)

/-- Strict complementarity predicate `∀ i, 0 < y i + w i`. -/
def IsStrictlyComplementary {m : ℕ} (y w : Fin m → ℝ) : Prop := ∀ i, 0 < y i + w i
theorem isStrictlyComplementary_def {m : ℕ} (y w : Fin m → ℝ) :
    IsStrictlyComplementary y w ↔ ∀ i, 0 < y i + w i := Iff.rfl
@[simp, grind =] theorem isStrictlyComplementary_iff {m : ℕ} {y w : Fin m → ℝ} :
    IsStrictlyComplementary y w ↔ ∀ i, 0 < y i + w i := Iff.rfl

/-- Under `y ≥ 0` and `w ≥ 0`, strict complementarity holds iff `betaSet y w = ∅`. -/
theorem isStrictlyComplementary_iff_betaSet_eq_empty {m : ℕ} {y w : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) :
    IsStrictlyComplementary y w ↔ betaSet y w = ∅ := by
  rw [isStrictlyComplementary_iff, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · rw [mem_betaSet_iff] at hi; have hpos := h i; linarith
  · simp only [mem_betaSet_iff, not_and_or] at h
    rcases h i with hyne | hwne
    · exact add_pos_of_pos_of_nonneg ((hy i).lt_of_ne (Ne.symm hyne)) (hw i)
    · exact add_pos_of_nonneg_of_pos (hy i) ((hw i).lt_of_ne (Ne.symm hwne))

/-- Under feasibility (`y ≥ 0`, `w ≥ 0`, `y ⬝ᵥ w = 0`), strict complementarity holds iff
`alphaSet y w ∪ gammaSet y w = Finset.univ`. -/
theorem isStrictlyComplementary_iff_alphaSet_union_gammaSet_eq_univ {m : ℕ} {y w : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) (hdot : y ⬝ᵥ w = 0) :
    IsStrictlyComplementary y w ↔ alphaSet y w ∪ gammaSet y w = Finset.univ := by
  rw [isStrictlyComplementary_iff_betaSet_eq_empty hy hw]
  constructor
  · intro hbeta; have huniv := alphaSet_union_betaSet_union_gammaSet_eq_univ hy hw hdot
    rwa [hbeta, Finset.union_empty] at huniv
  · intro huniv; ext i; simp only [Finset.notMem_empty, iff_false]; intro hβ
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ i) with hα | hγ
    · exact Finset.disjoint_left.mp (disjoint_alphaSet_betaSet y w) hα hβ
    · exact Finset.disjoint_left.mp (disjoint_betaSet_gammaSet y w) hβ hγ

/-- Average complementarity product `μ = (y ⬝ᵥ w) / m`. -/
noncomputable def avgCompProduct {m : ℕ} (y w : Fin m → ℝ) : ℝ := (y ⬝ᵥ w) / (m : ℝ)
theorem avgCompProduct_def {m : ℕ} (y w : Fin m → ℝ) :
    avgCompProduct y w = (y ⬝ᵥ w) / (m : ℝ) := rfl
/-- Clearing the positive dimension `0 < m`: `(m : ℝ) * avgCompProduct y w = y ⬝ᵥ w`. -/
theorem mul_avgCompProduct {m : ℕ} (hm : 0 < m) (y w : Fin m → ℝ) :
    (m : ℝ) * avgCompProduct y w = y ⬝ᵥ w := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')
/-- Nonnegativity of `avgCompProduct y w` whenever `y ≥ 0` and `w ≥ 0`. -/
theorem avgCompProduct_nonneg {m : ℕ} {y w : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) : 0 ≤ avgCompProduct y w :=
  div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hw i)) (Nat.cast_nonneg m)

/-- Strict positivity of `y > 0` and `w > 0` for interior-point iterates. -/
def IsInteriorComp {m : ℕ} (y w : Fin m → ℝ) : Prop := (∀ i, 0 < y i) ∧ (∀ i, 0 < w i)
theorem isInteriorComp_def {m : ℕ} (y w : Fin m → ℝ) :
    IsInteriorComp y w ↔ (∀ i, 0 < y i) ∧ (∀ i, 0 < w i) := Iff.rfl
@[simp, grind =] theorem isInteriorComp_iff {m : ℕ} {y w : Fin m → ℝ} :
    IsInteriorComp y w ↔ (∀ i, 0 < y i) ∧ (∀ i, 0 < w i) := Iff.rfl
section InteriorAPI
variable {m : ℕ} {y w : Fin m → ℝ}
theorem IsInteriorComp.y_pos (h : IsInteriorComp y w) (i : Fin m) : 0 < y i := h.1 i
theorem IsInteriorComp.w_pos (h : IsInteriorComp y w) (i : Fin m) : 0 < w i := h.2 i
theorem IsInteriorComp.y_nonneg (h : IsInteriorComp y w) (i : Fin m) : 0 ≤ y i := (h.1 i).le
theorem IsInteriorComp.w_nonneg (h : IsInteriorComp y w) (i : Fin m) : 0 ≤ w i := (h.2 i).le
/-- Strict positivity of `y ⬝ᵥ w` for an interior pair when `0 < m`. -/
theorem IsInteriorComp.dotProduct_pos (hm : 0 < m) (h : IsInteriorComp y w) : 0 < y ⬝ᵥ w :=
  Finset.sum_pos (fun i _ ↦ mul_pos (h.y_pos i) (h.w_pos i)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
/-- Strict positivity of `avgCompProduct y w` for an interior pair when `0 < m`. -/
theorem IsInteriorComp.avgCompProduct_pos (hm : 0 < m) (h : IsInteriorComp y w) :
    0 < avgCompProduct y w := div_pos (h.dotProduct_pos hm) (Nat.cast_pos.mpr hm)
end InteriorAPI

/-- Centrality condition `IsInteriorComp y w ∧ ∀ i, p * avgCompProduct y w ≤ y i * w i`. -/
def IsCentral {m : ℕ} (p : ℝ) (y w : Fin m → ℝ) : Prop :=
  IsInteriorComp y w ∧ ∀ i, p * avgCompProduct y w ≤ y i * w i
theorem isCentral_def {m : ℕ} (p : ℝ) (y w : Fin m → ℝ) :
    IsCentral p y w ↔ IsInteriorComp y w ∧ ∀ i, p * avgCompProduct y w ≤ y i * w i := Iff.rfl
@[simp, grind =] theorem isCentral_iff {m : ℕ} {p : ℝ} {y w : Fin m → ℝ} :
    IsCentral p y w ↔ IsInteriorComp y w ∧ ∀ i, p * avgCompProduct y w ≤ y i * w i := Iff.rfl
theorem IsCentral.isInteriorComp {m : ℕ} {p : ℝ} {y w : Fin m → ℝ} (h : IsCentral p y w) :
    IsInteriorComp y w := h.1
theorem IsCentral.prod_ge {m : ℕ} {p : ℝ} {y w : Fin m → ℝ} (h : IsCentral p y w) (i : Fin m) :
    p * avgCompProduct y w ≤ y i * w i := h.2 i
/-- Monotonicity of `IsCentral` in the centering parameter `p`. -/
theorem IsCentral.mono {m : ℕ} {p₁ p₂ : ℝ} {y w : Fin m → ℝ} (hp : p₁ ≤ p₂)
    (h : IsCentral p₂ y w) : IsCentral p₁ y w :=
  ⟨h.isInteriorComp, fun i ↦ (mul_le_mul_of_nonneg_right hp
    (avgCompProduct_nonneg h.isInteriorComp.y_nonneg h.isInteriorComp.w_nonneg)).trans
    (h.prod_ge i)⟩

end ComplementarityIndexSets

/-! ### 3. Monotone-LCP MPEC -/

/-- A linear-complementarity-constrained MPEC with upper-level polyhedral constraints
`upperMat *ᵥ x ≤ upperRhs` and lower-level affine complementarity system
`w = qVec + NMat *ᵥ x + MMat *ᵥ y`, `y ≥ 0`, `w ≥ 0`, `y ⬝ᵥ w = 0`. -/
@[ext]
structure LCPMPECProblem (n m k : ℕ) where
  /-- Objective function `f(x, y)`. -/
  obj : (Fin n → ℝ) → (Fin m → ℝ) → ℝ
  /-- Upper-level polyhedral constraint matrix `G`. -/
  upperMat : Matrix (Fin k) (Fin n) ℝ
  /-- Upper-level polyhedral constraint right-hand side `a`. -/
  upperRhs : Fin k → ℝ
  /-- Lower-level LCP constant vector `q`. -/
  qVec : Fin m → ℝ
  /-- Lower-level upper-variable coupling matrix `N`. -/
  NMat : Matrix (Fin m) (Fin n) ℝ
  /-- Lower-level LCP matrix `M` (monotone via `Complementarity.IsMonotoneMatrix`). -/
  MMat : Matrix (Fin m) (Fin m) ℝ

namespace LCPMPECProblem
section Basic
variable {n m k : ℕ} (P : LCPMPECProblem n m k)

/-- The upper-level polyhedral feasible set `{x | ∀ j, (P.upperMat *ᵥ x) j ≤ P.upperRhs j}`. -/
def upperSet : Set (Fin n → ℝ) := {x | ∀ j, (P.upperMat *ᵥ x) j ≤ P.upperRhs j}
theorem upperSet_def : P.upperSet = {x | ∀ j, (P.upperMat *ᵥ x) j ≤ P.upperRhs j} := rfl
@[simp, grind =] theorem mem_upperSet_iff {x : Fin n → ℝ} :
    x ∈ P.upperSet ↔ ∀ j, (P.upperMat *ᵥ x) j ≤ P.upperRhs j := Iff.rfl
/-- The upper-level set `P.upperSet` is a convex polyhedron. -/
theorem isConvexPolyhedron_upperSet : TauCeti.IsConvexPolyhedron P.upperSet :=
  isConvexPolyhedron_mulVec_le P.upperMat P.upperRhs
/-- The upper-level set `P.upperSet` is closed. -/
theorem isClosed_upperSet : IsClosed P.upperSet := P.isConvexPolyhedron_upperSet.isClosed
/-- The upper-level set `P.upperSet` is convex over `ℝ`. -/
theorem convex_upperSet : Convex ℝ P.upperSet := P.isConvexPolyhedron_upperSet.convex

/-- Affine residual `r(x, y, w) = q + N x + M y - w`. -/
def residual (x : Fin n → ℝ) (y w : Fin m → ℝ) : Fin m → ℝ :=
  P.qVec + P.NMat *ᵥ x + P.MMat *ᵥ y - w
theorem residual_def : P.residual = fun x y w ↦ P.qVec + P.NMat *ᵥ x + P.MMat *ᵥ y - w := rfl
@[simp, grind =] theorem residual_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) :
    P.residual x y w = P.qVec + P.NMat *ᵥ x + P.MMat *ᵥ y - w := rfl
/-- Affine linearity of `LCPMPECProblem.residual` along trial steps `(dx, dy, dw)`. -/
theorem residual_add_smul (x dx : Fin n → ℝ) (y dy w dw : Fin m → ℝ) (t : ℝ) :
    P.residual (x + t • dx) (y + t • dy) (w + t • dw) =
      P.residual x y w + t • (P.NMat *ᵥ dx + P.MMat *ᵥ dy - dw) := by
  ext i; simp only [residual_apply, mulVec_add, mulVec_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]; ring

/-- Infeasibility measure `ϕ(x, y, w) = y ⬝ᵥ w + euclidNorm (r(x, y, w))`. -/
noncomputable def phi (x : Fin n → ℝ) (y w : Fin m → ℝ) : ℝ :=
  y ⬝ᵥ w + euclidNorm (P.residual x y w)
theorem phi_def : P.phi = fun x y w ↦ y ⬝ᵥ w + euclidNorm (P.residual x y w) := rfl
@[simp, grind =] theorem phi_apply (x : Fin n → ℝ) (y w : Fin m → ℝ) :
    P.phi x y w = y ⬝ᵥ w + euclidNorm (P.residual x y w) := rfl
/-- Nonnegativity of `LCPMPECProblem.phi` whenever `y ≥ 0` and `w ≥ 0`. -/
theorem phi_nonneg {x : Fin n → ℝ} {y w : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) : 0 ≤ P.phi x y w :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hw i)) (euclidNorm_nonneg _)
/-- Vanishing characterization for `LCPMPECProblem.phi` when `y ≥ 0` and `w ≥ 0`. -/
theorem phi_eq_zero_iff {x : Fin n → ℝ} {y w : Fin m → ℝ}
    (hy : ∀ i, 0 ≤ y i) (hw : ∀ i, 0 ≤ w i) :
    P.phi x y w = 0 ↔ y ⬝ᵥ w = 0 ∧ P.residual x y w = 0 := by
  rw [phi_apply]; have hdot_nn : 0 ≤ y ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hw i)
  rw [add_eq_zero_iff_of_nonneg hdot_nn (euclidNorm_nonneg _), euclidNorm_eq_zero_iff]

/-- Feasibility predicate for `LCPMPECProblem`. -/
def IsFeasible (x : Fin n → ℝ) (y w : Fin m → ℝ) : Prop :=
  x ∈ P.upperSet ∧ w = P.qVec + P.NMat *ᵥ x + P.MMat *ᵥ y ∧
    (∀ i, 0 ≤ y i) ∧ (∀ i, 0 ≤ w i) ∧ y ⬝ᵥ w = 0
theorem isFeasible_def (x : Fin n → ℝ) (y w : Fin m → ℝ) : P.IsFeasible x y w ↔
    x ∈ P.upperSet ∧ w = P.qVec + P.NMat *ᵥ x + P.MMat *ᵥ y ∧
      (∀ i, 0 ≤ y i) ∧ (∀ i, 0 ≤ w i) ∧ y ⬝ᵥ w = 0 := Iff.rfl
@[simp, grind =] theorem isFeasible_iff {x : Fin n → ℝ} {y w : Fin m → ℝ} : P.IsFeasible x y w ↔
    x ∈ P.upperSet ∧ w = P.qVec + P.NMat *ᵥ x + P.MMat *ᵥ y ∧
      (∀ i, 0 ≤ y i) ∧ (∀ i, 0 ≤ w i) ∧ y ⬝ᵥ w = 0 := Iff.rfl
/-- Equivalence between `LCPMPECProblem.IsFeasible` and `Complementarity.IsLCPSolution`. -/
theorem isFeasible_iff_isLCPSolution {x : Fin n → ℝ} {y w : Fin m → ℝ} :
    P.IsFeasible x y w ↔ x ∈ P.upperSet ∧ w = P.qVec + P.NMat *ᵥ x + P.MMat *ᵥ y ∧
      Complementarity.IsLCPSolution P.MMat (P.qVec + P.NMat *ᵥ x) y := by
  rw [isFeasible_iff, Complementarity.isLCPSolution_iff_dotProduct_eq_zero]
  exact ⟨fun ⟨hx, hw, hy, hw0, hdot⟩ ↦ by
      have heq : P.MMat *ᵥ y + (P.qVec + P.NMat *ᵥ x) = w := by rw [hw]; abel
      exact ⟨hx, hw, hy, fun i ↦ heq ▸ hw0 i, heq ▸ hdot⟩,
    fun ⟨hx, hw, hy, hMq, hdot⟩ ↦ by
      have heq : w = P.MMat *ᵥ y + (P.qVec + P.NMat *ᵥ x) := by rw [hw]; abel
      exact ⟨hx, hw, hy, fun i ↦ heq ▸ hMq i, heq ▸ hdot⟩⟩
/-- Feasible set of `P` inside `(Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)`. -/
def feasibleSet : Set ((Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) :=
  {u | P.IsFeasible u.1 u.2.1 u.2.2}
theorem feasibleSet_def : P.feasibleSet = {u | P.IsFeasible u.1 u.2.1 u.2.2} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff {u : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)} :
    u ∈ P.feasibleSet ↔ P.IsFeasible u.1 u.2.1 u.2.2 := Iff.rfl
end Basic

section FeasibleProjections
variable {n m k : ℕ} {P : LCPMPECProblem n m k} {x : Fin n → ℝ} {y w : Fin m → ℝ}
theorem IsFeasible.mem_upperSet (h : P.IsFeasible x y w) : x ∈ P.upperSet := h.1
theorem IsFeasible.w_eq (h : P.IsFeasible x y w) : w = P.qVec + P.NMat *ᵥ x + P.MMat *ᵥ y := h.2.1
theorem IsFeasible.residual_eq_zero (h : P.IsFeasible x y w) : P.residual x y w = 0 := by
  rw [residual_apply, ← h.w_eq, sub_self]
theorem IsFeasible.y_nonneg (h : P.IsFeasible x y w) (i : Fin m) : 0 ≤ y i := h.2.2.1 i
theorem IsFeasible.w_nonneg (h : P.IsFeasible x y w) (i : Fin m) : 0 ≤ w i := h.2.2.2.1 i
theorem IsFeasible.dotProduct_eq_zero (h : P.IsFeasible x y w) : y ⬝ᵥ w = 0 := h.2.2.2.2
theorem IsFeasible.phi_eq_zero (h : P.IsFeasible x y w) : P.phi x y w = 0 :=
  (P.phi_eq_zero_iff h.y_nonneg h.w_nonneg).mpr ⟨h.dotProduct_eq_zero, h.residual_eq_zero⟩
end FeasibleProjections
end LCPMPECProblem

/-! ### 4. VI-Constrained MPEC -/

/-- A variational-inequality-constrained MPEC with upper-level constraint set `upperSet`,
lower-level constraint set `lowerSet`, and parametric VI operator `lowerOp`. -/
@[ext]
structure VIMPECProblem (n m : ℕ) where
  /-- Objective function `f(x, y)`. -/
  obj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ
  /-- Upper-level feasible set `\mathcal{X}`. -/
  upperSet : Set (EuclideanSpace ℝ (Fin n))
  /-- Lower-level variational inequality feasible set `K`. -/
  lowerSet : Set (EuclideanSpace ℝ (Fin m))
  /-- Lower-level parametric operator `x ↦ F(x, ·)`. -/
  lowerOp : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)

namespace VIMPECProblem
section Basic
variable {n m : ℕ} (P : VIMPECProblem n m)

/-- Lower-level parametric variational inequality solution set `S(x) = SOL(K, F(x, ·))`. -/
noncomputable def solSet (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  GameTheory.viSolSet P.lowerSet (P.lowerOp x)
theorem solSet_def (x : EuclideanSpace ℝ (Fin n)) :
    P.solSet x = GameTheory.viSolSet P.lowerSet (P.lowerOp x) := rfl
@[simp, grind =] theorem mem_solSet_iff
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ P.solSet x ↔ GameTheory.IsVariationalInequalitySol P.lowerSet (P.lowerOp x) y :=
  GameTheory.mem_viSolSet_iff

/-- Feasibility predicate for `VIMPECProblem`: `x ∈ P.upperSet` and `y` solves
`VI(P.lowerSet, P.lowerOp x)`. -/
def IsFeasible (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : Prop :=
  x ∈ P.upperSet ∧ GameTheory.IsVariationalInequalitySol P.lowerSet (P.lowerOp x) y
theorem isFeasible_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.IsFeasible x y ↔
      x ∈ P.upperSet ∧ GameTheory.IsVariationalInequalitySol P.lowerSet (P.lowerOp x) y := Iff.rfl
@[simp, grind =] theorem isFeasible_iff
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    P.IsFeasible x y ↔
      x ∈ P.upperSet ∧ GameTheory.IsVariationalInequalitySol P.lowerSet (P.lowerOp x) y := Iff.rfl
/-- Characterization of `VIMPECProblem.IsFeasible` via membership in `P.solSet x`. -/
theorem isFeasible_iff_mem_solSet {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    P.IsFeasible x y ↔ x ∈ P.upperSet ∧ y ∈ P.solSet x := by rw [isFeasible_iff, mem_solSet_iff]
/-- Feasible set `F = (X × R^m) ∩ Gr(S)` of `P`. -/
def feasibleSet : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {u | P.IsFeasible u.1 u.2}
theorem feasibleSet_def : P.feasibleSet = {u | P.IsFeasible u.1 u.2} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} :
    u ∈ P.feasibleSet ↔ P.IsFeasible u.1 u.2 := Iff.rfl
/-- Graph-intersection form `(P.upperSet ×ˢ Set.univ) ∩ {u | u.2 ∈ P.solSet u.1}`. -/
theorem feasibleSet_eq_upperSet_prod_inter_graph :
    P.feasibleSet = (P.upperSet ×ˢ Set.univ) ∩ {u | u.2 ∈ P.solSet u.1} := by ext u; simp
end Basic

section FeasibleProjections
variable {n m : ℕ} {P : VIMPECProblem n m} {x : EuclideanSpace ℝ (Fin n)}
  {y : EuclideanSpace ℝ (Fin m)}
theorem IsFeasible.mem_upperSet (h : P.IsFeasible x y) : x ∈ P.upperSet := h.1
theorem IsFeasible.isVariationalInequalitySol (h : P.IsFeasible x y) :
    GameTheory.IsVariationalInequalitySol P.lowerSet (P.lowerOp x) y := h.2
theorem IsFeasible.mem_lowerSet (h : P.IsFeasible x y) : y ∈ P.lowerSet := h.2.mem
end FeasibleProjections
end VIMPECProblem

/-! ### 5. KKT-Constrained MPEC -/

/-- A KKT-constrained MPEC with joint upper-level linear inequality constraints
`G *ᵥ x + H *ᵥ y + a ≤ 0`, lower-level stationarity `F(x, y) + ∑ i, λ_i • ∇_y g_i(x, y) = 0`,
and lower-level complementarity `λ ≥ 0`, `g(x, y) ≤ 0`, `λ ⬝ᵥ g(x, y) = 0`. -/
@[ext]
structure KKTMPECProblem (n m p q : ℕ) where
  /-- Objective function `f(x, y)`. -/
  obj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ
  /-- Upper-level matrix `G` acting on `x`. -/
  upperXMat : Matrix (Fin q) (Fin n) ℝ
  /-- Upper-level matrix `H` acting on `y`. -/
  upperYMat : Matrix (Fin q) (Fin m) ℝ
  /-- Upper-level affine offset vector `a`. -/
  upperRhs : Fin q → ℝ
  /-- Lower-level gradient/equilibrium map `F(x, y)`. -/
  lowerEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  /-- Lower-level inequality constraint maps `g_i(x, y) ≤ 0`. -/
  lowerIneq : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ

namespace KKTMPECProblem
section Basic
variable {n m p q : ℕ} (P : KKTMPECProblem n m p q)

/-- Lower-level KKT Lagrangian stationarity residual
`L(x, y, λ) = F(x, y) + ∑ i, λ_i • ∇_y g_i(x, y)`. -/
noncomputable def kktEqResidual
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  P.lowerEq x y + ∑ i : Fin p, lam i • gradient (P.lowerIneq i x) y
theorem kktEqResidual_def : P.kktEqResidual = fun x y lam ↦
    P.lowerEq x y + ∑ i : Fin p, lam i • gradient (P.lowerIneq i x) y := rfl
@[simp, grind =] theorem kktEqResidual_apply
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ) (j : Fin m) :
    P.kktEqResidual x y lam j =
      P.lowerEq x y j + ∑ i : Fin p, lam i * gradient (P.lowerIneq i x) y j := by
  simp [kktEqResidual_def, PiLp.add_apply, smul_eq_mul, Finset.sum_apply]
@[simp] theorem kktEqResidual_zero (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    P.kktEqResidual x y 0 = P.lowerEq x y := by simp [kktEqResidual_def]

/-- Feasibility predicate for `KKTMPECProblem`. -/
noncomputable def IsFeasible
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ) : Prop :=
  (∀ j, (P.upperXMat *ᵥ x.ofLp + P.upperYMat *ᵥ y.ofLp + P.upperRhs) j ≤ 0) ∧
    (∀ i, 0 ≤ lam i) ∧ (∀ i, P.lowerIneq i x y ≤ 0) ∧
    P.kktEqResidual x y lam = 0 ∧ lam ⬝ᵥ (fun i ↦ P.lowerIneq i x y) = 0
theorem isFeasible_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (lam : Fin p → ℝ) : P.IsFeasible x y lam ↔
      (∀ j, (P.upperXMat *ᵥ x.ofLp + P.upperYMat *ᵥ y.ofLp + P.upperRhs) j ≤ 0) ∧
        (∀ i, 0 ≤ lam i) ∧ (∀ i, P.lowerIneq i x y ≤ 0) ∧
        P.kktEqResidual x y lam = 0 ∧ lam ⬝ᵥ (fun i ↦ P.lowerIneq i x y) = 0 := Iff.rfl
@[simp, grind =] theorem isFeasible_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ} : P.IsFeasible x y lam ↔
      (∀ j, (P.upperXMat *ᵥ x.ofLp + P.upperYMat *ᵥ y.ofLp + P.upperRhs) j ≤ 0) ∧
        (∀ i, 0 ≤ lam i) ∧ (∀ i, P.lowerIneq i x y ≤ 0) ∧
        P.kktEqResidual x y lam = 0 ∧ lam ⬝ᵥ (fun i ↦ P.lowerIneq i x y) = 0 := Iff.rfl

/-- Feasible set of `P` inside
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)`. -/
noncomputable def feasibleSet :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)) :=
  {u | P.IsFeasible u.1 u.2.1 u.2.2}
theorem feasibleSet_def : P.feasibleSet = {u | P.IsFeasible u.1 u.2.1 u.2.2} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff
    {u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × (Fin p → ℝ)} :
    u ∈ P.feasibleSet ↔ P.IsFeasible u.1 u.2.1 u.2.2 := Iff.rfl

/-- Degenerate active-inequality index set `I₀ = {i | P.lowerIneq i x y = 0 ∧ lam i = 0}`. -/
noncomputable def degenerateSet (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (lam : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ P.lowerIneq i x y = 0 ∧ lam i = 0
theorem degenerateSet_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (lam : Fin p → ℝ) : P.degenerateSet x y lam =
      Finset.univ.filter fun i ↦ P.lowerIneq i x y = 0 ∧ lam i = 0 := rfl
@[simp, grind =] theorem mem_degenerateSet_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ} {i : Fin p} :
    i ∈ P.degenerateSet x y lam ↔ P.lowerIneq i x y = 0 ∧ lam i = 0 := by simp [degenerateSet_def]
/-- Strictly positive active-multiplier index set `I₊ = {i | P.lowerIneq i x y = 0 ∧ 0 < lam i}`. -/
noncomputable def activePosSet (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (lam : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ P.lowerIneq i x y = 0 ∧ 0 < lam i
theorem activePosSet_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (lam : Fin p → ℝ) : P.activePosSet x y lam =
      Finset.univ.filter fun i ↦ P.lowerIneq i x y = 0 ∧ 0 < lam i := rfl
@[simp, grind =] theorem mem_activePosSet_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ} {i : Fin p} :
    i ∈ P.activePosSet x y lam ↔ P.lowerIneq i x y = 0 ∧ 0 < lam i := by simp [activePosSet_def]
/-- Strictly inactive inequality index set `I₋ = {i | P.lowerIneq i x y < 0 ∧ lam i = 0}`. -/
noncomputable def inactiveSet (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (lam : Fin p → ℝ) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ P.lowerIneq i x y < 0 ∧ lam i = 0
theorem inactiveSet_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (lam : Fin p → ℝ) : P.inactiveSet x y lam =
      Finset.univ.filter fun i ↦ P.lowerIneq i x y < 0 ∧ lam i = 0 := rfl
@[simp, grind =] theorem mem_inactiveSet_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ} {i : Fin p} :
    i ∈ P.inactiveSet x y lam ↔ P.lowerIneq i x y < 0 ∧ lam i = 0 := by simp [inactiveSet_def]

/-- `degenerateSet` and `activePosSet` are disjoint. -/
theorem disjoint_degenerateSet_activePosSet (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ) :
    Disjoint (P.degenerateSet x y lam) (P.activePosSet x y lam) :=
  Finset.disjoint_left.mpr fun _ h₀ hpos ↦
    (P.mem_activePosSet_iff.mp hpos).2.ne' (P.mem_degenerateSet_iff.mp h₀).2
/-- `degenerateSet` and `inactiveSet` are disjoint. -/
theorem disjoint_degenerateSet_inactiveSet (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ) :
    Disjoint (P.degenerateSet x y lam) (P.inactiveSet x y lam) :=
  Finset.disjoint_left.mpr fun _ h₀ hin ↦
    (P.mem_inactiveSet_iff.mp hin).1.ne (P.mem_degenerateSet_iff.mp h₀).1
/-- `activePosSet` and `inactiveSet` are disjoint. -/
theorem disjoint_activePosSet_inactiveSet (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) (lam : Fin p → ℝ) :
    Disjoint (P.activePosSet x y lam) (P.inactiveSet x y lam) :=
  Finset.disjoint_left.mpr fun _ hpos hin ↦
    (P.mem_activePosSet_iff.mp hpos).2.ne' (P.mem_inactiveSet_iff.mp hin).2
end Basic

section FeasibleProjections
variable {n m p q : ℕ} {P : KKTMPECProblem n m p q}
  {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} {lam : Fin p → ℝ}
theorem IsFeasible.upper_le (h : P.IsFeasible x y lam) (j : Fin q) :
    (P.upperXMat *ᵥ x.ofLp + P.upperYMat *ᵥ y.ofLp + P.upperRhs) j ≤ 0 := h.1 j
theorem IsFeasible.lam_nonneg (h : P.IsFeasible x y lam) (i : Fin p) : 0 ≤ lam i := h.2.1 i
theorem IsFeasible.lowerIneq_nonpos (h : P.IsFeasible x y lam) (i : Fin p) :
    P.lowerIneq i x y ≤ 0 := h.2.2.1 i
theorem IsFeasible.kktEqResidual_eq_zero (h : P.IsFeasible x y lam) : P.kktEqResidual x y lam = 0 :=
  h.2.2.2.1
theorem IsFeasible.dotProduct_eq_zero (h : P.IsFeasible x y lam) :
    lam ⬝ᵥ (fun i ↦ P.lowerIneq i x y) = 0 := h.2.2.2.2
/-- Complementarity holds coordinatewise at any KKT-feasible point: `lam i * g_i(x, y) = 0`. -/
theorem IsFeasible.mul_eq_zero (h : P.IsFeasible x y lam) (i : Fin p) :
    lam i * P.lowerIneq i x y = 0 :=
  (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦
    mul_nonpos_of_nonneg_of_nonpos (h.lam_nonneg j) (h.lowerIneq_nonpos j)).mp
    h.dotProduct_eq_zero i (Finset.mem_univ i)
/-- At any KKT-feasible point, `I₀ ∪ I₊ ∪ I₋ = Finset.univ`. -/
theorem degenerateSet_union_activePosSet_union_inactiveSet_eq_univ (h : P.IsFeasible x y lam) :
    P.degenerateSet x y lam ∪ P.activePosSet x y lam ∪ P.inactiveSet x y lam = Finset.univ := by
  ext i; simp only [Finset.mem_union, mem_degenerateSet_iff, mem_activePosSet_iff,
    mem_inactiveSet_iff, Finset.mem_univ, iff_true]
  rcases (h.lowerIneq_nonpos i).lt_or_eq with hlt | heq
  · exact Or.inr ⟨hlt, (mul_eq_zero.mp (h.mul_eq_zero i)).resolve_right hlt.ne⟩
  · rcases (h.lam_nonneg i).eq_or_lt with hlam0 | hlampos
    · exact Or.inl (Or.inl ⟨heq, hlam0.symm⟩)
    · exact Or.inl (Or.inr ⟨heq, hlampos⟩)
end FeasibleProjections
end KKTMPECProblem

/-! ### 6. Non-Degenerate Intended-Domain Witnesses -/
section Witnesses
/-- `MPECProgram` from Computational Problem 1: `F(x, y, w) = x + y - w` with `x ∈ ℝ`,
`y, w ≥ 0`, `y * w = 0`. -/
def compProblem1Program : MPECProgram 1 1 0 0 where
  obj x y w _ := (x 0) ^ 2 + (y 0) ^ 2 + (w 0) ^ 2
  eqMap x y w _ := ![x 0 + y 0 - w 0]
  upperMat := 0
  upperRhs := Fin.elim0

/-- Verification of Computational Problem 1 at `(1, 0, 0)` (degenerate non-feasible evaluation
point with `0 ∈ betaSet`, `alphaSet = ∅`, `gammaSet = ∅`, `phi = 1`) together with feasible
degenerate `(0, 0, 0)` and feasible strictly complementary `(1, 0, 1)`. -/
theorem compProblem1Program_witness :
    (0 : Fin 1) ∈ betaSet (![(0 : ℝ)] : Fin 1 → ℝ) ![0] ∧
      alphaSet (![(0 : ℝ)] : Fin 1 → ℝ) ![0] = ∅ ∧
      gammaSet (![(0 : ℝ)] : Fin 1 → ℝ) ![0] = ∅ ∧
      ¬ IsStrictlyComplementary (![(0 : ℝ)] : Fin 1 → ℝ) ![0] ∧
      compProblem1Program.phi ![1] ![0] ![0] Fin.elim0 = 1 ∧
      ¬ compProblem1Program.IsFeasible ![1] ![0] ![0] Fin.elim0 ∧
      compProblem1Program.IsFeasible ![0] ![0] ![0] Fin.elim0 ∧
      compProblem1Program.IsFeasible ![1] ![0] ![1] Fin.elim0 ∧
      IsStrictlyComplementary (![(0 : ℝ)] : Fin 1 → ℝ) ![1] := by
  refine ⟨by simp, by ext i; simp, by ext i; simp, fun h ↦ by have h0 := h 0; norm_num at h0,
    by simp [compProblem1Program, dotProduct], ?_, ?_, ?_, fun i ↦ by fin_cases i; norm_num⟩
  · intro h; have hF := congrFun h.eqMap_eq_zero 0; norm_num [compProblem1Program] at hF
  · rw [MPECProgram.isFeasible_iff]
    refine ⟨fun j ↦ Fin.elim0 j, ?_, fun i ↦ by fin_cases i; norm_num,
      fun i ↦ by fin_cases i; norm_num, by simp [dotProduct]⟩
    ext i; fin_cases i; simp [compProblem1Program]
  · rw [MPECProgram.isFeasible_iff]
    refine ⟨fun j ↦ Fin.elim0 j, ?_, fun i ↦ by fin_cases i; norm_num,
      fun i ↦ by fin_cases i; norm_num, by simp [dotProduct]⟩
    ext i; fin_cases i; norm_num [compProblem1Program]

/-- `LCPMPECProblem` from Computational Problem 2: minimize `(1 / 2) x^2 + x y + y^2` subject to
`x ≥ 0`, `w = -2 + x + y`, `y ≥ 0`, `w ≥ 0`, `y w = 0`. -/
noncomputable def compProblem2LCP : LCPMPECProblem 1 1 1 where
  obj x y := (1 / 2 : ℝ) * (x 0) ^ 2 + (x 0) * (y 0) + (y 0) ^ 2
  upperMat := Matrix.of ![![(-1 : ℝ)]]
  upperRhs := ![0]
  qVec := ![-2]
  NMat := Matrix.of ![![1]]
  MMat := Matrix.of ![![1]]

/-- Verification of Computational Problem 2: `MMat` is monotone, the interior iterate `(1, 2, 1)`
satisfies centrality with `residual = 0` and `phi = 2`, and `(2, 0, 0)` is a feasible solution. -/
theorem compProblem2LCP_witness :
    Complementarity.IsMonotoneMatrix compProblem2LCP.MMat ∧
      (![(1 : ℝ)] ∈ compProblem2LCP.upperSet) ∧
      IsInteriorComp (![(2 : ℝ)] : Fin 1 → ℝ) ![1] ∧
      IsCentral (1 / 2 : ℝ) (![(2 : ℝ)] : Fin 1 → ℝ) ![1] ∧
      compProblem2LCP.residual ![1] ![2] ![1] = 0 ∧
      compProblem2LCP.phi ![1] ![2] ![1] = 2 ∧
      ¬ compProblem2LCP.IsFeasible ![1] ![2] ![1] ∧
      compProblem2LCP.IsFeasible ![2] ![0] ![0] ∧
      compProblem2LCP.phi ![2] ![0] ![0] = 0 := by
  have hup : ∀ a : ℝ, a ≥ 0 → ![a] ∈ compProblem2LCP.upperSet := fun a ha j ↦ by
    fin_cases j; simp [compProblem2LCP, mulVec, dotProduct]; linarith
  have hint : IsInteriorComp (![(2 : ℝ)] : Fin 1 → ℝ) ![1] :=
    ⟨fun i ↦ by fin_cases i; norm_num, fun i ↦ by fin_cases i; norm_num⟩
  have hres0 : compProblem2LCP.residual ![1] ![2] ![1] = 0 := by
    ext i; fin_cases i; simp only [LCPMPECProblem.residual_apply, compProblem2LCP, mulVec,
      dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; norm_num
  have hfeas : compProblem2LCP.IsFeasible ![2] ![0] ![0] := by
    rw [LCPMPECProblem.isFeasible_iff]
    refine ⟨hup 2 (by norm_num), ?_, fun i ↦ by fin_cases i; norm_num,
      fun i ↦ by fin_cases i; norm_num, by simp [dotProduct]⟩
    ext i; fin_cases i; simp only [compProblem2LCP, mulVec, dotProduct, Fin.sum_univ_one,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Pi.add_apply]; norm_num
  refine ⟨fun v ↦ by simp [compProblem2LCP, dotProduct, mulVec, mul_self_nonneg],
    hup 1 (by norm_num), hint,
    ⟨hint, fun i ↦ by fin_cases i; norm_num [avgCompProduct, dotProduct]⟩,
    hres0, ?_, fun h ↦ ?_, hfeas, hfeas.phi_eq_zero⟩
  · rw [LCPMPECProblem.phi_apply, hres0, euclidNorm_zero, add_zero]; norm_num [dotProduct]
  · have hdot := h.dotProduct_eq_zero; norm_num [dotProduct] at hdot

/-- `VIMPECProblem` from Computational Problem 3: minimize `x^2 - y` over `x ∈ [-1, 1]` and
`y ∈ SOL(y ↦ y - x, ℝ_+)`. -/
def compProblem3VI : VIMPECProblem 1 1 where
  obj x y := (x 0) ^ 2 - y 0
  upperSet := {x | x 0 ∈ Set.Icc (-1 : ℝ) 1}
  lowerSet := {y | 0 ≤ y 0}
  lowerOp x y := y - x

/-- Exact parametric VI solution set for Computational Problem 3: `solSet x = {max (x 0) 0}`. -/
theorem compProblem3VI_solSet (x : EuclideanSpace ℝ (Fin 1)) :
    compProblem3VI.solSet x = {WithLp.toLp 2 ![max (x 0) 0]} := by
  rw [VIMPECProblem.solSet_def, GameTheory.viSolSet_eq_singleton_iff,
    GameTheory.isVariationalInequalitySol_iff]
  refine ⟨⟨by change (0 : ℝ) ≤ max (x 0) 0; exact le_max_right _ _, fun z hz ↦ ?_⟩,
    fun z hz ↦ ?_⟩
  · have hz0 : 0 ≤ z 0 := hz
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [compProblem3VI, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    change 0 ≤ (z 0 - max (x 0) 0) * (max (x 0) 0 - x 0)
    rcases le_total (x 0) 0 with hx0 | hx0
    · rw [max_eq_right hx0]; nlinarith
    · rw [max_eq_left hx0]; simp
  · rw [GameTheory.isVariationalInequalitySol_iff] at hz
    have hz0 : 0 ≤ z 0 := hz.1
    have h0 := hz.2 0 (le_rfl : (0 : ℝ) ≤ 0)
    have h1 := hz.2 (z + WithLp.toLp 2 ![1]) (by change (0 : ℝ) ≤ z 0 + 1; linarith)
    rw [PiLp.inner_apply, Fin.sum_univ_one] at h0 h1
    simp only [compProblem3VI, PiLp.sub_apply, PiLp.zero_apply, PiLp.add_apply,
      RCLike.inner_apply, conj_trivial] at h0 h1
    change 0 ≤ (0 - z 0) * (z 0 - x 0) at h0
    change 0 ≤ (z 0 + 1 - z 0) * (z 0 - x 0) at h1
    have hzx : x 0 ≤ z 0 := by linarith
    have hmul : z 0 * (z 0 - x 0) = 0 := by nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hzx)]
    suffices hcoord : z 0 = max (x 0) 0 by ext i; fin_cases i; simpa using hcoord
    rcases le_total (x 0) 0 with hx0 | hx0
    · rw [max_eq_right hx0]
      by_contra hne
      have hpos : 0 < z 0 := lt_of_le_of_ne hz0 (Ne.symm hne)
      exact hne ((mul_eq_zero.mp hmul).resolve_right (by linarith : 0 < z 0 - x 0).ne')
    · rw [max_eq_left hx0]
      rcases hx0.eq_or_lt with hx_eq | hx_pos
      · rcases hz0.eq_or_lt with hz_eq | hz_pos <;> [linarith;
          linarith [(mul_eq_zero.mp hmul).resolve_left hz_pos.ne']]
      · linarith [(mul_eq_zero.mp hmul).resolve_left (hx_pos.trans_le hzx).ne']

/-- Verification of Computational Problem 3 at `x = 0` and `x = 1` (and infeasibility at `2`). -/
theorem compProblem3VI_witness :
    compProblem3VI.solSet 0 = {0} ∧ compProblem3VI.IsFeasible 0 0 ∧
      compProblem3VI.solSet (WithLp.toLp 2 ![1]) = {WithLp.toLp 2 ![1]} ∧
      compProblem3VI.IsFeasible (WithLp.toLp 2 ![1]) (WithLp.toLp 2 ![1]) ∧
      ¬ compProblem3VI.IsFeasible (WithLp.toLp 2 ![2]) (WithLp.toLp 2 ![2]) := by
  have hsol0 : compProblem3VI.solSet 0 = {0} := by
    rw [compProblem3VI_solSet]; congr 1; ext i; fin_cases i; simp
  have hsol1 : compProblem3VI.solSet (WithLp.toLp 2 ![1]) = {WithLp.toLp 2 ![1]} := by
    rw [compProblem3VI_solSet]; congr 1; ext i; fin_cases i; simp
  refine ⟨hsol0, ?_, hsol1, ?_, fun h ↦ ?_⟩
  · rw [VIMPECProblem.isFeasible_iff_mem_solSet, hsol0]
    exact ⟨by norm_num [compProblem3VI], Set.mem_singleton _⟩
  · rw [VIMPECProblem.isFeasible_iff_mem_solSet, hsol1]
    exact ⟨by norm_num [compProblem3VI], Set.mem_singleton _⟩
  · have hx := h.mem_upperSet; norm_num [compProblem3VI] at hx

/-- Nontrivial `KKTMPECProblem` witness (`n = 1`, `m = 2`, `p = 3`, `q = 1`) with nonlinear
inequality `g₁(x, y) = y₀^2 - y₁ + x₀ - 1`, exhibiting `0 ∈ I₀`, `1 ∈ I₊`, and `2 ∈ I₋` at
`(x*, y*, λ*) = (![1], ![0, 0], ![0, 2, 0])`. -/
def kktPiecewiseWitnessProblem : KKTMPECProblem 1 2 3 1 where
  obj x y := (x 0) ^ 2 + (y 0 - 1) ^ 2 + (y 1) ^ 2
  upperXMat := Matrix.of ![![1]]
  upperYMat := Matrix.of ![![1, 1]]
  upperRhs := ![-2]
  lowerEq x y := WithLp.toLp 2 ![y 0, 2 * x 0 + y 1]
  lowerIneq i x y :=
    match i with
    | ⟨0, _⟩ => -y 0
    | ⟨1, _⟩ => (y 0) ^ 2 - y 1 + x 0 - 1
    | ⟨2, _⟩ => y 0 + y 1 - 1

private lemma hasGradientAt_proj_euclideanSpace {m : ℕ} (i : Fin m)
    (y : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) (EuclideanSpace.single i (1 : ℝ)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_fderiv ?_
  ext z; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, EuclideanSpace.single,
    PiLp.single_apply]

/-- Verification that `(![1], ![0, 0], ![0, 2, 0])` is KKT-feasible for
`kktPiecewiseWitnessProblem` with `0 ∈ degenerateSet`, `1 ∈ activePosSet`, `2 ∈ inactiveSet`. -/
theorem kktPiecewiseWitness_feasible_and_sets :
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let y : EuclideanSpace ℝ (Fin 2) := 0
    let lam : Fin 3 → ℝ := ![0, 2, 0]
    kktPiecewiseWitnessProblem.IsFeasible x y lam ∧
      0 ∈ kktPiecewiseWitnessProblem.degenerateSet x y lam ∧
      1 ∈ kktPiecewiseWitnessProblem.activePosSet x y lam ∧
      2 ∈ kktPiecewiseWitnessProblem.inactiveSet x y lam ∧
      kktPiecewiseWitnessProblem.degenerateSet x y lam = {0} ∧
      kktPiecewiseWitnessProblem.activePosSet x y lam = {1} := by
  intro x y lam
  have hgrad1 :
      gradient (kktPiecewiseWitnessProblem.lowerIneq 1 x) y = -EuclideanSpace.single 1 (1 : ℝ) := by
    have hp0 := (hasGradientAt_proj_euclideanSpace (0 : Fin 2) y).hasFDerivAt
    have hp1 := (hasGradientAt_proj_euclideanSpace (1 : Fin 2) y).hasFDerivAt
    have hf0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2)
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) y := by
      have hy0 : (y 0 : ℝ) = 0 := rfl; simpa [hy0] using hp0.pow 2
    have hfd : HasFDerivAt (kktPiecewiseWitnessProblem.lowerIneq 1 x)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-EuclideanSpace.single 1 (1 : ℝ)))
        y := by
      change HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2 - w 1 + x 0 - 1) _ y
      simpa only [zero_sub, map_neg] using ((hf0.fun_sub hp1).add_const (x 0)).sub_const 1
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hkkt : kktPiecewiseWitnessProblem.kktEqResidual x y lam = 0 := by
    ext j; rw [KKTMPECProblem.kktEqResidual_apply, Fin.sum_univ_three]
    have hlam0 : lam 0 = 0 := rfl; have hlam1 : lam 1 = 2 := rfl; have hlam2 : lam 2 = 0 := rfl
    rw [hlam0, hlam1, hlam2, hgrad1]
    fin_cases j <;> simp [kktPiecewiseWitnessProblem, x, y, EuclideanSpace.single]
  have hfeas : kktPiecewiseWitnessProblem.IsFeasible x y lam := by
    rw [KKTMPECProblem.isFeasible_iff]
    refine ⟨fun j ↦ by
        fin_cases j; simp only [kktPiecewiseWitnessProblem, mulVec, dotProduct, Fin.sum_univ_one,
          Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Pi.add_apply, x, y]
        norm_num,
      fun i ↦ by fin_cases i <;> norm_num [lam],
      fun i ↦ by fin_cases i <;> norm_num [kktPiecewiseWitnessProblem, x, y],
      hkkt, by simp [Fin.sum_univ_three, dotProduct, kktPiecewiseWitnessProblem, x, y, lam]⟩
  refine ⟨hfeas, by simp [kktPiecewiseWitnessProblem, y, lam],
    by simp [kktPiecewiseWitnessProblem, x, y, lam],
    by norm_num [kktPiecewiseWitnessProblem, y, lam],
    by ext i; fin_cases i <;> simp [kktPiecewiseWitnessProblem, x, y, lam],
    by ext i; fin_cases i <;> simp [kktPiecewiseWitnessProblem, x, y, lam]⟩
end Witnesses
end Papers.arxiv_2604_15690
