module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Hegde, Jon Cockayne, Chris. J. Oates,
   "Extrapolating from Regularised Solutions for Solving Ill-Conditioned Linear Systems in
   Machine Learning", arXiv:2606.30328 (v1), https://arxiv.org/abs/2606.30328. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Polynomial

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.TietzeExtension

/-!
# Polynomial Extrapolation, Lebesgue Functions, and Dilation Invariance

For `arXiv:2606.30328v1` (*Extrapolating from Regularised Solutions for Solving Ill-Conditioned
Linear Systems in Machine Learning* by Disha Hegde, Jon Cockayne, and Chris. J. Oates), this
module formalizes general polynomial extrapolation over `ℝ[X]`, Lagrange basis and Lebesgue
functions, the extrapolation projection operator `Π_Σ` and its exact operator norm, best-approximant
lemmas, and the convergence-acceleration analysis.

## Main declarations

- **Polynomial subspaces and unisolvence**: `polySubspace`, `basisVandermonde`, `basisVdm`,
  `IsUnisolvent`, `monomialBasis`, `polySubspace_monomialBasis`, `isUnisolvent_monomialBasis_iff`,
  `IsUnisolvent.injective`, `IsUnisolvent.linearIndependent`, `IsUnisolvent.finrank_polySubspace`.
- **Extrapolation estimator**: `polyInterp`, `vecPolyInterp`, `extrapEstimator`,
  `existsUnique_polyInterp`, `existsUnique_vecPolyInterp`.
- **Lagrange basis and Lebesgue function**: `lagrangeElem`, `eval_lagrangeElem_eq_vdm_div`,
  `lagrangeElem_monomialBasis_eq`, `sum_lagrangeElem_eq_one`, `lebesgueFn`,
  `lebesgueFn_monomialBasis_eq_lebesgueFunction`, `one_le_lebesgueFn`.
- **Extrapolation projection and quasi-optimality**: `extrapProjScalar`, `extrapProj`,
  `norm_extrapProjScalar_eq`, `bestSubspaceError`, `exists_bestApproximant_polySubspace`,
  `abs_sub_extrapProjScalar_le`.
- **Dilation invariance and convergence acceleration**: `IsDilationInvariant`,
  `isDilationInvariant_monomialBasis`, `IsUnisolvent.smul_of_dilationInvariant`,
  `lagrangeElem_smul`, `lebesgueFn_smul_zero`, `abs_sub_extrapProjScalar_smul_le`,
  `tendsto_extrapProjScalar_smul`, and the counterexamples
  `not_isUnisolvent_erratumBasis_one_third` and `erratum_prop2_counterexample`.

## Source correspondence

- `02_methodology.tex`:
  - Lines 28–47: `polySubspace`, `basisVandermonde`, `basisVdm`,
    `IsUnisolvent`, `polyInterp`, `vecPolyInterp`, `extrapEstimator`, `existsUnique_vecPolyInterp`.
  - Lines 61–70 (`\eqref{eq: leb fn}`): `lagrangeElem`, `eval_lagrangeElem_eq_vdm_div`,
    `lebesgueFn`.
  - Lines 101–109 (`\eqref{eq: op norm}`): `extrapProjScalar`, `extrapProj`.
- `A2_proofs.tex`:
  - Lines 16–41: `bestSubspaceError`, `exists_bestApproximant_polySubspace`,
    `norm_extrapProjScalar_eq`, `abs_sub_extrapProjScalar_le`.
  - Lines 47–81: `IsDilationInvariant`,
    `abs_sub_extrapProjScalar_smul_le`, `tendsto_extrapProjScalar_smul`, and erratum
    counterexamples `not_isUnisolvent_erratumBasis_one_third`, `erratum_prop2_counterexample`.

## Formalization Notes

In `A2_proofs.tex` (`\label{thm: conv acc}`, lines 47–81), the
stated convergence-acceleration bound for general polynomial spans $\mathcal{P}$ claims without a
dilation-invariance assumption on $\mathcal{P}$ that $\mathcal{P}$-unisolvence of
$\Sigma_{\mathrm{ref}}$ implies $\mathcal{P}$-unisolvence of $\Sigma_h = h \Sigma_{\mathrm{ref}}$
and $\lambda(0; \Sigma_h) = \lambda(0; \Sigma_{\mathrm{ref}})$ for all $h \in (0, 1]$. For
$\mathcal{P} = \mathrm{span}\{1, X - X^2\}$ and $\Sigma_{\mathrm{ref}} = \{1, 2\}$, $1 \in
\mathcal{P}$ and $\Sigma_{\mathrm{ref}}$ is $\mathcal{P}$-unisolvent with
$\lambda(0; \Sigma_{\mathrm{ref}}) = 1$, yet $\Sigma_{1/3}$ fails unisolvence
(`not_isUnisolvent_erratumBasis_one_third`) and at $h = 1/4$, $\lambda(0; \Sigma_{1/4}) = 7$
violates the bound (`erratum_prop2_counterexample`). The repaired statement
(`abs_sub_extrapProjScalar_smul_le`) holds under `IsDilationInvariant p` (in particular for the
standard monomial subspace `monomialBasis n`).
-/

@[expose] public section

open scoped Matrix Polynomial Topology
open Filter Set

namespace Papers.arxiv_2606_30328

/-! ### 1. Polynomial Basis Subspaces, Vandermonde Matrix, and Unisolvence -/

section SubspaceAndUnisolvence

/-- Subspace `P = span {p_0, ..., p_{n-1}}` of `ℝ[X]` spanned by `p : Fin n → ℝ[X]`. -/
noncomputable def polySubspace {n : ℕ} (p : Fin n → ℝ[X]) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range p)

/-- Definitional formula for `polySubspace`. -/
theorem polySubspace_def {n : ℕ} (p : Fin n → ℝ[X]) :
    polySubspace p = Submodule.span ℝ (Set.range p) :=
  rfl

/-- Every basis element `p j` belongs to `polySubspace p`. -/
@[simp]
theorem mem_polySubspace_self {n : ℕ} (p : Fin n → ℝ[X]) (j : Fin n) :
    p j ∈ polySubspace p :=
  Submodule.subset_span ⟨j, rfl⟩

/-- Generalized Vandermonde matrix `V(σ)_{i, j} = (p j).eval (σ i)`. -/
noncomputable def basisVandermonde {m n : ℕ} (p : Fin m → ℝ[X]) (σ : Fin n → ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (p j).eval (σ i)

/-- Definitional formula for `basisVandermonde`. -/
theorem basisVandermonde_def {m n : ℕ} (p : Fin m → ℝ[X]) (σ : Fin n → ℝ) :
    basisVandermonde p σ = Matrix.of fun i j ↦ (p j).eval (σ i) :=
  rfl

/-- Entrywise evaluation of `basisVandermonde`. -/
@[simp, grind =]
theorem basisVandermonde_apply {m n : ℕ} (p : Fin m → ℝ[X]) (σ : Fin n → ℝ) (i : Fin n)
    (j : Fin m) :
    basisVandermonde p σ i j = (p j).eval (σ i) :=
  rfl

/-- Generalized Vandermonde determinant `VDM(σ) = det(V(σ))`. -/
noncomputable def basisVdm {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) : ℝ :=
  (basisVandermonde p σ).det

/-- Definitional formula for `basisVdm`. -/
theorem basisVdm_def {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) :
    basisVdm p σ = (basisVandermonde p σ).det :=
  rfl

/-- A node configuration `σ : Fin n → ℝ` is `P`-unisolvent when `basisVdm p σ ≠ 0`. -/
def IsUnisolvent {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) : Prop :=
  basisVdm p σ ≠ 0

/-- Definitional characterization of `IsUnisolvent`. -/
theorem isUnisolvent_def {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) :
    IsUnisolvent p σ ↔ basisVdm p σ ≠ 0 :=
  Iff.rfl

/-- Equivalence characterization of `IsUnisolvent` as invertibility of `basisVandermonde p σ`. -/
theorem isUnisolvent_iff_isUnit {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) :
    IsUnisolvent p σ ↔ IsUnit (basisVandermonde p σ) := by
  rw [isUnisolvent_def, basisVdm_def, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Standard monomial basis `j ↦ X ^ j` of degree `< n`. -/
noncomputable def monomialBasis (n : ℕ) : Fin n → ℝ[X] :=
  fun j ↦ Polynomial.X ^ (j : ℕ)

/-- Definitional formula for `monomialBasis`. -/
theorem monomialBasis_def (n : ℕ) :
    monomialBasis n = fun j : Fin n ↦ Polynomial.X ^ (j : ℕ) :=
  rfl

/-- Evaluation of `monomialBasis`. -/
@[simp, grind =]
theorem monomialBasis_apply (n : ℕ) (j : Fin n) :
    monomialBasis n j = Polynomial.X ^ (j : ℕ) :=
  rfl

/-- The span of `monomialBasis n` coincides with `Polynomial.degreeLT ℝ n`. -/
theorem polySubspace_monomialBasis (n : ℕ) :
    polySubspace (monomialBasis n) = Polynomial.degreeLT ℝ n := by
  refine le_antisymm ?_ ?_
  · rw [polySubspace_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Polynomial.mem_degreeLT.mpr (by
      rw [monomialBasis_apply, Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr j.isLt)
  · intro q hq
    rw [Polynomial.mem_degreeLT] at hq
    have hcoeff_sum : ∀ (s : Finset ℕ) (g : ℕ → ℝ[X]) (k : ℕ),
        (∑ j ∈ s, g j).coeff k = ∑ j ∈ s, (g j).coeff k := by
      intro s g k
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    have hsum : q = ∑ j ∈ Finset.range n, Polynomial.C (q.coeff j) * Polynomial.X ^ j := by
      ext k
      rw [hcoeff_sum]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hk : k < n
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hkn; exact absurd (Finset.mem_range.mpr hk) hkn
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hq
            (Nat.cast_le.mpr (not_lt.mp hk)))
        · intro b hb
          have hbn : b < n := Finset.mem_range.mp hb
          simp [(Nat.ne_of_lt (lt_of_lt_of_le hbn (not_lt.mp hk))).symm]
    rw [hsum]
    refine (polySubspace (monomialBasis n)).sum_mem fun k hk ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    exact (polySubspace (monomialBasis n)).smul_mem _
      (Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩)

/-- For `monomialBasis n`, `basisVandermonde` equals `Matrix.vandermonde σ`. -/
theorem basisVandermonde_monomialBasis (n : ℕ) (σ : Fin n → ℝ) :
    basisVandermonde (monomialBasis n) σ = Matrix.vandermonde σ := by
  ext i j
  simp [Matrix.vandermonde_apply]

/-- For `monomialBasis n`, `IsUnisolvent` is equivalent to pairwise distinctness of `σ`. -/
@[simp, grind =]
theorem isUnisolvent_monomialBasis_iff {n : ℕ} {σ : Fin n → ℝ} :
    IsUnisolvent (monomialBasis n) σ ↔ Function.Injective σ := by
  rw [isUnisolvent_def, basisVdm_def, basisVandermonde_monomialBasis,
    Matrix.det_vandermonde_ne_zero_iff]

/-- Every `P`-unisolvent node vector `σ` is injective. -/
theorem IsUnisolvent.injective {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) : Function.Injective σ := by
  intro i j hij
  by_contra hne
  apply huni
  rw [basisVdm_def]
  exact Matrix.det_zero_of_row_eq hne (funext fun k ↦ by simp [hij])

/-- Every `P`-unisolvent basis `p` is linearly independent over `ℝ`. -/
theorem IsUnisolvent.linearIndependent {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) : LinearIndependent ℝ p := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : basisVandermonde p σ *ᵥ c = 0 := by
    ext i
    have hi := congrArg (fun q : ℝ[X] ↦ q.eval (σ i)) hc
    rw [Polynomial.eval_finsetSum, Polynomial.eval_zero] at hi
    simpa [Matrix.mulVec, dotProduct, Polynomial.eval_smul, mul_comm] using hi
  have hunit : IsUnit (basisVandermonde p σ) := (isUnisolvent_iff_isUnit p σ).mp huni
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero hmul)

/-- Any `P`-unisolvent tuple `(p, σ)` yields a vector-space basis of `polySubspace p`. -/
noncomputable def IsUnisolvent.basis {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) : Module.Basis (Fin n) ℝ (polySubspace p) :=
  Module.Basis.span huni.linearIndependent

/-- Under `IsUnisolvent p σ`, `polySubspace p` has dimension `n`. -/
theorem IsUnisolvent.finrank_polySubspace {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) : Module.finrank ℝ (polySubspace p) = n := by
  rw [Module.finrank_eq_card_basis huni.basis, Fintype.card_fin]

/-- Under `IsUnisolvent p σ`, any `q ∈ polySubspace p` vanishing at all `σ i` is zero. -/
theorem IsUnisolvent.eq_zero_of_eval_eq_zero {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) {q : ℝ[X]} (hq : q ∈ polySubspace p)
    (heval : ∀ i : Fin n, q.eval (σ i) = 0) : q = 0 := by
  rw [polySubspace_def, Submodule.mem_span_range_iff_exists_fun] at hq
  obtain ⟨c, rfl⟩ := hq
  have hmul : basisVandermonde p σ *ᵥ c = 0 := by
    ext i
    have hi := heval i
    rw [Polynomial.eval_finsetSum] at hi
    simpa [Matrix.mulVec, dotProduct, Polynomial.eval_smul, mul_comm] using hi
  have hc : c = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero
      ((Matrix.isUnit_iff_isUnit_det _).mp ((isUnisolvent_iff_isUnit p σ).mp huni)).ne_zero hmul
  simp [hc]

end SubspaceAndUnisolvence

/-! ### 2. Polynomial Interpolation and the Extrapolation Estimator (Definition 1) -/

section InterpolationAndExtrapolation

/-- The unique `P`-interpolant (when `IsUnisolvent p σ`) matching node values `y : Fin n → ℝ` on
`σ : Fin n → ℝ`, computed via `(basisVandermonde p σ)⁻¹ *ᵥ y`. -/
noncomputable def polyInterp {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ)
    (y : Fin n → ℝ) : ℝ[X] :=
  ∑ j : Fin n, ((basisVandermonde p σ)⁻¹ *ᵥ y) j • p j

/-- Definitional formula for `polyInterp`. -/
theorem polyInterp_def {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) (y : Fin n → ℝ) :
    polyInterp p σ y = ∑ j : Fin n, ((basisVandermonde p σ)⁻¹ *ᵥ y) j • p j :=
  rfl

/-- `polyInterp p σ y` always belongs to `polySubspace p`. -/
theorem polyInterp_mem {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) (y : Fin n → ℝ) :
    polyInterp p σ y ∈ polySubspace p :=
  (polySubspace p).sum_mem fun j _ ↦ (polySubspace p).smul_mem _ (mem_polySubspace_self p j)

/-- Linearity of `polyInterp` under addition of nodal data. -/
theorem polyInterp_add {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) (y₁ y₂ : Fin n → ℝ) :
    polyInterp p σ (y₁ + y₂) = polyInterp p σ y₁ + polyInterp p σ y₂ := by
  simp [polyInterp_def, Matrix.mulVec_add, add_smul, Finset.sum_add_distrib]

/-- Linearity of `polyInterp` under scalar multiplication of nodal data. -/
theorem polyInterp_smul {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) (c : ℝ) (y : Fin n → ℝ) :
    polyInterp p σ (c • y) = c • polyInterp p σ y := by
  simp [polyInterp_def, Matrix.mulVec_smul, smul_smul, Finset.smul_sum]

/-- At each interpolation node `σ i`, `polyInterp p σ y` equals `y i` under unisolvence. -/
@[simp]
theorem eval_polyInterp_node {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) (y : Fin n → ℝ) (i : Fin n) :
    (polyInterp p σ y).eval (σ i) = y i := by
  have hdet : IsUnit (basisVandermonde p σ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isUnisolvent_iff_isUnit p σ).mp huni)
  have hmul : (basisVandermonde p σ *ᵥ ((basisVandermonde p σ)⁻¹ *ᵥ y)) i = y i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  simpa only [polyInterp_def, Matrix.mulVec, dotProduct, basisVandermonde_apply,
    Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, mul_comm] using hmul

/-- Uniqueness of polynomial interpolation in `polySubspace p` under `IsUnisolvent p σ`. -/
theorem IsUnisolvent.eq_polyInterp {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) {q : ℝ[X]} (hq : q ∈ polySubspace p) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, q.eval (σ i) = y i) :
    q = polyInterp p σ y := by
  rw [← sub_eq_zero]
  exact huni.eq_zero_of_eval_eq_zero ((polySubspace p).sub_mem hq (polyInterp_mem p σ y))
    fun i ↦ by simp [hy i, eval_polyInterp_node huni]

/-- Exact existence and uniqueness of an interpolant in `polySubspace p` on `P`-unisolvent nodes. -/
theorem existsUnique_polyInterp {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) (y : Fin n → ℝ) :
    ∃! q : ℝ[X], q ∈ polySubspace p ∧ ∀ i : Fin n, q.eval (σ i) = y i :=
  ⟨polyInterp p σ y, ⟨polyInterp_mem p σ y, eval_polyInterp_node huni y⟩,
    fun _ ⟨hq, hy⟩ ↦ huni.eq_polyInterp hq hy⟩

/-- Polynomial reproduction: `polyInterp p σ` fixes any `q ∈ polySubspace p`. -/
theorem polyInterp_self {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) {q : ℝ[X]} (hq : q ∈ polySubspace p) :
    polyInterp p σ (fun i ↦ q.eval (σ i)) = q :=
  (huni.eq_polyInterp hq fun _ ↦ rfl).symm

/-- Coordinatewise `P`-interpolant `f_n ∈ P^d` of `f : ℝ → Fin d → ℝ` on nodes `σ`. -/
noncomputable def vecPolyInterp {n d : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ)
    (f : ℝ → Fin d → ℝ) (k : Fin d) : ℝ[X] :=
  polyInterp p σ (fun i ↦ f (σ i) k)

/-- Definitional formula for `vecPolyInterp`. -/
theorem vecPolyInterp_def {n d : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ)
    (f : ℝ → Fin d → ℝ) (k : Fin d) :
    vecPolyInterp p σ f k = polyInterp p σ (fun i ↦ f (σ i) k) :=
  rfl

/-- Each coordinate of `vecPolyInterp p σ f` lies in `polySubspace p`. -/
theorem vecPolyInterp_mem {n d : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ)
    (f : ℝ → Fin d → ℝ) (k : Fin d) :
    vecPolyInterp p σ f k ∈ polySubspace p :=
  polyInterp_mem p σ _

/-- Existence and uniqueness of the vector-valued polynomial interpolant `f_n ∈ P^d` under
`IsUnisolvent p σ`. -/
theorem existsUnique_vecPolyInterp {n d : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) (f : ℝ → Fin d → ℝ) :
    ∃! q : Fin d → ℝ[X], (∀ k, q k ∈ polySubspace p) ∧
      (∀ i k, (q k).eval (σ i) = f (σ i) k) := by
  refine ⟨vecPolyInterp p σ f, ⟨vecPolyInterp_mem p σ f, fun i k ↦
    eval_polyInterp_node huni _ i⟩, fun q ⟨hq, hq_eq⟩ ↦ ?_⟩
  ext1 k
  exact huni.eq_polyInterp (hq k) fun i ↦ hq_eq i k

/-- The extrapolation estimator `f_n(0) ∈ ℝ^d`: coordinatewise
evaluation at `0` of the polynomial interpolant of `f` on `σ`. -/
noncomputable def extrapEstimator {n d : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ)
    (f : ℝ → Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ (vecPolyInterp p σ f k).eval 0

/-- Definitional formula for `extrapEstimator`. -/
theorem extrapEstimator_def {n d : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ)
    (f : ℝ → Fin d → ℝ) :
    extrapEstimator p σ f = fun k ↦ (vecPolyInterp p σ f k).eval 0 :=
  rfl

end InterpolationAndExtrapolation

/-! ### 3. Lagrange Basis, Cramer Determinant Ratio, and Lebesgue Function -/

section LagrangeAndLebesgue

/-- The `i`-th generalized Lagrange basis polynomial `ℓ_i(·; σ) ∈ P` satisfying
`ℓ_i(σ_j; σ) = δ_{i,j}`. -/
noncomputable def lagrangeElem {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  polyInterp p σ (Pi.single i 1)

/-- Definitional formula for `lagrangeElem`. -/
theorem lagrangeElem_def {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) (i : Fin n) :
    lagrangeElem p σ i = polyInterp p σ (Pi.single i 1) :=
  rfl

/-- Every generalized Lagrange basis polynomial belongs to `polySubspace p`. -/
theorem lagrangeElem_mem {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) (i : Fin n) :
    lagrangeElem p σ i ∈ polySubspace p :=
  polyInterp_mem p σ _

/-- Kronecker delta evaluation property `ℓ_i(σ j; σ) = if j = i then 1 else 0`. -/
@[simp]
theorem eval_lagrangeElem_node {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) (i j : Fin n) :
    (lagrangeElem p σ i).eval (σ j) = if j = i then 1 else 0 := by
  simpa only [lagrangeElem_def, Pi.single_apply] using eval_polyInterp_node huni (Pi.single i 1) j

/-- Lagrange expansion of `polyInterp p σ y`. -/
theorem polyInterp_eq_sum_smul_lagrangeElem {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) (y : Fin n → ℝ) :
    polyInterp p σ y = ∑ i : Fin n, y i • lagrangeElem p σ i := by
  refine (huni.eq_polyInterp ((polySubspace p).sum_mem fun i _ ↦
    (polySubspace p).smul_mem _ (lagrangeElem_mem p σ i)) fun j ↦ ?_).symm
  simp [Polynomial.eval_finsetSum, Polynomial.eval_smul, eval_lagrangeElem_node huni]

/-- Cramer's determinant ratio formula for generalized Lagrange polynomials:
`ℓ_i(x; σ) = VDM(Function.update σ i x) / VDM(σ)`. -/
theorem eval_lagrangeElem_eq_vdm_div {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (huni : IsUnisolvent p σ) (i : Fin n) (x : ℝ) :
    (lagrangeElem p σ i).eval x = basisVdm p (Function.update σ i x) / basisVdm p σ := by
  have hdet_ne : basisVdm p σ ≠ 0 := huni
  rw [eq_div_iff hdet_ne]
  let V := basisVandermonde p σ
  let v : Fin n → ℝ := fun j ↦ (p j).eval x
  have hupd : basisVandermonde p (Function.update σ i x) = V.updateRow i v := by
    ext r c
    by_cases hr : r = i
    · subst hr; simp [V, v]
    · simp [V, hr]
  have hdet_upd : basisVdm p (Function.update σ i x) = Vᵀ.cramer v i := by
    rw [basisVdm_def, hupd, ← Matrix.det_transpose, Matrix.cramer_apply]
    congr 1
    ext r c
    by_cases hc : c = i
    · subst hc; simp [Matrix.updateRow_apply]
    · simp [Matrix.updateRow_apply, hc]
  have hcramer : Vᵀ.cramer v = V.adjugateᵀ *ᵥ v := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.adjugate_transpose]
  have hV_unit : IsUnit V.det :=
    (Matrix.isUnit_iff_isUnit_det V).mp ((isUnisolvent_iff_isUnit p σ).mp huni)
  have hinv_eq : V⁻¹ = V.det⁻¹ • V.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hlhs : (lagrangeElem p σ i).eval x = ∑ j : Fin n, V⁻¹ j i * v j := by
    simp only [lagrangeElem_def, polyInterp_def, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, V, v]
  rw [hlhs, hinv_eq, hdet_upd, hcramer]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [basisVdm_def]
  change (∑ j, V.det⁻¹ * V.adjugate j i * v j) * V.det = ∑ j, V.adjugate j i * v j
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hVdet : V.det ≠ 0 := hdet_ne
  field_simp [hVdet]

/-- For the monomial basis `monomialBasis n` on pairwise distinct nodes `σ`, `lagrangeElem`
coincides with Mathlib's `Lagrange.basis Finset.univ σ`. -/
theorem lagrangeElem_monomialBasis_eq {n : ℕ} {σ : Fin n → ℝ} (hσ : Function.Injective σ)
    (i : Fin n) :
    lagrangeElem (monomialBasis n) σ i = Lagrange.basis Finset.univ σ i := by
  have huni : IsUnisolvent (monomialBasis n) σ := isUnisolvent_monomialBasis_iff.mpr hσ
  have hdeg : (Lagrange.basis Finset.univ σ i).degree < (n : WithBot ℕ) := by
    rw [Lagrange.degree_basis hσ.injOn (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact Nat.cast_lt.mpr (Nat.sub_lt (Fin.pos i) Nat.one_pos)
  have hmem : Lagrange.basis Finset.univ σ i ∈ polySubspace (monomialBasis n) := by
    rw [polySubspace_monomialBasis]
    exact Polynomial.mem_degreeLT.mpr hdeg
  refine (huni.eq_polyInterp hmem fun j ↦ ?_).symm
  by_cases hji : j = i
  · subst hji; simpa using Lagrange.eval_basis_self hσ.injOn (Finset.mem_univ j)
  · simp [hji, Lagrange.eval_basis_of_ne (Ne.symm hji) (Finset.mem_univ j)]

/-- Partition of unity: when `1 ∈ polySubspace p` and `σ` is `P`-unisolvent, the generalized
Lagrange polynomials sum to `1`. -/
theorem sum_lagrangeElem_eq_one {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (h1 : (1 : ℝ[X]) ∈ polySubspace p) (huni : IsUnisolvent p σ) :
    ∑ i : Fin n, lagrangeElem p σ i = 1 := by
  have hmem : ∑ i : Fin n, lagrangeElem p σ i ∈ polySubspace p :=
    (polySubspace p).sum_mem fun i _ ↦ lagrangeElem_mem p σ i
  rw [← sub_eq_zero]
  refine huni.eq_zero_of_eval_eq_zero ((polySubspace p).sub_mem hmem h1) fun j ↦ ?_
  simp [Polynomial.eval_finsetSum, eval_lagrangeElem_node huni]

/-- The Lebesgue function `λ(x; σ) = ∑ i, |ℓ_i(x; σ)|` (`\eqref{eq: leb fn}`). -/
noncomputable def lebesgueFn {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin n, |(lagrangeElem p σ i).eval x|

/-- Definitional formula for `lebesgueFn`. -/
theorem lebesgueFn_def {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) (x : ℝ) :
    lebesgueFn p σ x = ∑ i : Fin n, |(lagrangeElem p σ i).eval x| :=
  rfl

/-- `lebesgueFn` is always nonnegative. -/
theorem lebesgueFn_nonneg {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ) (x : ℝ) :
    0 ≤ lebesgueFn p σ x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Whenever `1 ∈ polySubspace p` and `σ` is `P`-unisolvent, `1 ≤ lebesgueFn p σ x` for all
`x : ℝ`. -/
theorem one_le_lebesgueFn {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    (h1 : (1 : ℝ[X]) ∈ polySubspace p) (huni : IsUnisolvent p σ) (x : ℝ) :
    1 ≤ lebesgueFn p σ x := by
  have hsum : ∑ i : Fin n, (lagrangeElem p σ i).eval x = 1 := by
    rw [← Polynomial.eval_finsetSum, sum_lagrangeElem_eq_one h1 huni, Polynomial.eval_one]
  calc
    (1 : ℝ) = |∑ i : Fin n, (lagrangeElem p σ i).eval x| := by simp [hsum]
    _ ≤ ∑ i : Fin n, |(lagrangeElem p σ i).eval x| := Finset.abs_sum_le_sum_abs _ _
    _ = lebesgueFn p σ x := rfl

/-- Bridge to `PaperLib`'s `Lagrange.lebesgueFunction`: for `monomialBasis (m + 1)` and
injective nodes `σ`, `lebesgueFn` agrees pointwise with `Lagrange.lebesgueFunction a b σ`. -/
theorem lebesgueFn_monomialBasis_eq_lebesgueFunction {m : ℕ} (a b : ℝ) {σ : Fin (m + 1) → ℝ}
    (hσ : Function.Injective σ) (t : Set.Icc a b) :
    lebesgueFn (monomialBasis (m + 1)) σ t.1 = Lagrange.lebesgueFunction a b σ t := by
  rw [lebesgueFn_def, Lagrange.lebesgueFunction_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [lagrangeElem_monomialBasis_eq hσ i]

end LagrangeAndLebesgue

/-! ### 4. Extrapolation Projection `Π_Σ`, Operator Norm, and Proposition 1 -/

section ProjectionAndProp1

/-- Continuous linear scalar extrapolation projection `Π_Σ : C([0, σ_max], ℝ) →L[ℝ] ℝ` sending
`f` to `f_n(0)` (`\eqref{eq: op norm}`). -/
noncomputable def extrapProjScalar {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ)
    {σ_max : ℝ} (hσ : ∀ i : Fin n, σ i ∈ Set.Icc 0 σ_max) :
    C(Set.Icc 0 σ_max, ℝ) →L[ℝ] ℝ where
  toFun f := (polyInterp p σ (fun i ↦ f ⟨σ i, hσ i⟩)).eval 0
  map_add' f g := by
    have hfun : (fun i ↦ (f + g) ⟨σ i, hσ i⟩) =
        (fun i ↦ f ⟨σ i, hσ i⟩) + (fun i ↦ g ⟨σ i, hσ i⟩) := rfl
    rw [hfun, polyInterp_add, Polynomial.eval_add]
  map_smul' c f := by
    have hfun : (fun i ↦ (c • f) ⟨σ i, hσ i⟩) = c • (fun i ↦ f ⟨σ i, hσ i⟩) := rfl
    rw [hfun, polyInterp_smul, Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
  cont := by
    have hform : (fun f : C(Set.Icc 0 σ_max, ℝ) ↦
        (polyInterp p σ (fun i ↦ f ⟨σ i, hσ i⟩)).eval 0) =
        fun f ↦ ∑ j : Fin n, (∑ i : Fin n,
          (basisVandermonde p σ)⁻¹ j i * f ⟨σ i, hσ i⟩) * (p j).eval 0 := by
      ext f
      simp [polyInterp_def, Matrix.mulVec, dotProduct, Polynomial.eval_finsetSum,
        Polynomial.eval_smul]
    rw [hform]
    have hev : ∀ i : Fin n,
        Continuous (fun f : C(Set.Icc 0 σ_max, ℝ) ↦ f ⟨σ i, hσ i⟩) := fun i ↦
      (ContinuousMap.evalCLM ℝ (⟨σ i, hσ i⟩ : Set.Icc 0 σ_max)).continuous
    fun_prop

/-- Definitional formula for `extrapProjScalar`. -/
theorem extrapProjScalar_def {n : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ)
    {σ_max : ℝ} (hσ : ∀ i : Fin n, σ i ∈ Set.Icc 0 σ_max)
    (f : C(Set.Icc 0 σ_max, ℝ)) :
    extrapProjScalar p σ hσ f = (polyInterp p σ (fun i ↦ f ⟨σ i, hσ i⟩)).eval 0 :=
  rfl

/-- Lagrange-sum expansion of `extrapProjScalar` under `IsUnisolvent p σ`. -/
theorem extrapProjScalar_apply_eq_sum {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    {σ_max : ℝ} (hσ : ∀ i : Fin n, σ i ∈ Set.Icc 0 σ_max) (huni : IsUnisolvent p σ)
    (f : C(Set.Icc 0 σ_max, ℝ)) :
    extrapProjScalar p σ hσ f = ∑ i : Fin n, f ⟨σ i, hσ i⟩ * (lagrangeElem p σ i).eval 0 := by
  rw [extrapProjScalar_def, polyInterp_eq_sum_smul_lagrangeElem huni]
  simp [Polynomial.eval_finsetSum, Polynomial.eval_smul]

/-- Reproduction of `polySubspace p`: for `q ∈ polySubspace p` and `IsUnisolvent p σ`,
`extrapProjScalar` fixes `q` at `0`. -/
theorem extrapProjScalar_toContinuousMapOn {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    {σ_max : ℝ} (hσ : ∀ i : Fin n, σ i ∈ Set.Icc 0 σ_max) (huni : IsUnisolvent p σ)
    {q : ℝ[X]} (hq : q ∈ polySubspace p) :
    extrapProjScalar p σ hσ (q.toContinuousMapOn (Set.Icc 0 σ_max)) = q.eval 0 := by
  rw [extrapProjScalar_def]
  have heval : (fun i : Fin n ↦ (q.toContinuousMapOn (Set.Icc 0 σ_max)) ⟨σ i, hσ i⟩) =
      fun i : Fin n ↦ q.eval (σ i) := by
    ext i
    simp
  rw [heval, polyInterp_self huni hq]

/-- Vector-valued continuous linear extrapolation projection
`Π_Σ : C([0, σ_max], ℝ^d) →L[ℝ] ℝ^d` (`\eqref{eq: op norm}`). -/
noncomputable def extrapProj {n d : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ)
    {σ_max : ℝ} (hσ : ∀ i : Fin n, σ i ∈ Set.Icc 0 σ_max) :
    C(Set.Icc 0 σ_max, Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun k ↦
    (extrapProjScalar p σ hσ).comp
      ((ContinuousLinearMap.proj (R := ℝ) k).compLeftContinuous ℝ (Set.Icc 0 σ_max))

/-- Definitional formula for `extrapProj`. -/
theorem extrapProj_def {n d : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ)
    {σ_max : ℝ} (hσ : ∀ i : Fin n, σ i ∈ Set.Icc 0 σ_max) :
    extrapProj (d := d) p σ hσ =
      ContinuousLinearMap.pi fun k ↦
        (extrapProjScalar p σ hσ).comp
          ((ContinuousLinearMap.proj (R := ℝ) k).compLeftContinuous ℝ (Set.Icc 0 σ_max)) :=
  rfl

/-- Coordinatewise action of `extrapProj`. -/
@[simp]
theorem extrapProj_apply {n d : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ)
    {σ_max : ℝ} (hσ : ∀ i : Fin n, σ i ∈ Set.Icc 0 σ_max)
    (f : C(Set.Icc 0 σ_max, Fin d → ℝ)) (k : Fin d) :
    extrapProj (d := d) p σ hσ f k =
      (polyInterp p σ (fun i ↦ f ⟨σ i, hσ i⟩ k)).eval 0 :=
  rfl

/-- Agreement between `extrapProj` on a continuous function and `extrapEstimator` on its ambient
extension. -/
theorem extrapProj_eq_extrapEstimator {n d : ℕ} (p : Fin n → ℝ[X]) (σ : Fin n → ℝ)
    {σ_max : ℝ} (hσ : ∀ i : Fin n, σ i ∈ Set.Icc 0 σ_max)
    (f : ℝ → Fin d → ℝ) (fc : C(Set.Icc 0 σ_max, Fin d → ℝ))
    (hfc : ∀ i : Fin n, fc ⟨σ i, hσ i⟩ = f (σ i)) :
    extrapProj p σ hσ fc = extrapEstimator p σ f := by
  ext k
  simp [extrapProj_apply, extrapEstimator_def, vecPolyInterp_def, hfc]

/-- Exact operator norm identity for the extrapolation projection (`\eqref{eq: op proj norm}`):
for `P`-unisolvent nodes `σ ⊂ [0, σ_max]`, `‖extrapProjScalar p σ hσ‖ = lebesgueFn p σ 0`. -/
theorem norm_extrapProjScalar_eq {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    {σ_max : ℝ} (hσ : ∀ i : Fin n, σ i ∈ Set.Icc 0 σ_max) (huni : IsUnisolvent p σ) :
    ‖extrapProjScalar p σ hσ‖ = lebesgueFn p σ 0 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (lebesgueFn_nonneg p σ 0) fun f ↦ ?_
    rw [Real.norm_eq_abs, extrapProjScalar_apply_eq_sum hσ huni f]
    calc
      |∑ i : Fin n, f ⟨σ i, hσ i⟩ * (lagrangeElem p σ i).eval 0|
          ≤ ∑ i : Fin n, |f ⟨σ i, hσ i⟩ * (lagrangeElem p σ i).eval 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |f ⟨σ i, hσ i⟩| * |(lagrangeElem p σ i).eval 0| := by
            simp_rw [abs_mul]
      _ ≤ ∑ i : Fin n, ‖f‖ * |(lagrangeElem p σ i).eval 0| := by
            gcongr with i
            simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨σ i, hσ i⟩
      _ = lebesgueFn p σ 0 * ‖f‖ := by
            rw [← Finset.mul_sum, mul_comm, lebesgueFn_def]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [lebesgueFn_def, Finset.univ_eq_empty, Finset.sum_empty]
      exact norm_nonneg _
    · let e : Fin n → Set.Icc 0 σ_max := fun i ↦ ⟨σ i, hσ i⟩
      have he_inj : Function.Injective e := fun i j hij ↦
        huni.injective (congrArg Subtype.val hij)
      have he : Topology.IsClosedEmbedding e :=
        continuous_of_discreteTopology.isClosedEmbedding he_inj
      let f₀ : C(Fin n, ℝ) :=
        ⟨fun i ↦ if 0 ≤ (lagrangeElem p σ i).eval 0 then 1 else -1, continuous_of_discreteTopology⟩
      have hf₀ : ∀ i, f₀ i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
        change (if 0 ≤ _ then (1 : ℝ) else -1) ∈ Set.Icc (-1 : ℝ) 1
        split_ifs <;> constructor <;> norm_num
      obtain ⟨g, hg_mem, hg_ext⟩ :=
        f₀.exists_extension_forall_mem_of_isClosedEmbedding hf₀ ⟨0, by norm_num⟩ he
      have hg_norm : ‖g‖ ≤ 1 := by
        refine (ContinuousMap.norm_le g zero_le_one).mpr fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_le]
        exact hg_mem y
      calc
        lebesgueFn p σ 0
            = ∑ i : Fin n, |(lagrangeElem p σ i).eval 0| := lebesgueFn_def p σ 0
        _ = ∑ i : Fin n, g ⟨σ i, hσ i⟩ * (lagrangeElem p σ i).eval 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hgi : g ⟨σ i, hσ i⟩ = f₀ i := congr_fun hg_ext i
              rw [hgi]
              change _ = (if 0 ≤ _ then (1 : ℝ) else -1) * _
              split_ifs with h
              · rw [one_mul, abs_of_nonneg h]
              · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
        _ = extrapProjScalar p σ hσ g := (extrapProjScalar_apply_eq_sum hσ huni g).symm
        _ ≤ |extrapProjScalar p σ hσ g| := le_abs_self _
        _ ≤ ‖extrapProjScalar p σ hσ‖ * ‖g‖ := by
              simpa only [Real.norm_eq_abs] using (extrapProjScalar p σ hσ).le_opNorm g
        _ ≤ ‖extrapProjScalar p σ hσ‖ * 1 := by gcongr
        _ = ‖extrapProjScalar p σ hσ‖ := mul_one _

/-- Best uniform approximation error of `f : C(Set.Icc a b, ℝ)` from `polySubspace p`. -/
noncomputable def bestSubspaceError {n : ℕ} (p : Fin n → ℝ[X]) (a b : ℝ)
    (f : C(Set.Icc a b, ℝ)) : ℝ :=
  sInf (Set.range fun q : polySubspace p ↦ ‖f - q.1.toContinuousMapOn (Set.Icc a b)‖)

/-- Definitional formula for `bestSubspaceError`. -/
theorem bestSubspaceError_def {n : ℕ} (p : Fin n → ℝ[X]) (a b : ℝ) (f : C(Set.Icc a b, ℝ)) :
    bestSubspaceError p a b f =
      sInf (Set.range fun q : polySubspace p ↦ ‖f - q.1.toContinuousMapOn (Set.Icc a b)‖) :=
  rfl

/-- `bestSubspaceError` is nonnegative. -/
theorem bestSubspaceError_nonneg {n : ℕ} (p : Fin n → ℝ[X]) (a b : ℝ) (f : C(Set.Icc a b, ℝ)) :
    0 ≤ bestSubspaceError p a b f :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨q, rfl⟩; exact norm_nonneg _)

/-- Every element `q ∈ polySubspace p` bounds `bestSubspaceError p a b f` from above. -/
theorem bestSubspaceError_le_of_mem {n : ℕ} {p : Fin n → ℝ[X]} (a b : ℝ)
    (f : C(Set.Icc a b, ℝ)) {q : ℝ[X]} (hq : q ∈ polySubspace p) :
    bestSubspaceError p a b f ≤ ‖f - q.toContinuousMapOn (Set.Icc a b)‖ :=
  csInf_le ⟨0, by rintro _ ⟨r, rfl⟩; exact norm_nonneg _⟩ ⟨⟨q, hq⟩, rfl⟩

/-- Bridge to `PaperLib`'s `Polynomial.bestUniformError`: for `monomialBasis (m + 1)`,
`bestSubspaceError` agrees with `Polynomial.bestUniformError a b m f`. -/
theorem bestSubspaceError_monomialBasis_eq (m : ℕ) (a b : ℝ) (f : C(Set.Icc a b, ℝ)) :
    bestSubspaceError (monomialBasis (m + 1)) a b f = Polynomial.bestUniformError a b m f := by
  have hsub : polySubspace (monomialBasis (m + 1)) = Polynomial.degreeLE ℝ m := by
    rw [polySubspace_monomialBasis, Polynomial.degreeLT_succ_eq_degreeLE]
  rw [bestSubspaceError_def, Polynomial.bestUniformError_def]
  congr 1
  ext r
  simp only [Set.mem_range, Subtype.exists, hsub]

/-- Attainment of `bestSubspaceError` in the finite-dimensional subspace `polySubspace p`. -/
theorem exists_bestApproximant_polySubspace {n : ℕ} (p : Fin n → ℝ[X]) (a b : ℝ)
    (f : C(Set.Icc a b, ℝ)) :
    ∃ q ∈ polySubspace p,
      ‖f - q.toContinuousMapOn (Set.Icc a b)‖ = bestSubspaceError p a b f := by
  let φ : ℝ[X] →ₗ[ℝ] C(Set.Icc a b, ℝ) :=
    (Polynomial.toContinuousMapOnAlgHom (Set.Icc a b)).toLinearMap
  let V : Submodule ℝ C(Set.Icc a b, ℝ) := (polySubspace p).map φ
  have hfg : (polySubspace p).FG := ⟨Finset.univ.image p, by simp [polySubspace_def]⟩
  have hfin_p : Module.Finite ℝ (polySubspace p) := Module.Finite.iff_fg.mpr hfg
  have hfin_V : Module.Finite ℝ V := Module.Finite.map (polySubspace p) φ
  let K : Set V := Metric.closedBall 0 (2 * ‖f‖)
  have hK_compact : IsCompact K := isCompact_closedBall 0 (2 * ‖f‖)
  have hK_ne : K.Nonempty := ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hcont : ContinuousOn (fun v : V ↦ ‖f - v.1‖) K := by fun_prop
  obtain ⟨v₀, -, hv₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont
  have hv₀_le_norm : ‖f - v₀.1‖ ≤ ‖f‖ := by
    have h0K : (0 : V) ∈ K := Metric.mem_closedBall_self (by positivity)
    simpa using hv₀_min h0K
  have hv₀_all : ∀ v : V, ‖f - v₀.1‖ ≤ ‖f - v.1‖ := by
    intro v
    by_cases hv : v ∈ K
    · exact hv₀_min hv
    · have hv_gt : 2 * ‖f‖ < ‖v.1‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hv
      have htri : ‖v.1‖ - ‖f‖ ≤ ‖f - v.1‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le v.1 f
      linarith
  obtain ⟨q, hq, hqv⟩ := Submodule.mem_map.mp v₀.2
  refine ⟨q, hq, le_antisymm ?_ (bestSubspaceError_le_of_mem a b f hq)⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨r, rfl⟩
  have hrV : φ r.1 ∈ V := Submodule.mem_map_of_mem r.2
  have hle := hv₀_all ⟨φ r.1, hrV⟩
  simpa [φ, ← hqv] using hle

/-- **Polynomial extrapolation error (Proposition 1)**: for `0 ≤ σ_max`,
`P`-unisolvent `σ ⊂ [0, σ_max]`, and `f ∈ C([0, σ_max], ℝ)`,
`|f(0) - Π_Σ(f)| ≤ (1 + λ(0; Σ)) * inf_{q ∈ P} ‖f - q‖_{∞, [0, σ_max]}`. -/
theorem abs_sub_extrapProjScalar_le {n : ℕ} {p : Fin n → ℝ[X]} {σ : Fin n → ℝ}
    {σ_max : ℝ} (hσ_max : 0 ≤ σ_max) (hσ : ∀ i : Fin n, σ i ∈ Set.Icc 0 σ_max)
    (huni : IsUnisolvent p σ) (f : C(Set.Icc 0 σ_max, ℝ)) :
    |f ⟨0, left_mem_Icc.mpr hσ_max⟩ - extrapProjScalar p σ hσ f| ≤
      (1 + lebesgueFn p σ 0) * bestSubspaceError p 0 σ_max f := by
  obtain ⟨q_star, hq_star, hq_err⟩ := exists_bestApproximant_polySubspace p 0 σ_max f
  let qC : C(Set.Icc 0 σ_max, ℝ) := q_star.toContinuousMapOn (Set.Icc 0 σ_max)
  let proj := extrapProjScalar p σ hσ
  have h1 : |f ⟨0, left_mem_Icc.mpr hσ_max⟩ - q_star.eval 0| ≤ ‖f - qC‖ := by
    have hpt := ContinuousMap.norm_coe_le_norm (f - qC) ⟨0, left_mem_Icc.mpr hσ_max⟩
    simpa [qC, Real.norm_eq_abs] using hpt
  have h2 : |q_star.eval 0 - proj f| ≤ ‖proj‖ * ‖f - qC‖ := by
    have heq : q_star.eval 0 - proj f = proj (qC - f) := by
      rw [map_sub, extrapProjScalar_toContinuousMapOn hσ huni hq_star]
    rw [heq, ← Real.norm_eq_abs]
    calc
      ‖proj (qC - f)‖ ≤ ‖proj‖ * ‖qC - f‖ := proj.le_opNorm (qC - f)
      _ = ‖proj‖ * ‖f - qC‖ := by rw [norm_sub_rev]
  calc
    |f ⟨0, left_mem_Icc.mpr hσ_max⟩ - proj f|
        ≤ |f ⟨0, left_mem_Icc.mpr hσ_max⟩ - q_star.eval 0| + |q_star.eval 0 - proj f| :=
          abs_sub_le _ _ _
    _ ≤ ‖f - qC‖ + ‖proj‖ * ‖f - qC‖ := add_le_add h1 h2
    _ = (1 + ‖proj‖) * ‖f - qC‖ := by ring
    _ = (1 + lebesgueFn p σ 0) * bestSubspaceError p 0 σ_max f := by
          rw [norm_extrapProjScalar_eq hσ huni, hq_err]

end ProjectionAndProp1

/-! ### 5. Dilation Invariance, Repaired Proposition 2, and Source Erratum Counterexamples -/

section DilationAndProp2

/-- A polynomial subspace `polySubspace p` is dilation-invariant if scaling `X ↦ h • X` for every
`h > 0` maps `polySubspace p` into itself. -/
def IsDilationInvariant {n : ℕ} (p : Fin n → ℝ[X]) : Prop :=
  ∀ q ∈ polySubspace p, ∀ h : ℝ, 0 < h → q.comp (h • Polynomial.X) ∈ polySubspace p

/-- Definitional characterization of `IsDilationInvariant`. -/
theorem isDilationInvariant_def {n : ℕ} (p : Fin n → ℝ[X]) :
    IsDilationInvariant p ↔
      ∀ q ∈ polySubspace p, ∀ h : ℝ, 0 < h → q.comp (h • Polynomial.X) ∈ polySubspace p :=
  Iff.rfl

/-- The standard monomial basis subspace `polySubspace (monomialBasis n)` is dilation-invariant. -/
theorem isDilationInvariant_monomialBasis (n : ℕ) :
    IsDilationInvariant (monomialBasis n) := by
  intro q hq h hh
  rw [polySubspace_monomialBasis, Polynomial.mem_degreeLT] at hq ⊢
  have hdegX : (h • Polynomial.X : ℝ[X]).degree = 1 := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul hh.ne', Polynomial.degree_X]
  by_cases hq0 : q = 0
  · simp [hq0]
  · rw [Polynomial.degree_comp, hdegX, mul_one]
    · exact hq
    · rw [hdegX]
      exact zero_lt_one

private lemma comp_smul_X_comp_inv {h : ℝ} (hh : h ≠ 0) (q : ℝ[X]) :
    (q.comp (h • Polynomial.X)).comp (h⁻¹ • Polynomial.X) = q := by
  rw [Polynomial.comp_assoc]
  have hinner : ((h • Polynomial.X : ℝ[X]).comp (h⁻¹ • Polynomial.X : ℝ[X])) = Polynomial.X := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ hh, Polynomial.C_1, one_mul]
  rw [hinner, Polynomial.comp_X]

/-- Under `IsDilationInvariant p` and `IsUnisolvent p σ`, scaling nodes `h • σ` (`h > 0`) preserves
`P`-unisolvence. -/
theorem IsUnisolvent.smul_of_dilationInvariant {n : ℕ} {p : Fin n → ℝ[X]}
    (hdil : IsDilationInvariant p) {σ : Fin n → ℝ} (huni : IsUnisolvent p σ) {h : ℝ}
    (hh : 0 < h) :
    IsUnisolvent p (h • σ) := by
  rw [isUnisolvent_iff_isUnit]
  refine (Matrix.mulVec_injective_iff_isUnit (A := basisVandermonde p (h • σ))).mp ?_
  intro u v huv
  have hw : basisVandermonde p (h • σ) *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  let q : ℝ[X] := ∑ j : Fin n, (u j - v j) • p j
  have hq_mem : q ∈ polySubspace p :=
    (polySubspace p).sum_mem fun j _ ↦ (polySubspace p).smul_mem _ (mem_polySubspace_self p j)
  have hq_eval : ∀ i : Fin n, q.eval (h * σ i) = 0 := fun i ↦ by
    have hi := congrFun hw i
    simpa [q, Matrix.mulVec, dotProduct, basisVandermonde_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_smul, smul_eq_mul, mul_comm] using hi
  let r : ℝ[X] := q.comp (h • Polynomial.X)
  have hr_mem : r ∈ polySubspace p := hdil q hq_mem h hh
  have hr_eval : ∀ i : Fin n, r.eval (σ i) = 0 := fun i ↦ by
    simpa [r, Polynomial.eval_comp, Polynomial.eval_smul] using hq_eval i
  have hr_zero : r = 0 := huni.eq_zero_of_eval_eq_zero hr_mem hr_eval
  have hq_zero : q = 0 := by
    have hcomp := congrArg (fun t : ℝ[X] ↦ t.comp (h⁻¹ • Polynomial.X)) hr_zero
    rw [Polynomial.zero_comp] at hcomp
    rwa [comp_smul_X_comp_inv hh.ne' q] at hcomp
  have hlin := Fintype.linearIndependent_iff.mp huni.linearIndependent (u - v) hq_zero
  ext i
  exact sub_eq_zero.mp (hlin i)

/-- Under `IsDilationInvariant p` and `IsUnisolvent p σ`, scaled Lagrange basis polynomials
satisfy `lagrangeElem p (h • σ) i = (lagrangeElem p σ i).comp (h⁻¹ • X)`. -/
theorem lagrangeElem_smul {n : ℕ} {p : Fin n → ℝ[X]} (hdil : IsDilationInvariant p)
    {σ : Fin n → ℝ} (huni : IsUnisolvent p σ) {h : ℝ} (hh : 0 < h) (i : Fin n) :
    lagrangeElem p (h • σ) i = (lagrangeElem p σ i).comp (h⁻¹ • Polynomial.X) := by
  have huni_h : IsUnisolvent p (h • σ) := huni.smul_of_dilationInvariant hdil hh
  have hmem : (lagrangeElem p σ i).comp (h⁻¹ • Polynomial.X) ∈ polySubspace p :=
    hdil _ (lagrangeElem_mem p σ i) h⁻¹ (inv_pos.mpr hh)
  refine (huni_h.eq_polyInterp hmem fun j ↦ ?_).symm
  rw [Polynomial.eval_comp, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_X, Pi.smul_apply,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul, eval_lagrangeElem_node huni,
    Pi.single_apply, eq_comm]

/-- Scale invariance of the Lebesgue constant at `0` under dilation invariance of `polySubspace p`:
`lebesgueFn p (h • σ) 0 = lebesgueFn p σ 0` for `0 < h`. -/
theorem lebesgueFn_smul_zero {n : ℕ} {p : Fin n → ℝ[X]} (hdil : IsDilationInvariant p)
    {σ : Fin n → ℝ} (huni : IsUnisolvent p σ) {h : ℝ} (hh : 0 < h) :
    lebesgueFn p (h • σ) 0 = lebesgueFn p σ 0 := by
  rw [lebesgueFn_def, lebesgueFn_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lagrangeElem_smul hdil huni hh i, Polynomial.eval_comp, Polynomial.eval_smul,
    Polynomial.eval_X, smul_zero]

/-- **Repaired Proposition 2**: under `IsDilationInvariant p`, for any
`h > 0`, `σ` `P`-unisolvent in `[0, σ_max]`, `f_h ∈ C([0, h * σ_max], ℝ)`, and coefficients `β`,
`|f_h(0) - Π_{hΣ}(f_h)| ≤ (1 + λ(0; Σ)) * ‖f_h - (∑ j, β j • p j)|_{[0, h σ_max]}‖`. -/
theorem abs_sub_extrapProjScalar_smul_le {n : ℕ} {p : Fin n → ℝ[X]}
    (hdil : IsDilationInvariant p) {σ : Fin n → ℝ} {σ_max : ℝ} (hσ_max : 0 ≤ σ_max)
    (hσ : ∀ i : Fin n, σ i ∈ Set.Icc 0 σ_max) (huni : IsUnisolvent p σ)
    {h : ℝ} (hh : 0 < h) (f_h : C(Set.Icc 0 (h * σ_max), ℝ)) (β : Fin n → ℝ) :
    |f_h ⟨0, left_mem_Icc.mpr (mul_nonneg hh.le hσ_max)⟩ -
        extrapProjScalar p (h • σ) (fun i ↦ ⟨mul_nonneg hh.le (hσ i).1,
          mul_le_mul_of_nonneg_left (hσ i).2 hh.le⟩) f_h| ≤
      (1 + lebesgueFn p σ 0) *
        ‖f_h - (∑ j : Fin n, β j • p j).toContinuousMapOn (Set.Icc 0 (h * σ_max))‖ := by
  have hσ_h : ∀ i : Fin n, (h • σ) i ∈ Set.Icc 0 (h * σ_max) := fun i ↦
    ⟨mul_nonneg hh.le (hσ i).1, mul_le_mul_of_nonneg_left (hσ i).2 hh.le⟩
  have huni_h := huni.smul_of_dilationInvariant hdil hh
  have hq_mem : (∑ j : Fin n, β j • p j) ∈ polySubspace p :=
    (polySubspace p).sum_mem fun j _ ↦ (polySubspace p).smul_mem _ (mem_polySubspace_self p j)
  have h1 := abs_sub_extrapProjScalar_le (mul_nonneg hh.le hσ_max) hσ_h huni_h f_h
  rw [lebesgueFn_smul_zero hdil huni hh] at h1
  refine h1.trans ?_
  gcongr
  · linarith [lebesgueFn_nonneg p σ 0]
  · exact bestSubspaceError_le_of_mem 0 (h * σ_max) f_h hq_mem

/-- Convergence corollary of repaired Proposition 2 (`A2_proofs.tex` line 63): when `polySubspace p`
is dilation-invariant and the residual `R(s) = f(s) - ∑ j, β j * (p j).eval s` vanishes as
`s → 0⁺`, `Π_{hΣ}(f|_{[0, h σ_max]}) → f(0)` as `h → 0⁺`. -/
theorem tendsto_extrapProjScalar_smul {n : ℕ} {p : Fin n → ℝ[X]}
    (hdil : IsDilationInvariant p) {σ : Fin n → ℝ} {σ_max : ℝ} (hσ_max : 0 ≤ σ_max)
    (hσ : ∀ i : Fin n, σ i ∈ Set.Icc 0 σ_max) (huni : IsUnisolvent p σ)
    (f : C(Set.Icc 0 σ_max, ℝ)) (β : Fin n → ℝ)
    (hR : Tendsto (fun s : Set.Icc 0 σ_max ↦ f s - (∑ j : Fin n, β j • p j).eval s.1)
      (𝓝 ⟨0, left_mem_Icc.mpr hσ_max⟩) (𝓝 0)) :
    Tendsto (fun h : ℝ ↦
      if hh : 0 < h ∧ h ≤ 1 then
        let hσ_h : ∀ i : Fin n, (h • σ) i ∈ Set.Icc 0 (h * σ_max) := fun i ↦
          ⟨mul_nonneg hh.1.le (hσ i).1, mul_le_mul_of_nonneg_left (hσ i).2 hh.1.le⟩
        let f_h : C(Set.Icc 0 (h * σ_max), ℝ) :=
          ⟨fun t ↦ f ⟨t.1, t.2.1, t.2.2.trans (mul_le_of_le_one_left hσ_max hh.2)⟩, by fun_prop⟩
        extrapProjScalar p (h • σ) hσ_h f_h
      else f ⟨0, left_mem_Icc.mpr hσ_max⟩)
      (𝓝[>] 0) (𝓝 (f ⟨0, left_mem_Icc.mpr hσ_max⟩)) := by
  let R : Set.Icc 0 σ_max → ℝ := fun s ↦ f s - (∑ j : Fin n, β j • p j).eval s.1
  let L : ℝ := 1 + lebesgueFn p σ 0
  have hL : 0 ≤ L := by linarith [lebesgueFn_nonneg p σ 0]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hR' := Metric.tendsto_nhds_nhds.mp hR (ε / (2 * (L + 1))) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hR'
  refine ⟨min 1 (δ₁ / (σ_max + 1)), lt_min zero_lt_one (by positivity), fun h hh_pos hh_dist ↦ ?_⟩
  have hh_lt_one : h < 1 := by
    have : h < min 1 (δ₁ / (σ_max + 1)) := by
      simpa [Real.dist_eq, abs_of_pos (Set.mem_Ioi.mp hh_pos)] using hh_dist
    exact lt_of_lt_of_le this (min_le_left _ _)
  have hh_cond : 0 < h ∧ h ≤ 1 := ⟨hh_pos, hh_lt_one.le⟩
  simp only [hh_cond]
  let hσ_h : ∀ i : Fin n, (h • σ) i ∈ Set.Icc 0 (h * σ_max) := fun i ↦
    ⟨mul_nonneg hh_cond.1.le (hσ i).1, mul_le_mul_of_nonneg_left (hσ i).2 hh_cond.1.le⟩
  let f_h : C(Set.Icc 0 (h * σ_max), ℝ) :=
    ⟨fun t ↦ f ⟨t.1, t.2.1, t.2.2.trans (mul_le_of_le_one_left hσ_max hh_cond.2)⟩, by fun_prop⟩
  have hbd := abs_sub_extrapProjScalar_smul_le hdil hσ_max hσ huni hh_cond.1 f_h β
  have hnorm_le : ‖f_h - (∑ j : Fin n, β j • p j).toContinuousMapOn (Set.Icc 0 (h * σ_max))‖ ≤
      ε / (2 * (L + 1)) := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    have ht_mem : t.1 ∈ Set.Icc 0 σ_max :=
      ⟨t.2.1, t.2.2.trans (mul_le_of_le_one_left hσ_max hh_cond.2)⟩
    have hdist_t : dist (⟨t.1, ht_mem⟩ : Set.Icc 0 σ_max) ⟨0, left_mem_Icc.mpr hσ_max⟩ < δ₁ := by
      have ht_le : t.1 ≤ h * σ_max := t.2.2
      have h_lt : h < δ₁ / (σ_max + 1) := by
        have : h < min 1 (δ₁ / (σ_max + 1)) := by
          simpa [Real.dist_eq, abs_of_pos (Set.mem_Ioi.mp hh_pos)] using hh_dist
        exact lt_of_lt_of_le this (min_le_right _ _)
      change dist t.1 0 < δ₁
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
      calc
        t.1 ≤ h * σ_max := ht_le
        _ ≤ h * (σ_max + 1) := mul_le_mul_of_nonneg_left (by linarith) hh_cond.1.le
        _ < (δ₁ / (σ_max + 1)) * (σ_max + 1) := by gcongr
        _ = δ₁ := div_mul_cancel₀ _ (by linarith)
    have hRt := hδ₁ hdist_t
    simpa [Real.dist_eq, f_h, R] using hRt.le
  rw [Real.dist_eq, abs_sub_comm]
  calc
    |f ⟨0, left_mem_Icc.mpr hσ_max⟩ - extrapProjScalar p (h • σ) hσ_h f_h|
        ≤ L * ‖f_h - (∑ j : Fin n, β j • p j).toContinuousMapOn (Set.Icc 0 (h * σ_max))‖ := by
          simpa [f_h] using hbd
    _ ≤ L * (ε / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hnorm_le hL
    _ ≤ (L + 1) * (ε / (2 * (L + 1))) := by
          gcongr; linarith
    _ = ε / 2 := by
          have hL1 : L + 1 ≠ 0 := by linarith
          field_simp [hL1]
    _ < ε := half_lt_self hε

/-- Concrete basis for the Proposition 2 counterexample: `p = ![1, X - X^2]`, whose span contains
the constant function `1` yet fails dilation invariance. -/
noncomputable def erratumBasis : Fin 2 → ℝ[X] :=
  ![1, Polynomial.X - Polynomial.X ^ 2]

/-- Concrete reference nodes for the Proposition 2 counterexample: `σ_ref = ![1, 2] ⊂ [0, 2]`. -/
def erratumNodes : Fin 2 → ℝ :=
  ![1, 2]

/-- The constant polynomial `1` belongs to `polySubspace erratumBasis`. -/
theorem one_mem_polySubspace_erratumBasis : (1 : ℝ[X]) ∈ polySubspace erratumBasis :=
  mem_polySubspace_self erratumBasis 0

/-- All reference nodes `erratumNodes` belong to `[0, 2]`. -/
theorem erratumNodes_mem_Icc : ∀ i : Fin 2, erratumNodes i ∈ Set.Icc (0 : ℝ) 2 := fun i ↦ by
  fin_cases i <;> simp [erratumNodes]

/-- `basisVdm erratumBasis erratumNodes = -2`. -/
theorem basisVdm_erratumBasis_erratumNodes :
    basisVdm erratumBasis erratumNodes = -2 := by
  rw [basisVdm_def, Matrix.det_fin_two]
  simp [basisVandermonde_apply, erratumBasis, erratumNodes]
  norm_num

/-- `erratumNodes` is `erratumBasis`-unisolvent. -/
theorem isUnisolvent_erratumBasis_erratumNodes :
    IsUnisolvent erratumBasis erratumNodes := by
  rw [isUnisolvent_def, basisVdm_erratumBasis_erratumNodes]
  norm_num

/-- Exact Lebesgue constant at `0` for `erratumNodes` is `1`. -/
theorem lebesgueFn_erratumBasis_erratumNodes_zero :
    lebesgueFn erratumBasis erratumNodes 0 = 1 := by
  have huni := isUnisolvent_erratumBasis_erratumNodes
  have hl0 : (lagrangeElem erratumBasis erratumNodes 0).eval 0 = 1 := by
    rw [eval_lagrangeElem_eq_vdm_div huni 0 0, basisVdm_erratumBasis_erratumNodes,
      basisVdm_def, Matrix.det_fin_two]
    simp [basisVandermonde_apply, erratumBasis, erratumNodes]
    norm_num
  have hl1 : (lagrangeElem erratumBasis erratumNodes 1).eval 0 = 0 := by
    rw [eval_lagrangeElem_eq_vdm_div huni 1 0, basisVdm_erratumBasis_erratumNodes,
      basisVdm_def, Matrix.det_fin_two]
    simp [basisVandermonde_apply, erratumBasis, erratumNodes]
  rw [lebesgueFn_def, Fin.sum_univ_two, hl0, hl1]
  norm_num

/-- **Counterexample 1 to Proposition 2**: scaling the unisolvent nodes
`erratumNodes = ![1, 2]` by `h = 1 / 3 ∈ (0, 1]` loses `erratumBasis`-unisolvence completely. -/
theorem not_isUnisolvent_erratumBasis_one_third :
    0 < (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) ≤ 1 ∧
      ¬ IsUnisolvent erratumBasis ((1 / 3 : ℝ) • erratumNodes) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [isUnisolvent_def, basisVdm_def, Matrix.det_fin_two]
  simp [basisVandermonde_apply, erratumBasis, erratumNodes]
  norm_num

/-- **Counterexample 2 to Proposition 2**: at `h = 1 / 4 ∈ (0, 1]`,
`(1 / 4) • erratumNodes` remains `erratumBasis`-unisolvent, yet `λ(0; Σ_{1/4}) = 7 ≠ 1` and there
exists `f ∈ C([0, 2], ℝ)` with `f(0) = 0`, `R = f → 0`, and `‖R|_{[0, 1/2]}‖ ≤ 1` for which
`|f(0) - Π_{Σ_{1/4}}(f)| = 7 > 2 = (1 + λ(0; Σ_ref)) * 1`. -/
theorem erratum_prop2_counterexample :
    ∃ (h : ℝ) (hh0 : 0 < h) (hh1 : h ≤ 1),
      IsUnisolvent erratumBasis (h • erratumNodes) ∧
      lebesgueFn erratumBasis (h • erratumNodes) 0 = 7 ∧
      lebesgueFn erratumBasis (h • erratumNodes) 0 ≠
        lebesgueFn erratumBasis erratumNodes 0 ∧
      ∃ (f : C(Set.Icc (0 : ℝ) 2, ℝ)) (β : Fin 2 → ℝ),
        let hσ : ∀ i : Fin 2, (h • erratumNodes) i ∈ Set.Icc (0 : ℝ) (h * 2) := fun i ↦
          ⟨mul_nonneg hh0.le (erratumNodes_mem_Icc i).1,
            mul_le_mul_of_nonneg_left (erratumNodes_mem_Icc i).2 hh0.le⟩
        let f_h : C(Set.Icc (0 : ℝ) (h * 2), ℝ) :=
          ⟨fun t ↦ f ⟨t.1, t.2.1, t.2.2.trans (mul_le_of_le_one_left (by norm_num) hh1)⟩,
            by fun_prop⟩
        Tendsto (fun s : Set.Icc (0 : ℝ) 2 ↦
            f s - (∑ j : Fin 2, β j • erratumBasis j).eval s.1)
          (𝓝 ⟨0, by norm_num⟩) (𝓝 0) ∧
        (∀ t : Set.Icc (0 : ℝ) (h * 2),
          |f_h t - (∑ j : Fin 2, β j • erratumBasis j).eval t.1| ≤ 1) ∧
        (1 + lebesgueFn erratumBasis erratumNodes 0) * 1 <
          |f_h ⟨0, left_mem_Icc.mpr (mul_nonneg hh0.le (by norm_num))⟩ -
            extrapProjScalar erratumBasis (h • erratumNodes) hσ f_h| := by
  have huni_h : IsUnisolvent erratumBasis ((1 / 4 : ℝ) • erratumNodes) := by
    rw [isUnisolvent_def, basisVdm_def, Matrix.det_fin_two]
    simp [basisVandermonde_apply, erratumBasis, erratumNodes]
    norm_num
  have hl0 : (lagrangeElem erratumBasis ((1 / 4 : ℝ) • erratumNodes) 0).eval 0 = 4 := by
    rw [eval_lagrangeElem_eq_vdm_div huni_h 0 0, basisVdm_def, basisVdm_def,
      Matrix.det_fin_two, Matrix.det_fin_two]
    simp [basisVandermonde_apply, erratumBasis, erratumNodes]
    norm_num
  have hl1 : (lagrangeElem erratumBasis ((1 / 4 : ℝ) • erratumNodes) 1).eval 0 = -3 := by
    rw [eval_lagrangeElem_eq_vdm_div huni_h 1 0, basisVdm_def, basisVdm_def,
      Matrix.det_fin_two, Matrix.det_fin_two]
    simp [basisVandermonde_apply, erratumBasis, erratumNodes]
    norm_num
  have hleb_h : lebesgueFn erratumBasis ((1 / 4 : ℝ) • erratumNodes) 0 = 7 := by
    rw [lebesgueFn_def, Fin.sum_univ_two, hl0, hl1]
    norm_num
  let fFun : ℝ → ℝ := fun σ ↦ max (-1) (min (4 * σ) (3 - 8 * σ))
  have hf_cont : Continuous fFun := by unfold fFun; fun_prop
  let f : C(Set.Icc (0 : ℝ) 2, ℝ) := ⟨fun t ↦ fFun t.1, hf_cont.comp continuous_subtype_val⟩
  let hσ : ∀ i : Fin 2, ((1 / 4 : ℝ) • erratumNodes) i ∈ Set.Icc (0 : ℝ) ((1 / 4 : ℝ) * 2) :=
    fun i ↦ ⟨mul_nonneg (by positivity) (erratumNodes_mem_Icc i).1,
      mul_le_mul_of_nonneg_left (erratumNodes_mem_Icc i).2 (by positivity)⟩
  let f_h : C(Set.Icc (0 : ℝ) ((1 / 4 : ℝ) * 2), ℝ) :=
    ⟨fun t ↦ f ⟨t.1, t.2.1, t.2.2.trans (by norm_num)⟩, by fun_prop⟩
  refine ⟨1 / 4, by norm_num, by norm_num, huni_h, hleb_h, by
      rw [hleb_h, lebesgueFn_erratumBasis_erratumNodes_zero]
      norm_num,
    f, 0, ?_, ?_, ?_⟩
  · have hf0 : fFun 0 = 0 := by norm_num [fFun]
    have hcont0 : ContinuousAt (fun s : Set.Icc (0 : ℝ) 2 ↦ f s) ⟨0, by norm_num⟩ :=
      f.continuous.continuousAt
    simpa [f, hf0] using hcont0.tendsto
  · intro t
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Polynomial.eval_zero, sub_zero]
    change |fFun t.1| ≤ 1
    rw [abs_le]
    constructor
    · exact le_max_left (-1) _
    · refine max_le (by norm_num) ?_
      rcases le_total t.1 (1 / 4) with ht | ht
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
  · have hf_14 : f_h ⟨((1 / 4 : ℝ) • erratumNodes) 0, hσ 0⟩ = 1 := by
      change fFun (1 / 4 * 1) = 1
      norm_num [fFun]
    have hf_12 : f_h ⟨((1 / 4 : ℝ) • erratumNodes) 1, hσ 1⟩ = -1 := by
      change fFun (1 / 4 * 2) = -1
      norm_num [fFun]
    have hf_0 : f_h ⟨0, by norm_num⟩ = 0 := by
      change fFun 0 = 0
      norm_num [fFun]
    have hextrap :
        extrapProjScalar erratumBasis ((1 / 4 : ℝ) • erratumNodes) hσ f_h = 7 := by
      rw [extrapProjScalar_apply_eq_sum hσ huni_h, Fin.sum_univ_two, hf_14, hf_12, hl0, hl1]
      norm_num
    rw [hf_0, hextrap, lebesgueFn_erratumBasis_erratumNodes_zero]
    norm_num

end DilationAndProp2

end Papers.arxiv_2606_30328
