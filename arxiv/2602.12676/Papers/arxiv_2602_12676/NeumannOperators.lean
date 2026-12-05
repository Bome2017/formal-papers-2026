module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "Semi-implicit Structure
   Preserving Method for The Landau-Lifshitz Equation", arXiv:2602.12676 (v1),
   https://arxiv.org/abs/2602.12676v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import Papers.arxiv_2602_12676.GridSpace

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Homogeneous-Neumann Finite-Difference Laplacian, Dirichlet Energy, and Helmholtz Solver

In Lean with standard Lean axioms, this module constructs the $d$-dimensional cell-centered
homogeneous-Neumann finite-difference Laplacian $\Delta_h$ on
`(Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)`, its ghost-reflected coordinate second-difference
stencil representation, the discrete Dirichlet exchange energy
$E_h(u) = \langle u, -\Delta_h u \rangle_h$, self-adjointness and constant-field kernel
characterization of $\Delta_h$, and unconditional invertibility and energy-contractivity of the
discrete Helmholtz operator $I - \Delta t \Delta_h$ for $\Delta t \ge 0$ and $h > 0$.

## Main declarations

* `Papers.arxiv_2602_12676.neumannFDLaplacian`,
  `Papers.arxiv_2602_12676.neumannFDLaplacian_def`,
  `Papers.arxiv_2602_12676.neumannFDLaplacian_apply`,
  `Papers.arxiv_2602_12676.neumannFDLaplacian_add`,
  `Papers.arxiv_2602_12676.neumannFDLaplacian_smul`,
  `Papers.arxiv_2602_12676.neumannFDLaplacian_neg`,
  `Papers.arxiv_2602_12676.neumannFDLaplacian_sub`,
  `Papers.arxiv_2602_12676.neumannFDLaplacian_zero`,
  `Papers.arxiv_2602_12676.neumannFDLaplacianLM`,
  `Papers.arxiv_2602_12676.neumannFDLaplacianLM_def`,
  `Papers.arxiv_2602_12676.neumannFDLaplacianLM_apply`,
  `Papers.arxiv_2602_12676.neumannFDLaplacian_const`,
  `Papers.arxiv_2602_12676.neumannCoordSecondDiff`,
  `Papers.arxiv_2602_12676.neumannCoordSecondDiff_def`,
  `Papers.arxiv_2602_12676.neumannCoordSecondDiff_apply`,
  `Papers.arxiv_2602_12676.neumannFDLaplacian_eq_sum_coordSecondDiff`: $d$-dimensional
  homogeneous-Neumann finite-difference Laplacian $\Delta_h$, bundled linear endomorphism,
  constant annihilation, and ghost-reflected coordinate second-difference stencil identity.
* `Papers.arxiv_2602_12676.gridDirichletEnergy`,
  `Papers.arxiv_2602_12676.gridDirichletEnergy_def`,
  `Papers.arxiv_2602_12676.gridDirichletEnergy_zero`,
  `Papers.arxiv_2602_12676.gridDirichletEnergy_const`,
  `Papers.arxiv_2602_12676.gridDirichletEnergy_neg`,
  `Papers.arxiv_2602_12676.gridDirichletEnergy_smul`,
  `Papers.arxiv_2602_12676.gridInner_neumannFDLaplacian_symm`,
  `Papers.arxiv_2602_12676.gridDirichletEnergy_nonneg`,
  `Papers.arxiv_2602_12676.gridDirichletEnergy_eq_zero_iff_neumannFDLaplacian_eq_zero`,
  `Papers.arxiv_2602_12676.neumannFDLaplacian_eq_zero_iff_const`,
  `Papers.arxiv_2602_12676.gridDirichletEnergy_eq_zero_iff_const`,
  `Papers.arxiv_2602_12676.gridInner_sub_neg_neumannFDLaplacian`: discrete Dirichlet energy,
  self-adjoint symmetry of $\Delta_h$, positive semidefiniteness, exact constant-field kernel
  characterization, and discrete Dirichlet BDF1 three-point identity.
* `Papers.arxiv_2602_12676.helmholtzLM`, `Papers.arxiv_2602_12676.helmholtzLM_def`,
  `Papers.arxiv_2602_12676.helmholtzLM_apply`, `Papers.arxiv_2602_12676.helmholtzLM_injective`,
  `Papers.arxiv_2602_12676.helmholtzLM_bijective`, `Papers.arxiv_2602_12676.helmholtzEquiv`,
  `Papers.arxiv_2602_12676.helmholtzEquiv_def`, `Papers.arxiv_2602_12676.helmholtzEquiv_apply`,
  `Papers.arxiv_2602_12676.helmholtzLM_helmholtzEquiv_symm`,
  `Papers.arxiv_2602_12676.helmholtzEquiv_symm_sub_smul_neumannFDLaplacian`,
  `Papers.arxiv_2602_12676.helmholtzEquiv_symm_helmholtzLM`,
  `Papers.arxiv_2602_12676.existsUnique_helmholtz_eq`,
  `Papers.arxiv_2602_12676.dt_smul_neumannFDLaplacian_helmholtzEquiv_symm`,
  `Papers.arxiv_2602_12676.gridNormSq_helmholtzEquiv_symm_le`,
  `Papers.arxiv_2602_12676.gridDirichletEnergy_helmholtzEquiv_symm_le`: unconditional
  invertibility, unique solvability, and $L^2$/Dirichlet energy contractivity of the discrete
  Helmholtz operator $I - \Delta t \Delta_h$.

## Source correspondence

* `arXiv:2602.12676v1` (`draft1_simulation_v1.tex`):
  * Section 2, `\label{boundary-large}` and `\label{LL-Energy}`: homogeneous Neumann boundary
    condition $\partial \mathbf{m} / \partial \boldsymbol{\nu}|_{\partial \Omega} = 0$ on
    $\Omega \subset \mathbb{R}^d$ and exchange Dirichlet energy
    $F[\mathbf{m}] = \int_\Omega |\nabla \mathbf{m}|^2 \, \mathrm{d}\mathbf{x}$, discretized via
    `neumannFDLaplacian`, `neumannCoordSecondDiff`, and `gridDirichletEnergy`.
  * Section 3, `\label{eq-CN_4}` and `\label{eq-proposed-scheme}`: spatial discrete Laplacian
    $\Delta_h$, unconditional invertibility of $I - \Delta t \Delta_h$ defining the semi-implicit
    predictor $\mathbf{g}_h^s = (I - \Delta t \Delta_h)^{-1} \mathbf{m}_h^s$ in Scheme III
    (`helmholtzLM`, `helmholtzEquiv`, `existsUnique_helmholtz_eq`,
    `dt_smul_neumannFDLaplacian_helmholtzEquiv_symm`), discrete Dirichlet BDF1 identity
    (`gridInner_sub_neg_neumannFDLaplacian`), and discrete $L^2$/Dirichlet stability bounds
    (`gridNormSq_helmholtzEquiv_symm_le`, `gridDirichletEnergy_helmholtzEquiv_symm_le`).

## Formalization Notes

None.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2602_12676

/-! ### 1. $d$-Dimensional Homogeneous-Neumann Finite-Difference Laplacian -/

section NeumannFDLaplacian

/-- The $d$-dimensional homogeneous-Neumann finite-difference Laplacian $\Delta_h$ on
`(Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)`, defined as the negative scaled coordinate tensor sum
of `Matrix.neumannLaplacian1D N`. -/
noncomputable def neumannFDLaplacian (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3))
    (idx : Fin d → Fin N) : EuclideanSpace ℝ (Fin 3) :=
  -(h ^ 2)⁻¹ • ∑ r : Fin d, ∑ j : Fin N,
    Matrix.neumannLaplacian1D N (idx r) j • u (Function.update idx r j)

/-- Definitional unfolding of `neumannFDLaplacian`. -/
theorem neumannFDLaplacian_def (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    neumannFDLaplacian d N h u = fun idx ↦
      -(h ^ 2)⁻¹ • ∑ r : Fin d, ∑ j : Fin N,
        Matrix.neumannLaplacian1D N (idx r) j • u (Function.update idx r j) := by
  rfl

/-- Pointwise evaluation of `neumannFDLaplacian`. -/
@[simp, grind =]
theorem neumannFDLaplacian_apply (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) (idx : Fin d → Fin N) :
    neumannFDLaplacian d N h u idx =
      -(h ^ 2)⁻¹ • ∑ r : Fin d, ∑ j : Fin N,
        Matrix.neumannLaplacian1D N (idx r) j • u (Function.update idx r j) := by
  rfl

/-- Additivity of `neumannFDLaplacian`. -/
theorem neumannFDLaplacian_add (d N : ℕ) (h : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    neumannFDLaplacian d N h (u + v) =
      neumannFDLaplacian d N h u + neumannFDLaplacian d N h v := by
  ext idx c
  simp only [Pi.add_apply, neumannFDLaplacian_apply, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `neumannFDLaplacian`. -/
theorem neumannFDLaplacian_smul (d N : ℕ) (h c : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    neumannFDLaplacian d N h (c • u) = c • neumannFDLaplacian d N h u := by
  ext idx m
  simp only [Pi.smul_apply, neumannFDLaplacian_apply, smul_comm _ c, ← Finset.smul_sum]

/-- Negation linearity of `neumannFDLaplacian`. -/
theorem neumannFDLaplacian_neg (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    neumannFDLaplacian d N h (-u) = -neumannFDLaplacian d N h u := by
  simpa only [neg_one_smul] using neumannFDLaplacian_smul d N h (-1) u

/-- Subtraction linearity of `neumannFDLaplacian`. -/
theorem neumannFDLaplacian_sub (d N : ℕ) (h : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    neumannFDLaplacian d N h (u - v) =
      neumannFDLaplacian d N h u - neumannFDLaplacian d N h v := by
  rw [sub_eq_add_neg, neumannFDLaplacian_add, neumannFDLaplacian_neg, ← sub_eq_add_neg]

/-- Zero preservation of `neumannFDLaplacian`. -/
@[simp]
theorem neumannFDLaplacian_zero (d N : ℕ) (h : ℝ) :
    neumannFDLaplacian d N h 0 = 0 := by
  simpa only [zero_smul] using neumannFDLaplacian_smul d N h 0 0

/-- `neumannFDLaplacian` bundled as an `ℝ`-linear endomorphism on
`(Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def neumannFDLaplacianLM (d N : ℕ) (h : ℝ) :
    ((Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
      ((Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) where
  toFun := neumannFDLaplacian d N h
  map_add' := neumannFDLaplacian_add d N h
  map_smul' c u := by
    simp only [RingHom.id_apply]
    exact neumannFDLaplacian_smul d N h c u

/-- Definitional unfolding of `neumannFDLaplacianLM`. -/
theorem neumannFDLaplacianLM_def (d N : ℕ) (h : ℝ) :
    ⇑(neumannFDLaplacianLM d N h) = neumannFDLaplacian d N h := by
  rfl

/-- Application of `neumannFDLaplacianLM` agrees with `neumannFDLaplacian`. -/
@[simp, grind =]
theorem neumannFDLaplacianLM_apply (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    neumannFDLaplacianLM d N h u = neumannFDLaplacian d N h u := by
  rfl

/-- Every spatially constant vector field lies in the kernel of `neumannFDLaplacian`. -/
@[simp]
theorem neumannFDLaplacian_const (d N : ℕ) (h : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    neumannFDLaplacian d N h (fun _ ↦ c) = 0 := by
  ext idx m
  have hrow : ∀ r : Fin d, (∑ j : Fin N, Matrix.neumannLaplacian1D N (idx r) j) = 0 := fun r ↦ by
    have hmul := congrFun (Matrix.neumannLaplacian1D_mulVec_const_eq_zero N (1 : ℝ)) (idx r)
    simpa only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one, Pi.zero_apply] using hmul
  simp only [neumannFDLaplacian_apply, ← Finset.sum_smul, hrow, zero_smul, Finset.sum_const_zero,
    smul_zero, Pi.zero_apply]

/-- Unscaled second finite difference along coordinate `r` with homogeneous-Neumann ghost-cell
reflection (`leftIdx = idx` at `idx r = 0` and `rightIdx = idx` at `(idx r).1 + 1 = N`). -/
noncomputable def neumannCoordSecondDiff (d N : ℕ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3))
    (r : Fin d) (idx : Fin d → Fin N) : EuclideanSpace ℝ (Fin 3) :=
  let leftIdx :=
    if h0 : 0 < (idx r).1 then Function.update idx r ⟨(idx r).1 - 1, by omega⟩ else idx
  let rightIdx :=
    if h1 : (idx r).1 + 1 < N then Function.update idx r ⟨(idx r).1 + 1, by omega⟩ else idx
  u rightIdx - (2 : ℝ) • u idx + u leftIdx

/-- Definitional unfolding of `neumannCoordSecondDiff`. -/
theorem neumannCoordSecondDiff_def (d N : ℕ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) (r : Fin d) (idx : Fin d → Fin N) :
    neumannCoordSecondDiff d N u r idx =
      (let leftIdx :=
        if h0 : 0 < (idx r).1 then Function.update idx r ⟨(idx r).1 - 1, by omega⟩ else idx
       let rightIdx :=
        if h1 : (idx r).1 + 1 < N then Function.update idx r ⟨(idx r).1 + 1, by omega⟩ else idx
       u rightIdx - (2 : ℝ) • u idx + u leftIdx) := by
  rfl

/-- Pointwise evaluation of `neumannCoordSecondDiff`. -/
@[simp, grind =]
theorem neumannCoordSecondDiff_apply (d N : ℕ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) (r : Fin d) (idx : Fin d → Fin N) :
    neumannCoordSecondDiff d N u r idx =
      u (if h1 : (idx r).1 + 1 < N then
          Function.update idx r ⟨(idx r).1 + 1, by omega⟩ else idx) -
        (2 : ℝ) • u idx +
        u (if h0 : 0 < (idx r).1 then
            Function.update idx r ⟨(idx r).1 - 1, by omega⟩ else idx) := by
  rfl

private lemma neumannLaplacian1D_entry_eq_stencil (N : ℕ) (i j : Fin N) :
    Matrix.neumannLaplacian1D N i j =
      (if j = i then (2 : ℝ) else 0) -
        (if j = (if h0 : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else i) then 1 else 0) -
        (if j = (if h1 : i.1 + 1 < N then ⟨i.1 + 1, by omega⟩ else i) then 1 else 0) := by
  rw [Matrix.neumannLaplacian1D_apply]
  have hi : i.1 < N := i.isLt
  have hj : j.1 < N := j.isLt
  split_ifs <;> simp only [Fin.ext_iff] at * <;> norm_num <;> omega

/-- Ghost-reflected stencil representation of `neumannFDLaplacian`:
$\Delta_h u(\mathrm{idx}) = h^{-2} \sum_{r < d} \delta_r^2 u(\mathrm{idx})$. -/
theorem neumannFDLaplacian_eq_sum_coordSecondDiff (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) (idx : Fin d → Fin N) :
    neumannFDLaplacian d N h u idx =
      (h ^ 2)⁻¹ • ∑ r : Fin d, neumannCoordSecondDiff d N u r idx := by
  rw [neumannFDLaplacian_apply, neg_smul, ← smul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let i : Fin N := idx r
  let iL : Fin N := if h0 : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else i
  let iR : Fin N := if h1 : i.1 + 1 < N then ⟨i.1 + 1, by omega⟩ else i
  have hterm : ∀ j : Fin N,
      Matrix.neumannLaplacian1D N i j • u (Function.update idx r j) =
        (if j = i then (2 : ℝ) • u (Function.update idx r j) else 0) -
          (if j = iL then u (Function.update idx r j) else 0) -
          (if j = iR then u (Function.update idx r j) else 0) := fun j ↦ by
    have hent := neumannLaplacian1D_entry_eq_stencil N i j
    change Matrix.neumannLaplacian1D N i j =
      (if j = i then (2 : ℝ) else 0) - (if j = iL then 1 else 0) -
        (if j = iR then 1 else 0) at hent
    rw [hent, sub_smul, sub_smul]
    congr 2
    · by_cases hji : j = i <;> simp [hji]
    · by_cases hjL : j = iL <;> simp [hjL]
    · by_cases hjR : j = iR <;> simp [hjR]
  change -(∑ j : Fin N, Matrix.neumannLaplacian1D N i j • u (Function.update idx r j)) =
    neumannCoordSecondDiff d N u r idx
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hupd_self : Function.update idx r i = idx := Function.update_eq_self r idx
  have hupd_L : Function.update idx r iL =
      if h0 : 0 < (idx r).1 then Function.update idx r ⟨(idx r).1 - 1, by omega⟩ else idx := by
    dsimp [iL, i]
    split_ifs with h0
    · rfl
    · exact Function.update_eq_self r idx
  have hupd_R : Function.update idx r iR =
      if h1 : (idx r).1 + 1 < N then Function.update idx r ⟨(idx r).1 + 1, by omega⟩ else idx := by
    dsimp [iR, i]
    split_ifs with h1
    · rfl
    · exact Function.update_eq_self r idx
  rw [hupd_self, hupd_L, hupd_R, neumannCoordSecondDiff_apply]
  abel

end NeumannFDLaplacian

/-! ### 2. Discrete Dirichlet Exchange Energy and Kernel Characterization -/

section DirichletEnergy

/-- Discrete Dirichlet exchange energy $\langle u, -\Delta_h u \rangle_h$ of a grid field `u`. -/
noncomputable def gridDirichletEnergy (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  gridInner d N h u (-neumannFDLaplacian d N h u)

/-- Definitional unfolding of `gridDirichletEnergy`. -/
theorem gridDirichletEnergy_def (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridDirichletEnergy d N h u = gridInner d N h u (-neumannFDLaplacian d N h u) := by
  rfl

/-- Zero value of `gridDirichletEnergy`. -/
@[simp]
theorem gridDirichletEnergy_zero (d N : ℕ) (h : ℝ) :
    gridDirichletEnergy d N h 0 = 0 := by
  simp [gridDirichletEnergy_def]

/-- Vanishing of `gridDirichletEnergy` on spatially constant vector fields. -/
@[simp]
theorem gridDirichletEnergy_const (d N : ℕ) (h : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    gridDirichletEnergy d N h (fun _ ↦ c) = 0 := by
  simp [gridDirichletEnergy_def]

/-- Quadratic scalar homogeneity of `gridDirichletEnergy`:
$E_h(c u) = c^2 E_h(u)$. -/
theorem gridDirichletEnergy_smul (d N : ℕ) (h c : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridDirichletEnergy d N h (c • u) = c ^ 2 * gridDirichletEnergy d N h u := by
  rw [gridDirichletEnergy_def, neumannFDLaplacian_smul, ← smul_neg,
    gridInner_smul_left, gridInner_smul_right, ← gridDirichletEnergy_def]
  ring

/-- Evenness (negation invariance) of `gridDirichletEnergy`: $E_h(-u) = E_h(u)$. -/
theorem gridDirichletEnergy_neg (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridDirichletEnergy d N h (-u) = gridDirichletEnergy d N h u := by
  simpa using gridDirichletEnergy_smul d N h (-1) u

/-- Self-adjoint symmetry of `neumannFDLaplacian` with respect to `gridInner`:
$\langle u, \Delta_h v \rangle_h = \langle \Delta_h u, v \rangle_h$. -/
theorem gridInner_neumannFDLaplacian_symm (d N : ℕ) (h : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridInner d N h u (neumannFDLaplacian d N h v) =
      gridInner d N h (neumannFDLaplacian d N h u) v := by
  rw [gridInner_def, gridInner_def]
  congr 1
  have hlhs : ∀ idx : Fin d → Fin N,
      ⟪u idx, neumannFDLaplacian d N h v idx⟫ =
        -(h ^ 2)⁻¹ * ∑ r : Fin d, ∑ j : Fin N,
          Matrix.neumannLaplacian1D N (idx r) j * ⟪u idx, v (Function.update idx r j)⟫ :=
    fun idx ↦ by
      rw [neumannFDLaplacian_apply, real_inner_smul_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_right _ _ _
  have hrhs : ∀ idx : Fin d → Fin N,
      ⟪neumannFDLaplacian d N h u idx, v idx⟫ =
        -(h ^ 2)⁻¹ * ∑ r : Fin d, ∑ j : Fin N,
          Matrix.neumannLaplacian1D N (idx r) j * ⟪u (Function.update idx r j), v idx⟫ :=
    fun idx ↦ by
      rw [neumannFDLaplacian_apply, real_inner_smul_left, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _
  simp_rw [hlhs, hrhs, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let swapEquiv : ((Fin d → Fin N) × Fin N) ≃ ((Fin d → Fin N) × Fin N) :=
    { toFun := fun p ↦ (Function.update p.1 r p.2, p.1 r)
      invFun := fun p ↦ (Function.update p.1 r p.2, p.1 r)
      left_inv := fun ⟨idx, j⟩ ↦ by ext1 <;> simp
      right_inv := fun ⟨idx, j⟩ ↦ by ext1 <;> simp }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv swapEquiv _ _ fun ⟨idx, j⟩ ↦ ?_
  change Matrix.neumannLaplacian1D N (idx r) j * ⟪u idx, v (Function.update idx r j)⟫ =
    Matrix.neumannLaplacian1D N (Function.update idx r j r) (idx r) *
      ⟪u (Function.update (Function.update idx r j) r (idx r)), v (Function.update idx r j)⟫
  rw [Function.update_self, Function.update_idem, Function.update_eq_self,
    (Matrix.isSymm_neumannLaplacian1D N).apply (idx r) j]

private def fiberEquiv (d N : ℕ) (r : Fin d) :
    (Fin N × ({s : Fin d // s ≠ r} → Fin N)) ≃ (Fin d → Fin N) where
  toFun p s := if hs : s = r then p.1 else p.2 ⟨s, hs⟩
  invFun idx := (idx r, fun s ↦ idx s.1)
  left_inv := fun ⟨i, base⟩ ↦ by
    ext1
    · simp
    · ext ⟨s, hs⟩
      simp [hs]
  right_inv idx := by
    ext s
    by_cases hs : s = r
    · subst hs; simp
    · simp [hs]

private lemma sum_coord_stiffness_eq_fiber_diff_sq (d N : ℕ) (r : Fin d)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    (∑ idx : Fin d → Fin N, ∑ j : Fin N,
        Matrix.neumannLaplacian1D N (idx r) j * ⟪u idx, u (Function.update idx r j)⟫) =
      ∑ base : {s : Fin d // s ≠ r} → Fin N, ∑ m : Fin (N - 1),
        ‖u (fiberEquiv d N r (⟨m.1 + 1, by omega⟩, base)) -
          u (fiberEquiv d N r (⟨m.1, by omega⟩, base))‖ ^ 2 := by
  let split := fiberEquiv d N r
  have hsplit_r : ∀ (i : Fin N) (base : {s : Fin d // s ≠ r} → Fin N),
      (split (i, base)) r = i := fun i base ↦ by
    simp [split, fiberEquiv]
  have hsplit_upd : ∀ (i j : Fin N) (base : {s : Fin d // s ≠ r} → Fin N),
      Function.update (split (i, base)) r j = split (j, base) := fun i j base ↦ by
    ext s
    by_cases hs : s = r
    · subst hs; simp [split, fiberEquiv]
    · simp [split, fiberEquiv, hs]
  rw [← Fintype.sum_equiv split (fun p ↦ ∑ j : Fin N,
    Matrix.neumannLaplacian1D N ((split p) r) j *
      ⟪u (split p), u (Function.update (split p) r j)⟫) _ (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun base _ ↦ ?_
  have hinner : ∀ i j : Fin N,
      ⟪u (split (i, base)), u (split (j, base))⟫ =
        ∑ c : Fin 3, (u (split (i, base))).ofLp c * (u (split (j, base))).ofLp c := fun i j ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun c _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial]
      ring
  have hrow_eq : ∀ i : Fin N,
      (∑ j : Fin N, Matrix.neumannLaplacian1D N ((split (i, base)) r) j *
          ⟪u (split (i, base)), u (Function.update (split (i, base)) r j)⟫) =
        ∑ c : Fin 3, ∑ j : Fin N,
          Matrix.neumannLaplacian1D N i j *
            ((u (split (i, base))).ofLp c * (u (split (j, base))).ofLp c) := fun i ↦ by
    calc (∑ j : Fin N, Matrix.neumannLaplacian1D N ((split (i, base)) r) j *
            ⟪u (split (i, base)), u (Function.update (split (i, base)) r j)⟫)
        = ∑ j : Fin N, ∑ c : Fin 3,
            Matrix.neumannLaplacian1D N i j *
              ((u (split (i, base))).ofLp c * (u (split (j, base))).ofLp c) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hsplit_r i base, hsplit_upd i j base, hinner i j, Finset.mul_sum]
      _ = ∑ c : Fin 3, ∑ j : Fin N,
            Matrix.neumannLaplacian1D N i j *
              ((u (split (i, base))).ofLp c * (u (split (j, base))).ofLp c) := Finset.sum_comm
  have hcomp : ∀ c : Fin 3,
      (∑ i : Fin N, ∑ j : Fin N,
          Matrix.neumannLaplacian1D N i j *
            ((u (split (i, base))).ofLp c * (u (split (j, base))).ofLp c)) =
        ∑ m : Fin (N - 1),
          ((u (split (⟨m.1 + 1, by omega⟩, base))).ofLp c -
            (u (split (⟨m.1, by omega⟩, base))).ofLp c) ^ 2 := fun c ↦ by
    let w : Fin N → ℝ := fun i ↦ (u (split (i, base))).ofLp c
    have hdot : (∑ i : Fin N, ∑ j : Fin N,
          Matrix.neumannLaplacian1D N i j * (w i * w j)) =
        dotProduct w (Matrix.neumannLaplacian1D N *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot, Matrix.dotProduct_neumannLaplacian1D_mulVec]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow_eq i, Finset.sum_comm,
    Finset.sum_congr rfl fun c _ ↦ hcomp c, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma gridDirichletEnergy_eq_sum_fiber_diff_sq (d N : ℕ) (h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridDirichletEnergy d N h u =
      h ^ d * (h ^ 2)⁻¹ * ∑ r : Fin d, ∑ base : {s : Fin d // s ≠ r} → Fin N, ∑ m : Fin (N - 1),
        ‖u (fiberEquiv d N r (⟨m.1 + 1, by omega⟩, base)) -
          u (fiberEquiv d N r (⟨m.1, by omega⟩, base))‖ ^ 2 := by
  rw [gridDirichletEnergy_def, gridInner_def]
  have hterm : ∀ idx : Fin d → Fin N,
      ⟪u idx, (-neumannFDLaplacian d N h u) idx⟫ =
        (h ^ 2)⁻¹ * ∑ r : Fin d, ∑ j : Fin N,
          Matrix.neumannLaplacian1D N (idx r) j * ⟪u idx, u (Function.update idx r j)⟫ :=
    fun idx ↦ by
      rw [Pi.neg_apply, neumannFDLaplacian_apply, neg_smul, neg_neg, real_inner_smul_right,
        inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_right _ _ _
  simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ sum_coord_stiffness_eq_fiber_diff_sq d N r u

/-- Positive semidefiniteness of $-\Delta_h$: `0 ≤ gridDirichletEnergy d N h u` when $h \ge 0$. -/
theorem gridDirichletEnergy_nonneg {d N : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ gridDirichletEnergy d N h u := by
  rw [gridDirichletEnergy_eq_sum_fiber_diff_sq]
  exact mul_nonneg (mul_nonneg (pow_nonneg hh d) (inv_nonneg.mpr (sq_nonneg h)))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)

private lemma update_eq_of_gridDirichletEnergy_eq_zero {d N : ℕ} {h : ℝ} (hh : 0 < h)
    {u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)} (hE : gridDirichletEnergy d N h u = 0)
    (idx : Fin d → Fin N) (r : Fin d) (j : Fin N) :
    u (Function.update idx r j) = u idx := by
  have hN_pos : 0 < N := j.pos
  rw [gridDirichletEnergy_eq_sum_fiber_diff_sq] at hE
  have hfac : h ^ d * (h ^ 2)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero d hh.ne') (inv_ne_zero (pow_ne_zero 2 hh.ne'))
  have hsum0 : (∑ r' : Fin d, ∑ base : {s : Fin d // s ≠ r'} → Fin N, ∑ m : Fin (N - 1),
      ‖u (fiberEquiv d N r' (⟨m.1 + 1, by omega⟩, base)) -
        u (fiberEquiv d N r' (⟨m.1, by omega⟩, base))‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hE).resolve_left hfac
  have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum0 r
    (Finset.mem_univ r)
  let split := fiberEquiv d N r
  let base : {s : Fin d // s ≠ r} → Fin N := fun s ↦ idx s.1
  have hbase0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hr0 base (Finset.mem_univ base)
  have hstep : ∀ m : Fin (N - 1),
      u (split (⟨m.1 + 1, by omega⟩, base)) = u (split (⟨m.1, by omega⟩, base)) := fun m ↦ by
    have hm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hbase0 m
      (Finset.mem_univ m)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hm))
  have hall : ∀ k : ℕ, (hk : k < N) →
      u (split (⟨k, hk⟩, base)) = u (split (⟨0, hN_pos⟩, base)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact (hstep ⟨k, by omega⟩).trans (ih (by omega))
  have hidx : split (idx r, base) = idx := by
    ext s
    by_cases hs : s = r
    · subst hs; simp [split, fiberEquiv]
    · simp [split, fiberEquiv, base, hs]
  have hupd : split (j, base) = Function.update idx r j := by
    ext s
    by_cases hs : s = r
    · subst hs; simp [split, fiberEquiv]
    · simp [split, fiberEquiv, base, hs]
  rw [← hupd, ← hidx, hall j.1 j.isLt, hall (idx r).1 (idx r).isLt]

/-- Exact vanishing equivalence between `gridDirichletEnergy` and `neumannFDLaplacian` for $h > 0$:
`gridDirichletEnergy d N h u = 0 ↔ neumannFDLaplacian d N h u = 0`. -/
theorem gridDirichletEnergy_eq_zero_iff_neumannFDLaplacian_eq_zero {d N : ℕ} {h : ℝ} (hh : 0 < h)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridDirichletEnergy d N h u = 0 ↔ neumannFDLaplacian d N h u = 0 := by
  constructor
  · intro hE
    funext idx
    have hconst : ∀ r : Fin d, ∀ j : Fin N, u (Function.update idx r j) = u idx :=
      fun r j ↦ update_eq_of_gridDirichletEnergy_eq_zero hh hE idx r j
    have hrow : ∀ r : Fin d, (∑ j : Fin N, Matrix.neumannLaplacian1D N (idx r) j) = 0 := fun r ↦ by
      have hmul := congrFun (Matrix.neumannLaplacian1D_mulVec_const_eq_zero N (1 : ℝ)) (idx r)
      simpa only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one, Pi.zero_apply]
        using hmul
    have hsum0 :
        (∑ r : Fin d, ∑ j : Fin N,
          Matrix.neumannLaplacian1D N (idx r) j • u (Function.update idx r j)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Finset.sum_congr rfl fun j _ ↦ by rw [hconst r j], ← Finset.sum_smul, hrow r, zero_smul]
    rw [neumannFDLaplacian_apply, Pi.zero_apply, hsum0, smul_zero]
  · intro hL
    rw [gridDirichletEnergy_def, hL, neg_zero, gridInner_zero_right]

/-- Exact kernel characterization of `neumannFDLaplacian` when $h > 0$: $\Delta_h u = 0$ if and
only if $u$ is spatially constant across `(Fin d → Fin N)`. -/
theorem neumannFDLaplacian_eq_zero_iff_const {d N : ℕ} {h : ℝ} (hh : 0 < h)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    neumannFDLaplacian d N h u = 0 ↔ ∃ c : EuclideanSpace ℝ (Fin 3), u = fun _ ↦ c := by
  constructor
  · intro hL
    have hE : gridDirichletEnergy d N h u = 0 :=
      (gridDirichletEnergy_eq_zero_iff_neumannFDLaplacian_eq_zero hh u).mpr hL
    by_cases hne : Nonempty (Fin d → Fin N)
    · obtain ⟨idx₀⟩ := hne
      refine ⟨u idx₀, funext fun idx ↦ ?_⟩
      let interp : ℕ → (Fin d → Fin N) := fun k s ↦ if s.1 < k then idx s else idx₀ s
      have hinterp : ∀ k : ℕ, k ≤ d → u (interp k) = u idx₀ := by
        intro k
        induction k with
        | zero =>
          intro _
          have h0 : interp 0 = idx₀ := by ext s; simp [interp]
          rw [h0]
        | succ k ih =>
          intro hk
          have hstep : interp (k + 1) = Function.update (interp k) ⟨k, hk⟩ (idx ⟨k, hk⟩) := by
            ext s
            by_cases hs : s = ⟨k, hk⟩
            · subst hs; simp [interp]
            · have hval : s.1 ≠ k := fun hv ↦ hs (Fin.ext hv)
              rw [Function.update_of_ne hs]
              dsimp [interp]
              split_ifs <;> first | rfl | omega
          rw [hstep, update_eq_of_gridDirichletEnergy_eq_zero hh hE, ih (Nat.le_of_succ_le hk)]
      have hd : interp d = idx := by ext s; simp [interp, s.isLt]
      rw [← hd]
      exact hinterp d le_rfl
    · refine ⟨0, funext fun idx ↦ False.elim (hne ⟨idx⟩)⟩
  · rintro ⟨c, rfl⟩
    exact neumannFDLaplacian_const d N h c

/-- Exact kernel characterization of `gridDirichletEnergy` when $h > 0$: $E_h(u) = 0$ if and
only if $u$ is spatially constant across `(Fin d → Fin N)`. -/
theorem gridDirichletEnergy_eq_zero_iff_const {d N : ℕ} {h : ℝ} (hh : 0 < h)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridDirichletEnergy d N h u = 0 ↔ ∃ c : EuclideanSpace ℝ (Fin 3), u = fun _ ↦ c :=
  (gridDirichletEnergy_eq_zero_iff_neumannFDLaplacian_eq_zero hh u).trans
    (neumannFDLaplacian_eq_zero_iff_const hh u)

/-- Three-point discrete Dirichlet BDF1 identity
$2 \langle u - v, -\Delta_h u \rangle_h = E_h(u) - E_h(v) + E_h(u - v)$. -/
theorem gridInner_sub_neg_neumannFDLaplacian (d N : ℕ) (h : ℝ)
    (u v : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    2 * gridInner d N h (u - v) (-neumannFDLaplacian d N h u) =
      gridDirichletEnergy d N h u - gridDirichletEnergy d N h v +
        gridDirichletEnergy d N h (u - v) := by
  simp only [gridDirichletEnergy_def, neumannFDLaplacian_sub, neg_sub]
  rw [gridInner_sub_left, gridInner_sub_left, gridInner_sub_right, gridInner_sub_right,
    gridInner_neg_right, gridInner_neg_right, gridInner_neg_right,
    gridInner_comm d N h v (neumannFDLaplacian d N h u),
    gridInner_neumannFDLaplacian_symm d N h u v]
  ring

end DirichletEnergy

/-! ### 3. Unconditional Invertibility of the Discrete Helmholtz Operator $I - \Delta t \Delta_h$ -/

section Helmholtz

/-- Discrete Helmholtz linear operator $I - \Delta t \Delta_h$ on
`(Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def helmholtzLM (d N : ℕ) (dt h : ℝ) :
    ((Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
      ((Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.id - dt • neumannFDLaplacianLM d N h

/-- Definitional unfolding of `helmholtzLM`. -/
theorem helmholtzLM_def (d N : ℕ) (dt h : ℝ) :
    helmholtzLM d N dt h = LinearMap.id - dt • neumannFDLaplacianLM d N h := by
  rfl

/-- Pointwise evaluation of `helmholtzLM`. -/
@[simp, grind =]
theorem helmholtzLM_apply (d N : ℕ) (dt h : ℝ)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    helmholtzLM d N dt h u = u - dt • neumannFDLaplacian d N h u := by
  rfl

/-- Unconditional injectivity of `helmholtzLM d N dt h` for $\Delta t \ge 0$ and $h > 0$. -/
theorem helmholtzLM_injective {d N : ℕ} {dt h : ℝ} (hdt : 0 ≤ dt) (hh : 0 < h) :
    Function.Injective (helmholtzLM d N dt h) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker, helmholtzLM_apply] at hu
  have hinner : gridInner d N h u (u - dt • neumannFDLaplacian d N h u) = 0 := by
    rw [hu, gridInner_zero_right]
  have hexp : gridInner d N h u (u - dt • neumannFDLaplacian d N h u) =
      gridNormSq d N h u + dt * gridDirichletEnergy d N h u := by
    rw [gridInner_sub_right, gridInner_self_eq_gridNormSq, gridInner_smul_right,
      gridDirichletEnergy_def, gridInner_neg_right]
    ring
  rw [hexp] at hinner
  have hnorm_nn : 0 ≤ gridNormSq d N h u := gridNormSq_nonneg hh.le u
  have henergy_nn : 0 ≤ dt * gridDirichletEnergy d N h u :=
    mul_nonneg hdt (gridDirichletEnergy_nonneg hh.le u)
  have hnorm0 : gridNormSq d N h u = 0 := by linarith
  exact (gridNormSq_eq_zero_iff hh u).mp hnorm0

/-- Unconditional bijectivity of `helmholtzLM d N dt h` for $\Delta t \ge 0$ and $h > 0$. -/
theorem helmholtzLM_bijective {d N : ℕ} {dt h : ℝ} (hdt : 0 ≤ dt) (hh : 0 < h) :
    Function.Bijective (helmholtzLM d N dt h) := by
  have hinj := helmholtzLM_injective (d := d) (N := N) hdt hh
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Linear equivalence $(I - \Delta t \Delta_h)$ on `(Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)`
for $\Delta t \ge 0$ and $h > 0$, whose inverse `.symm` computes the semi-implicit predictor
$\mathbf{g}_h^s = (I - \Delta t \Delta_h)^{-1} \mathbf{m}_h^s$. -/
noncomputable def helmholtzEquiv (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h) :
    ((Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ]
      ((Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :=
  LinearEquiv.ofBijective (helmholtzLM d N dt h) (helmholtzLM_bijective hdt hh)

/-- Definitional unfolding of `helmholtzEquiv`. -/
theorem helmholtzEquiv_def (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h) :
    helmholtzEquiv d N dt h hdt hh =
      LinearEquiv.ofBijective (helmholtzLM d N dt h) (helmholtzLM_bijective hdt hh) := by
  rfl

/-- Application of `helmholtzEquiv` agrees with `helmholtzLM`. -/
@[simp]
theorem helmholtzEquiv_apply (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    helmholtzEquiv d N dt h hdt hh u = helmholtzLM d N dt h u := by
  rfl

/-- Right-inverse identity $(I - \Delta t \Delta_h)((I - \Delta t \Delta_h)^{-1} \mathrm{rhs}) =
\mathrm{rhs}$ for `helmholtzEquiv`. -/
theorem helmholtzLM_helmholtzEquiv_symm (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (rhs : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    helmholtzLM d N dt h ((helmholtzEquiv d N dt h hdt hh).symm rhs) = rhs := by
  exact (helmholtzEquiv d N dt h hdt hh).apply_symm_apply rhs

/-- Expanded right-inverse identity
$g - \Delta t \Delta_h g = \mathrm{rhs}$ for $g = (I - \Delta t \Delta_h)^{-1} \mathrm{rhs}$. -/
@[simp]
theorem helmholtzEquiv_symm_sub_smul_neumannFDLaplacian (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt)
    (hh : 0 < h) (rhs : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    (helmholtzEquiv d N dt h hdt hh).symm rhs -
      dt • neumannFDLaplacian d N h ((helmholtzEquiv d N dt h hdt hh).symm rhs) = rhs := by
  simpa only [helmholtzLM_apply] using helmholtzLM_helmholtzEquiv_symm d N dt h hdt hh rhs

/-- Left-inverse identity $(I - \Delta t \Delta_h)^{-1}((I - \Delta t \Delta_h) u) = u$ for
`helmholtzEquiv`. -/
theorem helmholtzEquiv_symm_helmholtzLM (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (u : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    (helmholtzEquiv d N dt h hdt hh).symm (helmholtzLM d N dt h u) = u := by
  exact (helmholtzEquiv d N dt h hdt hh).symm_apply_apply u

/-- Unique solvability of the discrete Helmholtz equation $(I - \Delta t \Delta_h) g = \mathrm{rhs}$
for every right-hand side grid field when $\Delta t \ge 0$ and $h > 0$. -/
theorem existsUnique_helmholtz_eq {d N : ℕ} {dt h : ℝ} (hdt : 0 ≤ dt) (hh : 0 < h)
    (rhs : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    ∃! g : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3), helmholtzLM d N dt h g = rhs := by
  exact (helmholtzLM_bijective hdt hh).existsUnique rhs

private lemma helmholtzEquiv_symm_sub_self (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (rhs : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    (helmholtzEquiv d N dt h hdt hh).symm rhs - rhs =
      dt • neumannFDLaplacian d N h ((helmholtzEquiv d N dt h hdt hh).symm rhs) :=
  sub_eq_iff_eq_add.mpr
    ((eq_add_of_sub_eq (helmholtzEquiv_symm_sub_smul_neumannFDLaplacian d N dt h hdt hh rhs)).trans
      (add_comm _ _))

/-- Explicit formula for $\Delta_h ((I - \Delta t \Delta_h)^{-1} \mathrm{rhs})$ when
$\Delta t \neq 0$: $\Delta_h g = (\Delta t)^{-1} (g - \mathrm{rhs})$. -/
theorem dt_smul_neumannFDLaplacian_helmholtzEquiv_symm (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt)
    (hh : 0 < h) (hdt_ne : dt ≠ 0) (rhs : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    neumannFDLaplacian d N h ((helmholtzEquiv d N dt h hdt hh).symm rhs) =
      dt⁻¹ • ((helmholtzEquiv d N dt h hdt hh).symm rhs - rhs) := by
  rw [helmholtzEquiv_symm_sub_self, inv_smul_smul₀ hdt_ne]

/-- Discrete $L^2$ stability of the Helmholtz resolvent for $\Delta t \ge 0$ and $h > 0$:
$\|(I - \Delta t \Delta_h)^{-1} \mathrm{rhs}\|_h^2 \le \|\mathrm{rhs}\|_h^2$. -/
theorem gridNormSq_helmholtzEquiv_symm_le (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h)
    (rhs : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridNormSq d N h ((helmholtzEquiv d N dt h hdt hh).symm rhs) ≤ gridNormSq d N h rhs := by
  set g := (helmholtzEquiv d N dt h hdt hh).symm rhs
  have hpol := gridInner_sub_left_self d N h g rhs
  have hinner : gridInner d N h (g - rhs) g = -(dt * gridDirichletEnergy d N h g) := by
    rw [helmholtzEquiv_symm_sub_self, gridInner_smul_left,
      gridInner_comm d N h (neumannFDLaplacian d N h g) g]
    have hneg : gridDirichletEnergy d N h g = -gridInner d N h g (neumannFDLaplacian d N h g) := by
      rw [gridDirichletEnergy_def, gridInner_neg_right]
    rw [hneg]
    ring
  have henergy : 0 ≤ dt * gridDirichletEnergy d N h g :=
    mul_nonneg hdt (gridDirichletEnergy_nonneg hh.le g)
  have hsq : 0 ≤ gridNormSq d N h (g - rhs) := gridNormSq_nonneg hh.le (g - rhs)
  linarith

/-- Discrete Dirichlet energy contractivity of the Helmholtz resolvent for $\Delta t \ge 0$ and
$h > 0$: $E_h((I - \Delta t \Delta_h)^{-1} \mathrm{rhs}) \le E_h(\mathrm{rhs})$. -/
theorem gridDirichletEnergy_helmholtzEquiv_symm_le (d N : ℕ) (dt h : ℝ) (hdt : 0 ≤ dt)
    (hh : 0 < h) (rhs : (Fin d → Fin N) → EuclideanSpace ℝ (Fin 3)) :
    gridDirichletEnergy d N h ((helmholtzEquiv d N dt h hdt hh).symm rhs) ≤
      gridDirichletEnergy d N h rhs := by
  set g := (helmholtzEquiv d N dt h hdt hh).symm rhs
  have hpol := gridInner_sub_neg_neumannFDLaplacian d N h g rhs
  have hinner : gridInner d N h (g - rhs) (-neumannFDLaplacian d N h g) =
      -(dt * gridNormSq d N h (neumannFDLaplacian d N h g)) := by
    rw [helmholtzEquiv_symm_sub_self, gridInner_smul_left, gridInner_neg_right,
      gridInner_self_eq_gridNormSq]
    ring
  have hdiss : 0 ≤ dt * gridNormSq d N h (neumannFDLaplacian d N h g) :=
    mul_nonneg hdt (gridNormSq_nonneg hh.le (neumannFDLaplacian d N h g))
  have henergy : 0 ≤ gridDirichletEnergy d N h (g - rhs) :=
    gridDirichletEnergy_nonneg hh.le (g - rhs)
  linarith

end Helmholtz

end Papers.arxiv_2602_12676
