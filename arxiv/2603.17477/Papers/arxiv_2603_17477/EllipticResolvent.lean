module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changjian Xie, "A New Fractional Step
   Structure Preserving Method for The Landau-Lifshitz-Gilbert Equation", arXiv:2603.17477 (v1),
   https://arxiv.org/abs/2603.17477. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian

import Mathlib.Algebra.Order.Star.Real

/-!
# Discrete Laplacians, Helmholtz Resolvents, and Sharp Elliptic Operator Bounds

This module develops the discrete spatial Laplacian operators, implicit Helmholtz resolvents
$(I - \Delta t\,\Delta_h)^{-1}$, exact resolvent-defect identities, and sharp discrete-$L^2$
operator bounds underlying the semi-implicit and fractional-step structure-preserving schemes
for the Landau-Lifshitz-Gilbert equation in `arXiv:2603.17477v1`, proved under standard Lean
axioms.

1. **Symmetric negative-semidefinite discrete Laplacians and 1D/3D physical grids**:
   the structural predicate `IsNegSemidefLaplacian`, closure under Kronecker sums, and its four
   canonical finite-difference realizations in one and three spatial dimensions under homogeneous
   Neumann (`neumannFDLaplacian1D`, `neumannFDLaplacian3D`) and periodic
   (`periodicFDLaplacian1D`, `periodicFDLaplacian3D`) boundary conditions, with exact stencils,
   constant kernels, Dirichlet-energy identities, and sharp spectral and operator-norm bounds.
2. **Elliptic Helmholtz operator $I - \Delta t\,\Delta_h$ and resolvent calculus**:
   strict positive definiteness and invertibility for $\Delta t \ge 0$, `helmholtzResolvent`,
   `helmholtzSolve`, weighted discrete-$L^2$ wrappers `helmholtzSolveL2` and `laplacianApplyL2`,
   unique solvability, symmetry, commutation with $\Delta_h$, eigenmode action, and exact
   non-perturbative resolvent-defect identities.
3. **Uniform $L^2_h$ resolvent contractivity, counterexamples, and sharp repaired bounds**:
   the exact quadratic identity
   $\|u\|_2^2 = \|g\|_2^2 + 2\Delta t\langle g, -\Delta_h g\rangle + \Delta t^2\|\Delta_h g\|_2^2$
   for $g = (I - \Delta t\,\Delta_h)^{-1} u$, uniform discrete-$L^2$ contractivity ($C = 1$),
   explicit counterexamples on 1D homogeneous Neumann and 1D periodic grids along $\Delta t = h^2$
   refuting mesh-independent boundedness of $\Delta_h(I - \Delta t\,\Delta_h)^{-1}$, and the sharp
   $\Delta t$-scaled, discrete-$H^2$, and 1D/3D spatial-mesh bounds.

## Main declarations

* `Papers.arxiv_2603_17477.IsNegSemidefLaplacian`,
  `Papers.arxiv_2603_17477.isNegSemidefLaplacian_kroneckerSum`,
  `Papers.arxiv_2603_17477.neumannFDLaplacian1D`,
  `Papers.arxiv_2603_17477.neumannFDLaplacian3D`,
  `Papers.arxiv_2603_17477.periodicFDLaplacian1D`,
  `Papers.arxiv_2603_17477.periodicFDLaplacian3D`.
* `Papers.arxiv_2603_17477.posDef_one_sub_smul_laplacian`,
  `Papers.arxiv_2603_17477.isUnit_one_sub_smul_laplacian`,
  `Papers.arxiv_2603_17477.helmholtzResolvent`, `Papers.arxiv_2603_17477.helmholtzSolve`,
  `Papers.arxiv_2603_17477.helmholtzSolveL2`, `Papers.arxiv_2603_17477.laplacianApplyL2`,
  `Papers.arxiv_2603_17477.one_sub_smul_mulVec_eq_iff`,
  `Papers.arxiv_2603_17477.laplacian_mul_helmholtzResolvent_comm`,
  `Papers.arxiv_2603_17477.helmholtzResolvent_sub_one`,
  `Papers.arxiv_2603_17477.helmholtzSolve_sub_self`,
  `Papers.arxiv_2603_17477.laplacian_helmholtzSolve_sub_laplacian`.
* `Papers.arxiv_2603_17477.dotProduct_eq_helmholtzSolve_quad`,
  `Papers.arxiv_2603_17477.norm_helmholtzSolveL2_le`,
  `Papers.arxiv_2603_17477.not_uniform_laplacian_helmholtzSolve_bound_neumann1D`,
  `Papers.arxiv_2603_17477.not_uniform_laplacian_helmholtzSolve_bound_periodic1D`,
  `Papers.arxiv_2603_17477.dt_mul_norm_laplacian_helmholtzSolveL2_le`,
  `Papers.arxiv_2603_17477.norm_laplacian_helmholtzSolveL2_le_div_dt`,
  `Papers.arxiv_2603_17477.norm_laplacian_helmholtzSolveL2_le_norm_laplacian`,
  `Papers.arxiv_2603_17477.norm_laplacian_helmholtzSolveL2_neumann1D_le`,
  `Papers.arxiv_2603_17477.norm_laplacian_helmholtzSolveL2_periodic1D_le`,
  `Papers.arxiv_2603_17477.norm_laplacian_helmholtzSolveL2_neumann3D_le`,
  `Papers.arxiv_2603_17477.norm_laplacian_helmholtzSolveL2_periodic3D_le`.

## Source correspondence

* `draft1_simulation_v1.tex` (`arXiv:2603.17477v1`):
  * Section 2 (lines 173-177, 331-351, 452-457): discrete Laplacians and auxiliary Helmholtz
    variable $g_h^s = (I - \Delta t\,\Delta_h)^{-1} m_h^s$.
  * Section 3.1 (lines 839-850, 877-886): exact resolvent-defect identities and $L^2_h$ bounds.
  * Section 3.3, Lemma 1 (lines 1067-1084): uniform $L^2_h$ contractivity ($C = 1$),
    counterexamples to $(\Delta t, h)$-independent boundedness of
    $\Delta_h(I - \Delta t\,\Delta_h)^{-1}$, and sharp repaired estimates.

## Formalization Notes

* In `arXiv:2603.17477v1`, Section 3.3, Lemma 1 (lines 1072-1084), the second inequality claims
  $\|\Delta_h(I - \Delta t\,\Delta_h)^{-1} u\|_{L^2} \le C\|u\|_{L^2}$ with $C$ independent of
  $\Delta t > 0$ and $h > 0$. Because the top eigenvalue $\mu_{\max}$ of $-\Delta_h$ scales as
  $\Theta(h^{-2})$, the multiplier $\mu_{\max}/(1 + \Delta t\,\mu_{\max})$ grows as $\Theta(N^2)$
  even along $\Delta t = h^2$ (Section 4, line 1126), as proved on both 1D Neumann and 1D periodic
  grids (`not_uniform_laplacian_helmholtzSolve_bound_neumann1D`,
  `not_uniform_laplacian_helmholtzSolve_bound_periodic1D`). The sharp true bounds are
  `dt_mul_norm_laplacian_helmholtzSolveL2_le`, `norm_laplacian_helmholtzSolveL2_le_norm_laplacian`,
  and the 1D/3D spatial-mesh bounds.
-/

@[expose] public section

namespace Papers.arxiv_2603_17477

open scoped BigOperators Kronecker InnerProductSpace Matrix

/-! ### 1. Symmetric Negative-Semidefinite Discrete Laplacians and 1D/3D Physical Grids -/

section DiscreteLaplacians

/-- Structural predicate for a symmetric negative-semidefinite discrete Laplacian matrix `Δh` on a
grid `ι`: `Δh` is symmetric (`Δhᵀ = Δh`) and `-Δh` is positive semidefinite. -/
def IsNegSemidefLaplacian {ι : Type*} (Δh : Matrix ι ι ℝ) : Prop :=
  Δh.IsSymm ∧ (-Δh).PosSemidef

/-- Definitional unfolding of `IsNegSemidefLaplacian`. -/
theorem isNegSemidefLaplacian_def {ι : Type*} (Δh : Matrix ι ι ℝ) :
    IsNegSemidefLaplacian Δh = (Δh.IsSymm ∧ (-Δh).PosSemidef) := rfl

/-- Characterization of `IsNegSemidefLaplacian` as symmetry and positive semidefiniteness of
`-Δh`. -/
@[simp, grind =]
theorem isNegSemidefLaplacian_iff {ι : Type*} {Δh : Matrix ι ι ℝ} :
    IsNegSemidefLaplacian Δh ↔ Δh.IsSymm ∧ (-Δh).PosSemidef := Iff.rfl

/-- Symmetry of a matrix satisfying `IsNegSemidefLaplacian`. -/
theorem IsNegSemidefLaplacian.isSymm {ι : Type*} {Δh : Matrix ι ι ℝ}
    (hL : IsNegSemidefLaplacian Δh) : Δh.IsSymm := hL.1

/-- Positive semidefiniteness of `-Δh` for a matrix satisfying `IsNegSemidefLaplacian`. -/
theorem IsNegSemidefLaplacian.neg_posSemidef {ι : Type*} {Δh : Matrix ι ι ℝ}
    (hL : IsNegSemidefLaplacian Δh) : (-Δh).PosSemidef := hL.2

/-- Nonpositivity of the quadratic form `u ⬝ᵥ (Δh *ᵥ u) ≤ 0` for `IsNegSemidefLaplacian`. -/
theorem IsNegSemidefLaplacian.dotProduct_mulVec_nonpos {ι : Type*} [Fintype ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) (u : ι → ℝ) :
    dotProduct u (Δh *ᵥ u) ≤ 0 := by
  have hnn : 0 ≤ dotProduct u ((-Δh) *ᵥ u) := by
    simpa only [star_trivial] using hL.2.dotProduct_mulVec_nonneg u
  rw [Matrix.neg_mulVec, dotProduct_neg] at hnn
  linarith

/-- Nonnegativity of `u ⬝ᵥ (-Δh *ᵥ u)` for `IsNegSemidefLaplacian`. -/
theorem IsNegSemidefLaplacian.dotProduct_neg_mulVec_nonneg {ι : Type*} [Fintype ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) (u : ι → ℝ) :
    0 ≤ dotProduct u (-Δh *ᵥ u) := by
  simpa only [star_trivial] using hL.2.dotProduct_mulVec_nonneg u

/-- Closure of `IsNegSemidefLaplacian` under Kronecker sums on finite index types. -/
theorem isNegSemidefLaplacian_kroneckerSum {ι₁ ι₂ : Type*}
    [Finite ι₁] [DecidableEq ι₁] [Finite ι₂] [DecidableEq ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₂ ι₂ ℝ}
    (hA : IsNegSemidefLaplacian A) (hB : IsNegSemidefLaplacian B) :
    IsNegSemidefLaplacian (Matrix.kroneckerSum A B) := by
  let _ := Fintype.ofFinite ι₁
  let _ := Fintype.ofFinite ι₂
  refine ⟨hA.1.kroneckerSum hB.1, ?_⟩
  have hneg : -Matrix.kroneckerSum A B = Matrix.kroneckerSum (-A) (-B) := by
    simpa only [neg_one_smul] using Matrix.smul_kroneckerSum (-1 : ℝ) A B
  rw [hneg]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (hA.1.neg.kroneckerSum hB.1.neg)) fun u ↦ ?_
  rw [star_trivial, Matrix.dotProduct_kroneckerSum_mulVec]
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ IsNegSemidefLaplacian.dotProduct_neg_mulVec_nonneg hA _)
    (Finset.sum_nonneg fun _ _ ↦ IsNegSemidefLaplacian.dotProduct_neg_mulVec_nonneg hB _)

private lemma dotProduct_self_nonneg {α : Type*} [Fintype α] (x : α → ℝ) :
    0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma dotProduct_add_self_le {α : Type*} [Fintype α] (x y : α → ℝ) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : dotProduct x x ≤ a ^ 2 * c) (hy : dotProduct y y ≤ b ^ 2 * c) :
    dotProduct (x + y) (x + y) ≤ (a + b) ^ 2 * c := by
  have heq0 : ∀ {z : α → ℝ}, dotProduct z z ≤ 0 → z = 0 := fun {z} hz ↦ by
    have h0 : ∑ i : α, z i * z i = 0 := le_antisymm hz (dotProduct_self_nonneg z)
    exact funext fun i ↦ mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (z j)).mp h0 i
        (Finset.mem_univ i))
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [heq0 (by simpa using hx)] using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simpa [heq0 (by simpa using hy)] using hx
    · let d : α → ℝ := fun i ↦ b * x i - a * y i
      have hd_nn : 0 ≤ dotProduct d d := dotProduct_self_nonneg d
      have hid : a * b * dotProduct (x + y) (x + y) + dotProduct d d =
          b * (a + b) * dotProduct x x + a * (a + b) * dotProduct y y := by
        simp only [dotProduct, Pi.add_apply, d, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h1 : b * (a + b) * dotProduct x x ≤ b * (a + b) * (a ^ 2 * c) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      have h2 : a * (a + b) * dotProduct y y ≤ a * (a + b) * (b ^ 2 * c) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      exact le_of_mul_le_mul_left (by nlinarith) (mul_pos ha_pos hb_pos)

private lemma dotProduct_neg_kroneckerSum_mulVec_le {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₂ ι₂ ℝ) {Λ₁ Λ₂ : ℝ}
    (hA : ∀ v : ι₁ → ℝ, dotProduct (-A *ᵥ v) v ≤ Λ₁ * dotProduct v v)
    (hB : ∀ w : ι₂ → ℝ, dotProduct (-B *ᵥ w) w ≤ Λ₂ * dotProduct w w)
    (u : ι₁ × ι₂ → ℝ) :
    dotProduct (-Matrix.kroneckerSum A B *ᵥ u) u ≤ (Λ₁ + Λ₂) * dotProduct u u := by
  have hneg : -Matrix.kroneckerSum A B = Matrix.kroneckerSum (-A) (-B) := by
    simpa only [neg_one_smul] using Matrix.smul_kroneckerSum (-1 : ℝ) A B
  rw [dotProduct_comm, hneg, Matrix.dotProduct_kroneckerSum_mulVec]
  have h1 : (∑ i₂ : ι₂, dotProduct (fun i₁ ↦ u (i₁, i₂)) (-A *ᵥ fun i₁ ↦ u (i₁, i₂))) ≤
      Λ₁ * dotProduct u u := by
    calc (∑ i₂ : ι₂, dotProduct (fun i₁ ↦ u (i₁, i₂)) (-A *ᵥ fun i₁ ↦ u (i₁, i₂)))
        = ∑ i₂ : ι₂, dotProduct (-A *ᵥ fun i₁ ↦ u (i₁, i₂)) (fun i₁ ↦ u (i₁, i₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ dotProduct_comm _ _
      _ ≤ ∑ i₂ : ι₂, Λ₁ * dotProduct (fun i₁ ↦ u (i₁, i₂)) (fun i₁ ↦ u (i₁, i₂)) :=
          Finset.sum_le_sum fun _ _ ↦ hA _
      _ = Λ₁ * dotProduct u u := by
          rw [← Finset.mul_sum]; simp only [dotProduct, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  have h2 : (∑ i₁ : ι₁, dotProduct (fun i₂ ↦ u (i₁, i₂)) (-B *ᵥ fun i₂ ↦ u (i₁, i₂))) ≤
      Λ₂ * dotProduct u u := by
    calc (∑ i₁ : ι₁, dotProduct (fun i₂ ↦ u (i₁, i₂)) (-B *ᵥ fun i₂ ↦ u (i₁, i₂)))
        = ∑ i₁ : ι₁, dotProduct (-B *ᵥ fun i₂ ↦ u (i₁, i₂)) (fun i₂ ↦ u (i₁, i₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ dotProduct_comm _ _
      _ ≤ ∑ i₁ : ι₁, Λ₂ * dotProduct (fun i₂ ↦ u (i₁, i₂)) (fun i₂ ↦ u (i₁, i₂)) :=
          Finset.sum_le_sum fun _ _ ↦ hB _
      _ = Λ₂ * dotProduct u u := by
          rw [← Finset.mul_sum]; simp only [dotProduct, Fintype.sum_prod_type]
  linarith

private lemma dotProduct_kroneckerSum_mulVec_self_le {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₂ ι₂ ℝ) {Λ₁ Λ₂ : ℝ}
    (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    (hA : ∀ v : ι₁ → ℝ, dotProduct (A *ᵥ v) (A *ᵥ v) ≤ Λ₁ ^ 2 * dotProduct v v)
    (hB : ∀ w : ι₂ → ℝ, dotProduct (B *ᵥ w) (B *ᵥ w) ≤ Λ₂ ^ 2 * dotProduct w w)
    (u : ι₁ × ι₂ → ℝ) :
    dotProduct (Matrix.kroneckerSum A B *ᵥ u) (Matrix.kroneckerSum A B *ᵥ u) ≤
      (Λ₁ + Λ₂) ^ 2 * dotProduct u u := by
  let x : ι₁ × ι₂ → ℝ := fun p ↦ (A *ᵥ fun j₁ ↦ u (j₁, p.2)) p.1
  let y : ι₁ × ι₂ → ℝ := fun p ↦ (B *ᵥ fun j₂ ↦ u (p.1, j₂)) p.2
  have hsum : Matrix.kroneckerSum A B *ᵥ u = x + y :=
    funext fun ⟨i₁, i₂⟩ ↦ Matrix.kroneckerSum_mulVec_apply A B u i₁ i₂
  have hx : dotProduct x x ≤ Λ₁ ^ 2 * dotProduct u u := by
    calc dotProduct x x
        = ∑ i₂ : ι₂, dotProduct (A *ᵥ fun j₁ ↦ u (j₁, i₂)) (A *ᵥ fun j₁ ↦ u (j₁, i₂)) := by
            simp only [dotProduct, Fintype.sum_prod_type, x]; exact Finset.sum_comm
      _ ≤ ∑ i₂ : ι₂, Λ₁ ^ 2 * dotProduct (fun j₁ ↦ u (j₁, i₂)) (fun j₁ ↦ u (j₁, i₂)) :=
          Finset.sum_le_sum fun _ _ ↦ hA _
      _ = Λ₁ ^ 2 * dotProduct u u := by
          rw [← Finset.mul_sum]; simp only [dotProduct, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  have hy : dotProduct y y ≤ Λ₂ ^ 2 * dotProduct u u := by
    calc dotProduct y y
        = ∑ i₁ : ι₁, dotProduct (B *ᵥ fun j₂ ↦ u (i₁, j₂)) (B *ᵥ fun j₂ ↦ u (i₁, j₂)) := by
            simp only [dotProduct, Fintype.sum_prod_type, y]
      _ ≤ ∑ i₁ : ι₁, Λ₂ ^ 2 * dotProduct (fun j₂ ↦ u (i₁, j₂)) (fun j₂ ↦ u (i₁, j₂)) :=
          Finset.sum_le_sum fun _ _ ↦ hB _
      _ = Λ₂ ^ 2 * dotProduct u u := by
          rw [← Finset.mul_sum]; simp only [dotProduct, Fintype.sum_prod_type]
  rw [hsum]
  exact dotProduct_add_self_le x y hΛ₁ hΛ₂ hx hy

/-! #### 1.1 One- and Three-Dimensional Homogeneous Neumann FD Laplacians -/

/-- One-dimensional homogeneous Neumann second-order finite-difference Laplacian
`Δ_h = -(1 / h²) • L_N` on `Fin N` with spatial mesh spacing `h`. -/
noncomputable def neumannFDLaplacian1D (N : ℕ) (h : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  -(1 / h ^ 2) • Matrix.neumannLaplacian1D N

/-- Definitional unfolding of `neumannFDLaplacian1D`. -/
theorem neumannFDLaplacian1D_def (N : ℕ) (h : ℝ) :
    neumannFDLaplacian1D N h = -(1 / h ^ 2) • Matrix.neumannLaplacian1D N := rfl

/-- Entrywise formula for `neumannFDLaplacian1D`. -/
@[simp, grind =]
theorem neumannFDLaplacian1D_apply (N : ℕ) (h : ℝ) (i j : Fin N) :
    neumannFDLaplacian1D N h i j = -(1 / h ^ 2) * Matrix.neumannLaplacian1D N i j := by
  simp [neumannFDLaplacian1D_def]

/-- Negation of `neumannFDLaplacian1D` recovers `(1 / h²) • Matrix.neumannLaplacian1D N`. -/
theorem neg_neumannFDLaplacian1D (N : ℕ) (h : ℝ) :
    -neumannFDLaplacian1D N h = (1 / h ^ 2) • Matrix.neumannLaplacian1D N := by
  rw [neumannFDLaplacian1D_def, neg_smul, neg_neg]

/-- `neumannFDLaplacian1D N h` satisfies `IsNegSemidefLaplacian` for every `N : ℕ` and `h : ℝ`. -/
theorem isNegSemidefLaplacian_neumannFDLaplacian1D (N : ℕ) (h : ℝ) :
    IsNegSemidefLaplacian (neumannFDLaplacian1D N h) := by
  refine ⟨(Matrix.isSymm_neumannLaplacian1D N).smul _, ?_⟩
  rw [neg_neumannFDLaplacian1D]
  exact (Matrix.posSemidef_neumannLaplacian1D N).smul (by positivity : (0 : ℝ) ≤ 1 / h ^ 2)

/-- Every constant vector lies in the kernel of `neumannFDLaplacian1D N h`. -/
@[simp]
theorem neumannFDLaplacian1D_mulVec_const (N : ℕ) (h c : ℝ) :
    neumannFDLaplacian1D N h *ᵥ Function.const (Fin N) c = 0 := by
  rw [neumannFDLaplacian1D_def, Matrix.smul_mulVec,
    Matrix.neumannLaplacian1D_mulVec_const_eq_zero, smul_zero]

/-- Discrete Dirichlet-energy quadratic form identity for `neumannFDLaplacian1D`:
`u ⬝ᵥ (Δ_h *ᵥ u) = -(1 / h²) ∑_{i=0}^{N-2} (u_{i+1} - u_i)²`. -/
theorem dotProduct_neumannFDLaplacian1D_mulVec (N : ℕ) (h : ℝ) (u : Fin N → ℝ) :
    dotProduct u (neumannFDLaplacian1D N h *ᵥ u) =
      -(1 / h ^ 2) * ∑ i : Fin (N - 1), (u ⟨i.1 + 1, by omega⟩ - u ⟨i.1, by omega⟩) ^ 2 := by
  rw [neumannFDLaplacian1D_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_neumannLaplacian1D_mulVec]

private lemma dctTwo_spectral_identities (N : ℕ) (u : Fin N → ℝ) :
    dotProduct u u = ∑ k : Fin N, ((Matrix.dctTwoMatrix N)ᵀ *ᵥ u) k ^ 2 ∧
      dotProduct u (Matrix.neumannLaplacian1D N *ᵥ u) =
        ∑ k : Fin N, Matrix.neumannLaplacian1DEig N k *
          ((Matrix.dctTwoMatrix N)ᵀ *ᵥ u) k ^ 2 ∧
      dotProduct (Matrix.neumannLaplacian1D N *ᵥ u) (Matrix.neumannLaplacian1D N *ᵥ u) =
        ∑ k : Fin N, Matrix.neumannLaplacian1DEig N k ^ 2 *
          ((Matrix.dctTwoMatrix N)ᵀ *ᵥ u) k ^ 2 := by
  let w := (Matrix.dctTwoMatrix N)ᵀ *ᵥ u
  have huC : u ᵥ* Matrix.dctTwoMatrix N = w := by
    simpa only [Matrix.transpose_transpose] using
      Matrix.vecMul_transpose (Matrix.dctTwoMatrix N)ᵀ u
  have hnorm : dotProduct u u = ∑ k : Fin N, w k ^ 2 := by
    have hww : dotProduct w w = dotProduct u u := by
      calc dotProduct w w
          = dotProduct (u ᵥ* Matrix.dctTwoMatrix N) ((Matrix.dctTwoMatrix N)ᵀ *ᵥ u) := by rw [huC]
        _ = dotProduct ((u ᵥ* Matrix.dctTwoMatrix N) ᵥ* (Matrix.dctTwoMatrix N)ᵀ) u :=
            Matrix.dotProduct_mulVec _ _ u
        _ = dotProduct (u ᵥ* (Matrix.dctTwoMatrix N * (Matrix.dctTwoMatrix N)ᵀ)) u := by
            rw [Matrix.vecMul_vecMul]
        _ = dotProduct u u := by rw [Matrix.dctTwoMatrix_mul_transpose, Matrix.vecMul_one]
    rw [← hww]; simp only [dotProduct, sq]
  have hLu : Matrix.neumannLaplacian1D N *ᵥ u =
      Matrix.dctTwoMatrix N *ᵥ (Matrix.diagonal (Matrix.neumannLaplacian1DEig N) *ᵥ w) := by
    rw [Matrix.neumannLaplacian1D_eq_dctTwoMatrix_mul_diagonal]
    simp only [← Matrix.mulVec_mulVec, w]
  have hquad : dotProduct u (Matrix.neumannLaplacian1D N *ᵥ u) =
      ∑ k : Fin N, Matrix.neumannLaplacian1DEig N k * w k ^ 2 := by
    rw [hLu, Matrix.dotProduct_mulVec, huC]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq : dotProduct (Matrix.neumannLaplacian1D N *ᵥ u) (Matrix.neumannLaplacian1D N *ᵥ u) =
      ∑ k : Fin N, Matrix.neumannLaplacian1DEig N k ^ 2 * w k ^ 2 := by
    let z : Fin N → ℝ := Matrix.diagonal (Matrix.neumannLaplacian1DEig N) *ᵥ w
    have hiso : dotProduct (Matrix.dctTwoMatrix N *ᵥ z) (Matrix.dctTwoMatrix N *ᵥ z) =
        dotProduct z z := by
      calc dotProduct (Matrix.dctTwoMatrix N *ᵥ z) (Matrix.dctTwoMatrix N *ᵥ z)
          = dotProduct (z ᵥ* (Matrix.dctTwoMatrix N)ᵀ) (Matrix.dctTwoMatrix N *ᵥ z) := by
              rw [Matrix.vecMul_transpose]
        _ = dotProduct ((z ᵥ* (Matrix.dctTwoMatrix N)ᵀ) ᵥ* Matrix.dctTwoMatrix N) z :=
            Matrix.dotProduct_mulVec _ _ z
        _ = dotProduct (z ᵥ* ((Matrix.dctTwoMatrix N)ᵀ * Matrix.dctTwoMatrix N)) z := by
            rw [Matrix.vecMul_vecMul]
        _ = dotProduct z z := by rw [Matrix.dctTwoMatrix_transpose_mul_self, Matrix.vecMul_one]
    rw [hLu]
    change dotProduct (Matrix.dctTwoMatrix N *ᵥ z) (Matrix.dctTwoMatrix N *ᵥ z) = _
    rw [hiso]; simp only [dotProduct, z, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact ⟨hnorm, hquad, hsq⟩

/-- Sharp spectral quadratic-form upper bound for `neumannFDLaplacian1D`:
`(-Δ_h *ᵥ u) ⬝ᵥ u ≤ (4 / h²) (u ⬝ᵥ u)`. -/
theorem dotProduct_neg_neumannFDLaplacian1D_mulVec_le (N : ℕ) (h : ℝ) (u : Fin N → ℝ) :
    dotProduct (-neumannFDLaplacian1D N h *ᵥ u) u ≤ (4 / h ^ 2) * dotProduct u u := by
  obtain ⟨hnorm, hquad, _⟩ := dctTwo_spectral_identities N u
  rw [dotProduct_comm, neg_neumannFDLaplacian1D, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hle : dotProduct u (Matrix.neumannLaplacian1D N *ᵥ u) ≤ 4 * dotProduct u u := by
    rw [hquad, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (Matrix.neumannLaplacian1DEig_lt_four N k).le (sq_nonneg _)
  calc (1 / h ^ 2) * dotProduct u (Matrix.neumannLaplacian1D N *ᵥ u)
      ≤ (1 / h ^ 2) * (4 * dotProduct u u) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (4 / h ^ 2) * dotProduct u u := by ring

/-- Sharp Euclidean operator-norm bound for `neumannFDLaplacian1D`:
`(Δ_h *ᵥ u) ⬝ᵥ (Δ_h *ᵥ u) ≤ (4 / h²)² (u ⬝ᵥ u)`. -/
theorem dotProduct_neumannFDLaplacian1D_mulVec_self_le (N : ℕ) (h : ℝ) (u : Fin N → ℝ) :
    dotProduct (neumannFDLaplacian1D N h *ᵥ u) (neumannFDLaplacian1D N h *ᵥ u) ≤
      (4 / h ^ 2) ^ 2 * dotProduct u u := by
  obtain ⟨hnorm, _, hsq⟩ := dctTwo_spectral_identities N u
  have hle16 :
      dotProduct (Matrix.neumannLaplacian1D N *ᵥ u) (Matrix.neumannLaplacian1D N *ᵥ u) ≤
        16 * dotProduct u u := by
    rw [hsq, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [Matrix.neumannLaplacian1DEig_nonneg N k,
      (Matrix.neumannLaplacian1DEig_lt_four N k).le]
  rw [neumannFDLaplacian1D_def, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul]
  calc -(1 / h ^ 2) * (-(1 / h ^ 2) *
          dotProduct (Matrix.neumannLaplacian1D N *ᵥ u) (Matrix.neumannLaplacian1D N *ᵥ u))
      = (1 / h ^ 2) ^ 2 *
          dotProduct (Matrix.neumannLaplacian1D N *ᵥ u) (Matrix.neumannLaplacian1D N *ᵥ u) := by
          ring
    _ ≤ (1 / h ^ 2) ^ 2 * (16 * dotProduct u u) := mul_le_mul_of_nonneg_left hle16 (by positivity)
    _ = (4 / h ^ 2) ^ 2 * dotProduct u u := by ring

/-- Three-dimensional homogeneous Neumann second-order finite-difference Laplacian on
`(Fin N₁ × Fin N₂) × Fin N₃` with spatial mesh spacings `h₁, h₂, h₃`. -/
noncomputable def neumannFDLaplacian3D (N₁ N₂ N₃ : ℕ) (h₁ h₂ h₃ : ℝ) :
    Matrix ((Fin N₁ × Fin N₂) × Fin N₃) ((Fin N₁ × Fin N₂) × Fin N₃) ℝ :=
  Matrix.kroneckerSum
    (Matrix.kroneckerSum (neumannFDLaplacian1D N₁ h₁) (neumannFDLaplacian1D N₂ h₂))
    (neumannFDLaplacian1D N₃ h₃)

/-- Definitional unfolding of `neumannFDLaplacian3D`. -/
theorem neumannFDLaplacian3D_def (N₁ N₂ N₃ : ℕ) (h₁ h₂ h₃ : ℝ) :
    neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ =
      Matrix.kroneckerSum
        (Matrix.kroneckerSum (neumannFDLaplacian1D N₁ h₁) (neumannFDLaplacian1D N₂ h₂))
        (neumannFDLaplacian1D N₃ h₃) := rfl

/-- Entrywise formula for `neumannFDLaplacian3D`. -/
@[simp, grind =]
theorem neumannFDLaplacian3D_apply (N₁ N₂ N₃ : ℕ) (h₁ h₂ h₃ : ℝ)
    (p q : (Fin N₁ × Fin N₂) × Fin N₃) :
    neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ p q =
      (if p.2 = q.2 then
        (if p.1.2 = q.1.2 then neumannFDLaplacian1D N₁ h₁ p.1.1 q.1.1 else 0) +
          (if p.1.1 = q.1.1 then neumannFDLaplacian1D N₂ h₂ p.1.2 q.1.2 else 0)
      else 0) +
      (if p.1 = q.1 then neumannFDLaplacian1D N₃ h₃ p.2 q.2 else 0) := by
  simp [neumannFDLaplacian3D_def, Matrix.kroneckerSum_apply]

/-- `neumannFDLaplacian3D` satisfies `IsNegSemidefLaplacian` for all grid sizes and spacings. -/
theorem isNegSemidefLaplacian_neumannFDLaplacian3D (N₁ N₂ N₃ : ℕ) (h₁ h₂ h₃ : ℝ) :
    IsNegSemidefLaplacian (neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) :=
  isNegSemidefLaplacian_kroneckerSum
    (isNegSemidefLaplacian_kroneckerSum
      (isNegSemidefLaplacian_neumannFDLaplacian1D N₁ h₁)
      (isNegSemidefLaplacian_neumannFDLaplacian1D N₂ h₂))
    (isNegSemidefLaplacian_neumannFDLaplacian1D N₃ h₃)

/-- Directional slice decomposition of `neumannFDLaplacian3D *ᵥ u` at `((i₁, i₂), i₃)`. -/
theorem neumannFDLaplacian3D_mulVec_apply (N₁ N₂ N₃ : ℕ) (h₁ h₂ h₃ : ℝ)
    (u : (Fin N₁ × Fin N₂) × Fin N₃ → ℝ) (i₁ : Fin N₁) (i₂ : Fin N₂) (i₃ : Fin N₃) :
    (neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ *ᵥ u) ((i₁, i₂), i₃) =
      (neumannFDLaplacian1D N₁ h₁ *ᵥ fun j₁ ↦ u ((j₁, i₂), i₃)) i₁ +
        (neumannFDLaplacian1D N₂ h₂ *ᵥ fun j₂ ↦ u ((i₁, j₂), i₃)) i₂ +
        (neumannFDLaplacian1D N₃ h₃ *ᵥ fun j₃ ↦ u ((i₁, i₂), j₃)) i₃ := by
  rw [neumannFDLaplacian3D_def, Matrix.kroneckerSum_mulVec_apply,
    Matrix.kroneckerSum_mulVec_apply]

/-- Every constant vector lies in the kernel of `neumannFDLaplacian3D`. -/
@[simp]
theorem neumannFDLaplacian3D_mulVec_const (N₁ N₂ N₃ : ℕ) (h₁ h₂ h₃ c : ℝ) :
    neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ *ᵥ
      Function.const ((Fin N₁ × Fin N₂) × Fin N₃) c = 0 := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩
  rw [neumannFDLaplacian3D_mulVec_apply]
  change (neumannFDLaplacian1D N₁ h₁ *ᵥ Function.const (Fin N₁) c) i₁ +
      (neumannFDLaplacian1D N₂ h₂ *ᵥ Function.const (Fin N₂) c) i₂ +
      (neumannFDLaplacian1D N₃ h₃ *ᵥ Function.const (Fin N₃) c) i₃ = 0
  simp

/-- Sharp spectral quadratic-form upper bound for `neumannFDLaplacian3D`. -/
theorem dotProduct_neg_neumannFDLaplacian3D_mulVec_le (N₁ N₂ N₃ : ℕ) (h₁ h₂ h₃ : ℝ)
    (u : (Fin N₁ × Fin N₂) × Fin N₃ → ℝ) :
    dotProduct (-neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ *ᵥ u) u ≤
      (4 / h₁ ^ 2 + 4 / h₂ ^ 2 + 4 / h₃ ^ 2) * dotProduct u u :=
  dotProduct_neg_kroneckerSum_mulVec_le _ _
    (dotProduct_neg_kroneckerSum_mulVec_le _ _
      (dotProduct_neg_neumannFDLaplacian1D_mulVec_le N₁ h₁)
      (dotProduct_neg_neumannFDLaplacian1D_mulVec_le N₂ h₂))
    (dotProduct_neg_neumannFDLaplacian1D_mulVec_le N₃ h₃) u

/-- Sharp Euclidean operator-norm bound for `neumannFDLaplacian3D`. -/
theorem dotProduct_neumannFDLaplacian3D_mulVec_self_le (N₁ N₂ N₃ : ℕ) (h₁ h₂ h₃ : ℝ)
    (u : (Fin N₁ × Fin N₂) × Fin N₃ → ℝ) :
    dotProduct (neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ *ᵥ u)
        (neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ *ᵥ u) ≤
      (4 / h₁ ^ 2 + 4 / h₂ ^ 2 + 4 / h₃ ^ 2) ^ 2 * dotProduct u u :=
  dotProduct_kroneckerSum_mulVec_self_le _ _ (by positivity) (by positivity)
    (dotProduct_kroneckerSum_mulVec_self_le _ _ (by positivity) (by positivity)
      (dotProduct_neumannFDLaplacian1D_mulVec_self_le N₁ h₁)
      (dotProduct_neumannFDLaplacian1D_mulVec_self_le N₂ h₂))
    (dotProduct_neumannFDLaplacian1D_mulVec_self_le N₃ h₃) u

/-! #### 1.2 One- and Three-Dimensional Periodic FD Laplacians -/

/-- One-dimensional periodic second-order finite-difference Laplacian
`Δ_h = -(1 / h²) • Matrix.periodicLaplacian N` on `ZMod N` with spatial mesh spacing `h`. -/
noncomputable def periodicFDLaplacian1D (N : ℕ) [NeZero N] (h : ℝ) :
    Matrix (ZMod N) (ZMod N) ℝ :=
  -(1 / h ^ 2) • Matrix.periodicLaplacian N

/-- Definitional unfolding of `periodicFDLaplacian1D`. -/
theorem periodicFDLaplacian1D_def (N : ℕ) [NeZero N] (h : ℝ) :
    periodicFDLaplacian1D N h = -(1 / h ^ 2) • Matrix.periodicLaplacian N := rfl

/-- Entrywise formula for `periodicFDLaplacian1D`. -/
@[simp, grind =]
theorem periodicFDLaplacian1D_apply (N : ℕ) [NeZero N] (h : ℝ) (i j : ZMod N) :
    periodicFDLaplacian1D N h i j = -(1 / h ^ 2) * Matrix.periodicLaplacian N i j := by
  simp [periodicFDLaplacian1D_def]

/-- Negation of `periodicFDLaplacian1D` recovers `(1 / h²) • Matrix.periodicLaplacian N`. -/
theorem neg_periodicFDLaplacian1D (N : ℕ) [NeZero N] (h : ℝ) :
    -periodicFDLaplacian1D N h = (1 / h ^ 2) • Matrix.periodicLaplacian N := by
  rw [periodicFDLaplacian1D_def, neg_smul, neg_neg]

/-- `periodicFDLaplacian1D N h` satisfies `IsNegSemidefLaplacian` for every `N` and `h`. -/
theorem isNegSemidefLaplacian_periodicFDLaplacian1D (N : ℕ) [NeZero N] (h : ℝ) :
    IsNegSemidefLaplacian (periodicFDLaplacian1D N h) := by
  refine ⟨(Matrix.isSymm_periodicLaplacian N).smul _, ?_⟩
  rw [neg_periodicFDLaplacian1D]
  exact (Matrix.posSemidef_periodicLaplacian N).smul (by positivity : (0 : ℝ) ≤ 1 / h ^ 2)

/-- Three-point centered periodic finite-difference stencil of `periodicFDLaplacian1D`:
`(Δ_h *ᵥ u) i = (u(i + 1) - 2 u(i) + u(i - 1)) / h²`. -/
theorem periodicFDLaplacian1D_mulVec (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → ℝ) (i : ZMod N) :
    (periodicFDLaplacian1D N h *ᵥ u) i = (u (i + 1) - 2 * u i + u (i - 1)) / h ^ 2 := by
  rw [periodicFDLaplacian1D_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.periodicLaplacian_mulVec]
  ring

/-- Every constant vector lies in the kernel of `periodicFDLaplacian1D N h`. -/
@[simp]
theorem periodicFDLaplacian1D_mulVec_const (N : ℕ) [NeZero N] (h c : ℝ) :
    periodicFDLaplacian1D N h *ᵥ Function.const (ZMod N) c = 0 := by
  ext i; rw [periodicFDLaplacian1D_mulVec]; simp only [Function.const_apply, Pi.zero_apply]; ring

/-- Discrete Dirichlet-energy quadratic form identity for `periodicFDLaplacian1D`:
`u ⬝ᵥ (Δ_h *ᵥ u) = -(1 / h²) ∑_{i : ZMod N} (u(i + 1) - u(i))²`. -/
theorem dotProduct_periodicFDLaplacian1D_mulVec (N : ℕ) [NeZero N] (h : ℝ) (u : ZMod N → ℝ) :
    dotProduct u (periodicFDLaplacian1D N h *ᵥ u) =
      -(1 / h ^ 2) * ∑ i : ZMod N, (u (i + 1) - u i) ^ 2 := by
  rw [periodicFDLaplacian1D_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_periodicLaplacian_mulVec]

private lemma periodicLaplacian_diff_norm_le (N : ℕ) [NeZero N] (u : ZMod N → ℝ) :
    (∑ i : ZMod N, (u (i + 1) - u i) ^ 2) ≤ 4 * dotProduct u u := by
  let x : ZMod N → ℝ := fun i ↦ u (i + 1)
  let y : ZMod N → ℝ := fun i ↦ -u i
  have hx : dotProduct x x ≤ 1 ^ 2 * dotProduct u u := by
    have hshift : dotProduct x x = dotProduct u u :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun j ↦ u j * u j
    rw [hshift]; linarith
  have hy : dotProduct y y ≤ 1 ^ 2 * dotProduct u u := by
    simp only [dotProduct, y, neg_mul_neg]; linarith
  have hlhs : (∑ i : ZMod N, (u (i + 1) - u i) ^ 2) = dotProduct (x + y) (x + y) :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp [x, y]; ring
  rw [hlhs]; linarith [dotProduct_add_self_le x y zero_le_one zero_le_one hx hy]

/-- Sharp spectral quadratic-form upper bound for `periodicFDLaplacian1D`:
`(-Δ_h *ᵥ u) ⬝ᵥ u ≤ (4 / h²) (u ⬝ᵥ u)`. -/
theorem dotProduct_neg_periodicFDLaplacian1D_mulVec_le (N : ℕ) [NeZero N] (h : ℝ)
    (u : ZMod N → ℝ) :
    dotProduct (-periodicFDLaplacian1D N h *ᵥ u) u ≤ (4 / h ^ 2) * dotProduct u u := by
  rw [dotProduct_comm, neg_periodicFDLaplacian1D, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.dotProduct_periodicLaplacian_mulVec]
  calc (1 / h ^ 2) * ∑ i : ZMod N, (u (i + 1) - u i) ^ 2
      ≤ (1 / h ^ 2) * (4 * dotProduct u u) :=
        mul_le_mul_of_nonneg_left (periodicLaplacian_diff_norm_le N u) (by positivity)
    _ = (4 / h ^ 2) * dotProduct u u := by ring

/-- Sharp Euclidean operator-norm bound for `periodicFDLaplacian1D`:
`(Δ_h *ᵥ u) ⬝ᵥ (Δ_h *ᵥ u) ≤ (4 / h²)² (u ⬝ᵥ u)`. -/
theorem dotProduct_periodicFDLaplacian1D_mulVec_self_le (N : ℕ) [NeZero N] (h : ℝ)
    (u : ZMod N → ℝ) :
    dotProduct (periodicFDLaplacian1D N h *ᵥ u) (periodicFDLaplacian1D N h *ᵥ u) ≤
      (4 / h ^ 2) ^ 2 * dotProduct u u := by
  let v₁ : ZMod N → ℝ := fun i ↦ u i - u (i + 1)
  let v₂ : ZMod N → ℝ := fun i ↦ u i - u (i - 1)
  have hv₁ : dotProduct v₁ v₁ ≤ 2 ^ 2 * dotProduct u u := by
    have heq : dotProduct v₁ v₁ = ∑ i : ZMod N, (u (i + 1) - u i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [v₁]; ring
    rw [heq]; linarith [periodicLaplacian_diff_norm_le N u]
  have hv₂ : dotProduct v₂ v₂ ≤ 2 ^ 2 * dotProduct u u := by
    have hshift : dotProduct v₂ v₂ = ∑ i : ZMod N, (u (i + 1) - u i) ^ 2 := by
      calc dotProduct v₂ v₂
          = ∑ i : ZMod N, (u ((i - 1) + 1) - u (i - 1)) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by dsimp [v₂]; rw [sub_add_cancel]; ring
        _ = ∑ i : ZMod N, (u (i + 1) - u i) ^ 2 :=
            Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) fun j ↦ (u (j + 1) - u j) ^ 2
    rw [hshift]; linarith [periodicLaplacian_diff_norm_le N u]
  have hsum : Matrix.periodicLaplacian N *ᵥ u = v₁ + v₂ :=
    funext fun i ↦ by rw [Matrix.periodicLaplacian_mulVec, Pi.add_apply]; dsimp [v₁, v₂]; ring
  have hle16 :
      dotProduct (Matrix.periodicLaplacian N *ᵥ u) (Matrix.periodicLaplacian N *ᵥ u) ≤
        16 * dotProduct u u := by
    rw [hsum]; linarith [dotProduct_add_self_le v₁ v₂ zero_le_two zero_le_two hv₁ hv₂]
  rw [periodicFDLaplacian1D_def, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul]
  calc -(1 / h ^ 2) * (-(1 / h ^ 2) *
          dotProduct (Matrix.periodicLaplacian N *ᵥ u) (Matrix.periodicLaplacian N *ᵥ u))
      = (1 / h ^ 2) ^ 2 *
          dotProduct (Matrix.periodicLaplacian N *ᵥ u) (Matrix.periodicLaplacian N *ᵥ u) := by
          ring
    _ ≤ (1 / h ^ 2) ^ 2 * (16 * dotProduct u u) := mul_le_mul_of_nonneg_left hle16 (by positivity)
    _ = (4 / h ^ 2) ^ 2 * dotProduct u u := by ring

/-- Three-dimensional periodic second-order finite-difference Laplacian on
`(ZMod N₁ × ZMod N₂) × ZMod N₃` with spatial mesh spacings `h₁, h₂, h₃`. -/
noncomputable def periodicFDLaplacian3D (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (h₁ h₂ h₃ : ℝ) :
    Matrix ((ZMod N₁ × ZMod N₂) × ZMod N₃) ((ZMod N₁ × ZMod N₂) × ZMod N₃) ℝ :=
  Matrix.kroneckerSum
    (Matrix.kroneckerSum (periodicFDLaplacian1D N₁ h₁) (periodicFDLaplacian1D N₂ h₂))
    (periodicFDLaplacian1D N₃ h₃)

/-- Definitional unfolding of `periodicFDLaplacian3D`. -/
theorem periodicFDLaplacian3D_def (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (h₁ h₂ h₃ : ℝ) :
    periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ =
      Matrix.kroneckerSum
        (Matrix.kroneckerSum (periodicFDLaplacian1D N₁ h₁) (periodicFDLaplacian1D N₂ h₂))
        (periodicFDLaplacian1D N₃ h₃) := rfl

/-- Entrywise formula for `periodicFDLaplacian3D`. -/
@[simp, grind =]
theorem periodicFDLaplacian3D_apply (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (h₁ h₂ h₃ : ℝ) (p q : (ZMod N₁ × ZMod N₂) × ZMod N₃) :
    periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ p q =
      (if p.2 = q.2 then
        (if p.1.2 = q.1.2 then periodicFDLaplacian1D N₁ h₁ p.1.1 q.1.1 else 0) +
          (if p.1.1 = q.1.1 then periodicFDLaplacian1D N₂ h₂ p.1.2 q.1.2 else 0)
      else 0) +
      (if p.1 = q.1 then periodicFDLaplacian1D N₃ h₃ p.2 q.2 else 0) := by
  simp [periodicFDLaplacian3D_def, Matrix.kroneckerSum_apply]

/-- `periodicFDLaplacian3D` satisfies `IsNegSemidefLaplacian` for all grid sizes and spacings. -/
theorem isNegSemidefLaplacian_periodicFDLaplacian3D (N₁ N₂ N₃ : ℕ)
    [NeZero N₁] [NeZero N₂] [NeZero N₃] (h₁ h₂ h₃ : ℝ) :
    IsNegSemidefLaplacian (periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) :=
  isNegSemidefLaplacian_kroneckerSum
    (isNegSemidefLaplacian_kroneckerSum
      (isNegSemidefLaplacian_periodicFDLaplacian1D N₁ h₁)
      (isNegSemidefLaplacian_periodicFDLaplacian1D N₂ h₂))
    (isNegSemidefLaplacian_periodicFDLaplacian1D N₃ h₃)

/-- Directional seven-point periodic stencil decomposition of `periodicFDLaplacian3D *ᵥ u`. -/
theorem periodicFDLaplacian3D_mulVec_apply (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (h₁ h₂ h₃ : ℝ) (u : (ZMod N₁ × ZMod N₂) × ZMod N₃ → ℝ)
    (i₁ : ZMod N₁) (i₂ : ZMod N₂) (i₃ : ZMod N₃) :
    (periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ *ᵥ u) ((i₁, i₂), i₃) =
      (periodicFDLaplacian1D N₁ h₁ *ᵥ fun j₁ ↦ u ((j₁, i₂), i₃)) i₁ +
        (periodicFDLaplacian1D N₂ h₂ *ᵥ fun j₂ ↦ u ((i₁, j₂), i₃)) i₂ +
        (periodicFDLaplacian1D N₃ h₃ *ᵥ fun j₃ ↦ u ((i₁, i₂), j₃)) i₃ := by
  rw [periodicFDLaplacian3D_def, Matrix.kroneckerSum_mulVec_apply,
    Matrix.kroneckerSum_mulVec_apply]

/-- Every constant vector lies in the kernel of `periodicFDLaplacian3D`. -/
@[simp]
theorem periodicFDLaplacian3D_mulVec_const (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
    (h₁ h₂ h₃ c : ℝ) :
    periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ *ᵥ
      Function.const ((ZMod N₁ × ZMod N₂) × ZMod N₃) c = 0 := by
  ext ⟨⟨i₁, i₂⟩, i₃⟩
  rw [periodicFDLaplacian3D_mulVec_apply]
  change (periodicFDLaplacian1D N₁ h₁ *ᵥ Function.const (ZMod N₁) c) i₁ +
      (periodicFDLaplacian1D N₂ h₂ *ᵥ Function.const (ZMod N₂) c) i₂ +
      (periodicFDLaplacian1D N₃ h₃ *ᵥ Function.const (ZMod N₃) c) i₃ = 0
  simp

/-- Sharp spectral quadratic-form upper bound for `periodicFDLaplacian3D`. -/
theorem dotProduct_neg_periodicFDLaplacian3D_mulVec_le (N₁ N₂ N₃ : ℕ)
    [NeZero N₁] [NeZero N₂] [NeZero N₃] (h₁ h₂ h₃ : ℝ)
    (u : (ZMod N₁ × ZMod N₂) × ZMod N₃ → ℝ) :
    dotProduct (-periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ *ᵥ u) u ≤
      (4 / h₁ ^ 2 + 4 / h₂ ^ 2 + 4 / h₃ ^ 2) * dotProduct u u :=
  dotProduct_neg_kroneckerSum_mulVec_le _ _
    (dotProduct_neg_kroneckerSum_mulVec_le _ _
      (dotProduct_neg_periodicFDLaplacian1D_mulVec_le N₁ h₁)
      (dotProduct_neg_periodicFDLaplacian1D_mulVec_le N₂ h₂))
    (dotProduct_neg_periodicFDLaplacian1D_mulVec_le N₃ h₃) u

/-- Sharp Euclidean operator-norm bound for `periodicFDLaplacian3D`. -/
theorem dotProduct_periodicFDLaplacian3D_mulVec_self_le (N₁ N₂ N₃ : ℕ)
    [NeZero N₁] [NeZero N₂] [NeZero N₃] (h₁ h₂ h₃ : ℝ)
    (u : (ZMod N₁ × ZMod N₂) × ZMod N₃ → ℝ) :
    dotProduct (periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ *ᵥ u)
        (periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃ *ᵥ u) ≤
      (4 / h₁ ^ 2 + 4 / h₂ ^ 2 + 4 / h₃ ^ 2) ^ 2 * dotProduct u u :=
  dotProduct_kroneckerSum_mulVec_self_le _ _ (by positivity) (by positivity)
    (dotProduct_kroneckerSum_mulVec_self_le _ _ (by positivity) (by positivity)
      (dotProduct_periodicFDLaplacian1D_mulVec_self_le N₁ h₁)
      (dotProduct_periodicFDLaplacian1D_mulVec_self_le N₂ h₂))
    (dotProduct_periodicFDLaplacian1D_mulVec_self_le N₃ h₃) u

end DiscreteLaplacians

/-! ### 2. Elliptic Helmholtz Operator `I - Δt Δ_h` and Resolvent Algebra -/

section HelmholtzResolvent

/-- For any symmetric negative-semidefinite discrete Laplacian `Δh` and `0 ≤ dt`, the implicit
Helmholtz matrix `1 - dt • Δh` is strictly positive definite. -/
theorem posDef_one_sub_smul_laplacian {ι : Type*} [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) :
    (1 - dt • Δh).PosDef := by
  have heq : (1 : Matrix ι ι ℝ) - dt • Δh = 1 + dt • (-Δh) := by rw [smul_neg, sub_eq_add_neg]
  rw [heq]
  exact Matrix.PosDef.one.add_posSemidef (hL.neg_posSemidef.smul hdt)

/-- For any symmetric negative-semidefinite discrete Laplacian `Δh` on a finite grid and `0 ≤ dt`,
`1 - dt • Δh` is invertible (`IsUnit`). -/
theorem isUnit_one_sub_smul_laplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) :
    IsUnit (1 - dt • Δh) :=
  (posDef_one_sub_smul_laplacian hL hdt).isUnit

/-- The discrete Helmholtz resolvent matrix `(1 - dt • Δh)⁻¹` on a finite grid `ι`. -/
noncomputable def helmholtzResolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) : Matrix ι ι ℝ :=
  (1 - dt • Δh)⁻¹

/-- Definitional unfolding of `helmholtzResolvent`. -/
theorem helmholtzResolvent_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) : helmholtzResolvent Δh dt = (1 - dt • Δh)⁻¹ := rfl

/-- Auxiliary Helmholtz grid solver `g = (1 - dt • Δh)⁻¹ *ᵥ u`. -/
noncomputable def helmholtzSolve {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (u : ι → ℝ) : ι → ℝ :=
  helmholtzResolvent Δh dt *ᵥ u

/-- Definitional unfolding of `helmholtzSolve`. -/
theorem helmholtzSolve_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (u : ι → ℝ) :
    helmholtzSolve Δh dt u = helmholtzResolvent Δh dt *ᵥ u := rfl

/-- Weighted discrete-$L^2$ wrapper for `helmholtzSolve` on `NumericalAnalysis.DiscreteL2Space`. -/
noncomputable def helmholtzSolveL2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (u : NumericalAnalysis.DiscreteL2Space ι w) : NumericalAnalysis.DiscreteL2Space ι w :=
  ⟨helmholtzSolve Δh dt u⟩

/-- Definitional unfolding of `helmholtzSolveL2`. -/
theorem helmholtzSolveL2_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (Δh : Matrix ι ι ℝ) (dt : ℝ) (u : NumericalAnalysis.DiscreteL2Space ι w) :
    helmholtzSolveL2 w Δh dt u = ⟨helmholtzSolve Δh dt u⟩ := rfl

/-- Pointwise evaluation of `helmholtzSolveL2`. -/
@[simp, grind =]
theorem helmholtzSolveL2_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) (Δh : Matrix ι ι ℝ) (dt : ℝ)
    (u : NumericalAnalysis.DiscreteL2Space ι w) (p : ι) :
    helmholtzSolveL2 w Δh dt u p = helmholtzSolve Δh dt u p := rfl

/-- Weighted discrete-$L^2$ wrapper for `u ↦ Δh *ᵥ u` on `NumericalAnalysis.DiscreteL2Space`. -/
noncomputable def laplacianApplyL2 {ι : Type*} [Fintype ι]
    (w : ℝ) (Δh : Matrix ι ι ℝ)
    (u : NumericalAnalysis.DiscreteL2Space ι w) : NumericalAnalysis.DiscreteL2Space ι w :=
  ⟨Δh *ᵥ u⟩

/-- Definitional unfolding of `laplacianApplyL2`. -/
theorem laplacianApplyL2_def {ι : Type*} [Fintype ι]
    (w : ℝ) (Δh : Matrix ι ι ℝ) (u : NumericalAnalysis.DiscreteL2Space ι w) :
    laplacianApplyL2 w Δh u = ⟨Δh *ᵥ u⟩ := rfl

/-- Pointwise evaluation of `laplacianApplyL2`. -/
@[simp, grind =]
theorem laplacianApplyL2_apply {ι : Type*} [Fintype ι]
    (w : ℝ) (Δh : Matrix ι ι ℝ) (u : NumericalAnalysis.DiscreteL2Space ι w) (p : ι) :
    laplacianApplyL2 w Δh u p = (Δh *ᵥ u) p := rfl

/-- `helmholtzSolve` maps zero to zero. -/
@[simp]
theorem helmholtzSolve_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) : helmholtzSolve Δh dt 0 = 0 :=
  Matrix.mulVec_zero _

/-- Additivity of `helmholtzSolve`. -/
theorem helmholtzSolve_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (u v : ι → ℝ) :
    helmholtzSolve Δh dt (u + v) = helmholtzSolve Δh dt u + helmholtzSolve Δh dt v :=
  Matrix.mulVec_add _ u v

/-- Subtraction preservation of `helmholtzSolve`. -/
theorem helmholtzSolve_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt : ℝ) (u v : ι → ℝ) :
    helmholtzSolve Δh dt (u - v) = helmholtzSolve Δh dt u - helmholtzSolve Δh dt v :=
  Matrix.mulVec_sub _ u v

/-- Scalar homogeneity of `helmholtzSolve`. -/
theorem helmholtzSolve_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δh : Matrix ι ι ℝ) (dt c : ℝ) (u : ι → ℝ) :
    helmholtzSolve Δh dt (c • u) = c • helmholtzSolve Δh dt u :=
  Matrix.mulVec_smul _ c u

/-- Right inverse identity `(1 - dt • Δh) * helmholtzResolvent Δh dt = 1`. -/
theorem one_sub_smul_mul_helmholtzResolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) :
    (1 - dt • Δh) * helmholtzResolvent Δh dt = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_laplacian hL hdt))

/-- Left inverse identity `helmholtzResolvent Δh dt * (1 - dt • Δh) = 1`. -/
theorem helmholtzResolvent_mul_one_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) :
    helmholtzResolvent Δh dt * (1 - dt • Δh) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_one_sub_smul_laplacian hL hdt))

/-- `helmholtzSolve Δh dt u` satisfies `(1 - dt • Δh) *ᵥ g = u`. -/
theorem one_sub_smul_mulVec_helmholtzSolve {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) (u : ι → ℝ) :
    (1 - dt • Δh) *ᵥ helmholtzSolve Δh dt u = u := by
  rw [helmholtzSolve_def, Matrix.mulVec_mulVec, one_sub_smul_mul_helmholtzResolvent hL hdt,
    Matrix.one_mulVec]

/-- Left-inverse action of `helmholtzSolve` on `(1 - dt • Δh) *ᵥ g`. -/
theorem helmholtzSolve_one_sub_smul_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) (g : ι → ℝ) :
    helmholtzSolve Δh dt ((1 - dt • Δh) *ᵥ g) = g := by
  rw [helmholtzSolve_def, Matrix.mulVec_mulVec, helmholtzResolvent_mul_one_sub_smul hL hdt,
    Matrix.one_mulVec]

/-- Unique solvability characterization for the discrete Helmholtz equation:
`(1 - dt • Δh) *ᵥ g = u ↔ g = helmholtzSolve Δh dt u`. -/
theorem one_sub_smul_mulVec_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt)
    (g u : ι → ℝ) :
    (1 - dt • Δh) *ᵥ g = u ↔ g = helmholtzSolve Δh dt u :=
  ⟨fun hgu ↦ by rw [← hgu, helmholtzSolve_one_sub_smul_mulVec hL hdt],
    fun h ↦ h ▸ one_sub_smul_mulVec_helmholtzSolve hL hdt u⟩

/-- Positive definiteness of `helmholtzResolvent Δh dt` for `0 ≤ dt`. -/
theorem posDef_helmholtzResolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) :
    (helmholtzResolvent Δh dt).PosDef :=
  (posDef_one_sub_smul_laplacian hL hdt).inv

/-- Symmetry of the Helmholtz resolvent matrix `helmholtzResolvent Δh dt`. -/
theorem isSymm_helmholtzResolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) :
    (helmholtzResolvent Δh dt).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDef_helmholtzResolvent hL hdt).isHermitian

/-- Matrix commutation `Δh * helmholtzResolvent Δh dt = helmholtzResolvent Δh dt * Δh`. -/
theorem laplacian_mul_helmholtzResolvent_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) :
    Δh * helmholtzResolvent Δh dt = helmholtzResolvent Δh dt * Δh := by
  have hcomm : (1 - dt • Δh) * Δh = Δh * (1 - dt • Δh) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
  calc Δh * helmholtzResolvent Δh dt
      = (helmholtzResolvent Δh dt * (1 - dt • Δh)) * (Δh * helmholtzResolvent Δh dt) := by
          rw [helmholtzResolvent_mul_one_sub_smul hL hdt, Matrix.one_mul]
    _ = helmholtzResolvent Δh dt * ((1 - dt • Δh) * Δh) * helmholtzResolvent Δh dt := by
          simp only [Matrix.mul_assoc]
    _ = helmholtzResolvent Δh dt * (Δh * (1 - dt • Δh)) * helmholtzResolvent Δh dt := by
          rw [hcomm]
    _ = helmholtzResolvent Δh dt * Δh * ((1 - dt • Δh) * helmholtzResolvent Δh dt) := by
          simp only [Matrix.mul_assoc]
    _ = helmholtzResolvent Δh dt * Δh := by
          rw [one_sub_smul_mul_helmholtzResolvent hL hdt, Matrix.mul_one]

/-- Operator commutation `Δh *ᵥ helmholtzSolve Δh dt u = helmholtzSolve Δh dt (Δh *ᵥ u)`. -/
theorem laplacian_mulVec_helmholtzSolve {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) (u : ι → ℝ) :
    Δh *ᵥ helmholtzSolve Δh dt u = helmholtzSolve Δh dt (Δh *ᵥ u) := by
  rw [helmholtzSolve_def, helmholtzSolve_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    laplacian_mul_helmholtzResolvent_comm hL hdt]

/-- Discrete-$L^2$ commutation of `laplacianApplyL2` and `helmholtzSolveL2`. -/
theorem laplacianApplyL2_helmholtzSolveL2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℝ) {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt)
    (u : NumericalAnalysis.DiscreteL2Space ι w) :
    laplacianApplyL2 w Δh (helmholtzSolveL2 w Δh dt u) =
      helmholtzSolveL2 w Δh dt (laplacianApplyL2 w Δh u) :=
  NumericalAnalysis.DiscreteL2Space.ext fun p ↦
    congrFun (laplacian_mulVec_helmholtzSolve hL hdt u) p

/-- Every kernel vector of `Δh` is an exact fixed point of `helmholtzSolve Δh dt`. -/
theorem helmholtzSolve_eq_self_of_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt)
    {u : ι → ℝ} (hu : Δh *ᵥ u = 0) :
    helmholtzSolve Δh dt u = u := by
  symm
  rw [← one_sub_smul_mulVec_eq_iff hL hdt, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, hu, smul_zero, sub_zero]

/-- Action of `helmholtzSolve` and `Δh *ᵥ helmholtzSolve` on an eigenvector `Δh *ᵥ v = (-μ) • v`. -/
theorem helmholtzSolve_of_mulVec_eq_neg_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt μ : ℝ} (hdt : 0 ≤ dt) (hμ : 0 ≤ μ)
    {v : ι → ℝ} (hv : Δh *ᵥ v = (-μ) • v) :
    helmholtzSolve Δh dt v = (1 + dt * μ)⁻¹ • v ∧
      Δh *ᵥ helmholtzSolve Δh dt v = (-(μ / (1 + dt * μ))) • v := by
  have hden : 1 + dt * μ ≠ 0 := by positivity
  have hsolve : helmholtzSolve Δh dt v = (1 + dt * μ)⁻¹ • v := by
    symm
    rw [← one_sub_smul_mulVec_eq_iff hL hdt, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_smul, hv, smul_smul, smul_smul]
    have hsc : (1 + dt * μ)⁻¹ - dt * (1 + dt * μ)⁻¹ * -μ = 1 := by field_simp; ring
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    calc (1 + dt * μ)⁻¹ * v i - dt * (1 + dt * μ)⁻¹ * -μ * v i
        = ((1 + dt * μ)⁻¹ - dt * (1 + dt * μ)⁻¹ * -μ) * v i := by ring
      _ = v i := by rw [hsc, one_mul]
  refine ⟨hsolve, ?_⟩
  rw [hsolve, Matrix.mulVec_smul, hv, smul_smul]
  congr 1; field_simp

/-- Exact first-order matrix resolvent-defect identity:
`(1 - dt • Δh)⁻¹ - 1 = dt • ((1 - dt • Δh)⁻¹ * Δh)`. -/
theorem helmholtzResolvent_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) :
    helmholtzResolvent Δh dt - 1 = dt • (helmholtzResolvent Δh dt * Δh) := by
  have hid := helmholtzResolvent_mul_one_sub_smul hL hdt
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at hid
  calc helmholtzResolvent Δh dt - 1
      = helmholtzResolvent Δh dt -
          (helmholtzResolvent Δh dt - dt • (helmholtzResolvent Δh dt * Δh)) := by rw [hid]
    _ = dt • (helmholtzResolvent Δh dt * Δh) := by abel

/-- Exact first-order vector resolvent-defect identity:
`helmholtzSolve Δh dt u - u = dt • helmholtzSolve Δh dt (Δh *ᵥ u)`. -/
theorem helmholtzSolve_sub_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) (u : ι → ℝ) :
    helmholtzSolve Δh dt u - u = dt • helmholtzSolve Δh dt (Δh *ᵥ u) := by
  calc helmholtzSolve Δh dt u - u
      = (helmholtzResolvent Δh dt - 1) *ᵥ u := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, helmholtzSolve_def]
    _ = dt • helmholtzSolve Δh dt (Δh *ᵥ u) := by
          rw [helmholtzResolvent_sub_one hL hdt, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
            helmholtzSolve_def]

/-- Exact exchange-field resolvent-defect identity:
`Δh *ᵥ helmholtzSolve Δh dt u - Δh *ᵥ u = dt • helmholtzSolve Δh dt (Δh *ᵥ (Δh *ᵥ u))`. -/
theorem laplacian_helmholtzSolve_sub_laplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) (u : ι → ℝ) :
    Δh *ᵥ helmholtzSolve Δh dt u - Δh *ᵥ u =
      dt • helmholtzSolve Δh dt (Δh *ᵥ (Δh *ᵥ u)) := by
  rw [laplacian_mulVec_helmholtzSolve hL hdt, helmholtzSolve_sub_self hL hdt (Δh *ᵥ u)]

/-- Exact second-order matrix Neumann-series remainder identity:
`(1 - dt • Δh)⁻¹ - 1 - dt • Δh = dt² • ((1 - dt • Δh)⁻¹ * (Δh * Δh))`. -/
theorem helmholtzResolvent_sub_one_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) :
    helmholtzResolvent Δh dt - 1 - dt • Δh =
      dt ^ 2 • (helmholtzResolvent Δh dt * (Δh * Δh)) := by
  have h1 := helmholtzResolvent_sub_one hL hdt
  calc helmholtzResolvent Δh dt - 1 - dt • Δh
      = dt • (helmholtzResolvent Δh dt * Δh - Δh) := by rw [h1, smul_sub]
    _ = dt • ((helmholtzResolvent Δh dt - 1) * Δh) := by rw [Matrix.sub_mul, Matrix.one_mul]
    _ = dt ^ 2 • (helmholtzResolvent Δh dt * (Δh * Δh)) := by
          rw [h1, Matrix.smul_mul, Matrix.mul_assoc, smul_smul, sq]

/-- Exact second-order vector Neumann-series remainder identity:
`helmholtzSolve Δh dt u - u - dt • (Δh *ᵥ u) = dt² • helmholtzSolve Δh dt (Δh *ᵥ (Δh *ᵥ u))`. -/
theorem helmholtzSolve_sub_self_sub_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) (u : ι → ℝ) :
    helmholtzSolve Δh dt u - u - dt • (Δh *ᵥ u) =
      dt ^ 2 • helmholtzSolve Δh dt (Δh *ᵥ (Δh *ᵥ u)) := by
  rw [helmholtzSolve_sub_self hL hdt, ← smul_sub, helmholtzSolve_sub_self hL hdt (Δh *ᵥ u),
    smul_smul, sq]

end HelmholtzResolvent

/-! ### 3. Resolvent Contractivity, High-Frequency Counterexamples, and Repaired Bounds -/

section EllipticBounds

/-- Exact Euclidean quadratic identity for `g = helmholtzSolve Δh dt u`:
`u ⬝ᵥ u = g ⬝ᵥ g + 2 dt (g ⬝ᵥ (-Δh *ᵥ g)) + dt² ((Δh *ᵥ g) ⬝ᵥ (Δh *ᵥ g))`. -/
theorem dotProduct_eq_helmholtzSolve_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) (u : ι → ℝ) :
    dotProduct u u =
      dotProduct (helmholtzSolve Δh dt u) (helmholtzSolve Δh dt u) +
        2 * dt * dotProduct (helmholtzSolve Δh dt u) (-Δh *ᵥ helmholtzSolve Δh dt u) +
        dt ^ 2 * dotProduct (Δh *ᵥ helmholtzSolve Δh dt u) (Δh *ᵥ helmholtzSolve Δh dt u) := by
  let g := helmholtzSolve Δh dt u
  have hgu : u = g - dt • (Δh *ᵥ g) := by
    have h := (one_sub_smul_mulVec_helmholtzSolve hL hdt u).symm
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h
  change dotProduct u u =
    dotProduct g g + 2 * dt * dotProduct g (-Δh *ᵥ g) + dt ^ 2 * dotProduct (Δh *ᵥ g) (Δh *ᵥ g)
  conv_lhs => rw [hgu]
  simp only [dotProduct, Matrix.neg_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Euclidean contractivity of `helmholtzSolve`: `(g ⬝ᵥ g) ≤ (u ⬝ᵥ u)` for all `0 ≤ dt`. -/
theorem dotProduct_helmholtzSolve_self_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) (u : ι → ℝ) :
    dotProduct (helmholtzSolve Δh dt u) (helmholtzSolve Δh dt u) ≤ dotProduct u u := by
  have hquad := dotProduct_eq_helmholtzSolve_quad hL hdt u
  have hmid : 0 ≤ 2 * dt *
      dotProduct (helmholtzSolve Δh dt u) (-Δh *ᵥ helmholtzSolve Δh dt u) :=
    mul_nonneg (by positivity) (IsNegSemidefLaplacian.dotProduct_neg_mulVec_nonneg hL _)
  have hlast : 0 ≤ dt ^ 2 *
      dotProduct (Δh *ᵥ helmholtzSolve Δh dt u) (Δh *ᵥ helmholtzSolve Δh dt u) :=
    mul_nonneg (sq_nonneg dt) (dotProduct_self_nonneg _)
  linarith

/-- Time-step scaled Euclidean bound for `Δh *ᵥ helmholtzSolve Δh dt u`:
`(dt * dt) * ((Δh *ᵥ g) ⬝ᵥ (Δh *ᵥ g)) ≤ (u ⬝ᵥ u)` for all `0 ≤ dt`. -/
theorem dt_sq_mul_dotProduct_laplacian_helmholtzSolve_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh) {dt : ℝ} (hdt : 0 ≤ dt) (u : ι → ℝ) :
    (dt * dt) *
        dotProduct (Δh *ᵥ helmholtzSolve Δh dt u) (Δh *ᵥ helmholtzSolve Δh dt u) ≤
      dotProduct u u := by
  have hquad := dotProduct_eq_helmholtzSolve_quad hL hdt u
  have hfirst : 0 ≤ dotProduct (helmholtzSolve Δh dt u) (helmholtzSolve Δh dt u) :=
    dotProduct_self_nonneg _
  have hmid : 0 ≤ 2 * dt *
      dotProduct (helmholtzSolve Δh dt u) (-Δh *ᵥ helmholtzSolve Δh dt u) :=
    mul_nonneg (by positivity) (IsNegSemidefLaplacian.dotProduct_neg_mulVec_nonneg hL _)
  nlinarith

private lemma norm_discreteL2_le_of_dotProduct_le {ι : Type*} [Fintype ι] {w : ℝ} [Fact (0 < w)]
    (v u : NumericalAnalysis.DiscreteL2Space ι w) {C : ℝ} (hC : 0 ≤ C)
    (hdot : dotProduct v v ≤ C ^ 2 * dotProduct u u) :
    ‖v‖ ≤ C * ‖u‖ := by
  have hw : 0 ≤ w := (Fact.out : 0 < w).le
  have hv_sq : ‖v‖ ^ 2 = w * dotProduct v v := by
    rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum]; simp only [dotProduct, sq]
  have hu_sq : ‖u‖ ^ 2 = w * dotProduct u u := by
    rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum]; simp only [dotProduct, sq]
  have hsq : ‖v‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    calc ‖v‖ ^ 2 = w * dotProduct v v := hv_sq
      _ ≤ w * (C ^ 2 * dotProduct u u) := mul_le_mul_of_nonneg_left hdot hw
      _ = (C * ‖u‖) ^ 2 := by rw [← mul_assoc, mul_comm w, mul_assoc, ← hu_sq]; ring
  nlinarith [norm_nonneg v, mul_nonneg hC (norm_nonneg u)]

/-! #### 3.1 Uniform Discrete-$L^2$ Contractivity of `(I - Δt Δ_h)⁻¹` (`C = 1`) -/

/-- Sharp uniform discrete-$L^2$ contractivity of the Helmholtz resolvent:
`‖(1 - dt • Δh)⁻¹ u‖_{L^2_h} ≤ ‖u‖_{L^2_h}` for every `0 ≤ dt` and positive weight `w > 0`. -/
theorem norm_helmholtzSolveL2_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℝ} [Fact (0 < w)] {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh)
    {dt : ℝ} (hdt : 0 ≤ dt) (u : NumericalAnalysis.DiscreteL2Space ι w) :
    ‖helmholtzSolveL2 w Δh dt u‖ ≤ ‖u‖ := by
  have hdot : dotProduct ⇑(helmholtzSolveL2 w Δh dt u) ⇑(helmholtzSolveL2 w Δh dt u) ≤
      1 ^ 2 * dotProduct ⇑u ⇑u := by
    rw [one_pow, one_mul, helmholtzSolveL2_def, NumericalAnalysis.DiscreteL2Space.coe_mk]
    exact dotProduct_helmholtzSolve_self_le hL hdt u
  simpa only [one_mul] using
    norm_discreteL2_le_of_dotProduct_le (helmholtzSolveL2 w Δh dt u) u zero_le_one hdot

/-- Non-asymptotic discrete-$L^2$ first-order resolvent-defect bound:
`‖(1 - dt • Δh)⁻¹ u - u‖_{L^2_h} ≤ dt * ‖Δh u‖_{L^2_h}` for `0 ≤ dt`. -/
theorem norm_helmholtzSolveL2_sub_self_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℝ} [Fact (0 < w)] {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh)
    {dt : ℝ} (hdt : 0 ≤ dt) (u : NumericalAnalysis.DiscreteL2Space ι w) :
    ‖helmholtzSolveL2 w Δh dt u - u‖ ≤ dt * ‖laplacianApplyL2 w Δh u‖ := by
  have hsub : helmholtzSolveL2 w Δh dt u - u =
      dt • helmholtzSolveL2 w Δh dt (laplacianApplyL2 w Δh u) :=
    NumericalAnalysis.DiscreteL2Space.ext fun p ↦ congrFun (helmholtzSolve_sub_self hL hdt u) p
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt]
  exact mul_le_mul_of_nonneg_left (norm_helmholtzSolveL2_le hL hdt _) hdt

/-- Non-asymptotic discrete-$L^2$ exchange-field defect bound:
`‖Δh (1 - dt • Δh)⁻¹ u - Δh u‖_{L^2_h} ≤ dt * ‖Δh² u‖_{L^2_h}` for `0 ≤ dt`. -/
theorem norm_laplacian_helmholtzSolveL2_sub_laplacian_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℝ} [Fact (0 < w)] {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh)
    {dt : ℝ} (hdt : 0 ≤ dt) (u : NumericalAnalysis.DiscreteL2Space ι w) :
    ‖laplacianApplyL2 w Δh (helmholtzSolveL2 w Δh dt u) - laplacianApplyL2 w Δh u‖ ≤
      dt * ‖laplacianApplyL2 w Δh (laplacianApplyL2 w Δh u)‖ := by
  rw [laplacianApplyL2_helmholtzSolveL2 w hL hdt u]
  exact norm_helmholtzSolveL2_sub_self_le hL hdt (laplacianApplyL2 w Δh u)

/-- Uniform discrete-$L^2$ boundedness (`C = 1`, independent of `N`, `h > 0`, and `dt ≥ 0`) of the
1D homogeneous Neumann Helmholtz resolvent. -/
theorem exists_uniform_helmholtzSolveL2_bound_neumann1D :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (h dt : ℝ) [Fact (0 < h)], 0 ≤ dt →
      ∀ (u : NumericalAnalysis.DiscreteL2Space (Fin N) h),
        ‖helmholtzSolveL2 h (neumannFDLaplacian1D N h) dt u‖ ≤ C * ‖u‖ :=
  ⟨1, one_pos, fun N h _dt _ hdt u ↦ by
    simpa only [one_mul] using
      norm_helmholtzSolveL2_le (isNegSemidefLaplacian_neumannFDLaplacian1D N h) hdt u⟩

/-- Uniform discrete-$L^2$ boundedness (`C = 1`, independent of `N₁, N₂, N₃`, `h₁, h₂, h₃`,
and `dt ≥ 0`) of the 3D homogeneous Neumann Helmholtz resolvent. -/
theorem exists_uniform_helmholtzSolveL2_bound_neumann3D :
    ∃ C : ℝ, 0 < C ∧ ∀ (N₁ N₂ N₃ : ℕ) (h₁ h₂ h₃ dt : ℝ) [Fact (0 < h₁ * h₂ * h₃)], 0 ≤ dt →
      ∀ (u : NumericalAnalysis.DiscreteL2Space ((Fin N₁ × Fin N₂) × Fin N₃) (h₁ * h₂ * h₃)),
        ‖helmholtzSolveL2 (h₁ * h₂ * h₃)
          (neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) dt u‖ ≤ C * ‖u‖ :=
  ⟨1, one_pos, fun N₁ N₂ N₃ h₁ h₂ h₃ _dt _ hdt u ↦ by
    simpa only [one_mul] using
      norm_helmholtzSolveL2_le
        (isNegSemidefLaplacian_neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) hdt u⟩

/-- Uniform discrete-$L^2$ boundedness (`C = 1`, independent of `N`, `h > 0`, and `dt ≥ 0`) of the
1D periodic Helmholtz resolvent. -/
theorem exists_uniform_helmholtzSolveL2_bound_periodic1D :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (h dt : ℝ) [Fact (0 < h)], 0 ≤ dt →
      ∀ (u : NumericalAnalysis.DiscreteL2Space (ZMod N) h),
        ‖helmholtzSolveL2 h (periodicFDLaplacian1D N h) dt u‖ ≤ C * ‖u‖ :=
  ⟨1, one_pos, fun N _ h _dt _ hdt u ↦ by
    simpa only [one_mul] using
      norm_helmholtzSolveL2_le (isNegSemidefLaplacian_periodicFDLaplacian1D N h) hdt u⟩

/-- Uniform discrete-$L^2$ boundedness (`C = 1`, independent of `N₁, N₂, N₃`, `h₁, h₂, h₃`,
and `dt ≥ 0`) of the 3D periodic Helmholtz resolvent. -/
theorem exists_uniform_helmholtzSolveL2_bound_periodic3D :
    ∃ C : ℝ, 0 < C ∧ ∀ (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]
      (h₁ h₂ h₃ dt : ℝ) [Fact (0 < h₁ * h₂ * h₃)], 0 ≤ dt →
      ∀ (u : NumericalAnalysis.DiscreteL2Space ((ZMod N₁ × ZMod N₂) × ZMod N₃) (h₁ * h₂ * h₃)),
        ‖helmholtzSolveL2 (h₁ * h₂ * h₃)
          (periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) dt u‖ ≤ C * ‖u‖ :=
  ⟨1, one_pos, fun N₁ N₂ N₃ _ _ _ h₁ h₂ h₃ _dt _ hdt u ↦ by
    simpa only [one_mul] using
      norm_helmholtzSolveL2_le
        (isNegSemidefLaplacian_periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) hdt u⟩

/-! #### 3.2 High-Frequency Counterexamples Refuting Uniform Boundedness of `Δ_h (I - Δt Δ_h)⁻¹` -/

private lemma two_le_neumannLaplacian1DEig_last {N : ℕ} (hN : 2 ≤ N) :
    2 ≤ Matrix.neumannLaplacian1DEig N ⟨N - 1, by omega⟩ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hN_two : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [Matrix.neumannLaplacian1DEig_eq_two_sub_two_cos]
  have hcast : (((⟨N - 1, by omega⟩ : Fin N).1 : ℝ) * Real.pi) / (N : ℝ) =
      Real.pi - Real.pi / (N : ℝ) := by
    change ((N - 1 : ℕ) : ℝ) * Real.pi / (N : ℝ) = Real.pi - Real.pi / (N : ℝ)
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp
  rw [hcast, Real.cos_pi_sub]
  have hle_pi2 : Real.pi / (N : ℝ) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos hN_two
  have hcos_nn : 0 ≤ Real.cos (Real.pi / (N : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hN_pos], hle_pi2⟩
  linarith

/-- **1D homogeneous Neumann counterexample**: for every candidate constant `C : ℝ`, there exist
grid size `N ≥ 2`, mesh spacing `h = 1 / N > 0`, parabolic time step `dt = h² > 0`, and a nonzero
discrete cosine mode `u` on `Fin N` such that
`C * ‖u‖_{L^2_h} < ‖Δ_h (I - dt • Δ_h)⁻¹ u‖_{L^2_h}`. -/
theorem not_uniform_laplacian_helmholtzSolve_bound_neumann1D :
    ∀ C : ℝ, ∃ (N : ℕ) (h dt : ℝ),
      2 ≤ N ∧ h = 1 / (N : ℝ) ∧ 0 < h ∧ dt = h ^ 2 ∧ 0 < dt ∧
      ∃ (_ : Fact (0 < h)) (u : NumericalAnalysis.DiscreteL2Space (Fin N) h),
        u ≠ 0 ∧
        C * ‖u‖ <
          ‖laplacianApplyL2 h (neumannFDLaplacian1D N h)
            (helmholtzSolveL2 h (neumannFDLaplacian1D N h) dt u)‖ := by
  intro C
  obtain ⟨M, hM⟩ := exists_nat_gt (max C 0 * 3)
  let N : ℕ := M + 2
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := div_pos one_pos hN_pos
  let dt : ℝ := h ^ 2
  have hdt_pos : 0 < dt := pow_pos hh_pos 2
  refine ⟨N, h, dt, hN2, rfl, hh_pos, rfl, hdt_pos, ⟨hh_pos⟩, ?_⟩
  let _ : Fact (0 < h) := ⟨hh_pos⟩
  let k : Fin N := ⟨N - 1, by omega⟩
  let v : Fin N → ℝ := Matrix.discreteCosineMode N k
  let u : NumericalAnalysis.DiscreteL2Space (Fin N) h := ⟨v⟩
  have hdot_v : dotProduct v v = (N : ℝ) / 2 := by
    have hd := Matrix.dotProduct_discreteCosineMode_self N k
    have hk_ne : k.1 ≠ 0 := by dsimp [k]; omega
    simpa only [v, hk_ne, ite_false] using hd
  have hu_pos : 0 < ‖u‖ := by
    have hsq : 0 < ‖u‖ ^ 2 := by
      rw [NumericalAnalysis.DiscreteL2Space.norm_sq_eq_sum]
      have hsum : (∑ p : Fin N, u p ^ 2) = dotProduct v v := by
        simp only [u, NumericalAnalysis.DiscreteL2Space.mk_apply, dotProduct, sq]
      rw [hsum, hdot_v]; positivity
    nlinarith [norm_nonneg u]
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_pos
  let lam : ℝ := Matrix.neumannLaplacian1DEig N k
  have hlam_ge : 2 ≤ lam := two_le_neumannLaplacian1DEig_last hN2
  have hlam_lt : lam < 4 := Matrix.neumannLaplacian1DEig_lt_four N k
  have heig : neumannFDLaplacian1D N h *ᵥ v = (-(lam / h ^ 2)) • v := by
    rw [neumannFDLaplacian1D_def, Matrix.smul_mulVec,
      Matrix.mulVec_neumannLaplacian1D_discreteCosineMode, smul_smul]
    ext i; simp only [v, lam, Pi.smul_apply, smul_eq_mul]; ring
  have hres := (helmholtzSolve_of_mulVec_eq_neg_smul
    (isNegSemidefLaplacian_neumannFDLaplacian1D N h) hdt_pos.le (by positivity) heig).2
  have hl2 : laplacianApplyL2 h (neumannFDLaplacian1D N h)
      (helmholtzSolveL2 h (neumannFDLaplacian1D N h) dt u) =
      (-((lam / h ^ 2) / (1 + dt * (lam / h ^ 2)))) • u :=
    NumericalAnalysis.DiscreteL2Space.ext fun i ↦ congrFun hres i
  refine ⟨u, hu_ne, ?_⟩
  rw [hl2, norm_smul, Real.norm_eq_abs]
  have hmult_eq : |(-((lam / h ^ 2) / (1 + dt * (lam / h ^ 2))))| =
      (lam / (1 + lam)) * (N : ℝ) ^ 2 := by
    have hh_ne : h ≠ 0 := hh_pos.ne'
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hdt_mul : dt * (lam / h ^ 2) = lam := by dsimp [dt]; field_simp
    have hdiv : (lam / h ^ 2) / (1 + dt * (lam / h ^ 2)) = (lam / (1 + lam)) * (N : ℝ) ^ 2 := by
      rw [hdt_mul]; dsimp [h]; field_simp
    rw [abs_neg, hdiv, abs_of_nonneg (by positivity)]
  rw [hmult_eq]
  have hC_lt : C < (lam / (1 + lam)) * (N : ℝ) ^ 2 := by
    have h25 : (2 / 5 : ℝ) ≤ lam / (1 + lam) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hN_cast : (N : ℝ) = (M : ℝ) + 2 := by dsimp [N]; push_cast; ring
    have hgt : C < (2 / 5 : ℝ) * (N : ℝ) ^ 2 := by
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      nlinarith [le_max_left C 0, le_max_right C 0]
    exact lt_of_lt_of_le hgt (mul_le_mul_of_nonneg_right h25 (sq_nonneg _))
  exact mul_lt_mul_of_pos_right hC_lt hu_pos

private lemma checkerboard_periodicLaplacian_mulVec {M : ℕ} (hM : 1 ≤ M) [NeZero (2 * M)] :
    Matrix.periodicLaplacian (2 * M) *ᵥ (fun i : ZMod (2 * M) ↦ if i.val % 2 = 0 then 1 else -1) =
      (4 : ℝ) • (fun i : ZMod (2 * M) ↦ if i.val % 2 = 0 then 1 else -1) := by
  let _ : Fact (1 < 2 * M) := ⟨by omega⟩
  let v : ZMod (2 * M) → ℝ := fun i ↦ if i.val % 2 = 0 then 1 else -1
  have hone_val : (1 : ZMod (2 * M)).val = 1 := ZMod.val_one (2 * M)
  have hsucc : ∀ j : ZMod (2 * M), v (j + 1) = -v j := fun j ↦ by
    have hj_lt : j.val < 2 * M := ZMod.val_lt j
    have hval : (j + 1).val = (j.val + 1) % (2 * M) := by rw [ZMod.val_add, hone_val]
    have hpar : (j + 1).val % 2 = (j.val + 1) % 2 := by
      rw [hval]
      by_cases hlt : j.val + 1 < 2 * M
      · rw [Nat.mod_eq_of_lt hlt]
      · rw [show j.val + 1 = 2 * M by omega, Nat.mod_self]; omega
    dsimp [v]
    by_cases hp : j.val % 2 = 0
    · have hp1 : (j + 1).val % 2 ≠ 0 := by omega
      simp [hp, hp1]
    · have hp1 : (j + 1).val % 2 = 0 := by omega
      simp [hp, hp1]
  have hpred : ∀ j : ZMod (2 * M), v (j - 1) = -v j := fun j ↦ by
    have h := hsucc (j - 1); rw [sub_add_cancel] at h; linarith
  ext i
  change (Matrix.periodicLaplacian (2 * M) *ᵥ v) i = ((4 : ℝ) • v) i
  rw [Matrix.periodicLaplacian_mulVec, hsucc i, hpred i, Pi.smul_apply, smul_eq_mul]
  ring

/-- **1D periodic counterexample**: for every candidate constant `C : ℝ`, there exist an even
periodic grid size `N ≥ 2` (`[NeZero N]`), mesh spacing `h = 1 / N > 0`, parabolic time step
`dt = h² > 0`, and a nonzero checkerboard mode `u` on `ZMod N` such that
`C * ‖u‖_{L^2_h} < ‖Δ_h (I - dt • Δ_h)⁻¹ u‖_{L^2_h}`. -/
theorem not_uniform_laplacian_helmholtzSolve_bound_periodic1D :
    ∀ C : ℝ, ∃ (N : ℕ) (_ : NeZero N) (h dt : ℝ),
      2 ≤ N ∧ h = 1 / (N : ℝ) ∧ 0 < h ∧ dt = h ^ 2 ∧ 0 < dt ∧
      ∃ (_ : Fact (0 < h)) (u : NumericalAnalysis.DiscreteL2Space (ZMod N) h),
        u ≠ 0 ∧
        C * ‖u‖ <
          ‖laplacianApplyL2 h (periodicFDLaplacian1D N h)
            (helmholtzSolveL2 h (periodicFDLaplacian1D N h) dt u)‖ := by
  intro C
  obtain ⟨K, hK⟩ := exists_nat_gt (max C 0)
  let M : ℕ := K + 1
  have hM1 : 1 ≤ M := by omega
  let N : ℕ := 2 * M
  have hN2 : 2 ≤ N := by omega
  let _ : NeZero N := ⟨by omega⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let h : ℝ := 1 / (N : ℝ)
  have hh_pos : 0 < h := div_pos one_pos hN_pos
  let dt : ℝ := h ^ 2
  have hdt_pos : 0 < dt := pow_pos hh_pos 2
  refine ⟨N, inferInstance, h, dt, hN2, rfl, hh_pos, rfl, hdt_pos, ⟨hh_pos⟩, ?_⟩
  let _ : Fact (0 < h) := ⟨hh_pos⟩
  let v : ZMod N → ℝ := fun i ↦ if i.val % 2 = 0 then 1 else -1
  let u : NumericalAnalysis.DiscreteL2Space (ZMod N) h := ⟨v⟩
  have hu0 : u 0 = 1 := by simp [u, v, ZMod.val_zero]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : NumericalAnalysis.DiscreteL2Space (ZMod N) h ↦ x 0) h0
    norm_num [hu0] at this
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have heig : periodicFDLaplacian1D N h *ᵥ v = (-(4 / h ^ 2)) • v := by
    rw [periodicFDLaplacian1D_def, Matrix.smul_mulVec]
    have hchk : Matrix.periodicLaplacian N *ᵥ v = (4 : ℝ) • v :=
      checkerboard_periodicLaplacian_mulVec hM1
    rw [hchk, smul_smul]
    ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hres := (helmholtzSolve_of_mulVec_eq_neg_smul
    (isNegSemidefLaplacian_periodicFDLaplacian1D N h) hdt_pos.le (by positivity) heig).2
  have hl2 : laplacianApplyL2 h (periodicFDLaplacian1D N h)
      (helmholtzSolveL2 h (periodicFDLaplacian1D N h) dt u) =
      (-((4 / h ^ 2) / (1 + dt * (4 / h ^ 2)))) • u :=
    NumericalAnalysis.DiscreteL2Space.ext fun i ↦ congrFun hres i
  refine ⟨u, hu_ne, ?_⟩
  rw [hl2, norm_smul, Real.norm_eq_abs]
  have hmult_eq : |(-((4 / h ^ 2) / (1 + dt * (4 / h ^ 2))))| = (4 / 5 : ℝ) * (N : ℝ) ^ 2 := by
    have hh_ne : h ≠ 0 := hh_pos.ne'
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hdt_mul : dt * (4 / h ^ 2) = 4 := by dsimp [dt]; field_simp
    have hdiv : (4 / h ^ 2) / (1 + dt * (4 / h ^ 2)) = (4 / 5 : ℝ) * (N : ℝ) ^ 2 := by
      rw [hdt_mul]; dsimp [h]; field_simp; norm_num
    rw [abs_neg, hdiv, abs_of_nonneg (by positivity)]
  rw [hmult_eq]
  have hC_lt : C < (4 / 5 : ℝ) * (N : ℝ) ^ 2 := by
    have hN_cast : (N : ℝ) = 2 * ((K : ℝ) + 1) := by dsimp [N, M]; push_cast; ring
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    nlinarith [le_max_left C 0, le_max_right C 0]
  exact mul_lt_mul_of_pos_right hC_lt hu_pos

/-! #### 3.3 Sharp Repaired Estimates for `Δ_h (I - Δt Δ_h)⁻¹` -/

/-- **Time-step scaled uniform bound (`C = 1`, independent of `dt` and `h`)**:
`dt * ‖Δ_h (I - dt • Δ_h)⁻¹ u‖_{L^2_h} ≤ ‖u‖_{L^2_h}` for all `0 ≤ dt`. -/
theorem dt_mul_norm_laplacian_helmholtzSolveL2_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℝ} [Fact (0 < w)] {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh)
    {dt : ℝ} (hdt : 0 ≤ dt) (u : NumericalAnalysis.DiscreteL2Space ι w) :
    dt * ‖laplacianApplyL2 w Δh (helmholtzSolveL2 w Δh dt u)‖ ≤ ‖u‖ := by
  let y := laplacianApplyL2 w Δh (helmholtzSolveL2 w Δh dt u)
  have hdot : dotProduct ⇑(dt • y) ⇑(dt • y) ≤ 1 ^ 2 * dotProduct ⇑u ⇑u := by
    have hsc : dotProduct ⇑(dt • y) ⇑(dt • y) =
        (dt * dt) *
          dotProduct (Δh *ᵥ helmholtzSolve Δh dt u) (Δh *ᵥ helmholtzSolve Δh dt u) := by
      simp only [dotProduct, NumericalAnalysis.DiscreteL2Space.smul_apply, y,
        laplacianApplyL2_apply, helmholtzSolveL2_def, NumericalAnalysis.DiscreteL2Space.coe_mk,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsc, one_pow, one_mul]
    exact dt_sq_mul_dotProduct_laplacian_helmholtzSolve_le hL hdt u
  have hle := norm_discreteL2_le_of_dotProduct_le (dt • y) u zero_le_one hdot
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt, one_mul] at hle

/-- **Inverse time-step bound (`C = 1`, independent of `h`)**:
`‖Δ_h (I - dt • Δ_h)⁻¹ u‖_{L^2_h} ≤ (1 / dt) * ‖u‖_{L^2_h}` for all `0 < dt`. -/
theorem norm_laplacian_helmholtzSolveL2_le_div_dt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℝ} [Fact (0 < w)] {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh)
    {dt : ℝ} (hdt : 0 < dt) (u : NumericalAnalysis.DiscreteL2Space ι w) :
    ‖laplacianApplyL2 w Δh (helmholtzSolveL2 w Δh dt u)‖ ≤ (1 / dt) * ‖u‖ := by
  have hmul := dt_mul_norm_laplacian_helmholtzSolveL2_le hL hdt.le u
  rw [one_div, ← le_div_iff₀' hdt] at *
  simpa only [div_eq_inv_mul] using hmul

/-- **Discrete-$H^2$ uniform bound (`C = 1`, independent of `dt` and `h`)**:
`‖Δ_h (I - dt • Δ_h)⁻¹ u‖_{L^2_h} ≤ ‖Δ_h u‖_{L^2_h}` for all `0 ≤ dt`. -/
theorem norm_laplacian_helmholtzSolveL2_le_norm_laplacian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ℝ} [Fact (0 < w)] {Δh : Matrix ι ι ℝ} (hL : IsNegSemidefLaplacian Δh)
    {dt : ℝ} (hdt : 0 ≤ dt) (u : NumericalAnalysis.DiscreteL2Space ι w) :
    ‖laplacianApplyL2 w Δh (helmholtzSolveL2 w Δh dt u)‖ ≤ ‖laplacianApplyL2 w Δh u‖ := by
  rw [laplacianApplyL2_helmholtzSolveL2 w hL hdt u]
  exact norm_helmholtzSolveL2_le hL hdt (laplacianApplyL2 w Δh u)

/-- **1D homogeneous Neumann spatial-mesh bound (independent of `dt ≥ 0`)**:
`‖Δ_h (I - dt • Δ_h)⁻¹ u‖_{L^2_h} ≤ (4 / h²) * ‖u‖_{L^2_h}` for `0 < h` and `0 ≤ dt`. -/
theorem norm_laplacian_helmholtzSolveL2_neumann1D_le {N : ℕ} {w h dt : ℝ} [Fact (0 < w)]
    (hh : 0 < h) (hdt : 0 ≤ dt) (u : NumericalAnalysis.DiscreteL2Space (Fin N) w) :
    ‖laplacianApplyL2 w (neumannFDLaplacian1D N h)
      (helmholtzSolveL2 w (neumannFDLaplacian1D N h) dt u)‖ ≤ (4 / h ^ 2) * ‖u‖ := by
  refine (norm_laplacian_helmholtzSolveL2_le_norm_laplacian
    (isNegSemidefLaplacian_neumannFDLaplacian1D N h) hdt u).trans ?_
  exact norm_discreteL2_le_of_dotProduct_le _ u (div_pos zero_lt_four (pow_pos hh 2)).le
    (dotProduct_neumannFDLaplacian1D_mulVec_self_le N h u)

/-- **1D periodic spatial-mesh bound (independent of `dt ≥ 0`)**:
`‖Δ_h (I - dt • Δ_h)⁻¹ u‖_{L^2_h} ≤ (4 / h²) * ‖u‖_{L^2_h}` for `0 < h` and `0 ≤ dt`. -/
theorem norm_laplacian_helmholtzSolveL2_periodic1D_le {N : ℕ} [NeZero N] {w h dt : ℝ}
    [Fact (0 < w)] (hh : 0 < h) (hdt : 0 ≤ dt)
    (u : NumericalAnalysis.DiscreteL2Space (ZMod N) w) :
    ‖laplacianApplyL2 w (periodicFDLaplacian1D N h)
      (helmholtzSolveL2 w (periodicFDLaplacian1D N h) dt u)‖ ≤ (4 / h ^ 2) * ‖u‖ := by
  refine (norm_laplacian_helmholtzSolveL2_le_norm_laplacian
    (isNegSemidefLaplacian_periodicFDLaplacian1D N h) hdt u).trans ?_
  exact norm_discreteL2_le_of_dotProduct_le _ u (div_pos zero_lt_four (pow_pos hh 2)).le
    (dotProduct_periodicFDLaplacian1D_mulVec_self_le N h u)

/-- **3D homogeneous Neumann spatial-mesh bound (independent of `dt ≥ 0`)**:
`‖Δ_h (I - dt • Δ_h)⁻¹ u‖_{L^2_h} ≤ (4 / h₁² + 4 / h₂² + 4 / h₃²) * ‖u‖_{L^2_h}` for
`0 < h₁, h₂, h₃` and `0 ≤ dt`. -/
theorem norm_laplacian_helmholtzSolveL2_neumann3D_le {N₁ N₂ N₃ : ℕ} {w h₁ h₂ h₃ dt : ℝ}
    [Fact (0 < w)] (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hh₃ : 0 < h₃) (hdt : 0 ≤ dt)
    (u : NumericalAnalysis.DiscreteL2Space ((Fin N₁ × Fin N₂) × Fin N₃) w) :
    ‖laplacianApplyL2 w (neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃)
      (helmholtzSolveL2 w (neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) dt u)‖ ≤
        (4 / h₁ ^ 2 + 4 / h₂ ^ 2 + 4 / h₃ ^ 2) * ‖u‖ := by
  have hΛ : 0 ≤ 4 / h₁ ^ 2 + 4 / h₂ ^ 2 + 4 / h₃ ^ 2 :=
    (add_pos (add_pos (div_pos zero_lt_four (pow_pos hh₁ 2))
      (div_pos zero_lt_four (pow_pos hh₂ 2)))
      (div_pos zero_lt_four (pow_pos hh₃ 2))).le
  refine (norm_laplacian_helmholtzSolveL2_le_norm_laplacian
    (isNegSemidefLaplacian_neumannFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) hdt u).trans ?_
  exact norm_discreteL2_le_of_dotProduct_le _ u hΛ
    (dotProduct_neumannFDLaplacian3D_mulVec_self_le N₁ N₂ N₃ h₁ h₂ h₃ u)

/-- **3D periodic spatial-mesh bound (independent of `dt ≥ 0`)**:
`‖Δ_h (I - dt • Δ_h)⁻¹ u‖_{L^2_h} ≤ (4 / h₁² + 4 / h₂² + 4 / h₃²) * ‖u‖_{L^2_h}` for
`0 < h₁, h₂, h₃` and `0 ≤ dt`. -/
theorem norm_laplacian_helmholtzSolveL2_periodic3D_le {N₁ N₂ N₃ : ℕ}
    [NeZero N₁] [NeZero N₂] [NeZero N₃] {w h₁ h₂ h₃ dt : ℝ} [Fact (0 < w)]
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hh₃ : 0 < h₃) (hdt : 0 ≤ dt)
    (u : NumericalAnalysis.DiscreteL2Space ((ZMod N₁ × ZMod N₂) × ZMod N₃) w) :
    ‖laplacianApplyL2 w (periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃)
      (helmholtzSolveL2 w (periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) dt u)‖ ≤
        (4 / h₁ ^ 2 + 4 / h₂ ^ 2 + 4 / h₃ ^ 2) * ‖u‖ := by
  have hΛ : 0 ≤ 4 / h₁ ^ 2 + 4 / h₂ ^ 2 + 4 / h₃ ^ 2 :=
    (add_pos (add_pos (div_pos zero_lt_four (pow_pos hh₁ 2))
      (div_pos zero_lt_four (pow_pos hh₂ 2)))
      (div_pos zero_lt_four (pow_pos hh₃ 2))).le
  refine (norm_laplacian_helmholtzSolveL2_le_norm_laplacian
    (isNegSemidefLaplacian_periodicFDLaplacian3D N₁ N₂ N₃ h₁ h₂ h₃) hdt u).trans ?_
  exact norm_discreteL2_le_of_dotProduct_le _ u hΛ
    (dotProduct_periodicFDLaplacian3D_mulVec_self_le N₁ N₂ N₃ h₁ h₂ h₃ u)

end EllipticBounds

end Papers.arxiv_2603_17477
