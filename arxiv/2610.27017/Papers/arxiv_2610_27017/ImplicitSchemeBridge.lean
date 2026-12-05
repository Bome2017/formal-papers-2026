module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Juan Zhang, "Data-driven
   accelerated multigrid method for Riesz space fractional diffusion equations",
   arXiv:2610.27017v1, https://arxiv.org/abs/2610.27017. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27017.FractionalDiscretization

/-!
# Implicit Shifted Grünwald Finite-Difference Stencil-to-Matrix Bridge

Formalizes the homogeneous Dirichlet boundary extensions in one and two spatial dimensions, the
exact stencil-to-matrix identity linking the left- and right-sided shifted Grünwald difference
operators `shiftedGrunwaldLeftOp` and `shiftedGrunwaldRightOp` to multiplication by the shifted
Grünwald matrix `grunwaldMatrix`, and the equivalence between the two-dimensional backward-Euler
Riesz shifted-Grünwald finite-difference scheme and the Kronecker linear systems
`systemMatrixUnscaled` and `systemMatrix` in `Fde_arxiv.tex`
(`arXiv:2610.27017v1`, Section 2), under standard Lean axioms.

## Main declarations

1. **Homogeneous Dirichlet Boundary Extensions**:
   - `Papers.arxiv_2610_27017.zeroBoundaryExtend1D`, `zeroBoundaryExtend1D_def`,
     `zeroBoundaryExtend1D_zero`, `zeroBoundaryExtend1D_succ_cast`, `zeroBoundaryExtend1D_of_gt`.
   - `Papers.arxiv_2610_27017.zeroBoundaryExtend2D`, `zeroBoundaryExtend2D_def`,
     `zeroBoundaryExtend2D_succ_cast`, `zeroBoundaryExtend2D_zero_left`,
     `zeroBoundaryExtend2D_zero_right`, `zeroBoundaryExtend2D_of_gt_left`,
     `zeroBoundaryExtend2D_of_gt_right`, `zeroBoundaryExtend2D_slice_x`,
     `zeroBoundaryExtend2D_slice_y`.
2. **1D and 2D Shifted Grünwald Stencil-to-Matrix Equivalence**:
   - `Papers.arxiv_2610_27017.neg_sum_grunwaldCoeff_zeroBoundaryExtend1D_eq`,
     `Papers.arxiv_2610_27017.shiftedGrunwald_sum_eq_grunwaldMatrix_mulVec`.
   - `Papers.arxiv_2610_27017.implicitSchemeLHS`, `implicitSchemeLHS_def`,
     `implicitSchemeLHS_apply`,
     `Papers.arxiv_2610_27017.implicitFiniteDifference_iff_semiDiscreteMatrix_mulVec`,
     `Papers.arxiv_2610_27017.implicitFiniteDifference_iff_systemMatrixUnscaled_mulVec`,
     `Papers.arxiv_2610_27017.implicitFiniteDifference_iff_systemMatrix_mulVec`,
     `Papers.arxiv_2610_27017.grid_implicitFiniteDifference_iff_systemMatrix_mulVec`.

## Source correspondence

- `Fde_arxiv.tex` (`arXiv:2610.27017v1`, Section 2):
  - Homogeneous Dirichlet grid extensions and column-major / outer-$y$, inner-$x$ vectorization
    $\mathbf{u}^{(m)} = [u_{1,1}^{(m)}, \dots, u_{N,1}^{(m)}, \dots, u_{1,N}^{(m)}, \dots,
    u_{N,N}^{(m)}]^T$: `zeroBoundaryExtend1D`, `zeroBoundaryExtend2D`.
  - Shifted Grünwald stencil matrix representation:
    `neg_sum_grunwaldCoeff_zeroBoundaryExtend1D_eq`,
    `shiftedGrunwald_sum_eq_grunwaldMatrix_mulVec`.
  - Backward-Euler + Riesz shifted-Grünwald implicit finite-difference scheme and Kronecker matrix
    systems: `implicitSchemeLHS`,
    `implicitFiniteDifference_iff_semiDiscreteMatrix_mulVec`,
    `implicitFiniteDifference_iff_systemMatrixUnscaled_mulVec`,
    `implicitFiniteDifference_iff_systemMatrix_mulVec`,
    `grid_implicitFiniteDifference_iff_systemMatrix_mulVec`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Kronecker Matrix

namespace Papers.arxiv_2610_27017

/-! ### 1. One-Dimensional Zero-Dirichlet Extension and Stencil-to-Matrix Bridge -/

section OneDimensionalStencil

/-- Homogeneous Dirichlet extension of an interior 1D grid vector `v : Fin N → ℝ` to `ℕ → ℝ`,
mapping `k` to `v ⟨k - 1, _⟩` for `1 ≤ k ≤ N` and `0` at the boundary/exterior indices `k = 0`
and `k > N`. -/
def zeroBoundaryExtend1D {N : ℕ} (v : Fin N → ℝ) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ N then v ⟨k - 1, by omega⟩ else 0

/-- Definitional unfolding of `zeroBoundaryExtend1D`. -/
theorem zeroBoundaryExtend1D_def {N : ℕ} (v : Fin N → ℝ) (k : ℕ) :
    zeroBoundaryExtend1D v k = if hk : 1 ≤ k ∧ k ≤ N then v ⟨k - 1, by omega⟩ else 0 := by
  rfl

@[simp, grind =]
theorem zeroBoundaryExtend1D_zero {N : ℕ} (v : Fin N → ℝ) :
    zeroBoundaryExtend1D v 0 = 0 := by
  simp [zeroBoundaryExtend1D]

@[simp, grind =]
theorem zeroBoundaryExtend1D_succ_cast {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    zeroBoundaryExtend1D v (i.1 + 1) = v i := by
  have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ N := ⟨by omega, by omega⟩
  rw [zeroBoundaryExtend1D_def, dite_eq_left hi]
  exact congrArg v (Fin.ext (Nat.add_sub_cancel i.1 1))

@[simp, grind =]
theorem zeroBoundaryExtend1D_of_gt {N : ℕ} (v : Fin N → ℝ) {k : ℕ} (hk : N < k) :
    zeroBoundaryExtend1D v k = 0 := by
  rw [zeroBoundaryExtend1D_def, dite_eq_right (by omega)]

private lemma left_grunwald_raw_sum_eq {N : ℕ} (γ : ℝ) (v : Fin N → ℝ) (i : Fin N) :
    (∑ k ∈ Finset.range (i.1 + 3),
        grunwaldCoeff γ k * zeroBoundaryExtend1D v (i.1 + 2 - k)) =
      ∑ j : Fin N,
        ((if j.1 = i.1 + 1 then grunwaldCoeff γ 0 else 0) +
          (if j.1 ≤ i.1 then grunwaldCoeff γ (i.1 - j.1 + 1) else 0)) * v j := by
  rw [show i.1 + 3 = (i.1 + 2) + 1 by omega, Finset.sum_range_succ]
  simp only [Nat.sub_self, zeroBoundaryExtend1D_zero, mul_zero, add_zero]
  rw [show i.1 + 2 = (i.1 + 1) + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.sub_zero]
  have h0 : grunwaldCoeff γ 0 * zeroBoundaryExtend1D v (i.1 + 1 + 1) =
      ∑ j : Fin N, (if j.1 = i.1 + 1 then grunwaldCoeff γ 0 else 0) * v j := by
    by_cases hlt : i.1 + 1 < N
    · let j₀ : Fin N := ⟨i.1 + 1, hlt⟩
      rw [show i.1 + 1 + 1 = j₀.1 + 1 from rfl, zeroBoundaryExtend1D_succ_cast,
        Finset.sum_eq_single j₀]
      · simp [j₀]
      · intro j _ hj
        have hjv : j.1 ≠ i.1 + 1 := fun h ↦ hj (Fin.ext h)
        simp [hjv]
      · intro hm
        exact absurd (Finset.mem_univ j₀) hm
    · have hgt : N < i.1 + 1 + 1 := by have := i.isLt; omega
      rw [zeroBoundaryExtend1D_of_gt v hgt, mul_zero]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjv : j.1 ≠ i.1 + 1 := by have := j.isLt; omega
      simp [hjv]
  have h1 : (∑ k ∈ Finset.range (i.1 + 1),
        grunwaldCoeff γ (k + 1) * zeroBoundaryExtend1D v (i.1 + 1 + 1 - (k + 1))) =
      ∑ j : Fin N, (if j.1 ≤ i.1 then grunwaldCoeff γ (i.1 - j.1 + 1) else 0) * v j := by
    have hrew : (∑ k ∈ Finset.range (i.1 + 1),
          grunwaldCoeff γ (k + 1) * zeroBoundaryExtend1D v (i.1 + 1 + 1 - (k + 1))) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ i.1),
          grunwaldCoeff γ (i.1 - j.1 + 1) * v j := by
      refine Finset.sum_bij' (fun k hk ↦ ⟨i.1 - k, by have := i.isLt; omega⟩)
        (fun j _ ↦ i.1 - j.1) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]
        omega
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Fin.ext (by simp; omega)
      · intro k hk
        simp only [Finset.mem_range] at hk
        let jₖ : Fin N := ⟨i.1 - k, by have := i.isLt; omega⟩
        have hidx : i.1 + 1 + 1 - (k + 1) = jₖ.1 + 1 := by simp [jₖ]; omega
        have hsub : i.1 - jₖ.1 + 1 = k + 1 := by simp [jₖ]; omega
        rw [hidx, zeroBoundaryExtend1D_succ_cast, hsub]
    rw [hrew, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 ≤ i.1 <;> simp [hj]
  rw [h1, h0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma right_grunwald_raw_sum_eq {N : ℕ} (γ : ℝ) (v : Fin N → ℝ) (i : Fin N) :
    (∑ k ∈ Finset.range (N + 3 - (i.1 + 1)),
        grunwaldCoeff γ k * zeroBoundaryExtend1D v (i.1 + 1 + k - 1)) =
      ∑ j : Fin N,
        ((if j.1 + 1 = i.1 then grunwaldCoeff γ 0 else 0) +
          (if i.1 ≤ j.1 then grunwaldCoeff γ (j.1 - i.1 + 1) else 0)) * v j := by
  have hi_lt : i.1 < N := i.isLt
  rw [show N + 3 - (i.1 + 1) = (N - i.1 + 1) + 1 by omega, Finset.sum_range_succ]
  have hlast : zeroBoundaryExtend1D v (i.1 + 1 + (N - i.1 + 1) - 1) = 0 :=
    zeroBoundaryExtend1D_of_gt v (by omega)
  rw [hlast, mul_zero, add_zero, show N - i.1 + 1 = (N - i.1) + 1 by omega, Finset.sum_range_succ']
  have h0 : grunwaldCoeff γ 0 * zeroBoundaryExtend1D v (i.1 + 1 + 0 - 1) =
      ∑ j : Fin N, (if j.1 + 1 = i.1 then grunwaldCoeff γ 0 else 0) * v j := by
    rw [show i.1 + 1 + 0 - 1 = i.1 by omega]
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · rw [hi0, zeroBoundaryExtend1D_zero, mul_zero]
      symm
      exact Finset.sum_eq_zero fun j _ ↦ by simp
    · let j₀ : Fin N := ⟨i.1 - 1, by omega⟩
      rw [show i.1 = j₀.1 + 1 by simp [j₀]; omega, zeroBoundaryExtend1D_succ_cast,
        Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        have hjv : j.1 + 1 ≠ j₀.1 + 1 := fun h ↦ hj (Fin.ext (Nat.add_right_cancel h))
        rw [ite_eq_right hjv, zero_mul]
      · intro hm
        exact absurd (Finset.mem_univ j₀) hm
  have h1 : (∑ k ∈ Finset.range (N - i.1),
        grunwaldCoeff γ (k + 1) * zeroBoundaryExtend1D v (i.1 + 1 + (k + 1) - 1)) =
      ∑ j : Fin N, (if i.1 ≤ j.1 then grunwaldCoeff γ (j.1 - i.1 + 1) else 0) * v j := by
    have hrew : (∑ k ∈ Finset.range (N - i.1),
          grunwaldCoeff γ (k + 1) * zeroBoundaryExtend1D v (i.1 + 1 + (k + 1) - 1)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i.1 ≤ j.1),
          grunwaldCoeff γ (j.1 - i.1 + 1) * v j := by
      refine Finset.sum_bij' (fun k hk ↦ ⟨i.1 + k, by simp only [Finset.mem_range] at hk; omega⟩)
        (fun j _ ↦ j.1 - i.1) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]
        have := j.isLt
        omega
      · intro k _
        simp
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Fin.ext (by simp; omega)
      · intro k hk
        simp only [Finset.mem_range] at hk
        let jₖ : Fin N := ⟨i.1 + k, by omega⟩
        have hidx : i.1 + 1 + (k + 1) - 1 = jₖ.1 + 1 := by simp [jₖ]; omega
        have hsub : jₖ.1 - i.1 + 1 = k + 1 := by simp [jₖ]
        rw [hidx, zeroBoundaryExtend1D_succ_cast, hsub]
    rw [hrew, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : i.1 ≤ j.1 <;> simp [hj]
  rw [h1, h0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Exact unscaled 1D shifted Grünwald stencil-to-matrix identity under homogeneous Dirichlet
boundary conditions. -/
theorem neg_sum_grunwaldCoeff_zeroBoundaryExtend1D_eq {N : ℕ} (γ : ℝ)
    (v : Fin N → ℝ) (i : Fin N) :
    -((∑ k ∈ Finset.range (i.1 + 3),
          grunwaldCoeff γ k * zeroBoundaryExtend1D v (i.1 + 2 - k)) +
      (∑ k ∈ Finset.range (N + 3 - (i.1 + 1)),
          grunwaldCoeff γ k * zeroBoundaryExtend1D v (i.1 + 1 + k - 1))) =
      (grunwaldMatrix N γ *ᵥ v) i := by
  rw [left_grunwald_raw_sum_eq, right_grunwald_raw_sum_eq, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [grunwaldMatrix_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl, ite_eq_right (by omega : ¬(i.1 = i.1 + 1)),
      ite_eq_left (le_rfl : i.1 ≤ i.1), ite_eq_right (by omega : ¬(i.1 + 1 = i.1)),
      Nat.sub_self, zero_add]
    ring
  · have hij_val : i.1 ≠ j.1 := Fin.ext_iff.ne.mp hij
    rw [ite_eq_right hij]
    by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · rw [ite_eq_left hadj]
      rcases hadj with h_right | h_left
      · rw [ite_eq_left (h_right.symm : j.1 = i.1 + 1),
          ite_eq_right (by omega : ¬(j.1 ≤ i.1)),
          ite_eq_right (by omega : ¬(j.1 + 1 = i.1)),
          ite_eq_left (by omega : i.1 ≤ j.1),
          show j.1 - i.1 + 1 = 2 by omega]
        ring
      · rw [ite_eq_right (by omega : ¬(j.1 = i.1 + 1)),
          ite_eq_left (by omega : j.1 ≤ i.1),
          ite_eq_left h_left,
          ite_eq_right (by omega : ¬(i.1 ≤ j.1)),
          show i.1 - j.1 + 1 = 2 by omega]
        ring
    · rw [ite_eq_right hadj]
      by_cases hlt : i.1 < j.1
      · rw [ite_eq_left hlt,
          ite_eq_right (by omega : ¬(j.1 = i.1 + 1)),
          ite_eq_right (by omega : ¬(j.1 ≤ i.1)),
          ite_eq_right (by omega : ¬(j.1 + 1 = i.1)),
          ite_eq_left hlt.le]
        ring
      · rw [ite_eq_right hlt,
          ite_eq_right (by omega : ¬(j.1 = i.1 + 1)),
          ite_eq_left (by omega : j.1 ≤ i.1),
          ite_eq_right (by omega : ¬(j.1 + 1 = i.1)),
          ite_eq_right (by omega : ¬(i.1 ≤ j.1))]
        ring

/-- **1D shifted Grünwald stencil-to-matrix theorem**: for step size `0 < h`, interior grid vector
`v : Fin N → ℝ`, and interior node `i : Fin N`, the negated sum of the left and right shifted
Grünwald difference operators applied to `zeroBoundaryExtend1D v` at `i.1 + 1` equals
`(1 / h ^ γ) * (grunwaldMatrix N γ *ᵥ v) i`. -/
theorem shiftedGrunwald_sum_eq_grunwaldMatrix_mulVec {N : ℕ} (γ : ℝ) {h : ℝ} (hh : 0 < h)
    (v : Fin N → ℝ) (i : Fin N) :
    -(shiftedGrunwaldLeftOp γ h (zeroBoundaryExtend1D v) (i.1 + 1) +
      shiftedGrunwaldRightOp N γ h (zeroBoundaryExtend1D v) (i.1 + 1)) =
      (1 / h ^ γ) * (grunwaldMatrix N γ *ᵥ v) i := by
  have hpow : h ^ γ ≠ 0 := (Real.rpow_pos_of_pos hh γ).ne'
  apply mul_left_cancel₀ hpow
  rw [shiftedGrunwaldLeftOp_apply, shiftedGrunwaldRightOp_apply,
    show i.1 + 1 + 2 = i.1 + 3 by omega, show i.1 + 1 + 1 = i.1 + 2 by omega]
  calc
    h ^ γ *
        -((1 / h ^ γ) *
              ∑ k ∈ Finset.range (i.1 + 3),
                grunwaldCoeff γ k * zeroBoundaryExtend1D v (i.1 + 2 - k) +
          (1 / h ^ γ) *
              ∑ k ∈ Finset.range (N + 3 - (i.1 + 1)),
                grunwaldCoeff γ k * zeroBoundaryExtend1D v (i.1 + 1 + k - 1))
        = (h ^ γ * (1 / h ^ γ)) *
            -((∑ k ∈ Finset.range (i.1 + 3),
                  grunwaldCoeff γ k * zeroBoundaryExtend1D v (i.1 + 2 - k)) +
              (∑ k ∈ Finset.range (N + 3 - (i.1 + 1)),
                  grunwaldCoeff γ k * zeroBoundaryExtend1D v (i.1 + 1 + k - 1))) := by ring
    _ = (h ^ γ * (1 / h ^ γ)) * (grunwaldMatrix N γ *ᵥ v) i := by
        rw [neg_sum_grunwaldCoeff_zeroBoundaryExtend1D_eq]
    _ = h ^ γ * ((1 / h ^ γ) * (grunwaldMatrix N γ *ᵥ v) i) := by ring

end OneDimensionalStencil

/-! ### 2. Two-Dimensional Zero-Dirichlet Extension and Implicit Scheme Equivalence -/

section TwoDimensionalImplicitScheme

/-- Homogeneous Dirichlet extension of an interior 2D grid vector `u : Fin N × Fin N → ℝ` (where
`u (j, i)` stores $u_{i+1, j+1}$ in the outer-$y$, inner-$x$ vectorization) to `ℕ → ℕ → ℝ`,
mapping `(p, q)` to `u (⟨q - 1, _⟩, ⟨p - 1, _⟩)` for `1 ≤ p, q ≤ N` and `0` on the boundary and
exterior. -/
def zeroBoundaryExtend2D {N : ℕ} (u : Fin N × Fin N → ℝ) (p q : ℕ) : ℝ :=
  if h : (1 ≤ p ∧ p ≤ N) ∧ (1 ≤ q ∧ q ≤ N) then
    u (⟨q - 1, by omega⟩, ⟨p - 1, by omega⟩)
  else 0

/-- Definitional unfolding of `zeroBoundaryExtend2D`. -/
theorem zeroBoundaryExtend2D_def {N : ℕ} (u : Fin N × Fin N → ℝ) (p q : ℕ) :
    zeroBoundaryExtend2D u p q =
      if h : (1 ≤ p ∧ p ≤ N) ∧ (1 ≤ q ∧ q ≤ N) then
        u (⟨q - 1, by omega⟩, ⟨p - 1, by omega⟩)
      else 0 := by
  rfl

@[simp, grind =]
theorem zeroBoundaryExtend2D_succ_cast {N : ℕ} (u : Fin N × Fin N → ℝ) (j i : Fin N) :
    zeroBoundaryExtend2D u (i.1 + 1) (j.1 + 1) = u (j, i) := by
  have hij : (1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ N) ∧ (1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ N) :=
    ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rw [zeroBoundaryExtend2D_def, dite_eq_left hij]
  exact congrArg u (Prod.ext (Fin.ext (Nat.add_sub_cancel j.1 1))
    (Fin.ext (Nat.add_sub_cancel i.1 1)))

@[simp, grind =]
theorem zeroBoundaryExtend2D_zero_left {N : ℕ} (u : Fin N × Fin N → ℝ) (q : ℕ) :
    zeroBoundaryExtend2D u 0 q = 0 := by
  simp [zeroBoundaryExtend2D]

@[simp, grind =]
theorem zeroBoundaryExtend2D_zero_right {N : ℕ} (u : Fin N × Fin N → ℝ) (p : ℕ) :
    zeroBoundaryExtend2D u p 0 = 0 := by
  simp [zeroBoundaryExtend2D]

@[simp, grind =]
theorem zeroBoundaryExtend2D_of_gt_left {N : ℕ} (u : Fin N × Fin N → ℝ) {p : ℕ} (hp : N < p)
    (q : ℕ) :
    zeroBoundaryExtend2D u p q = 0 := by
  rw [zeroBoundaryExtend2D_def, dite_eq_right (by omega)]

@[simp, grind =]
theorem zeroBoundaryExtend2D_of_gt_right {N : ℕ} (u : Fin N × Fin N → ℝ) (p : ℕ) {q : ℕ}
    (hq : N < q) :
    zeroBoundaryExtend2D u p q = 0 := by
  rw [zeroBoundaryExtend2D_def, dite_eq_right (by omega)]

/-- Fixing an interior $y$-index `j : Fin N` restricts `zeroBoundaryExtend2D u` in the
$x$-direction to `zeroBoundaryExtend1D (fun i ↦ u (j, i))`. -/
theorem zeroBoundaryExtend2D_slice_x {N : ℕ} (u : Fin N × Fin N → ℝ) (j : Fin N) :
    (fun p ↦ zeroBoundaryExtend2D u p (j.1 + 1)) = zeroBoundaryExtend1D (fun i ↦ u (j, i)) := by
  ext p
  have hj : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ N := ⟨by omega, by omega⟩
  by_cases hp : 1 ≤ p ∧ p ≤ N
  · rw [zeroBoundaryExtend2D_def, dite_eq_left ⟨hp, hj⟩, zeroBoundaryExtend1D_def, dite_eq_left hp]
    exact congrArg (fun j' ↦ u (j', ⟨p - 1, by omega⟩))
      (Fin.ext (Nat.add_sub_cancel j.1 1))
  · rw [zeroBoundaryExtend2D_def, dite_eq_right (fun h ↦ hp h.1),
      zeroBoundaryExtend1D_def, dite_eq_right hp]

/-- Fixing an interior $x$-index `i : Fin N` restricts `zeroBoundaryExtend2D u` in the
$y$-direction to `zeroBoundaryExtend1D (fun j ↦ u (j, i))`. -/
theorem zeroBoundaryExtend2D_slice_y {N : ℕ} (u : Fin N × Fin N → ℝ) (i : Fin N) :
    zeroBoundaryExtend2D u (i.1 + 1) = zeroBoundaryExtend1D (fun j ↦ u (j, i)) := by
  ext q
  have hi : 1 ≤ i.1 + 1 ∧ i.1 + 1 ≤ N := ⟨by omega, by omega⟩
  by_cases hq : 1 ≤ q ∧ q ≤ N
  · rw [zeroBoundaryExtend2D_def, dite_eq_left ⟨hi, hq⟩, zeroBoundaryExtend1D_def, dite_eq_left hq]
    exact congrArg (fun i' ↦ u (⟨q - 1, by omega⟩, i'))
      (Fin.ext (Nat.add_sub_cancel i.1 1))
  · rw [zeroBoundaryExtend2D_def, dite_eq_right (fun h ↦ hq h.2),
      zeroBoundaryExtend1D_def, dite_eq_right hq]

private lemma one_kronecker_mulVec_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N × Fin N → ℝ) (j i : Fin N) :
    (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ M) *ᵥ u) (j, i) =
      (M *ᵥ fun i' ↦ u (j, i')) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [hj'.symm]
  · intro hm
    exact absurd (Finset.mem_univ j) hm

private lemma kronecker_one_mulVec_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (u : Fin N × Fin N → ℝ) (j i : Fin N) :
    ((M ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ u) (j, i) =
      (M *ᵥ fun j' ↦ u (j', i)) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi'.symm]
  · intro hm
    exact absurd (Finset.mem_univ i) hm

/-- Left-hand side of the 2D backward-Euler + Riesz shifted-Grünwald implicit finite-difference
scheme at interior node `(j, i) : Fin N × Fin N` (corresponding to spatial grid node
$(x_{i+1}, y_{j+1})$ under homogeneous Dirichlet boundary conditions). -/
noncomputable def implicitSchemeLHS {N : ℕ} (γ₁ γ₂ dx dy dt : ℝ)
    (dVec uPrev u : Fin N × Fin N → ℝ) (j i : Fin N) : ℝ :=
  dVec (j, i) * ((u (j, i) - uPrev (j, i)) / dt) -
    rieszDiffusionCoeff γ₁ *
      (shiftedGrunwaldLeftOp γ₁ dx (fun p ↦ zeroBoundaryExtend2D u p (j.1 + 1)) (i.1 + 1) +
        shiftedGrunwaldRightOp N γ₁ dx (fun p ↦ zeroBoundaryExtend2D u p (j.1 + 1)) (i.1 + 1)) -
    rieszDiffusionCoeff γ₂ *
      (shiftedGrunwaldLeftOp γ₂ dy (zeroBoundaryExtend2D u (i.1 + 1)) (j.1 + 1) +
        shiftedGrunwaldRightOp N γ₂ dy (zeroBoundaryExtend2D u (i.1 + 1)) (j.1 + 1))

/-- Definitional unfolding of `implicitSchemeLHS`. -/
theorem implicitSchemeLHS_def {N : ℕ} (γ₁ γ₂ dx dy dt : ℝ)
    (dVec uPrev u : Fin N × Fin N → ℝ) :
    implicitSchemeLHS γ₁ γ₂ dx dy dt dVec uPrev u = fun j i ↦
      dVec (j, i) * ((u (j, i) - uPrev (j, i)) / dt) -
        rieszDiffusionCoeff γ₁ *
          (shiftedGrunwaldLeftOp γ₁ dx (fun p ↦ zeroBoundaryExtend2D u p (j.1 + 1)) (i.1 + 1) +
            shiftedGrunwaldRightOp N γ₁ dx
              (fun p ↦ zeroBoundaryExtend2D u p (j.1 + 1)) (i.1 + 1)) -
        rieszDiffusionCoeff γ₂ *
          (shiftedGrunwaldLeftOp γ₂ dy (zeroBoundaryExtend2D u (i.1 + 1)) (j.1 + 1) +
            shiftedGrunwaldRightOp N γ₂ dy (zeroBoundaryExtend2D u (i.1 + 1)) (j.1 + 1)) := by
  rfl

@[simp, grind =]
theorem implicitSchemeLHS_apply {N : ℕ} (γ₁ γ₂ dx dy dt : ℝ)
    (dVec uPrev u : Fin N × Fin N → ℝ) (j i : Fin N) :
    implicitSchemeLHS γ₁ γ₂ dx dy dt dVec uPrev u j i =
      dVec (j, i) * ((u (j, i) - uPrev (j, i)) / dt) -
        rieszDiffusionCoeff γ₁ *
          (shiftedGrunwaldLeftOp γ₁ dx (fun p ↦ zeroBoundaryExtend2D u p (j.1 + 1)) (i.1 + 1) +
            shiftedGrunwaldRightOp N γ₁ dx
              (fun p ↦ zeroBoundaryExtend2D u p (j.1 + 1)) (i.1 + 1)) -
        rieszDiffusionCoeff γ₂ *
          (shiftedGrunwaldLeftOp γ₂ dy (zeroBoundaryExtend2D u (i.1 + 1)) (j.1 + 1) +
            shiftedGrunwaldRightOp N γ₂ dy (zeroBoundaryExtend2D u (i.1 + 1)) (j.1 + 1)) := by
  rfl

/-- Equivalence between the pointwise 2D backward-Euler Riesz shifted-Grünwald finite-difference
equation across all interior nodes `(j, i) : Fin N × Fin N` and the unmultiplied Kronecker matrix
form $D^{(m)} \frac{\mathbf{u}^{(m)} - \mathbf{u}^{(m-1)}}{\Delta t} +
(\frac{\sigma_{\gamma_1}}{\Delta x^{\gamma_1}} I_N \otimes T_N^{\gamma_1} +
\frac{\sigma_{\gamma_2}}{\Delta y^{\gamma_2}} T_N^{\gamma_2} \otimes I_N)\mathbf{u}^{(m)} =
\mathbf{f}^{(m)}$. -/
theorem implicitFiniteDifference_iff_semiDiscreteMatrix_mulVec {N : ℕ} (γ₁ γ₂ : ℝ)
    {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (dt : ℝ) (dVec fVec uPrev u : Fin N × Fin N → ℝ) :
    (∀ j i : Fin N, implicitSchemeLHS γ₁ γ₂ dx dy dt dVec uPrev u j i = fVec (j, i)) ↔
      Matrix.diagonal dVec *ᵥ ((1 / dt) • (u - uPrev)) +
        (((rieszDiffusionCoeff γ₁ / dx ^ γ₁) •
            ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ grunwaldMatrix N γ₁) +
          (rieszDiffusionCoeff γ₂ / dy ^ γ₂) •
            (grunwaldMatrix N γ₂ ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))) *ᵥ u) = fVec := by
  rw [funext_iff, Prod.forall]
  refine forall₂_congr fun j i ↦ ?_
  have hx := shiftedGrunwald_sum_eq_grunwaldMatrix_mulVec γ₁ hdx (fun i' ↦ u (j, i')) i
  have hy := shiftedGrunwald_sum_eq_grunwaldMatrix_mulVec γ₂ hdy (fun j' ↦ u (j', i)) j
  rw [implicitSchemeLHS_apply, zeroBoundaryExtend2D_slice_x u j, zeroBoundaryExtend2D_slice_y u i]
  simp only [Pi.add_apply, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.add_mulVec, Matrix.smul_mulVec, one_kronecker_mulVec_apply, kronecker_one_mulVec_apply]
  have hdt_div : dVec (j, i) * (1 / dt * (u (j, i) - uPrev (j, i))) =
      dVec (j, i) * ((u (j, i) - uPrev (j, i)) / dt) := by ring
  have hterm_x : -rieszDiffusionCoeff γ₁ *
        (shiftedGrunwaldLeftOp γ₁ dx (zeroBoundaryExtend1D fun i' ↦ u (j, i')) (i.1 + 1) +
          shiftedGrunwaldRightOp N γ₁ dx (zeroBoundaryExtend1D fun i' ↦ u (j, i')) (i.1 + 1)) =
      (rieszDiffusionCoeff γ₁ / dx ^ γ₁) * (grunwaldMatrix N γ₁ *ᵥ fun i' ↦ u (j, i')) i := by
    calc
      -rieszDiffusionCoeff γ₁ * _
          = rieszDiffusionCoeff γ₁ *
              -(shiftedGrunwaldLeftOp γ₁ dx (zeroBoundaryExtend1D fun i' ↦ u (j, i')) (i.1 + 1) +
                shiftedGrunwaldRightOp N γ₁ dx
                  (zeroBoundaryExtend1D fun i' ↦ u (j, i')) (i.1 + 1)) := by ring
      _ = rieszDiffusionCoeff γ₁ *
            ((1 / dx ^ γ₁) * (grunwaldMatrix N γ₁ *ᵥ fun i' ↦ u (j, i')) i) := by rw [hx]
      _ = (rieszDiffusionCoeff γ₁ / dx ^ γ₁) * (grunwaldMatrix N γ₁ *ᵥ fun i' ↦ u (j, i')) i := by
          ring
  have hterm_y : -rieszDiffusionCoeff γ₂ *
        (shiftedGrunwaldLeftOp γ₂ dy (zeroBoundaryExtend1D fun j' ↦ u (j', i)) (j.1 + 1) +
          shiftedGrunwaldRightOp N γ₂ dy (zeroBoundaryExtend1D fun j' ↦ u (j', i)) (j.1 + 1)) =
      (rieszDiffusionCoeff γ₂ / dy ^ γ₂) * (grunwaldMatrix N γ₂ *ᵥ fun j' ↦ u (j', i)) j := by
    calc
      -rieszDiffusionCoeff γ₂ * _
          = rieszDiffusionCoeff γ₂ *
              -(shiftedGrunwaldLeftOp γ₂ dy (zeroBoundaryExtend1D fun j' ↦ u (j', i)) (j.1 + 1) +
                shiftedGrunwaldRightOp N γ₂ dy
                  (zeroBoundaryExtend1D fun j' ↦ u (j', i)) (j.1 + 1)) := by ring
      _ = rieszDiffusionCoeff γ₂ *
            ((1 / dy ^ γ₂) * (grunwaldMatrix N γ₂ *ᵥ fun j' ↦ u (j', i)) j) := by rw [hy]
      _ = (rieszDiffusionCoeff γ₂ / dy ^ γ₂) * (grunwaldMatrix N γ₂ *ᵥ fun j' ↦ u (j', i)) j := by
          ring
  constructor <;> intro h <;> linarith

/-- Equivalence between the pointwise 2D backward-Euler Riesz shifted-Grünwald finite-difference
equation across all interior nodes `(j, i) : Fin N × Fin N` and the unscaled Kronecker linear
system `systemMatrixUnscaled N γ₁ γ₂ η₁ η₂ dVec *ᵥ u = dt • fVec + dVec * uPrev`. -/
theorem implicitFiniteDifference_iff_systemMatrixUnscaled_mulVec {N : ℕ} (γ₁ γ₂ : ℝ)
    {dx dy dt : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hdt : 0 < dt)
    (dVec fVec uPrev u : Fin N × Fin N → ℝ) :
    let η₁ : ℝ := rieszDiffusionCoeff γ₁ * (dt / dx ^ γ₁)
    let η₂ : ℝ := rieszDiffusionCoeff γ₂ * (dt / dy ^ γ₂)
    (∀ j i : Fin N, implicitSchemeLHS γ₁ γ₂ dx dy dt dVec uPrev u j i = fVec (j, i)) ↔
      systemMatrixUnscaled N γ₁ γ₂ η₁ η₂ dVec *ᵥ u = dt • fVec + dVec * uPrev := by
  intro η₁ η₂
  rw [implicitFiniteDifference_iff_semiDiscreteMatrix_mulVec γ₁ γ₂ hdx hdy dt dVec fVec uPrev u,
    funext_iff, funext_iff, Prod.forall, Prod.forall]
  refine forall₂_congr fun j i ↦ ?_
  simp only [systemMatrixUnscaled_def, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  have hdt_ne : dt ≠ 0 := hdt.ne'
  constructor <;> intro h
  · have hmul := congrArg (dt * ·) h
    dsimp only [η₁, η₂] at hmul ⊢
    field_simp [hdt_ne] at hmul ⊢
    linarith
  · apply mul_left_cancel₀ hdt_ne
    dsimp only [η₁, η₂] at h ⊢
    field_simp [hdt_ne] at h ⊢
    linarith

/-- **2D backward-Euler + Riesz shifted-Grünwald implicit scheme equivalence**: for
`γ₁ ∈ (1, 2)` and positive step sizes `0 < dx`, `0 < dy`, `0 < dt`, the pointwise finite-difference
scheme across all interior nodes `(j, i) : Fin N × Fin N` is equivalent both to the unscaled
Kronecker system `systemMatrixUnscaled N γ₁ γ₂ η₁ η₂ dVec *ᵥ u = dt • fVec + dVec * uPrev` and to
the normalized Kronecker system
`systemMatrix N γ₁ γ₂ η₁ η₂ dVec *ᵥ u = systemRhs η₁ dt fVec uPrev dVec`. -/
theorem implicitFiniteDifference_iff_systemMatrix_mulVec {N : ℕ} {γ₁ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (γ₂ : ℝ) {dx dy dt : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hdt : 0 < dt) (dVec fVec uPrev u : Fin N × Fin N → ℝ) :
    let η₁ : ℝ := rieszDiffusionCoeff γ₁ * (dt / dx ^ γ₁)
    let η₂ : ℝ := rieszDiffusionCoeff γ₂ * (dt / dy ^ γ₂)
    ((∀ j i : Fin N, implicitSchemeLHS γ₁ γ₂ dx dy dt dVec uPrev u j i = fVec (j, i)) ↔
      systemMatrixUnscaled N γ₁ γ₂ η₁ η₂ dVec *ᵥ u = dt • fVec + dVec * uPrev) ∧
    ((∀ j i : Fin N, implicitSchemeLHS γ₁ γ₂ dx dy dt dVec uPrev u j i = fVec (j, i)) ↔
      systemMatrix N γ₁ γ₂ η₁ η₂ dVec *ᵥ u = systemRhs η₁ dt fVec uPrev dVec) := by
  intro η₁ η₂
  have hunscaled :=
    implicitFiniteDifference_iff_systemMatrixUnscaled_mulVec γ₁ γ₂ hdx hdy hdt dVec fVec uPrev u
  have hη₁_pos : 0 < η₁ :=
    mul_pos (rieszDiffusionCoeff_pos hγ₁) (div_pos hdt (Real.rpow_pos_of_pos hdx γ₁))
  exact ⟨hunscaled, hunscaled.trans
    (systemMatrixUnscaled_mulVec_eq_iff hη₁_pos.ne' dVec fVec uPrev u)⟩

/-- Mesh-parameterized form of `implicitFiniteDifference_iff_systemMatrix_mulVec` on a domain
$(x_L, x_R) \times (y_L, y_R) \times (0, T)$ with spatial partition $N + 1$ and temporal partition
$M > 0$, using `gridStepX`, `gridStepY`, `gridStepT`, `etaX`, and `etaY`. -/
theorem grid_implicitFiniteDifference_iff_systemMatrix_mulVec {xL xR yL yR T γ₁ : ℝ}
    (hx : xL < xR) (hy : yL < yR) (hT : 0 < T) (hγ₁ : γ₁ ∈ Set.Ioo 1 2) (γ₂ : ℝ)
    (N : ℕ) {M : ℕ} (hM : 0 < M) (dVec fVec uPrev u : Fin N × Fin N → ℝ) :
    let dx : ℝ := gridStepX xL xR N
    let dy : ℝ := gridStepY yL yR N
    let dt : ℝ := gridStepT T M
    let η₁ : ℝ := etaX xL xR T γ₁ N M
    let η₂ : ℝ := etaY yL yR T γ₂ N M
    ((∀ j i : Fin N, implicitSchemeLHS γ₁ γ₂ dx dy dt dVec uPrev u j i = fVec (j, i)) ↔
      systemMatrixUnscaled N γ₁ γ₂ η₁ η₂ dVec *ᵥ u = dt • fVec + dVec * uPrev) ∧
    ((∀ j i : Fin N, implicitSchemeLHS γ₁ γ₂ dx dy dt dVec uPrev u j i = fVec (j, i)) ↔
      systemMatrix N γ₁ γ₂ η₁ η₂ dVec *ᵥ u = systemRhs η₁ dt fVec uPrev dVec) := by
  simpa only [etaX_def, etaY_def] using
    implicitFiniteDifference_iff_systemMatrix_mulVec hγ₁ γ₂ (gridStepX_pos hx N)
      (gridStepY_pos hy N) (gridStepT_pos hT hM) dVec fVec uPrev u

end TwoDimensionalImplicitScheme

end Papers.arxiv_2610_27017
