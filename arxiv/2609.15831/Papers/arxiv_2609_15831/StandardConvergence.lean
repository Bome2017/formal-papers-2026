module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario J. Bencomo, Joseph Igot, Emma
   Maltes, "Superconvergence of Centered Finite Difference Approximations", arXiv:2609.15831
   (staged source dated 2026-02-07; published 2026-09-14), https://arxiv.org/abs/2609.15831.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2609_15831.AsymptoticsAndVandermonde
public import Papers.arxiv_2609_15831.CenteredStencil

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Notation and Standard Convergence for Finite Difference Approximations

This module formalizes Section 2.1 of Mario J. Bencomo, Joseph Igot, and Emma Maltes
(`arXiv:2609.15831`, `main.tex`, lines 231–380), together with
Peano-remainder Taylor expansions, polynomial exactness, and `BigTheta` leading-term bridges used
in the superconvergence analysis of Sections 2.2–2.3.

## Main declarations

* **Finite difference approximations and Vandermonde weights**: `Papers.arxiv_2609_15831.fdApprox`
  ,
  `Papers.arxiv_2609_15831.fdApprox_def` , `Papers.arxiv_2609_15831.fdApprox_apply` ,
  `Papers.arxiv_2609_15831.fdApprox_fun_add` ,
  `Papers.arxiv_2609_15831.fdApprox_fun_const_mul` , `Papers.arxiv_2609_15831.scaledWeights` ,
  `Papers.arxiv_2609_15831.scaledWeights_def` ,
  `Papers.arxiv_2609_15831.scaledWeights_apply` ,
  `Papers.arxiv_2609_15831.fdApprox_scaledWeights` ,
  `Papers.arxiv_2609_15831.IsSymmetricCoeffs.scaledWeights` ,
  `Papers.arxiv_2609_15831.IsSkewSymmetricCoeffs.scaledWeights` ,
  `Papers.arxiv_2609_15831.fdApprox_consistency_eq` ,
  `Papers.arxiv_2609_15831.sum_scaledWeights_mul_pow_eq_iff` ,
  `Papers.arxiv_2609_15831.fdWeights` , `Papers.arxiv_2609_15831.fdWeights_def` ,
  `Papers.arxiv_2609_15831.vanderMatrix_mulVec_fdWeights` ,
  `Papers.arxiv_2609_15831.sum_fdWeights_mul_pow`, `Papers.arxiv_2609_15831.fdWeights_unique`,
  `Papers.arxiv_2609_15831.IsCenteredStencil.fdWeights_symmetric_of_even`,
  `Papers.arxiv_2609_15831.IsCenteredStencil.fdWeights_skewSymmetric_of_odd`.
* **Taylor expansions, Peano remainders, and polynomial exactness**:
  `Papers.arxiv_2609_15831.stencil_mem_Ioo_eventually` ,
  `Papers.arxiv_2609_15831.stencil_mem_Icc_eventually` ,
  `Papers.arxiv_2609_15831.taylor_lagrange_shifted` ,
  `Papers.arxiv_2609_15831.fdApprox_taylor_lagrange_eq` ,
  `Papers.arxiv_2609_15831.fdApprox_scaledWeights_taylor_lagrange_eq`,
  `Papers.arxiv_2609_15831.fdApprox_taylor_sum_isLittleO`,
  `Papers.arxiv_2609_15831.fdApprox_scaledWeights_error_leading_isLittleO`,
  `Papers.arxiv_2609_15831.fdApprox_scaledWeights_error_isBigO`,
  `Papers.arxiv_2609_15831.fdApprox_fdWeights_error_isTheta_of_moment_ne_zero`,
  `Papers.arxiv_2609_15831.fdApprox_fdWeights_error_isTheta_succ_of_moments`,
  `Papers.arxiv_2609_15831.fdApprox_fdWeights_pow_eq` ,
  `Papers.arxiv_2609_15831.fdApprox_fdWeights_polynomial_eq` .
* **Standard convergence theorem and Lagrange remainder**:
  `Papers.arxiv_2609_15831.standard_convergence_weights_unique`,
  `Papers.arxiv_2609_15831.standard_convergence_weights_unique_of_deriv_ne_zero`,
  `Papers.arxiv_2609_15831.fdApprox_scaledWeights_isBigO_iff_eq_fdWeights` ,
  `Papers.arxiv_2609_15831.standard_convergence` ,
  `Papers.arxiv_2609_15831.standard_convergence_lagrange_eq` ,
  `Papers.arxiv_2609_15831.standard_convergence_lagrange_bound` ,
  `Papers.arxiv_2609_15831.standard_convergence_nonunique_fixed_fn`.

## Source correspondence

Anchored to `main.tex`, Section 2.1 (lines 231–380):

* : `Papers.arxiv_2609_15831.fdApprox`
* : `Papers.arxiv_2609_15831.scaledWeights`
* : `Papers.arxiv_2609_15831.fdApprox_consistency_eq`,
  `Papers.arxiv_2609_15831.sum_scaledWeights_mul_pow_eq_iff`
*  : `Papers.arxiv_2609_15831.fdWeights` ,
  `Papers.arxiv_2609_15831.vanderMatrix_mulVec_fdWeights` ,
  `Papers.arxiv_2609_15831.sum_fdWeights_mul_pow`, `Papers.arxiv_2609_15831.fdWeights_unique`
* : `Papers.arxiv_2609_15831.taylor_lagrange_shifted`
* : `Papers.arxiv_2609_15831.fdApprox_taylor_lagrange_eq`
* : `Papers.arxiv_2609_15831.fdApprox_scaledWeights_taylor_lagrange_eq`
* : `Papers.arxiv_2609_15831.standard_convergence_weights_unique`,
  `Papers.arxiv_2609_15831.fdApprox_scaledWeights_isBigO_iff_eq_fdWeights` ,
  `Papers.arxiv_2609_15831.standard_convergence`
*  and compact-subinterval bound:
  `Papers.arxiv_2609_15831.standard_convergence_lagrange_eq` ,
  `Papers.arxiv_2609_15831.standard_convergence_lagrange_bound`

## Formalization Notes

None recorded here; `Papers.arxiv_2609_15831.standard_convergence_nonunique_fixed_fn` records the
structural
observation that fixing a single smooth function `f` (even with `iteratedDeriv k f x₀ ≠ 0`) does
not uniquely determine `cTilde` when `2 ≤ N`.
-/

@[expose] public section

open Asymptotics Filter
open scoped Matrix Nat Polynomial Topology

namespace Papers.arxiv_2609_15831

section Definitions

/-- The `N`-point finite difference approximation `∑ n, c n * f (x₀ + a n * h)` to the `k`-th
derivative `f^{(k)}(x₀)` using weights `c`, fundamental stencil `a`, and step size `h`. -/
def fdApprox {N : ℕ} (c a : Fin N → ℝ) (f : ℝ → ℝ) (x₀ h : ℝ) : ℝ :=
  ∑ n : Fin N, c n * f (x₀ + a n * h)

/-- Definitional equality for `Papers.arxiv_2609_15831.fdApprox`. -/
theorem fdApprox_def {N : ℕ} (c a : Fin N → ℝ) (f : ℝ → ℝ) (x₀ h : ℝ) :
    fdApprox c a f x₀ h = ∑ n : Fin N, c n * f (x₀ + a n * h) := rfl

/-- Evaluation of `Papers.arxiv_2609_15831.fdApprox`. -/
@[simp, grind =]
theorem fdApprox_apply {N : ℕ} (c a : Fin N → ℝ) (f : ℝ → ℝ) (x₀ h : ℝ) :
    fdApprox c a f x₀ h = ∑ n : Fin N, c n * f (x₀ + a n * h) := rfl

/-- Additivity of `fdApprox` in the sampled function. -/
theorem fdApprox_fun_add {N : ℕ} (c a : Fin N → ℝ) (f g : ℝ → ℝ) (x₀ h : ℝ) :
    fdApprox c a (fun x ↦ f x + g x) x₀ h = fdApprox c a f x₀ h + fdApprox c a g x₀ h := by
  simp only [fdApprox_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `fdApprox` in the sampled function. -/
theorem fdApprox_fun_const_mul {N : ℕ} (c a : Fin N → ℝ) (s : ℝ) (f : ℝ → ℝ) (x₀ h : ℝ) :
    fdApprox c a (fun x ↦ s * f x) x₀ h = s * fdApprox c a f x₀ h := by
  simp only [fdApprox_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Stencil-size rescaled finite difference weights `c_n = cTilde n * (k! / h^k)`. -/
noncomputable def scaledWeights {N : ℕ} (k : ℕ) (cTilde : Fin N → ℝ) (h : ℝ) : Fin N → ℝ :=
  fun n ↦ cTilde n * ((k.factorial : ℝ) / h ^ k)

/-- Definitional equality for `Papers.arxiv_2609_15831.scaledWeights`. -/
theorem scaledWeights_def {N : ℕ} (k : ℕ) (cTilde : Fin N → ℝ) (h : ℝ) :
    scaledWeights k cTilde h = fun n ↦ cTilde n * ((k.factorial : ℝ) / h ^ k) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2609_15831.scaledWeights`. -/
@[simp, grind =]
theorem scaledWeights_apply {N : ℕ} (k : ℕ) (cTilde : Fin N → ℝ) (h : ℝ) (n : Fin N) :
    scaledWeights k cTilde h n = cTilde n * ((k.factorial : ℝ) / h ^ k) := rfl

/-- Factoring the step-size scale `(k! / h^k)` out of `fdApprox (scaledWeights k cTilde h)`. -/
theorem fdApprox_scaledWeights {N : ℕ} (k : ℕ) (cTilde a : Fin N → ℝ) (f : ℝ → ℝ) (x₀ h : ℝ) :
    fdApprox (scaledWeights k cTilde h) a f x₀ h =
      ((k.factorial : ℝ) / h ^ k) * fdApprox cTilde a f x₀ h := by
  simp only [fdApprox_apply, scaledWeights_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Rescaling preserves symmetry of finite-difference coefficients. -/
theorem IsSymmetricCoeffs.scaledWeights {N : ℕ} {cTilde : Fin N → ℝ}
    (hc : IsSymmetricCoeffs cTilde) (k : ℕ) (h : ℝ) :
    IsSymmetricCoeffs (scaledWeights k cTilde h) :=
  isSymmetricCoeffs_iff.mpr fun i ↦ by
    simp only [scaledWeights_apply, isSymmetricCoeffs_rev hc i]

/-- Rescaling preserves skew-symmetry of finite-difference coefficients. -/
theorem IsSkewSymmetricCoeffs.scaledWeights {N : ℕ} {cTilde : Fin N → ℝ}
    (hc : IsSkewSymmetricCoeffs cTilde) (k : ℕ) (h : ℝ) :
    IsSkewSymmetricCoeffs (scaledWeights k cTilde h) :=
  isSkewSymmetricCoeffs_iff.mpr fun i ↦ by
    simp only [scaledWeights_apply, isSkewSymmetricCoeffs_rev hc i, neg_mul]

/-- Algebraic simplification of the consistency expression `(h^k / k!) * ∑ n, c_n a_n^k - 1`
when `c = scaledWeights k cTilde h` and `h ≠ 0`. -/
theorem fdApprox_consistency_eq {N k : ℕ} (cTilde a : Fin N → ℝ) {h : ℝ} (hh : h ≠ 0) :
    (h ^ k / (k.factorial : ℝ)) * (∑ n : Fin N, scaledWeights k cTilde h n * a n ^ k) - 1 =
      ∑ n : Fin N, cTilde n * a n ^ k - 1 := by
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hh_ne : h ^ k ≠ 0 := pow_ne_zero k hh
  simp only [scaledWeights_apply]
  have hsum :
      ∑ n : Fin N, cTilde n * ((k.factorial : ℝ) / h ^ k) * a n ^ k =
        ((k.factorial : ℝ) / h ^ k) * ∑ n : Fin N, cTilde n * a n ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [hsum, ← mul_assoc, div_mul_div_cancel₀ hk_ne, div_self hh_ne, one_mul]

/-- For nonzero step size `h ≠ 0`, the consistency condition for `scaledWeights k cTilde h` holds
if and only if `∑ n, cTilde n * a n ^ k = 1`. -/
theorem sum_scaledWeights_mul_pow_eq_iff {N k : ℕ} (cTilde a : Fin N → ℝ) {h : ℝ} (hh : h ≠ 0) :
    (h ^ k / (k.factorial : ℝ)) * (∑ n : Fin N, scaledWeights k cTilde h n * a n ^ k) - 1 = 0 ↔
      ∑ n : Fin N, cTilde n * a n ^ k = 1 := by
  rw [fdApprox_consistency_eq cTilde a hh, sub_eq_zero]

/-- The canonical stencil-size-independent finite difference weights solving
`vanderMatrix a *ᵥ cTilde = Pi.single ⟨k, hk⟩ 1`. -/
noncomputable def fdWeights {N k : ℕ} (hk : k < N) (a : Fin N → ℝ) : Fin N → ℝ :=
  (vanderMatrix a)⁻¹ *ᵥ Pi.single ⟨k, hk⟩ 1

/-- Definitional equality for `Papers.arxiv_2609_15831.fdWeights`. -/
theorem fdWeights_def {N k : ℕ} (hk : k < N) (a : Fin N → ℝ) :
    fdWeights hk a = (vanderMatrix a)⁻¹ *ᵥ Pi.single ⟨k, hk⟩ 1 := rfl

/-- When `a : Fin N → ℝ` is injective, `fdWeights hk a` solves the square Vandermonde system
`vanderMatrix a *ᵥ w = Pi.single ⟨k, hk⟩ 1`. -/
theorem vanderMatrix_mulVec_fdWeights {N k : ℕ} {hk : k < N} {a : Fin N → ℝ}
    (ha : Function.Injective a) :
    vanderMatrix a *ᵥ fdWeights hk a = Pi.single ⟨k, hk⟩ 1 := by
  have hunit : IsUnit (vanderMatrix a).det :=
    (Matrix.isUnit_iff_isUnit_det (vanderMatrix a)).mp (isUnit_vanderMatrix_iff.mpr ha)
  rw [fdWeights_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (vanderMatrix a) hunit,
    Matrix.one_mulVec]

/-- Moment identities satisfied by `fdWeights hk a` on an injective stencil `a`: for every
`m : Fin N`, `∑ n, fdWeights hk a n * a n ^ (m : ℕ)` equals `1` if `m.1 = k` and `0` otherwise. -/
theorem sum_fdWeights_mul_pow {N k : ℕ} {hk : k < N} {a : Fin N → ℝ} (ha : Function.Injective a)
    (m : Fin N) :
    ∑ n : Fin N, fdWeights hk a n * a n ^ (m : ℕ) = if m.1 = k then 1 else 0 := by
  have hm := congrFun (vanderMatrix_mulVec_fdWeights ha (hk := hk)) m
  have hleft :
      (vanderMatrix a *ᵥ fdWeights hk a) m = ∑ n : Fin N, fdWeights hk a n * a n ^ (m : ℕ) := by
    simp only [Matrix.mulVec, dotProduct, vanderMatrix_apply, mul_comm]
  have hright : (Pi.single ⟨k, hk⟩ (1 : ℝ) : Fin N → ℝ) m = if m.1 = k then 1 else 0 := by
    by_cases hmk : m.1 = k
    · have hm_eq : m = ⟨k, hk⟩ := Fin.ext hmk
      rw [ite_eq_left hmk, hm_eq, Pi.single_eq_same]
    · have hm_ne : m ≠ ⟨k, hk⟩ := fun heq ↦ hmk (congrArg Fin.val heq)
      rw [Pi.single_eq_of_ne hm_ne, ite_eq_right hmk]
  rw [← hleft, ← hright]
  exact hm

/-- Uniqueness of the solution to `vanderMatrix a *ᵥ cTilde = Pi.single ⟨k, hk⟩ 1` for an
injective fundamental stencil `a`. -/
theorem fdWeights_unique {N k : ℕ} {hk : k < N} {a cTilde : Fin N → ℝ}
    (ha : Function.Injective a) (hc : vanderMatrix a *ᵥ cTilde = Pi.single ⟨k, hk⟩ 1) :
    cTilde = fdWeights hk a := by
  have hdet : (vanderMatrix a).det ≠ 0 := vanderMatrix_det_ne_zero_iff.mpr ha
  have hdiff : vanderMatrix a *ᵥ (cTilde - fdWeights hk a) = 0 := by
    rw [Matrix.mulVec_sub, hc, vanderMatrix_mulVec_fdWeights ha, sub_self]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hdet hdiff)

/-- For a centered, injective stencil `a`, the canonical finite difference weights `fdWeights hk a`
for an even-order derivative `k` are symmetric. -/
theorem IsCenteredStencil.fdWeights_symmetric_of_even {N k : ℕ} (hk : k < N) {a : Fin N → ℝ}
    (ha_cent : IsCenteredStencil a) (ha_inj : Function.Injective a) (hk_even : Even k) :
    IsSymmetricCoeffs (fdWeights hk a) := by
  let w : Fin N → ℝ := fun n ↦ fdWeights hk a n.rev
  have hw : vanderMatrix a *ᵥ w = Pi.single ⟨k, hk⟩ 1 := by
    ext m
    have hmul :
        (vanderMatrix a *ᵥ w) m =
          (-1 : ℝ) ^ (m : ℕ) * ∑ n : Fin N, fdWeights hk a n * a n ^ (m : ℕ) := by
      simp only [Matrix.mulVec, dotProduct, vanderMatrix_apply]
      have hrev :
          (∑ n : Fin N, a n ^ (m : ℕ) * w n) =
            ∑ n : Fin N, a n.rev ^ (m : ℕ) * fdWeights hk a n := by
        refine Fintype.sum_equiv Fin.revPerm _ _ fun n ↦ ?_
        simp [w]
      rw [hrev, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [isCenteredStencil_rev ha_cent n, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hmul, sum_fdWeights_mul_pow ha_inj m]
    by_cases hmk : m.1 = k
    · have hm_eq : m = ⟨k, hk⟩ := Fin.ext hmk
      rw [ite_eq_left hmk, hm_eq, Pi.single_eq_same]
      simp [hk_even.neg_one_pow]
    · have hm_ne : m ≠ ⟨k, hk⟩ := fun heq ↦ hmk (congrArg Fin.val heq)
      rw [Pi.single_eq_of_ne hm_ne, ite_eq_right hmk, mul_zero]
  have hw_eq : w = fdWeights hk a := fdWeights_unique ha_inj hw
  exact isSymmetricCoeffs_iff.mpr fun i ↦ congrFun hw_eq i

/-- For a centered, injective stencil `a`, the canonical finite difference weights `fdWeights hk a`
for an odd-order derivative `k` are skew-symmetric. -/
theorem IsCenteredStencil.fdWeights_skewSymmetric_of_odd {N k : ℕ} (hk : k < N) {a : Fin N → ℝ}
    (ha_cent : IsCenteredStencil a) (ha_inj : Function.Injective a) (hk_odd : Odd k) :
    IsSkewSymmetricCoeffs (fdWeights hk a) := by
  let w : Fin N → ℝ := fun n ↦ -(fdWeights hk a n.rev)
  have hw : vanderMatrix a *ᵥ w = Pi.single ⟨k, hk⟩ 1 := by
    ext m
    have hmul :
        (vanderMatrix a *ᵥ w) m =
          -((-1 : ℝ) ^ (m : ℕ) * ∑ n : Fin N, fdWeights hk a n * a n ^ (m : ℕ)) := by
      simp only [Matrix.mulVec, dotProduct, vanderMatrix_apply]
      have hrev :
          (∑ n : Fin N, a n ^ (m : ℕ) * w n) =
            ∑ n : Fin N, -(a n.rev ^ (m : ℕ) * fdWeights hk a n) := by
        refine Fintype.sum_equiv Fin.revPerm _ _ fun n ↦ ?_
        simp [w]
      rw [hrev, Finset.sum_neg_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [isCenteredStencil_rev ha_cent n, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hmul, sum_fdWeights_mul_pow ha_inj m]
    by_cases hmk : m.1 = k
    · have hm_eq : m = ⟨k, hk⟩ := Fin.ext hmk
      rw [ite_eq_left hmk, hm_eq, Pi.single_eq_same]
      simp [hk_odd.neg_one_pow]
    · have hm_ne : m ≠ ⟨k, hk⟩ := fun heq ↦ hmk (congrArg Fin.val heq)
      rw [Pi.single_eq_of_ne hm_ne, ite_eq_right hmk, mul_zero, neg_zero]
  have hw_eq : w = fdWeights hk a := fdWeights_unique ha_inj hw
  exact isSkewSymmetricCoeffs_iff.mpr fun i ↦ by
    have hi := congrFun hw_eq i
    dsimp only [w] at hi
    linarith

end Definitions

section TaylorAndExactness

/-- For any `x₀ ∈ (a₀, b₀)` and finite fundamental stencil `a : Fin N → ℝ`, all stencil nodes
`x₀ + a n * h` lie in `(a₀, b₀)` for sufficiently small `h > 0`. -/
theorem stencil_mem_Ioo_eventually {N : ℕ} {a₀ b₀ x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a₀ b₀)
    (a : Fin N → ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n : Fin N, x₀ + a n * h ∈ Set.Ioo a₀ b₀ := by
  rw [Filter.eventually_all]
  intro n
  have hcont : ContinuousAt (fun h : ℝ ↦ x₀ + a n * h) 0 := by fun_prop
  have hmem : Set.Ioo a₀ b₀ ∈ 𝓝 (x₀ + a n * 0) := by
    rw [mul_zero, add_zero]
    exact isOpen_Ioo.mem_nhds hx₀
  exact nhdsWithin_le_nhds (hcont.preimage_mem_nhds hmem)

/-- For any `x₀ ∈ (a₁, b₁)` and finite fundamental stencil `a : Fin N → ℝ`, all stencil nodes
`x₀ + a n * h` lie in `[a₁, b₁]` for sufficiently small `h > 0`. -/
theorem stencil_mem_Icc_eventually {N : ℕ} {a₁ b₁ x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a₁ b₁)
    (a : Fin N → ℝ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n : Fin N, x₀ + a n * h ∈ Set.Icc a₁ b₁ :=
  (stencil_mem_Ioo_eventually hx₀ a).mono fun _ hn n ↦ Set.Ioo_subset_Icc_self (hn n)

private lemma uIcc_subset_Ioo_of_mem {a₀ b₀ x y : ℝ}
    (hx : x ∈ Set.Ioo a₀ b₀) (hy : y ∈ Set.Ioo a₀ b₀) :
    Set.uIcc x y ⊆ Set.Ioo a₀ b₀ := by
  intro z hz
  exact ⟨lt_of_lt_of_le (lt_min hx.1 hy.1) hz.1, lt_of_le_of_lt hz.2 (max_lt hx.2 hy.2)⟩

private lemma taylorWithinEval_Ioo_eq {M : ℕ} {f : ℝ → ℝ} {a₀ b₀ x₀ y : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a₀ b₀) :
    taylorWithinEval f M (Set.Ioo a₀ b₀) x₀ y =
      ∑ m ∈ Finset.range (M + 1),
        ((m.factorial : ℝ)⁻¹ * (y - x₀) ^ m) * iteratedDeriv m f x₀ := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, iteratedDerivWithin_of_isOpen isOpen_Ioo hx₀]

/-- Degree-`(N - 1)` Taylor expansion with Lagrange remainder centered at `x₀ ∈ (a₀, b₀)` for
the shifted node `x₀ + a * h ∈ (a₀, b₀)`. -/
theorem taylor_lagrange_shifted {N : ℕ} (hN : 1 ≤ N) {f : ℝ → ℝ} {a₀ b₀ x₀ a h : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a₀ b₀) (hf : ContDiffOn ℝ N f (Set.Ioo a₀ b₀))
    (hx : x₀ + a * h ∈ Set.Ioo a₀ b₀) :
    ∃ ξ ∈ Set.uIcc x₀ (x₀ + a * h),
      f (x₀ + a * h) =
        (∑ m ∈ Finset.range N, iteratedDeriv m f x₀ * ((a * h) ^ m / (m.factorial : ℝ))) +
          iteratedDeriv N f ξ * ((a * h) ^ N / (N.factorial : ℝ)) := by
  obtain ⟨K, hNK⟩ := Nat.exists_eq_add_of_le' hN
  subst hNK
  by_cases hzero : a * h = 0
  · refine ⟨x₀, Set.left_mem_uIcc, ?_⟩
    have hx_eq : x₀ + a * h = x₀ := by rw [hzero, add_zero]
    rw [hx_eq, hzero, zero_pow (Nat.succ_ne_zero K), zero_div, mul_zero, add_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0
      rw [zero_pow hm0, zero_div, mul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos K)) h0
  · have hne : x₀ ≠ x₀ + a * h := fun heq ↦ hzero (by linarith)
    have huIcc : Set.uIcc x₀ (x₀ + a * h) ⊆ Set.Ioo a₀ b₀ := uIcc_subset_Ioo_of_mem hx₀ hx
    have hf_uIcc : ContDiffOn ℝ (K + 1) f (Set.uIcc x₀ (x₀ + a * h)) := by
      simpa using hf.mono huIcc
    obtain ⟨ξ, hξ_uIoo, hξ_eq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv hne hf_uIcc
    refine ⟨ξ, Set.uIoo_subset_uIcc_self hξ_uIoo, ?_⟩
    have hsub : x₀ + a * h - x₀ = a * h := by ring
    have htay :
        taylorWithinEval f K (Set.uIcc x₀ (x₀ + a * h)) x₀ (x₀ + a * h) =
          ∑ m ∈ Finset.range (K + 1),
            iteratedDeriv m f x₀ * ((a * h) ^ m / (m.factorial : ℝ)) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hcd : ContDiffAt ℝ m f x₀ :=
        (hf.contDiffAt (isOpen_Ioo.mem_nhds hx₀)).of_le
          (by exact_mod_cast (Finset.mem_range.mp hm).le)
      have hderiv :
          iteratedDerivWithin m f (Set.uIcc x₀ (x₀ + a * h)) x₀ = iteratedDeriv m f x₀ :=
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hcd Set.left_mem_uIcc
      rw [hderiv, hsub, smul_eq_mul]
      ring
    rw [hsub] at hξ_eq
    have hadd := eq_add_of_sub_eq hξ_eq
    rw [hadd, htay, mul_div_assoc]
    ring

/-- Exact Lagrange-form Taylor expansion of the finite difference error
`fdApprox c a f x₀ h - iteratedDeriv k f x₀` for arbitrary weights `c`. -/
theorem fdApprox_taylor_lagrange_eq {N k : ℕ} (hk : k < N) {c a : Fin N → ℝ} {f : ℝ → ℝ}
    {a₀ b₀ x₀ h : ℝ} (hx₀ : x₀ ∈ Set.Ioo a₀ b₀) (hf : ContDiffOn ℝ N f (Set.Ioo a₀ b₀))
    (hmem : ∀ n : Fin N, x₀ + a n * h ∈ Set.Ioo a₀ b₀) :
    ∃ ξ : Fin N → ℝ, (∀ n : Fin N, ξ n ∈ Set.uIcc x₀ (x₀ + a n * h)) ∧
      fdApprox c a f x₀ h - iteratedDeriv k f x₀ =
        iteratedDeriv k f x₀ *
            ((h ^ k / (k.factorial : ℝ)) * (∑ n : Fin N, c n * a n ^ k) - 1) +
          (∑ m ∈ (Finset.range N).erase k,
            iteratedDeriv m f x₀ * (h ^ m / (m.factorial : ℝ)) *
              (∑ n : Fin N, c n * a n ^ m)) +
          (h ^ N / (N.factorial : ℝ)) *
            ∑ n : Fin N, iteratedDeriv N f (ξ n) * c n * a n ^ N := by
  classical
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
  have hex :
      ∀ n : Fin N,
        ∃ ξn ∈ Set.uIcc x₀ (x₀ + a n * h),
          f (x₀ + a n * h) =
            (∑ m ∈ Finset.range N,
              iteratedDeriv m f x₀ * ((a n * h) ^ m / (m.factorial : ℝ))) +
              iteratedDeriv N f ξn * ((a n * h) ^ N / (N.factorial : ℝ)) :=
    fun n ↦ taylor_lagrange_shifted hN hx₀ hf (hmem n)
  choose ξ hξ_mem hξ_eq using hex
  refine ⟨ξ, hξ_mem, ?_⟩
  have hfd :
      fdApprox c a f x₀ h =
        (∑ m ∈ Finset.range N,
          iteratedDeriv m f x₀ * (h ^ m / (m.factorial : ℝ)) *
            (∑ n : Fin N, c n * a n ^ m)) +
          (h ^ N / (N.factorial : ℝ)) *
            ∑ n : Fin N, iteratedDeriv N f (ξ n) * c n * a n ^ N := by
    simp only [fdApprox_apply]
    have hsplit :
        (∑ n : Fin N, c n * f (x₀ + a n * h)) =
          (∑ n : Fin N,
            c n * ∑ m ∈ Finset.range N,
              iteratedDeriv m f x₀ * ((a n * h) ^ m / (m.factorial : ℝ))) +
            ∑ n : Fin N,
              c n * (iteratedDeriv N f (ξ n) * ((a n * h) ^ N / (N.factorial : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hξ_eq n, mul_add]
    rw [hsplit]
    congr 1
    · have hswap :
          (∑ n : Fin N,
            c n * ∑ m ∈ Finset.range N,
              iteratedDeriv m f x₀ * ((a n * h) ^ m / (m.factorial : ℝ))) =
            ∑ m ∈ Finset.range N, ∑ n : Fin N,
              c n * (iteratedDeriv m f x₀ * ((a n * h) ^ m / (m.factorial : ℝ))) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_pow]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_pow]
      ring
  have hsplit_k :
      (∑ m ∈ Finset.range N,
        iteratedDeriv m f x₀ * (h ^ m / (m.factorial : ℝ)) *
          (∑ n : Fin N, c n * a n ^ m)) =
        iteratedDeriv k f x₀ * (h ^ k / (k.factorial : ℝ)) *
          (∑ n : Fin N, c n * a n ^ k) +
          ∑ m ∈ (Finset.range N).erase k,
            iteratedDeriv m f x₀ * (h ^ m / (m.factorial : ℝ)) *
              (∑ n : Fin N, c n * a n ^ m) :=
    (Finset.add_sum_erase (Finset.range N)
      (fun m ↦ iteratedDeriv m f x₀ * (h ^ m / (m.factorial : ℝ)) *
        (∑ n : Fin N, c n * a n ^ m))
      (Finset.mem_range.mpr hk)).symm
  rw [hfd, hsplit_k]
  ring

/-- Exact Lagrange-form Taylor expansion of the finite difference error in terms of the
rescaled stencil-size-independent weights `cTilde` for `h ≠ 0`. -/
theorem fdApprox_scaledWeights_taylor_lagrange_eq {N k : ℕ} (hk : k < N)
    {cTilde a : Fin N → ℝ} {f : ℝ → ℝ} {a₀ b₀ x₀ h : ℝ} (hh : h ≠ 0)
    (hx₀ : x₀ ∈ Set.Ioo a₀ b₀) (hf : ContDiffOn ℝ N f (Set.Ioo a₀ b₀))
    (hmem : ∀ n : Fin N, x₀ + a n * h ∈ Set.Ioo a₀ b₀) :
    ∃ ξ : Fin N → ℝ, (∀ n : Fin N, ξ n ∈ Set.uIcc x₀ (x₀ + a n * h)) ∧
      fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀ =
        iteratedDeriv k f x₀ * (∑ n : Fin N, cTilde n * a n ^ k - 1) +
          (∑ m ∈ (Finset.range N).erase k,
            iteratedDeriv m f x₀ * ((k.factorial : ℝ) / (m.factorial : ℝ)) *
              (∑ n : Fin N, cTilde n * a n ^ m) * h ^ ((m : ℤ) - k)) +
          (h ^ (N - k) * (k.factorial : ℝ) / (N.factorial : ℝ)) *
            ∑ n : Fin N, iteratedDeriv N f (ξ n) * cTilde n * a n ^ N := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    fdApprox_taylor_lagrange_eq hk (c := scaledWeights k cTilde h) hx₀ hf hmem
  refine ⟨ξ, hξ_mem, ?_⟩
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hh_pow_k : h ^ k ≠ 0 := pow_ne_zero k hh
  rw [hξ_eq, fdApprox_consistency_eq cTilde a hh]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsum :
        ∑ n : Fin N, scaledWeights k cTilde h n * a n ^ m =
          ((k.factorial : ℝ) / h ^ k) * ∑ n : Fin N, cTilde n * a n ^ m := by
      simp only [scaledWeights_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    have hpow : h ^ m / h ^ k = h ^ ((m : ℤ) - k) := by
      rw [zpow_sub₀ hh, zpow_natCast, zpow_natCast]
    rw [hsum]
    calc
      iteratedDeriv m f x₀ * (h ^ m / (m.factorial : ℝ)) *
          (((k.factorial : ℝ) / h ^ k) * ∑ n : Fin N, cTilde n * a n ^ m)
          = iteratedDeriv m f x₀ * ((k.factorial : ℝ) / (m.factorial : ℝ)) *
              (∑ n : Fin N, cTilde n * a n ^ m) * (h ^ m / h ^ k) := by ring
      _ = iteratedDeriv m f x₀ * ((k.factorial : ℝ) / (m.factorial : ℝ)) *
            (∑ n : Fin N, cTilde n * a n ^ m) * h ^ ((m : ℤ) - k) := by rw [hpow]
  · have hsumN :
        ∑ n : Fin N, iteratedDeriv N f (ξ n) * scaledWeights k cTilde h n * a n ^ N =
          ((k.factorial : ℝ) / h ^ k) *
            ∑ n : Fin N, iteratedDeriv N f (ξ n) * cTilde n * a n ^ N := by
      simp only [scaledWeights_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    have hpowN : h ^ N / h ^ k = h ^ (N - k) := by
      have hkN : N = (N - k) + k := (Nat.sub_add_cancel hk.le).symm
      conv_lhs => rw [hkN]
      rw [pow_add, mul_div_cancel_right₀ _ hh_pow_k]
    rw [hsumN]
    calc
      (h ^ N / (N.factorial : ℝ)) *
          (((k.factorial : ℝ) / h ^ k) *
            ∑ n : Fin N, iteratedDeriv N f (ξ n) * cTilde n * a n ^ N)
          = ((h ^ N / h ^ k) * (k.factorial : ℝ) / (N.factorial : ℝ)) *
              ∑ n : Fin N, iteratedDeriv N f (ξ n) * cTilde n * a n ^ N := by ring
      _ = (h ^ (N - k) * (k.factorial : ℝ) / (N.factorial : ℝ)) *
            ∑ n : Fin N, iteratedDeriv N f (ξ n) * cTilde n * a n ^ N := by rw [hpowN]

/-- `M`-order Peano-remainder Taylor expansion of `fdApprox (scaledWeights k cTilde h)` around
`x₀ ∈ (a₀, b₀)` as `h → 0⁺`. -/
theorem fdApprox_taylor_sum_isLittleO {N M : ℕ} (f : ℝ → ℝ) {a₀ b₀ x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a₀ b₀) (hf : ContDiffOn ℝ M f (Set.Ioo a₀ b₀))
    (a cTilde : Fin N → ℝ) (k : ℕ) :
    (fun h : ℝ ↦
      fdApprox (scaledWeights k cTilde h) a f x₀ h -
        ∑ m ∈ Finset.range (M + 1),
          (iteratedDeriv m f x₀ * ((k.factorial : ℝ) / (m.factorial : ℝ)) *
            (∑ n : Fin N, cTilde n * a n ^ m)) * h ^ ((m : ℤ) - k))
      =o[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ ((M : ℤ) - k)) := by
  have htay := taylor_isLittleO (convex_Ioo a₀ b₀) hx₀ hf
  have hterm :
      ∀ n : Fin N,
        (fun h : ℝ ↦
          cTilde n * (f (x₀ + a n * h) - taylorWithinEval f M (Set.Ioo a₀ b₀) x₀ (x₀ + a n * h)))
          =o[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ M) := by
    intro n
    have htend_Ioo : ∀ᶠ h in 𝓝[>] (0 : ℝ), x₀ + a n * h ∈ Set.Ioo a₀ b₀ := by
      filter_upwards [stencil_mem_Ioo_eventually hx₀ a] with h hn
      exact hn n
    have htend : Tendsto (fun h : ℝ ↦ x₀ + a n * h) (𝓝[>] (0 : ℝ)) (𝓝[Set.Ioo a₀ b₀] x₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, htend_Ioo⟩
      have hcont : ContinuousAt (fun h : ℝ ↦ x₀ + a n * h) 0 := by fun_prop
      have hlim : Tendsto (fun h : ℝ ↦ x₀ + a n * h) (𝓝[>] (0 : ℝ)) (𝓝 (x₀ + a n * 0)) :=
        hcont.continuousWithinAt
      simpa using hlim
    have hcomp_raw := htay.comp_tendsto htend
    have hcomp :
        (fun h : ℝ ↦
          f (x₀ + a n * h) - taylorWithinEval f M (Set.Ioo a₀ b₀) x₀ (x₀ + a n * h))
          =o[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ (a n * h) ^ M) := by
      simpa only [Function.comp_def, add_sub_cancel_left] using hcomp_raw
    have hconst : (fun h : ℝ ↦ (a n * h) ^ M) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ M) := by
      simp_rw [mul_pow]
      exact (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ M) (𝓝[>] (0 : ℝ))).const_mul_left (a n ^ M)
    exact (hcomp.trans_isBigO hconst).const_mul_left (cTilde n)
  have hsum_rem :
      (fun h : ℝ ↦
        ∑ n : Fin N,
          cTilde n * (f (x₀ + a n * h) - taylorWithinEval f M (Set.Ioo a₀ b₀) x₀ (x₀ + a n * h)))
        =o[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ M) :=
    Asymptotics.IsLittleO.fun_sum fun n _ ↦ hterm n
  have hmul_o :
      (fun h : ℝ ↦
        ((k.factorial : ℝ) / h ^ k) *
          ∑ n : Fin N,
            cTilde n *
              (f (x₀ + a n * h) - taylorWithinEval f M (Set.Ioo a₀ b₀) x₀ (x₀ + a n * h)))
        =o[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ ((k.factorial : ℝ) / h ^ k) * h ^ M) :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ (k.factorial : ℝ) / h ^ k) (𝓝[>] (0 : ℝ))).mul_isLittleO
      hsum_rem
  have hrhs_O :
      (fun h : ℝ ↦ ((k.factorial : ℝ) / h ^ k) * h ^ M)
        =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ ((M : ℤ) - k)) := by
    refine Asymptotics.IsBigO.of_bound (k.factorial : ℝ) ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have hpow : ((k.factorial : ℝ) / h ^ k) * h ^ M = (k.factorial : ℝ) * h ^ ((M : ℤ) - k) := by
      rw [zpow_sub₀ hh.ne', zpow_natCast, zpow_natCast]
      ring
    rw [hpow, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k.factorial),
      Real.norm_eq_abs]
  refine (hmul_o.trans_isBigO hrhs_O).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  have hdiff_eq :
      (∑ n : Fin N,
        cTilde n * (f (x₀ + a n * h) - taylorWithinEval f M (Set.Ioo a₀ b₀) x₀ (x₀ + a n * h))) =
        fdApprox cTilde a f x₀ h -
          ∑ m ∈ Finset.range (M + 1),
            (iteratedDeriv m f x₀ * ((m.factorial : ℝ)⁻¹ * h ^ m)) *
              (∑ n : Fin N, cTilde n * a n ^ m) := by
    simp only [mul_sub, Finset.sum_sub_distrib, fdApprox_apply]
    congr 1
    have htay_sum :
        (∑ n : Fin N, cTilde n * taylorWithinEval f M (Set.Ioo a₀ b₀) x₀ (x₀ + a n * h)) =
          ∑ n : Fin N, ∑ m ∈ Finset.range (M + 1),
            cTilde n * (((m.factorial : ℝ)⁻¹ * (a n * h) ^ m) * iteratedDeriv m f x₀) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [taylorWithinEval_Ioo_eq hx₀, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsub : x₀ + a n * h - x₀ = a n * h := by ring
      rw [hsub]
    rw [htay_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hdiff_eq, mul_sub, ← fdApprox_scaledWeights k cTilde a f x₀ h]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hzpow : h ^ ((m : ℤ) - k) = h ^ m / h ^ k := by
    rw [zpow_sub₀ hh.ne', zpow_natCast, zpow_natCast]
  rw [hzpow]
  ring

/-- Higher-order Peano expansion of the finite difference error using `fdWeights hk a` for any
order `M ≥ N`: all terms with `m < N` cancel except `-iteratedDeriv k f x₀`, leaving the
residual sum over `m ∈ Finset.Ico N (M + 1)` up to `o(h ^ (M - k))`. -/
theorem fdApprox_scaledWeights_error_leading_isLittleO {N M k : ℕ} (hk : k < N)
    (hNM : N ≤ M) {f : ℝ → ℝ} {a₀ b₀ x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a₀ b₀)
    (hf : ContDiffOn ℝ M f (Set.Ioo a₀ b₀)) {a : Fin N → ℝ} (ha : Function.Injective a) :
    (fun h : ℝ ↦
      (fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀) -
        ∑ m ∈ Finset.Ico N (M + 1),
          (iteratedDeriv m f x₀ * ((k.factorial : ℝ) / (m.factorial : ℝ)) *
            (∑ n : Fin N, fdWeights hk a n * a n ^ m)) * h ^ (m - k))
      =o[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ (M - k)) := by
  have hpeano := fdApprox_taylor_sum_isLittleO f hx₀ hf a (fdWeights hk a) k
  have hkM : k ≤ M := hk.le.trans hNM
  have hRHS :
      (fun h : ℝ ↦ h ^ ((M : ℤ) - k)) = (fun h : ℝ ↦ h ^ (M - k)) := by
    funext h
    have hexp : (M : ℤ) - k = ((M - k : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
  rw [hRHS] at hpeano
  refine hpeano.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  have hsplit :
      (∑ m ∈ Finset.range (M + 1),
        (iteratedDeriv m f x₀ * ((k.factorial : ℝ) / (m.factorial : ℝ)) *
          (∑ n : Fin N, fdWeights hk a n * a n ^ m)) * h ^ ((m : ℤ) - k)) =
        (∑ m ∈ Finset.range N,
          (iteratedDeriv m f x₀ * ((k.factorial : ℝ) / (m.factorial : ℝ)) *
            (∑ n : Fin N, fdWeights hk a n * a n ^ m)) * h ^ ((m : ℤ) - k)) +
          ∑ m ∈ Finset.Ico N (M + 1),
            (iteratedDeriv m f x₀ * ((k.factorial : ℝ) / (m.factorial : ℝ)) *
              (∑ n : Fin N, fdWeights hk a n * a n ^ m)) * h ^ ((m : ℤ) - k) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le N) (Nat.le_succ_of_le hNM)).symm
  have hlow :
      (∑ m ∈ Finset.range N,
        (iteratedDeriv m f x₀ * ((k.factorial : ℝ) / (m.factorial : ℝ)) *
          (∑ n : Fin N, fdWeights hk a n * a n ^ m)) * h ^ ((m : ℤ) - k)) =
        iteratedDeriv k f x₀ := by
    rw [Finset.sum_eq_single k]
    · have hmom := sum_fdWeights_mul_pow (hk := hk) ha (⟨k, hk⟩ : Fin N)
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      simp only [↓reduceIte] at hmom
      rw [hmom, div_self hk_ne, mul_one, mul_one, sub_self, zpow_zero, mul_one]
    · intro m hm hmk
      have hm_lt : m < N := Finset.mem_range.mp hm
      have hmom := sum_fdWeights_mul_pow (hk := hk) ha (⟨m, hm_lt⟩ : Fin N)
      simp only [ite_eq_right hmk] at hmom
      rw [hmom, mul_zero, zero_mul]
    · intro hk_nmem
      exact absurd (Finset.mem_range.mpr hk) hk_nmem
  have hhigh :
      (∑ m ∈ Finset.Ico N (M + 1),
        (iteratedDeriv m f x₀ * ((k.factorial : ℝ) / (m.factorial : ℝ)) *
          (∑ n : Fin N, fdWeights hk a n * a n ^ m)) * h ^ ((m : ℤ) - k)) =
        ∑ m ∈ Finset.Ico N (M + 1),
          (iteratedDeriv m f x₀ * ((k.factorial : ℝ) / (m.factorial : ℝ)) *
            (∑ n : Fin N, fdWeights hk a n * a n ^ m)) * h ^ (m - k) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hkm : k ≤ m := hk.le.trans (Finset.mem_Ico.mp hm).1
    have hexp : (m : ℤ) - k = ((m - k : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
  rw [hsplit, hlow, hhigh]
  ring

/-- Standard `O(h^(N - k))` error bound for `fdWeights hk a` on any `C^N` function `f` on
`(a₀, b₀)` at `x₀ ∈ (a₀, b₀)`. -/
theorem fdApprox_scaledWeights_error_isBigO {N k : ℕ} (hk : k < N) {f : ℝ → ℝ}
    {a₀ b₀ x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a₀ b₀) (hf : ContDiffOn ℝ N f (Set.Ioo a₀ b₀))
    {a : Fin N → ℝ} (ha : Function.Injective a) :
    (fun h : ℝ ↦
      fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀)
      =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k)) := by
  have hlead := fdApprox_scaledWeights_error_leading_isLittleO hk le_rfl hx₀ hf ha
  rw [Nat.Ico_succ_singleton] at hlead
  simp only [Finset.sum_singleton] at hlead
  set cN : ℝ :=
    iteratedDeriv N f x₀ * ((k.factorial : ℝ) / (N.factorial : ℝ)) *
      (∑ n : Fin N, fdWeights hk a n * a n ^ N)
  have hcN : (fun h : ℝ ↦ cN * h ^ (N - k)) =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k)) :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (N - k)) (𝓝[>] (0 : ℝ))).const_mul_left cN
  simpa [cN] using hlead.isBigO.add hcN

/-- Exact `Θ(h^(N - k))` error order when both the `N`-th stencil moment
`∑ n, fdWeights hk a n * a n ^ N` and `iteratedDeriv N f x₀` are nonzero. -/
theorem fdApprox_fdWeights_error_isTheta_of_moment_ne_zero {N k : ℕ} (hk : k < N)
    {f : ℝ → ℝ} {a₀ b₀ x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a₀ b₀)
    (hf : ContDiffOn ℝ N f (Set.Ioo a₀ b₀)) {a : Fin N → ℝ} (ha : Function.Injective a)
    (hmom : (∑ n : Fin N, fdWeights hk a n * a n ^ N) ≠ 0)
    (hderiv : iteratedDeriv N f x₀ ≠ 0) :
    (fun h : ℝ ↦
      fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀)
      =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k)) := by
  have hrem := fdApprox_scaledWeights_error_leading_isLittleO hk le_rfl hx₀ hf ha
  rw [Nat.Ico_succ_singleton] at hrem
  simp only [Finset.sum_singleton] at hrem
  set cN : ℝ :=
    iteratedDeriv N f x₀ * ((k.factorial : ℝ) / (N.factorial : ℝ)) *
      (∑ n : Fin N, fdWeights hk a n * a n ^ N)
  have hcN_ne : cN ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hderiv ?_) hmom
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
  have hlead : (fun h : ℝ ↦ cN * h ^ (N - k)) =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k)) :=
    (Asymptotics.isTheta_const_mul_left hcN_ne).mpr Asymptotics.isTheta_rfl
  have heq :
      (fun h : ℝ ↦
        fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀)
        =ᶠ[𝓝[>] (0 : ℝ)]
      ((fun h : ℝ ↦ cN * h ^ (N - k)) + fun h ↦
        fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀ -
          cN * h ^ (N - k)) :=
    Eventually.of_forall fun h ↦ by
      simp only [Pi.add_apply]
      ring
  exact heq.trans_isTheta (hlead.add_isLittleO hrem)

/-- Superconvergent `Θ(h^(N - k + 1))` error order when the `N`-th stencil moment vanishes, the
`(N + 1)`-th stencil moment is nonzero, and `iteratedDeriv (N + 1) f x₀ ≠ 0`. -/
theorem fdApprox_fdWeights_error_isTheta_succ_of_moments {N k : ℕ} (hk : k < N)
    {f : ℝ → ℝ} {a₀ b₀ x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a₀ b₀)
    (hf : ContDiffOn ℝ (N + 1 : ℕ) f (Set.Ioo a₀ b₀)) {a : Fin N → ℝ}
    (ha : Function.Injective a)
    (hmomN : ∑ n : Fin N, fdWeights hk a n * a n ^ N = 0)
    (hmomSucc : (∑ n : Fin N, fdWeights hk a n * a n ^ (N + 1)) ≠ 0)
    (hderiv : iteratedDeriv (N + 1) f x₀ ≠ 0) :
    (fun h : ℝ ↦
      fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀)
      =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k + 1)) := by
  have hrem := fdApprox_scaledWeights_error_leading_isLittleO hk (Nat.le_succ N) hx₀ hf ha
  have hexp_eq : N.succ - k = N - k + 1 := by omega
  set cSucc : ℝ :=
    iteratedDeriv (N + 1) f x₀ * ((k.factorial : ℝ) / ((N + 1).factorial : ℝ)) *
      (∑ n : Fin N, fdWeights hk a n * a n ^ (N + 1))
  have hrem' :
      (fun h : ℝ ↦
        (fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀) -
          cSucc * h ^ (N - k + 1))
        =o[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ (N - k + 1)) := by
    refine hrem.congr' (Eventually.of_forall fun h ↦ ?_)
      (Eventually.of_forall fun _ ↦ by rw [hexp_eq])
    dsimp only
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : N < N.succ + 1), Nat.Ico_succ_singleton,
      Finset.sum_singleton, hmomN, mul_zero, zero_mul, zero_add]
    simp only [hexp_eq, cSucc]
  have hcSucc_ne : cSucc ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hderiv ?_) hmomSucc
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + 1)))
  have hlead :
      (fun h : ℝ ↦ cSucc * h ^ (N - k + 1)) =Θ[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k + 1)) :=
    (Asymptotics.isTheta_const_mul_left hcSucc_ne).mpr Asymptotics.isTheta_rfl
  have heq :
      (fun h : ℝ ↦
        fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀)
        =ᶠ[𝓝[>] (0 : ℝ)]
      ((fun h : ℝ ↦ cSucc * h ^ (N - k + 1)) + fun h ↦
        fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀ -
          cSucc * h ^ (N - k + 1)) :=
    Eventually.of_forall fun h ↦ by
      simp only [Pi.add_apply]
      ring
  exact heq.trans_isTheta (hlead.add_isLittleO hrem')

/-- Polynomial exactness on monomials: for any `m < N` and `h ≠ 0`, the `N`-point finite
difference approximation with weights `fdWeights hk a` recovers `iteratedDeriv k (· ^ m) x₀`
exactly. -/
theorem fdApprox_fdWeights_pow_eq {N k m : ℕ} (hk : k < N) (hm : m < N)
    {a : Fin N → ℝ} (ha : Function.Injective a) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    fdApprox (scaledWeights k (fdWeights hk a) h) a (fun x ↦ x ^ m) x₀ h =
      iteratedDeriv k (fun x ↦ x ^ m) x₀ := by
  have hh_pow_k : h ^ k ≠ 0 := pow_ne_zero k hh
  have hexp :
      fdApprox (scaledWeights k (fdWeights hk a) h) a (fun x ↦ x ^ m) x₀ h =
        ∑ j ∈ Finset.range (m + 1),
          (m.choose j : ℝ) * x₀ ^ (m - j) * h ^ j * ((k.factorial : ℝ) / h ^ k) *
            ∑ n : Fin N, fdWeights hk a n * a n ^ j := by
    simp only [fdApprox_apply, scaledWeights_apply]
    have hbin :
        (∑ n : Fin N,
          fdWeights hk a n * ((k.factorial : ℝ) / h ^ k) * (x₀ + a n * h) ^ m) =
          ∑ n : Fin N, ∑ j ∈ Finset.range (m + 1),
            fdWeights hk a n * ((k.factorial : ℝ) / h ^ k) *
              ((a n * h) ^ j * x₀ ^ (m - j) * (m.choose j : ℝ)) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [add_comm x₀ (a n * h), add_pow, Finset.mul_sum]
    rw [hbin, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hexp, iteratedDeriv_pow m k]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single k]
    · have hmom := sum_fdWeights_mul_pow (hk := hk) ha (⟨k, hk⟩ : Fin N)
      simp only [↓reduceIte] at hmom
      rw [hmom, mul_one]
      have hdesc : (m.descFactorial k : ℝ) = (k.factorial : ℝ) * (m.choose k : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m k
      rw [hdesc]
      field_simp
    · intro j hj hjk
      have hj_lt : j < N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hm
      have hmom := sum_fdWeights_mul_pow (hk := hk) ha (⟨j, hj_lt⟩ : Fin N)
      simp only [ite_eq_right hjk] at hmom
      rw [hmom, mul_zero]
    · intro hk_nmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm)) hk_nmem
  · have hm_lt_k : m < k := Nat.lt_of_not_ge hkm
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm_lt_k, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le_m : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk : j ≠ k := (hj_le_m.trans_lt hm_lt_k).ne
    have hj_lt : j < N := hj_le_m.trans_lt hm
    have hmom := sum_fdWeights_mul_pow (hk := hk) ha (⟨j, hj_lt⟩ : Fin N)
    simp only [ite_eq_right hjk] at hmom
    rw [hmom, mul_zero]

/-- Polynomial exactness: for every polynomial `p : ℝ[X]` of degree `< N` and nonzero step size
`h ≠ 0`, the `N`-point finite difference approximation with weights `fdWeights hk a` recovers
`iteratedDeriv k (fun x ↦ p.eval x) x₀` with zero error. -/
theorem fdApprox_fdWeights_polynomial_eq {N k : ℕ} (hk : k < N) {a : Fin N → ℝ}
    (ha : Function.Injective a) (p : ℝ[X]) (hp : p.natDegree < N) (x₀ : ℝ) {h : ℝ}
    (hh : h ≠ 0) :
    fdApprox (scaledWeights k (fdWeights hk a) h) a (fun x ↦ p.eval x) x₀ h =
      iteratedDeriv k (fun x ↦ p.eval x) x₀ := by
  have hfun : (fun x : ℝ ↦ p.eval x) = fun x ↦ ∑ m ∈ Finset.range N, p.coeff m * x ^ m := by
    funext x
    exact Polynomial.eval_eq_sum_range' hp x
  rw [hfun, fdApprox_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcd : ∀ m ∈ Finset.range N, ContDiffAt ℝ k (fun x : ℝ ↦ p.coeff m * x ^ m) x₀ := by
    intro m _
    fun_prop
  rw [iteratedDeriv_fun_sum hcd]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < N := Finset.mem_range.mp hm
  have hpow := fdApprox_fdWeights_pow_eq hk hm_lt ha x₀ hh
  rw [fdApprox_apply] at hpow
  rw [iteratedDeriv_const_mul_field, ← hpow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

end TaylorAndExactness

section StandardConvergence

private lemma eq_fdWeights_of_pow_isBigO {N k : ℕ} (hk : k < N) {a : Fin N → ℝ}
    (ha : Function.Injective a) {cTilde : Fin N → ℝ}
    (hO : ∀ m : Fin N,
      (fun h : ℝ ↦
        fdApprox (scaledWeights k cTilde h) a (fun x : ℝ ↦ x ^ (m : ℕ)) 0 h -
          iteratedDeriv k (fun x : ℝ ↦ x ^ (m : ℕ)) 0)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k))) :
    cTilde = fdWeights hk a := by
  refine fdWeights_unique ha ?_
  ext m
  obtain ⟨C, _, a₁, ha₁, hbound⟩ := isBigO_nhdsGT_iff.mp (hO m)
  set S : ℝ := ∑ n : Fin N, cTilde n * a n ^ (m : ℕ)
  set δ : ℝ := if m.1 = k then (1 : ℝ) else 0
  have hdiff_eq :
      ∀ {h : ℝ}, 0 < h →
        fdApprox (scaledWeights k cTilde h) a (fun x : ℝ ↦ x ^ (m : ℕ)) 0 h -
          iteratedDeriv k (fun x : ℝ ↦ x ^ (m : ℕ)) 0 =
          (S - δ) * (k.factorial : ℝ) * (h ^ (m : ℕ) / h ^ k) := by
    intro h hh
    have hh_pow : h ^ k ≠ 0 := pow_ne_zero k hh.ne'
    have hfd :
        fdApprox (scaledWeights k cTilde h) a (fun x : ℝ ↦ x ^ (m : ℕ)) 0 h =
          S * (k.factorial : ℝ) * (h ^ (m : ℕ) / h ^ k) := by
      simp only [fdApprox_apply, scaledWeights_apply, zero_add, mul_pow, S, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    have hderiv :
        iteratedDeriv k (fun x : ℝ ↦ x ^ (m : ℕ)) 0 =
          δ * (k.factorial : ℝ) * (h ^ (m : ℕ) / h ^ k) := by
      rw [iteratedDeriv_fun_pow_zero]
      by_cases hmk : m.1 = k
      · simp [δ, hmk, div_self hh_pow]
      · have hkm : k ≠ m.1 := fun h_eq ↦ hmk h_eq.symm
        simp [δ, hmk, hkm]
    rw [hfd, hderiv]
    ring
  have hle :
      ∀ h ∈ Set.Ioo (0 : ℝ) a₁, |(S - δ) * (k.factorial : ℝ)| ≤ C * h ^ (N - m.1) := by
    intro h hh
    have hh_pos : 0 < h := hh.1
    have hbm_pos : 0 < h ^ (m : ℕ) := pow_pos hh_pos m.1
    have hbk_pos : 0 < h ^ k := pow_pos hh_pos k
    have hfac_pos : 0 < h ^ k / h ^ (m : ℕ) := div_pos hbk_pos hbm_pos
    have hb := hbound h hh
    rw [hdiff_eq hh_pos] at hb
    have hmul := mul_le_mul_of_nonneg_right hb hfac_pos.le
    have hleft :
        |(S - δ) * (k.factorial : ℝ) * (h ^ (m : ℕ) / h ^ k)| * (h ^ k / h ^ (m : ℕ)) =
          |(S - δ) * (k.factorial : ℝ)| := by
      rw [abs_mul, abs_of_pos (div_pos hbm_pos hbk_pos)]
      field_simp [hbm_pos.ne', hbk_pos.ne']
    have hright :
        C * |h ^ (N - k)| * (h ^ k / h ^ (m : ℕ)) = C * h ^ (N - m.1) := by
      have hkN : h ^ (N - k) * h ^ k = h ^ N := by
        rw [← pow_add, Nat.sub_add_cancel hk.le]
      have hmN : h ^ m.1 * h ^ (N - m.1) = h ^ N := by
        rw [← pow_add, Nat.add_sub_cancel' m.2.le]
      rw [abs_of_pos (pow_pos hh_pos _)]
      calc
        C * h ^ (N - k) * (h ^ k / h ^ (m : ℕ))
            = C * (h ^ (N - k) * h ^ k) / h ^ (m : ℕ) := by ring
        _ = C * (h ^ m.1 * h ^ (N - m.1)) / h ^ (m : ℕ) := by rw [hkN, hmN]
        _ = C * h ^ (N - m.1) := by field_simp [hbm_pos.ne']
    rw [hleft, hright] at hmul
    exact hmul
  have h_ev :
      ∀ᶠ h in 𝓝[>] (0 : ℝ), |(S - δ) * (k.factorial : ℝ)| ≤ C * h ^ (N - m.1) := by
    filter_upwards [(nhdsGT_basis (0 : ℝ)).mem_of_mem ha₁] with h hh
    exact hle h hh
  have hm_pos : 0 < N - m.1 := Nat.sub_pos_of_lt m.2
  have htend_rhs : Tendsto (fun h : ℝ ↦ C * h ^ (N - m.1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ C * h ^ (N - m.1)) 0 := by fun_prop
    have hlim : Tendsto (fun h : ℝ ↦ C * h ^ (N - m.1)) (𝓝[>] (0 : ℝ))
        (𝓝 (C * (0 : ℝ) ^ (N - m.1))) := hcont.continuousWithinAt
    simpa [zero_pow hm_pos.ne'] using hlim
  have hle_zero : |(S - δ) * (k.factorial : ℝ)| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend_rhs h_ev
  have hmul_zero : (S - δ) * (k.factorial : ℝ) = 0 := abs_nonpos_iff.mp hle_zero
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hS_eq : S = δ := sub_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_right hk_ne)
  have hleft :
      (vanderMatrix a *ᵥ cTilde) m = S := by
    simp only [Matrix.mulVec, dotProduct, vanderMatrix_apply, mul_comm, S]
  have hright : (Pi.single ⟨k, hk⟩ (1 : ℝ) : Fin N → ℝ) m = δ := by
    dsimp only [δ]
    by_cases hmk : m.1 = k
    · have hm_eq : m = ⟨k, hk⟩ := Fin.ext hmk
      rw [ite_eq_left hmk, hm_eq, Pi.single_eq_same]
    · have hm_ne : m ≠ ⟨k, hk⟩ := fun heq ↦ hmk (congrArg Fin.val heq)
      rw [Pi.single_eq_of_ne hm_ne, ite_eq_right hmk]
  rw [hleft, hright]
  exact hS_eq

/-- Uniqueness of stencil-size-independent coefficients `cTilde` achieving `O(h^(N - k))`
accuracy uniformly over all `C^N` functions `f` and basepoints `x₀`. -/
theorem standard_convergence_weights_unique {N k : ℕ} (hk : k < N) {a : Fin N → ℝ}
    (ha : Function.Injective a) {cTilde : Fin N → ℝ}
    (hO : ∀ (f : ℝ → ℝ) (x₀ : ℝ), ContDiff ℝ N f →
      (fun h : ℝ ↦
        fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k))) :
    cTilde = fdWeights hk a :=
  eq_fdWeights_of_pow_isBigO hk ha fun m ↦ hO (fun x : ℝ ↦ x ^ (m : ℕ)) 0 (by fun_prop)

/-- Uniqueness of stencil-size-independent coefficients `cTilde` achieving `O(h^(N - k))`
accuracy even when restricted to `C^M` functions (`N ≤ M`) satisfying the nondegeneracy condition
`iteratedDeriv M f x₀ ≠ 0`. -/
theorem standard_convergence_weights_unique_of_deriv_ne_zero {N M k : ℕ} (hk : k < N)
    (hNM : N ≤ M) {a : Fin N → ℝ} (ha : Function.Injective a) {cTilde : Fin N → ℝ}
    (hO : ∀ (f : ℝ → ℝ) (x₀ : ℝ), ContDiff ℝ M f → iteratedDeriv M f x₀ ≠ 0 →
      (fun h : ℝ ↦
        fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k))) :
    cTilde = fdWeights hk a := by
  refine eq_fdWeights_of_pow_isBigO hk ha fun m ↦ ?_
  let f : ℝ → ℝ := fun x ↦ x ^ (m : ℕ) + x ^ M
  have hcd : ContDiff ℝ M f := by fun_prop
  have hm_ne_M : M ≠ m.1 := (m.2.trans_le hNM).ne'
  have hk_ne_M : k ≠ M := (hk.trans_le hNM).ne
  have hfM_ne : iteratedDeriv M f 0 ≠ 0 := by
    have hcd1 : ContDiffAt ℝ M (fun x : ℝ ↦ x ^ (m : ℕ)) 0 := (by fun_prop)
    have hcd2 : ContDiffAt ℝ M (fun x : ℝ ↦ x ^ M) 0 := (by fun_prop)
    rw [iteratedDeriv_fun_add hcd1 hcd2, iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
    simp [hm_ne_M, Nat.factorial_ne_zero M]
  have hOf := hO f 0 hcd hfM_ne
  have hOM :
      (fun h : ℝ ↦
        fdApprox (scaledWeights k cTilde h) a (fun x : ℝ ↦ x ^ M) 0 h -
          iteratedDeriv k (fun x : ℝ ↦ x ^ M) 0)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k)) := by
    set S_M : ℝ := ∑ n : Fin N, cTilde n * a n ^ M
    refine Asymptotics.IsBigO.of_bound |S_M * (k.factorial : ℝ)| ?_
    filter_upwards [self_mem_nhdsWithin, (nhdsGT_basis (0 : ℝ)).mem_of_mem one_pos]
      with h (hh : 0 < h) (hmem1 : h ∈ Set.Ioo (0 : ℝ) 1)
    have hh_lt1 : h < 1 := hmem1.2
    have hfd :
        fdApprox (scaledWeights k cTilde h) a (fun x : ℝ ↦ x ^ M) 0 h =
          S_M * (k.factorial : ℝ) * h ^ (M - k) := by
      have hh_pow : h ^ k ≠ 0 := pow_ne_zero k hh.ne'
      have hMN : h ^ M / h ^ k = h ^ (M - k) := by
        have hkM : k ≤ M := hk.le.trans hNM
        conv_lhs => rw [← Nat.sub_add_cancel hkM]
        rw [pow_add, mul_div_cancel_right₀ _ hh_pow]
      simp only [fdApprox_apply, scaledWeights_apply, zero_add, mul_pow, S_M]
      calc
        (∑ n : Fin N, cTilde n * ((k.factorial : ℝ) / h ^ k) * (a n ^ M * h ^ M))
            = (∑ n : Fin N, cTilde n * a n ^ M) * (k.factorial : ℝ) * (h ^ M / h ^ k) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              ring
        _ = (∑ n : Fin N, cTilde n * a n ^ M) * (k.factorial : ℝ) * h ^ (M - k) := by rw [hMN]
    have hderiv : iteratedDeriv k (fun x : ℝ ↦ x ^ M) 0 = 0 := by
      rw [iteratedDeriv_fun_pow_zero]
      simp [hk_ne_M]
    rw [hfd, hderiv, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos hh (M - k)), abs_of_pos (pow_pos hh (N - k))]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hexp_le : N - k ≤ M - k := Nat.sub_le_sub_right hNM k
    exact pow_le_pow_of_le_one hh.le hh_lt1.le hexp_le
  have hsub := hOf.sub hOM
  refine hsub.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  have hcd1 : ContDiffAt ℝ k (fun x : ℝ ↦ x ^ (m : ℕ)) 0 := (by fun_prop)
  have hcd2 : ContDiffAt ℝ k (fun x : ℝ ↦ x ^ M) 0 := (by fun_prop)
  dsimp only [f]
  rw [fdApprox_fun_add, iteratedDeriv_fun_add hcd1 hcd2]
  ring

/-- Stencil-size-independent coefficients `cTilde` achieve `O(h^(N - k))` error uniformly over all
`C^N` functions `f` and basepoints `x₀` if and only if `cTilde = fdWeights hk a`. -/
theorem fdApprox_scaledWeights_isBigO_iff_eq_fdWeights {N k : ℕ} (hk : k < N)
    {a : Fin N → ℝ} (ha : Function.Injective a) (cTilde : Fin N → ℝ) :
    (∀ (f : ℝ → ℝ) (x₀ : ℝ), ContDiff ℝ N f →
      (fun h : ℝ ↦
        fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k))) ↔
      cTilde = fdWeights hk a := by
  refine ⟨fun hO ↦ standard_convergence_weights_unique hk ha hO, ?_⟩
  rintro rfl f x₀ hf
  exact fdApprox_scaledWeights_error_isBigO hk (a₀ := x₀ - 1) (b₀ := x₀ + 1)
    ⟨by linarith, by linarith⟩ hf.contDiffOn ha

/-- **Standard Convergence Theorem**: for any injective fundamental stencil `a : Fin N → ℝ` and
`k < N`, there exists a unique stencil-size-independent weight vector `cTilde : Fin N → ℝ` such
that `fdApprox (scaledWeights k cTilde h) a f x₀ h` approximates `iteratedDeriv k f x₀` to order
`O(h^(N - k))` for every `C^N` function `f` on any open interval `(a₀, b₀)` containing `x₀`. -/
theorem standard_convergence {N k : ℕ} (hk : k < N) {a : Fin N → ℝ}
    (ha : Function.Injective a) :
    ∃! cTilde : Fin N → ℝ,
      ∀ (a₀ b₀ x₀ : ℝ) (f : ℝ → ℝ),
        x₀ ∈ Set.Ioo a₀ b₀ → ContDiffOn ℝ N f (Set.Ioo a₀ b₀) →
        (fun h : ℝ ↦
          fdApprox (scaledWeights k cTilde h) a f x₀ h - iteratedDeriv k f x₀)
          =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k)) := by
  refine ⟨fdWeights hk a, fun a₀ b₀ x₀ f hx₀ hf ↦ ?_, fun cTilde hc ↦ ?_⟩
  · exact fdApprox_scaledWeights_error_isBigO hk hx₀ hf ha
  · exact standard_convergence_weights_unique hk ha fun f x₀ hf ↦
      hc (x₀ - 1) (x₀ + 1) x₀ f ⟨by linarith, by linarith⟩ hf.contDiffOn

/-- Exact Lagrange-form error representation for the canonical weights `fdWeights hk a`: when `x₀`
and all nodes `x₀ + a n * h` lie in `(a₀, b₀)` with `h > 0`, there exist intermediate points `ξ n`
between `x₀` and `x₀ + a n * h` realizing the `N`-th derivative remainder identity. -/
theorem standard_convergence_lagrange_eq {N k : ℕ} (hk : k < N) {a : Fin N → ℝ}
    (ha : Function.Injective a) {f : ℝ → ℝ} {a₀ b₀ x₀ h : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a₀ b₀) (hf : ContDiffOn ℝ N f (Set.Ioo a₀ b₀))
    (hh : 0 < h) (hmem : ∀ n : Fin N, x₀ + a n * h ∈ Set.Ioo a₀ b₀) :
    ∃ ξ : Fin N → ℝ, (∀ n : Fin N, ξ n ∈ Set.uIcc x₀ (x₀ + a n * h)) ∧
      fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀ =
        (h ^ (N - k) * (k.factorial : ℝ) / (N.factorial : ℝ)) *
          ∑ n : Fin N, iteratedDeriv N f (ξ n) * fdWeights hk a n * a n ^ N := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    fdApprox_scaledWeights_taylor_lagrange_eq hk (cTilde := fdWeights hk a) hh.ne' hx₀ hf hmem
  refine ⟨ξ, hξ_mem, ?_⟩
  have hsum_zero :
      (∑ m ∈ (Finset.range N).erase k,
        iteratedDeriv m f x₀ * ((k.factorial : ℝ) / (m.factorial : ℝ)) *
          (∑ n : Fin N, fdWeights hk a n * a n ^ m) * h ^ ((m : ℤ) - k)) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_lt : m < N := Finset.mem_range.mp (Finset.mem_of_mem_erase hm)
    have hmk : m ≠ k := Finset.ne_of_mem_erase hm
    have hmom := sum_fdWeights_mul_pow (hk := hk) ha (⟨m, hm_lt⟩ : Fin N)
    simp only [ite_eq_right hmk] at hmom
    rw [hmom, mul_zero, zero_mul]
  have hmom_k := sum_fdWeights_mul_pow (hk := hk) ha (⟨k, hk⟩ : Fin N)
  simp only [↓reduceIte] at hmom_k
  rw [hξ_eq, hmom_k, sub_self, mul_zero, hsum_zero, zero_add, zero_add]

/-- Explicit compact-subinterval uniform error bound accompanying
`standard_convergence_lagrange_eq`: on any compact subinterval `[a₁, b₁] ⊆ (a₀, b₀)` with
`a₁ < x₀ < b₁`, whenever `h > 0` keeps all stencil nodes in `[a₁, b₁]`, the error is bounded by
`C * h ^ (N - k)` with
`C = (k! / N!) * (∑ n, |fdWeights hk a n * a n ^ N|) * max_{[a₁,b₁]} |f^(N)|`. -/
theorem standard_convergence_lagrange_bound {N k : ℕ} (hk : k < N) {a : Fin N → ℝ}
    (ha : Function.Injective a) {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a₀ b₀) (ha₁ : a₁ < x₀) (hb₁ : x₀ < b₁)
    (hsub : Set.Icc a₁ b₁ ⊆ Set.Ioo a₀ b₀) (hf : ContDiffOn ℝ N f (Set.Ioo a₀ b₀))
    {h : ℝ} (hh : 0 < h) (hmem : ∀ n : Fin N, x₀ + a n * h ∈ Set.Icc a₁ b₁) :
    |fdApprox (scaledWeights k (fdWeights hk a) h) a f x₀ h - iteratedDeriv k f x₀| ≤
      ((k.factorial : ℝ) / (N.factorial : ℝ) *
        (∑ n : Fin N, |fdWeights hk a n * a n ^ N|) *
        sSup ((fun x ↦ |iteratedDeriv N f x|) '' Set.Icc a₁ b₁)) * h ^ (N - k) := by
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    standard_convergence_lagrange_eq hk ha hx₀ hf hh fun n ↦ hsub (hmem n)
  have hx₀_Icc : x₀ ∈ Set.Icc a₁ b₁ := ⟨ha₁.le, hb₁.le⟩
  have hξ_Icc : ∀ n : Fin N, ξ n ∈ Set.Icc a₁ b₁ :=
    fun n ↦ Set.uIcc_subset_Icc hx₀_Icc (hmem n) (hξ_mem n)
  have hcont_Ioo : ContinuousOn (iteratedDeriv N f) (Set.Ioo a₀ b₀) := by
    have hcont_within :
        ContinuousOn (iteratedDerivWithin N f (Set.Ioo a₀ b₀)) (Set.Ioo a₀ b₀) :=
      hf.continuousOn_iteratedDerivWithin le_rfl isOpen_Ioo.uniqueDiffOn
    exact hcont_within.congr fun x hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm
  have hcont_abs : ContinuousOn (fun x ↦ |iteratedDeriv N f x|) (Set.Icc a₁ b₁) :=
    (hcont_Ioo.mono hsub).abs
  have hbdd : BddAbove ((fun x ↦ |iteratedDeriv N f x|) '' Set.Icc a₁ b₁) :=
    (isCompact_Icc.image_of_continuousOn hcont_abs).bddAbove
  set M_N : ℝ := sSup ((fun x ↦ |iteratedDeriv N f x|) '' Set.Icc a₁ b₁)
  have hM_bound : ∀ n : Fin N, |iteratedDeriv N f (ξ n)| ≤ M_N :=
    fun n ↦ le_csSup hbdd ⟨ξ n, hξ_Icc n, rfl⟩
  have hM_nonneg : 0 ≤ M_N :=
    (abs_nonneg (iteratedDeriv N f x₀)).trans (le_csSup hbdd ⟨x₀, hx₀_Icc, rfl⟩)
  have hfac_nonneg : 0 ≤ h ^ (N - k) * (k.factorial : ℝ) / (N.factorial : ℝ) := by positivity
  rw [hξ_eq, abs_mul, abs_of_nonneg hfac_nonneg]
  calc
    (h ^ (N - k) * (k.factorial : ℝ) / (N.factorial : ℝ)) *
        |∑ n : Fin N, iteratedDeriv N f (ξ n) * fdWeights hk a n * a n ^ N|
        ≤ (h ^ (N - k) * (k.factorial : ℝ) / (N.factorial : ℝ)) *
            ∑ n : Fin N, |iteratedDeriv N f (ξ n) * fdWeights hk a n * a n ^ N| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (h ^ (N - k) * (k.factorial : ℝ) / (N.factorial : ℝ)) *
            ∑ n : Fin N, M_N * |fdWeights hk a n * a n ^ N| := by
          gcongr with n _
          rw [mul_assoc, abs_mul]
          exact mul_le_mul_of_nonneg_right (hM_bound n) (abs_nonneg _)
    _ = ((k.factorial : ℝ) / (N.factorial : ℝ) *
          (∑ n : Fin N, |fdWeights hk a n * a n ^ N|) * M_N) * h ^ (N - k) := by
          rw [← Finset.mul_sum]
          ring

/-- For `2 ≤ N` and a fixed smooth function `f` (even with `iteratedDeriv k f x₀ ≠ 0`), requiring
`O(h^(N - k))` convergence at a single `(f, x₀)` does not uniquely determine `cTilde`. -/
theorem standard_convergence_nonunique_fixed_fn {N k : ℕ} (hN : 2 ≤ N) (hk : k < N)
    {a : Fin N → ℝ} (ha : Function.Injective a) :
    ∃ (f : ℝ → ℝ) (x₀ : ℝ) (c₁ c₂ : Fin N → ℝ),
      ContDiff ℝ ⊤ f ∧ iteratedDeriv k f x₀ ≠ 0 ∧ c₁ ≠ c₂ ∧
      (fun h : ℝ ↦ fdApprox (scaledWeights k c₁ h) a f x₀ h - iteratedDeriv k f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k)) ∧
      (fun h : ℝ ↦ fdApprox (scaledWeights k c₂ h) a f x₀ h - iteratedDeriv k f x₀)
        =O[𝓝[>] (0 : ℝ)] (fun h ↦ h ^ (N - k)) := by
  let m : Fin N := if hk0 : k = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hm_ne : m.1 ≠ k := by
    dsimp [m]
    split_ifs with hk0
    · simp [hk0]
    · simp [Ne.symm hk0]
  have hm_ne_fin : m ≠ ⟨k, hk⟩ := fun heq ↦ hm_ne (congrArg Fin.val heq)
  let c₁ : Fin N → ℝ := fdWeights hk a
  let δv : Fin N → ℝ := (vanderMatrix a)⁻¹ *ᵥ Pi.single m 1
  let c₂ : Fin N → ℝ := c₁ + δv
  have hunit : IsUnit (vanderMatrix a).det :=
    (Matrix.isUnit_iff_isUnit_det (vanderMatrix a)).mp (isUnit_vanderMatrix_iff.mpr ha)
  have hmul_δ : vanderMatrix a *ᵥ δv = Pi.single m 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (vanderMatrix a) hunit, Matrix.one_mulVec]
  have hne : c₁ ≠ c₂ := by
    intro heq
    have hδ0 : δv = 0 := by
      funext i
      have hi := congrFun heq i
      simp only [c₂, Pi.add_apply, Pi.zero_apply] at hi ⊢
      linarith
    have hm1 := congrFun hmul_δ m
    rw [hδ0, Matrix.mulVec_zero, Pi.zero_apply, Pi.single_eq_same] at hm1
    exact one_ne_zero hm1.symm
  have hcd : ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ k) := contDiff_id.pow k
  have hderiv_ne : iteratedDeriv k (fun x : ℝ ↦ x ^ k) 0 ≠ 0 := by
    rw [iteratedDeriv_fun_pow_zero, ite_eq_left rfl]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  refine ⟨fun x : ℝ ↦ x ^ k, 0, c₁, c₂, hcd, hderiv_ne, hne, ?_, ?_⟩
  · exact fdApprox_scaledWeights_error_isBigO hk (a₀ := -1) (b₀ := 1) ⟨by norm_num, by norm_num⟩
      (hcd.of_le le_top).contDiffOn ha
  · have hmom_c₂ : ∑ n : Fin N, c₂ n * a n ^ k = 1 := by
      have hk_row := congrFun (by rw [Matrix.mulVec_add, vanderMatrix_mulVec_fdWeights ha, hmul_δ] :
        vanderMatrix a *ᵥ c₂ = Pi.single ⟨k, hk⟩ 1 + Pi.single m 1) ⟨k, hk⟩
      have hleft : (vanderMatrix a *ᵥ c₂) ⟨k, hk⟩ = ∑ n : Fin N, c₂ n * a n ^ k := by
        simp only [Matrix.mulVec, dotProduct, vanderMatrix_apply, mul_comm]
      rw [hleft, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hm_ne_fin.symm, add_zero]
        at hk_row
      exact hk_row
    have hzero :
        ∀ᶠ h in 𝓝[>] (0 : ℝ),
          fdApprox (scaledWeights k c₂ h) a (fun x : ℝ ↦ x ^ k) 0 h -
            iteratedDeriv k (fun x : ℝ ↦ x ^ k) 0 = 0 := by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hfd :
          fdApprox (scaledWeights k c₂ h) a (fun x : ℝ ↦ x ^ k) 0 h = (k.factorial : ℝ) := by
        simp only [fdApprox_apply, scaledWeights_apply, zero_add, mul_pow]
        have hsum :
            (∑ n : Fin N, c₂ n * ((k.factorial : ℝ) / h ^ k) * (a n ^ k * h ^ k)) =
              (k.factorial : ℝ) * ∑ n : Fin N, c₂ n * a n ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hh_pow : h ^ k ≠ 0 := pow_ne_zero k hh.ne'
          field_simp
        rw [hsum, hmom_c₂, mul_one]
      rw [hfd, iteratedDeriv_fun_pow_zero, ite_eq_left rfl, sub_self]
    exact (Asymptotics.isBigO_zero _ _).congr'
      (hzero.mono fun _ h ↦ h.symm) (Eventually.of_forall fun _ ↦ rfl)

end StandardConvergence

end Papers.arxiv_2609_15831
