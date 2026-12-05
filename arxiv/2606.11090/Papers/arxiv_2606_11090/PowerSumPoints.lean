module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "A short proof of a
   quadratic lower bound on the border determinantal complexity of $x_1^n+\cdots+x_n^n$ over
   $\mathbb{C}$: A simple human exposition", arXiv:2606.11090 (v2),
   https://arxiv.org/abs/2606.11090. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.MultihomogeneousBezout
public import Papers.arxiv_2606_11090.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Explicit Simple Solutions of the Power-Sum Slice System and Persistence (Sections 3 & 6.1)

This module formalizes Section 3 (`\label{sec:points}`) and Section 6.1 (`\label{sec:border}`,
Persistence of simple solutions) of Karthik Sheshadri, *"A short proof of a quadratic lower bound
on the border determinantal complexity of $x_1^n+\cdots+x_n^n$ over $\mathbb{C}$: A simple human
exposition"* (`arXiv:2606.11090v2`):

1. **Exact complex $m$-th root counting**:
   - `nthRootFinset`: for $m \ge 1$ and $R \neq 0$ in $\mathbb{C}$, the equation $z^m = R$ has
     exact cardinality $m$ of distinct nonzero complex roots.
2. **Explicit simple solutions for general power sums $F_{N,d}$ and Fermat $F_n$**:
   - `powerSumSliceSolutions`: for $N \ge 3$, $d \ge 2$, $\rho > 0$ with $(N - 2)\rho^d < 1$, and
     $\alpha = \rho^{d-1}$, the slice system $\Phi_{F_{N,d}}(x) = 0$ has exact solution finset of
     cardinality $d(d - 1)^{N - 2}$; every solution is simple and a smooth zero of $F_{N,d}$.
   - `lemma_3_1_powerPoints` (**Lemma 3.1**, `\label{lem:powerpoints}`, `main.tex:344-349`): for
     $n \ge 3$ and $\alpha = 2^{-(n-1)}$, system (3) for $F_n$ has exact cardinality
     $n(n - 1)^{n - 2}$ solutions, all simple and all smooth zeros of $F_n$.
   - `example_3_2_cubic` (**Example 3.2**, `\label{ex:cubic}`, `main.tex:397-411`): for $n = 3$,
     $\alpha = 1/4$ yields $6$ simple solutions ($y = 1$, $x = \pm 1/2$, $z^3 = -9/8$ or $-7/8$),
     whereas the unscaled choice $\alpha = 1$ admits the non-simple solution $(-1, 1, 0)$.
3. **Isolation of simple solutions and persistence under coefficient perturbation**:
   - `IsSimpleSliceSolution.isIsolatedZero`: every simple complex solution of `sliceSystemPoly` is
     an isolated zero in the Euclidean topology (`PaperLib.AlgebraicGeometry.IsIsolatedZero`).
   - `MonomialsLe`, `BoundedDegCoeffs`, `polyOfBoundedCoeffs`, `boundedCoeffsOfPoly`: the space of
     multivariate polynomials in `N` variables of total degree at most `D`.
   - `persistence_of_simpleSliceSolutions` and `lemma_6_1_persistence` (**Lemma 6.1**,
     `\label{lem:persistence}`, `main.tex:732-739`): via the Banach Implicit Function Theorem, any
     finite set of simple solutions persists to an open neighborhood in `BoundedDegCoeffs N D`; in
     particular, for $D \ge n \ge 3$, an open neighborhood of $F_n$ in degree-$\le D$ polynomials
     retains at least $n(n - 1)^{n - 2}$ distinct simple solutions, each a smooth zero.
-/

public section

namespace Papers.arxiv_2606_11090

open Matrix MvPolynomial PaperLib
open scoped Topology ContDiff

/-! ### 1. Exact complex $m$-th root sets -/

section NthRoots

/-- The finite set of complex solutions to $z^m = R$, defined as the distinct roots of
$X^m - C(R) \in \mathbb{C}[X]$. -/
noncomputable def nthRootFinset (m : ℕ) (R : ℂ) : Finset ℂ :=
  (Polynomial.X ^ m - Polynomial.C R).roots.toFinset

private lemma X_pow_sub_C_ne_zero {m : ℕ} (hm : 1 ≤ m) (R : ℂ) :
    (Polynomial.X ^ m - Polynomial.C R : Polynomial ℂ) ≠ 0 := by
  intro h0
  have hdeg := congrArg Polynomial.natDegree h0
  rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
  omega

/-- Membership in `nthRootFinset m R` for `1 ≤ m` is equivalent to $z^m = R$. -/
@[simp]
theorem mem_nthRootFinset_iff {m : ℕ} (hm : 1 ≤ m) {R z : ℂ} :
    z ∈ nthRootFinset m R ↔ z ^ m = R := by
  rw [nthRootFinset, Multiset.mem_toFinset, Polynomial.mem_roots (X_pow_sub_C_ne_zero hm R),
    Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero]

/-- Every $m$-th root of a nonzero complex number $R$ (with $1 \le m$) is nonzero. -/
theorem ne_zero_of_mem_nthRootFinset {m : ℕ} (hm : 1 ≤ m) {R z : ℂ} (hR : R ≠ 0)
    (hz : z ∈ nthRootFinset m R) : z ≠ 0 := by
  intro hz0
  have hpow := (mem_nthRootFinset_iff hm).mp hz
  rw [hz0, zero_pow (by omega)] at hpow
  exact hR hpow.symm

/-- For $1 \le m$ and $R \neq 0$ in $\mathbb{C}$, the equation $z^m = R$ has exact cardinality $m$
(`main.tex:262-263`, `main.tex:370-371`). -/
theorem card_nthRootFinset {m : ℕ} (hm : 1 ≤ m) {R : ℂ} (hR : R ≠ 0) :
    (nthRootFinset m R).card = m := by
  let p : Polynomial ℂ := Polynomial.X ^ m - Polynomial.C R
  have hp_ne : p ≠ 0 := X_pow_sub_C_ne_zero hm R
  have hnodup : p.roots.Nodup := by
    refine Polynomial.nodup_roots_of_forall_derivative_eval_ne_zero fun z hz ↦ ?_
    have hzm : z ^ m = R := by
      have hroot := (Polynomial.mem_roots hp_ne).mp hz
      simpa [p, Polynomial.IsRoot, sub_eq_zero] using hroot
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, zero_pow (by omega)] at hzm
      exact hR hzm.symm
    have hderiv : p.derivative = (m : Polynomial ℂ) * Polynomial.X ^ (m - 1) := by
      simp [p, Polynomial.derivative_X_pow]
    rw [hderiv, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz_ne)
  have hsplits : p.Splits := IsAlgClosed.splits p
  rw [nthRootFinset, Multiset.toFinset_card_of_nodup hnodup,
    ← hsplits.natDegree_eq_card_roots]
  dsimp only [p]
  exact Polynomial.natDegree_X_pow_sub_C R

end NthRoots

/-! ### 2. Explicit simple solutions for $F_{N,d}$ and $F_n$ (Section 3 & Section 8.3) -/

section PowerSumSolutions

/-- Assembles a point in $\mathbb{C}^N$ from its first $N - 2$ coordinates `y`, coordinate
$x_{N-2} = 1$, and last coordinate $x_{N-1} = z$ (`0`-indexed). -/
def mkSlicePoint {N : ℕ} (y : Fin (N - 2) → ℂ) (z : ℂ) : Fin N → ℂ :=
  fun k ↦
    if hk : k.1 < N - 2 then y ⟨k.1, hk⟩
    else if k.1 = N - 2 then 1
    else z

@[simp]
theorem mkSlicePoint_lt {N : ℕ} (y : Fin (N - 2) → ℂ) (z : ℂ) (i : Fin (N - 2)) :
    mkSlicePoint y z ⟨i.1, by have := i.2; omega⟩ = y i := by
  simp [mkSlicePoint, i.2]

@[simp]
theorem mkSlicePoint_penult {N : ℕ} (hN : 2 ≤ N) (y : Fin (N - 2) → ℂ) (z : ℂ) :
    mkSlicePoint y z ⟨N - 2, by omega⟩ = 1 := by
  simp [mkSlicePoint]

@[simp]
theorem mkSlicePoint_last {N : ℕ} (hN : 3 ≤ N) (y : Fin (N - 2) → ℂ) (z : ℂ) :
    mkSlicePoint y z ⟨N - 1, by omega⟩ = z := by
  have h1 : ¬ (N - 1 < N - 2) := by omega
  have h2 : N - 1 ≠ N - 2 := by omega
  simp [mkSlicePoint, h1, h2]

private lemma mkSlicePoint_inj {N : ℕ} (hN : 3 ≤ N) {y₁ y₂ : Fin (N - 2) → ℂ} {z₁ z₂ : ℂ}
    (h : mkSlicePoint (N := N) y₁ z₁ = mkSlicePoint y₂ z₂) : y₁ = y₂ ∧ z₁ = z₂ := by
  refine ⟨?_, ?_⟩
  · ext i
    have hi := congrFun h ⟨i.1, by have := i.2; omega⟩
    simpa using hi
  · have hl := congrFun h ⟨N - 1, by omega⟩
    simpa [mkSlicePoint_last hN] using hl

private lemma sum_fin_split_last_two {M : Type*} [AddCommMonoid M] {N : ℕ} (hN : 3 ≤ N)
    (g : Fin N → M) :
    (∑ k : Fin N, g k) =
      (∑ i : Fin (N - 2), g ⟨i.1, by have := i.2; omega⟩) +
        g ⟨N - 2, by omega⟩ + g ⟨N - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 2 := ⟨N - 2, by omega⟩
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  change ((∑ i : Fin m, g i.castSucc.castSucc) + g (Fin.last m).castSucc) +
      g (Fin.last (m + 1)) =
    (∑ i : Fin m, g ⟨i.1, by have := i.2; omega⟩) + g ⟨m, by omega⟩ + g ⟨m + 1, by omega⟩
  congr 1

/-- The right-hand side $-\bigl(1 + \sum_{i=0}^{N-3} y_i^d\bigr)$ of the last-coordinate equation
(Equation (4), `main.tex:362-364` and `main.tex:991`). -/
def lastCoordRhs {N : ℕ} (y : Fin (N - 2) → ℂ) (d : ℕ) : ℂ :=
  -(1 + ∑ i : Fin (N - 2), y i ^ d)

/-- The finite set of $(N - 2)$-tuples $y$ satisfying $y_i^{d-1} = \alpha$ for every
`i : Fin (N - 2)`. -/
noncomputable def firstCoordsFinset (N d : ℕ) (α : ℂ) : Finset (Fin (N - 2) → ℂ) :=
  Fintype.piFinset fun _ : Fin (N - 2) ↦ nthRootFinset (d - 1) α

/-- The explicit finite set of all solutions in $\mathbb{C}^N$ to the power-sum slice system
$\Phi_{F_{N,d}}(x) = 0$ (`main.tex:351-371` and `main.tex:987-995`). -/
noncomputable def powerSumSliceSolutions (N d : ℕ) (α : ℂ) : Finset (Fin N → ℂ) :=
  (firstCoordsFinset N d α).biUnion fun y ↦
    (nthRootFinset d (lastCoordRhs y d)).image (mkSlicePoint y)

private lemma lastCoordRhs_ne_zero {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_small : ((N : ℝ) - 2) * ρ ^ d < 1) {α : ℂ}
    (hα : α = (ρ : ℂ) ^ (d - 1)) {y : Fin (N - 2) → ℂ} (hy : y ∈ firstCoordsFinset N d α) :
    lastCoordRhs y d ≠ 0 := by
  have hy_norm : ∀ i : Fin (N - 2), ‖y i‖ = ρ := fun i ↦ by
    have hmem : y i ∈ nthRootFinset (d - 1) α := (Fintype.mem_piFinset.mp hy) i
    have hpow : y i ^ (d - 1) = (ρ : ℂ) ^ (d - 1) := by
      rw [← hα]
      exact (mem_nthRootFinset_iff (by omega)).mp hmem
    have hnpow : ‖y i‖ ^ (d - 1) = ρ ^ (d - 1) := by
      calc
        ‖y i‖ ^ (d - 1) = ‖y i ^ (d - 1)‖ := (norm_pow (y i) (d - 1)).symm
        _ = ‖(ρ : ℂ) ^ (d - 1)‖ := by rw [hpow]
        _ = ‖(ρ : ℂ)‖ ^ (d - 1) := norm_pow (ρ : ℂ) (d - 1)
        _ = ρ ^ (d - 1) := by rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    exact (pow_left_inj₀ (norm_nonneg _) hρ_pos.le (by omega : d - 1 ≠ 0)).mp hnpow
  have hsum_lt : ‖∑ i : Fin (N - 2), y i ^ d‖ < 1 := by
    calc
      ‖∑ i : Fin (N - 2), y i ^ d‖ ≤ ∑ i : Fin (N - 2), ‖y i ^ d‖ := norm_sum_le _ _
      _ = ∑ i : Fin (N - 2), ρ ^ d := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_pow, hy_norm i]
      _ = ((N : ℝ) - 2) * ρ ^ d := by
        simp [Nat.cast_sub hN]
      _ < 1 := hρ_small
  intro hzero
  rw [lastCoordRhs, neg_eq_zero, add_eq_zero_iff_eq_neg'] at hzero
  rw [hzero, norm_neg, norm_one] at hsum_lt
  exact lt_irrefl (1 : ℝ) hsum_lt

/-- Exact characterization of solutions: for $N \ge 3$ and $d \ge 2$, a point $x \in \mathbb{C}^N$
belongs to `powerSumSliceSolutions N d α` if and only if $\Phi_{F_{N,d}}(x) = 0$. -/
theorem mem_powerSumSliceSolutions_iff {N d : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d) (α : ℂ)
    (x : Fin N → ℂ) :
    x ∈ powerSumSliceSolutions N d α ↔
      sliceSystemMap (diagonalPowerSum ℂ N d) α x = 0 := by
  have hN2 : 2 ≤ N := by omega
  have hd1 : 1 ≤ d - 1 := by omega
  have hd_pos : 1 ≤ d := by omega
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [powerSumSliceSolutions, Finset.mem_biUnion, sliceSystemMap_eq_zero_iff hN2]
  constructor
  · rintro ⟨y, hy, hx_img⟩
    rcases Finset.mem_image.mp hx_img with ⟨z, hz, rfl⟩
    have hy_pow : ∀ i : Fin (N - 2), y i ^ (d - 1) = α := fun i ↦
      (mem_nthRootFinset_iff hd1).mp ((Fintype.mem_piFinset.mp hy) i)
    have hz_pow : z ^ d = lastCoordRhs y d := (mem_nthRootFinset_iff hd_pos).mp hz
    refine ⟨?_, mkSlicePoint_penult hN2 y z, fun i ↦ ?_⟩
    · rw [eval_diagonalPowerSum, sum_fin_split_last_two hN]
      simp only [mkSlicePoint_lt, mkSlicePoint_penult hN2, mkSlicePoint_last hN, one_pow, hz_pow,
        lastCoordRhs]
      ring
    · rw [eval_derivDiffPoly, eval_pderiv_diagonalPowerSum, eval_pderiv_diagonalPowerSum,
        mkSlicePoint_lt, mkSlicePoint_penult hN2, hy_pow i, one_pow, mul_one]
      ring
  · rintro ⟨hf, hx1, hP⟩
    let y : Fin (N - 2) → ℂ := fun i ↦ x ⟨i.1, by have := i.2; omega⟩
    let z : ℂ := x ⟨N - 1, by omega⟩
    have hy_mem : y ∈ firstCoordsFinset N d α := by
      rw [firstCoordsFinset, Fintype.mem_piFinset]
      intro i
      rw [mem_nthRootFinset_iff hd1]
      have hi := hP i
      rw [eval_derivDiffPoly, eval_pderiv_diagonalPowerSum, eval_pderiv_diagonalPowerSum, hx1,
        one_pow, mul_one] at hi
      have hmul : (d : ℂ) * (y i ^ (d - 1) - α) = 0 := by
        dsimp [y]
        linear_combination hi
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd_ne)
    have hz_mem : z ∈ nthRootFinset d (lastCoordRhs y d) := by
      rw [mem_nthRootFinset_iff hd_pos]
      rw [eval_diagonalPowerSum, sum_fin_split_last_two hN, hx1, one_pow] at hf
      dsimp [y, z, lastCoordRhs] at hf ⊢
      linear_combination hf
    refine ⟨y, hy_mem, Finset.mem_image.mpr ⟨z, hz_mem, ?_⟩⟩
    ext ⟨k, hk⟩
    by_cases hk1 : k < N - 2
    · simp [mkSlicePoint, hk1, y]
    · by_cases hk2 : k = N - 2
      · subst hk2
        simpa [mkSlicePoint] using hx1.symm
      · have hk3 : k = N - 1 := by omega
        subst hk3
        simp [mkSlicePoint, hk1, hk2, z]

/-- Exact cardinality $d(d - 1)^{N - 2}$ of `powerSumSliceSolutions N d α` when
$\alpha = \rho^{d-1}$ with $\rho > 0$ and $(N - 2)\rho^d < 1$
(`main.tex:371`, `main.tex:994`). -/
theorem card_powerSumSliceSolutions {N d : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d) {ρ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_small : ((N : ℝ) - 2) * ρ ^ d < 1) {α : ℂ}
    (hα : α = (ρ : ℂ) ^ (d - 1)) :
    (powerSumSliceSolutions N d α).card = d * (d - 1) ^ (N - 2) := by
  have hN2 : 2 ≤ N := by omega
  have hα_ne : α ≠ 0 := by
    rw [hα]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
  have hdisj :
      (↑(firstCoordsFinset N d α) : Set (Fin (N - 2) → ℂ)).PairwiseDisjoint fun y ↦
        (nthRootFinset d (lastCoordRhs y d)).image (mkSlicePoint y) := by
    intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨z₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨z₂, _, heq⟩
    exact hne (mkSlicePoint_inj hN heq.symm).1
  rw [powerSumSliceSolutions, Finset.card_biUnion hdisj]
  have hinner :
      ∀ y ∈ firstCoordsFinset N d α,
        ((nthRootFinset d (lastCoordRhs y d)).image (mkSlicePoint y)).card = d := fun y hy ↦ by
    have hinj : Function.Injective (mkSlicePoint (N := N) y) := fun z₁ z₂ h ↦
      (mkSlicePoint_inj hN h).2
    rw [Finset.card_image_of_injective _ hinj]
    exact card_nthRootFinset (by omega)
      (lastCoordRhs_ne_zero hN2 hd hρ_pos hρ_small hα hy)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm, firstCoordsFinset,
    Fintype.card_piFinset]
  simp [card_nthRootFinset (by omega : 1 ≤ d - 1) hα_ne]

/-- Every point of `powerSumSliceSolutions N d α` (under $N \ge 3$, $d \ge 2$, $\rho > 0$,
$(N - 2)\rho^d < 1$, $\alpha = \rho^{d-1}$) is a simple solution of `sliceSystemPoly`
(`main.tex:373-385`, `main.tex:994-995`). -/
theorem isSimpleSliceSolution_of_mem_powerSumSliceSolutions {N d : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_small : ((N : ℝ) - 2) * ρ ^ d < 1) {α : ℂ}
    (hα : α = (ρ : ℂ) ^ (d - 1)) {x : Fin N → ℂ} (hx : x ∈ powerSumSliceSolutions N d α) :
    IsSimpleSliceSolution (diagonalPowerSum ℂ N d) α x := by
  refine ⟨(mem_powerSumSliceSolutions_iff hN hd α x).mp hx, ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (sliceJacobiMatrix (diagonalPowerSum ℂ N d) α x).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro w hw
  change sliceJacobiMatrix (diagonalPowerSum ℂ N d) α x *ᵥ w = 0 at hw
  rcases Finset.mem_biUnion.mp hx with ⟨y, hy, hx_img⟩
  rcases Finset.mem_image.mp hx_img with ⟨z, hz, rfl⟩
  have hN2 : 2 ≤ N := by omega
  have hα_ne : α ≠ 0 := by
    rw [hα]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
  have hy_ne : ∀ i : Fin (N - 2), y i ≠ 0 := fun i ↦
    ne_zero_of_mem_nthRootFinset (by omega) hα_ne ((Fintype.mem_piFinset.mp hy) i)
  have hz_ne : z ≠ 0 :=
    ne_zero_of_mem_nthRootFinset (by omega)
      (lastCoordRhs_ne_zero hN2 hd hρ_pos hρ_small hα hy) hz
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : ((d - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- Step 1: Row 1 (`x_{N-2} - 1`) forces `w ⟨N - 2, _⟩ = 0`.
  have hw_penult : w ⟨N - 2, by omega⟩ = 0 := by
    have hrow1 := congrFun hw ⟨1, by omega⟩
    simp only [Pi.zero_apply, mulVec, dotProduct, sliceJacobiMatrix_apply,
      sliceSystemPoly_one hN2] at hrow1
    rw [Finset.sum_eq_single ⟨N - 2, by omega⟩] at hrow1
    · simpa [pderiv_X_self] using hrow1
    · intro c _ hc
      have hne : (⟨N - 2, by omega⟩ : Fin N) ≠ c := Ne.symm hc
      simp [pderiv_X_of_ne hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  -- Step 2: Rows `i + 2` force `w ⟨i.1, _⟩ = 0` for all `i : Fin (N - 2)`.
  have hw_first : ∀ i : Fin (N - 2), w ⟨i.1, by have := i.2; omega⟩ = 0 := fun i ↦ by
    have hi_lt : i.1 < N - 2 := i.2
    have hrow := congrFun hw ⟨i.1 + 2, by omega⟩
    simp only [Pi.zero_apply, mulVec, dotProduct, sliceJacobiMatrix_apply,
      sliceSystemPoly_add_two] at hrow
    have hterm :
        ∀ c : Fin N,
          eval (mkSlicePoint y z) (pderiv c (derivDiffPoly (diagonalPowerSum ℂ N d) α i)) * w c =
            if c = ⟨i.1, by omega⟩ then
              (d : ℂ) * ((d - 1 : ℕ) : ℂ) * (y i) ^ (d - 2) * w ⟨i.1, by omega⟩
            else 0 := fun c ↦ by
      by_cases hci : c = ⟨i.1, by omega⟩
      · subst hci
        have hne_pen : (⟨N - 2, by omega⟩ : Fin N) ≠ ⟨i.1, by omega⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          omega
        have hd_sub : d - 1 - 1 = d - 2 := by omega
        rw [ite_eq_left rfl, pderiv_derivDiffPoly, pderiv_diagonalPowerSum,
          pderiv_diagonalPowerSum, ← C_eq_natCast]
        conv_lhs => simp [pderiv_X_of_ne hne_pen, hd_sub]
        ring
      · simp only [hci, ↓reduceIte]
        by_cases hcp : c = ⟨N - 2, by omega⟩
        · rw [hcp, hw_penult, mul_zero]
        · have hne1 : (⟨i.1, by omega⟩ : Fin N) ≠ c := Ne.symm hci
          have hne2 : (⟨N - 2, by omega⟩ : Fin N) ≠ c := Ne.symm hcp
          rw [pderiv_derivDiffPoly]
          simp [pderiv_diagonalPowerSum, pderiv_X_of_ne hne1, pderiv_X_of_ne hne2]
    simp_rw [hterm] at hrow
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrow
    have hcoef_ne : (d : ℂ) * ((d - 1 : ℕ) : ℂ) * (y i) ^ (d - 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hd_ne hd1_ne) (pow_ne_zero _ (hy_ne i))
    exact (mul_eq_zero.mp hrow).resolve_left hcoef_ne
  -- Step 3: Row 0 (`F_{N,d}`) forces `w ⟨N - 1, _⟩ = 0`.
  have hw_last : w ⟨N - 1, by omega⟩ = 0 := by
    have hN1 : 1 ≤ N := by omega
    have hrow0 := congrFun hw ⟨0, hN1⟩
    simp only [Pi.zero_apply, mulVec, dotProduct, sliceJacobiMatrix_apply,
      sliceSystemPoly_zero hN1, eval_pderiv_diagonalPowerSum] at hrow0
    rw [sum_fin_split_last_two hN] at hrow0
    have hsum0 :
        (∑ i : Fin (N - 2),
            (d : ℂ) * mkSlicePoint y z ⟨i.1, by have := i.2; omega⟩ ^ (d - 1) *
              w ⟨i.1, by have := i.2; omega⟩) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hw_first i]
    rw [hsum0, zero_add, hw_penult, mul_zero, zero_add, mkSlicePoint_last hN] at hrow0
    have hcoef_ne : (d : ℂ) * z ^ (d - 1) ≠ 0 := mul_ne_zero hd_ne (pow_ne_zero _ hz_ne)
    exact (mul_eq_zero.mp hrow0).resolve_left hcoef_ne
  ext ⟨k, hk⟩
  by_cases hk1 : k < N - 2
  · exact hw_first ⟨k, hk1⟩
  · by_cases hk2 : k = N - 2
    · subst hk2
      exact hw_penult
    · have hk3 : k = N - 1 := by omega
      subst hk3
      exact hw_last

private lemma sub_two_mul_half_pow_lt_one {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) - 2) * (1 / 2 : ℝ) ^ n < 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm1 : (1 : ℝ) ≤ (m : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    calc
      (((m + 1 : ℕ) : ℝ) - 2) * (1 / 2 : ℝ) ^ (m + 1)
          = (((m : ℝ) - 2) + 1) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) := by push_cast; ring
      _ ≤ (2 * ((m : ℝ) - 2)) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m) := by
        refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((m : ℝ) - 2) * (1 / 2 : ℝ) ^ m := by ring
      _ < 1 := ih

private lemma fermatAlpha_eq_half_pow (n : ℕ) :
    fermatAlpha n = ((1 / 2 : ℝ) : ℂ) ^ (n - 1) := by
  rw [fermatAlpha_eq_inv_two_pow]
  simp

/-- **Lemma 3.1 (`\label{lem:powerpoints}`, `main.tex:344-349`)**: for $n \ge 3$ and
$\alpha = 2^{-(n-1)}$, the slice system (3) for $F_n$ has exact solution finset
`powerSumSliceSolutions n n (fermatAlpha n)` of cardinality $n(n - 1)^{n - 2}$; every solution is
simple and every solution is a smooth zero of $F_n$. -/
theorem lemma_3_1_powerPoints {n : ℕ} (hn : 3 ≤ n) :
    (∀ x : Fin n → ℂ,
        x ∈ powerSumSliceSolutions n n (fermatAlpha n) ↔
          sliceSystemMap (fermatPowerSum ℂ n) (fermatAlpha n) x = 0) ∧
      (powerSumSliceSolutions n n (fermatAlpha n)).card = n * (n - 1) ^ (n - 2) ∧
      (∀ x ∈ powerSumSliceSolutions n n (fermatAlpha n),
        IsSimpleSliceSolution (fermatPowerSum ℂ n) (fermatAlpha n) x ∧
          IsSmoothZero (fermatPowerSum ℂ n) x) := by
  have hd : 2 ≤ n := by omega
  have hρ_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ_small := sub_two_mul_half_pow_lt_one hn
  have hα := fermatAlpha_eq_half_pow n
  refine ⟨fun x ↦ mem_powerSumSliceSolutions_iff hn hd (fermatAlpha n) x,
    card_powerSumSliceSolutions hn hd hρ_pos hρ_small hα, fun x hx ↦ ?_⟩
  have hsimple :=
    isSimpleSliceSolution_of_mem_powerSumSliceSolutions hn hd hρ_pos hρ_small hα hx
  exact ⟨hsimple, hsimple.isSmoothZero (by omega)⟩

/-- **Example 3.2 (`\label{ex:cubic}`, `main.tex:397-411`)**: for $n = 3$, $\alpha = 1/4$ yields
exact cardinality $6$ simple solutions with $x_1 = 1$ and either $(x_0 = 1/2, x_2^3 = -9/8)$ or
$(x_0 = -1/2, x_2^3 = -7/8)$; whereas the unscaled choice $\alpha = 1$ admits the solution
$(-1, 1, 0)$ whose Jacobian determinant vanishes (not simple). -/
theorem example_3_2_cubic :
    (powerSumSliceSolutions 3 3 (fermatAlpha 3)).card = 6 ∧
      (∀ x ∈ powerSumSliceSolutions 3 3 (fermatAlpha 3),
        IsSimpleSliceSolution (fermatPowerSum ℂ 3) (fermatAlpha 3) x ∧
          x 1 = 1 ∧
          ((x 0 = 1 / 2 ∧ x 2 ^ 3 = -9 / 8) ∨ (x 0 = -1 / 2 ∧ x 2 ^ 3 = -7 / 8))) ∧
      sliceSystemMap (fermatPowerSum ℂ 3) 1 ![-1, 1, 0] = 0 ∧
      ¬ IsSimpleSliceSolution (fermatPowerSum ℂ 3) 1 ![-1, 1, 0] := by
  have h3 := lemma_3_1_powerPoints (n := 3) (by decide)
  refine ⟨by simpa using h3.2.1, fun x hx ↦ ?_, ?_, ?_⟩
  · refine ⟨(h3.2.2 x hx).1, ?_⟩
    have hmap := (h3.1 x).mp hx
    rw [sliceSystemMap_eq_zero_iff (by decide)] at hmap
    rcases hmap with ⟨hf, hx1, hP⟩
    have hx1' : x 1 = 1 := hx1
    have hP0 := hP ⟨0, by decide⟩
    rw [eval_derivDiffPoly, eval_pderiv_diagonalPowerSum, eval_pderiv_diagonalPowerSum] at hP0
    change (3 : ℂ) * x 0 ^ 2 - fermatAlpha 3 * ((3 : ℂ) * x 1 ^ 2) = 0 at hP0
    rw [hx1', fermatAlpha_three] at hP0
    have hsq : (x 0 - 1 / 2) * (x 0 + 1 / 2) = 0 := by linear_combination hP0 / 3
    rw [eval_diagonalPowerSum, Fin.sum_univ_three, hx1'] at hf
    refine ⟨hx1', ?_⟩
    rcases mul_eq_zero.mp hsq with hpos | hneg
    · left
      have hx0 : x 0 = 1 / 2 := sub_eq_zero.mp hpos
      refine ⟨hx0, ?_⟩
      rw [hx0] at hf
      linear_combination hf
    · right
      have hx0 : x 0 = -1 / 2 := by linear_combination hneg
      refine ⟨hx0, ?_⟩
      rw [hx0] at hf
      linear_combination hf
  · rw [sliceSystemMap_eq_zero_iff (by decide)]
    refine ⟨?_, rfl, fun i ↦ ?_⟩
    · rw [eval_diagonalPowerSum, Fin.sum_univ_three]
      norm_num
    · fin_cases i
      rw [eval_derivDiffPoly, eval_pderiv_diagonalPowerSum, eval_pderiv_diagonalPowerSum]
      change (3 : ℂ) * (-1 : ℂ) ^ 2 - 1 * ((3 : ℂ) * (1 : ℂ) ^ 2) = 0
      norm_num
  · rintro ⟨_, hunit⟩
    have hcol : ∀ r : Fin 3, sliceJacobiMatrix (fermatPowerSum ℂ 3) 1 ![-1, 1, 0] r 2 = 0 := by
      intro r
      rw [sliceJacobiMatrix_apply]
      fin_cases r
      · rw [sliceSystemPoly_of_val_eq_zero _ _ rfl, eval_pderiv_diagonalPowerSum]
        norm_num
      · rw [sliceSystemPoly_of_val_eq_one _ _ rfl]
        simp
      · rw [sliceSystemPoly_of_two_le _ _ (by decide), pderiv_derivDiffPoly]
        have hne0 : (0 : Fin 3) ≠ 2 := by decide
        have hne1 : (1 : Fin 3) ≠ 2 := by decide
        simp [pderiv_diagonalPowerSum, pderiv_X_of_ne hne0, pderiv_X_of_ne hne1]
    have hdet0 : (sliceJacobiMatrix (fermatPowerSum ℂ 3) 1 ![-1, 1, 0]).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero 2 hcol
    rw [hdet0] at hunit
    exact not_isUnit_zero hunit

end PowerSumSolutions

/-! ### 3. Isolation of simple solutions and persistence (Section 6.1, Lemma 6.1) -/

section CalculusAndPersistence

private lemma contDiff_eval_mvPolynomial {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) :
    ContDiff ℂ (⊤ : ℕ∞ω) (fun x : σ → ℂ ↦ eval x p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C] using (contDiff_const : ContDiff ℂ (⊤ : ℕ∞ω) fun _ : σ → ℂ ↦ a)
  | add p q hp hq =>
    simpa only [eval_add] using hp.add hq
  | mul_X p i hp =>
    have hfun :
        (fun x : σ → ℂ ↦ eval x (p * X i)) = (fun x ↦ eval x p) * (fun x ↦ x i) := by
      ext x
      simp
    rw [hfun]
    exact hp.mul (contDiff_apply ℂ (fun _ : σ ↦ ℂ) i)

private lemma hasFDerivAt_eval_mvPolynomial {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℂ) (x : σ → ℂ) :
    HasFDerivAt (fun y : σ → ℂ ↦ eval y p)
      (∑ i : σ, eval x (pderiv i p) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) i) x := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 :
        (∑ i : σ, eval x (pderiv i (C a : MvPolynomial σ ℂ)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) i) = 0 := by
      simp
    rw [h0]
    exact (hasFDerivAt_const a x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)
  | add p q hp hq =>
    have hsum :
        (∑ i : σ, eval x (pderiv i (p + q)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) i) =
          (∑ i : σ, eval x (pderiv i p) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) i) +
            ∑ i : σ, eval x (pderiv i q) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, eval_add, add_smul]
    rw [hsum]
    exact (hp.add hq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)
  | mul_X p j hp =>
    have hj : HasFDerivAt (fun y : σ → ℂ ↦ y j)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) j) x :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) j).hasFDerivAt
    have hmul := hp.mul hj
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)).congr_fderiv
      ?_
    ext w
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      pderiv_mul, eval_add, eval_mul, eval_X, add_mul, Finset.sum_add_distrib]
    have h1 :
        (∑ i : σ, eval x (pderiv i p) * x j * w i) =
          (∑ i : σ, eval x (pderiv i p) * w i) * x j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 :
        (∑ i : σ, eval x p * eval x (pderiv i (X j : MvPolynomial σ ℂ)) * w i) =
          eval x p * w j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [pderiv_X_of_ne (Ne.symm hij)]
      · intro h
        exact (h (Finset.mem_univ j)).elim
    rw [h1, h2]
    ring

private lemma contDiff_sliceSystemMap {N : ℕ} (f : MvPolynomial (Fin N) ℂ) (α : ℂ) :
    ContDiff ℂ (⊤ : ℕ∞ω) (sliceSystemMap f α) :=
  contDiff_pi.mpr fun r ↦ by
    simpa only [sliceSystemMap_apply] using contDiff_eval_mvPolynomial (sliceSystemPoly f α r)

private lemma hasFDerivAt_sliceSystemMap {N : ℕ} (f : MvPolynomial (Fin N) ℂ) (α : ℂ)
    (x : Fin N → ℂ) :
    HasFDerivAt (sliceSystemMap f α)
      ((sliceJacobiMatrix f α x).mulVecLin.toContinuousLinearMap) x := by
  refine (hasFDerivAt_pi.mpr fun r ↦ by
    simpa only [sliceSystemMap_apply] using
      hasFDerivAt_eval_mvPolynomial (sliceSystemPoly f α r) x).congr_fderiv ?_
  ext w r
  simp [Matrix.mulVec, dotProduct]

private lemma isInvertible_sliceJacobiCLM {N : ℕ} {f : MvPolynomial (Fin N) ℂ} {α : ℂ}
    {x : Fin N → ℂ} (hunit : IsUnit (sliceJacobiMatrix f α x).det) :
    ((sliceJacobiMatrix f α x).mulVecLin.toContinuousLinearMap).IsInvertible := by
  let J := sliceJacobiMatrix f α x
  let _ : Invertible J := Matrix.invertibleOfIsUnitDet J hunit
  let g := (⅟J).mulVecLin.toContinuousLinearMap
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := g) ?_ ?_
  · ext w r
    simp [J, g, Matrix.mulVec_mulVec]
  · ext w r
    simp [J, g, Matrix.mulVec_mulVec]

/-- Every simple complex solution `x` of `sliceSystemPoly f α` is an isolated zero of
`sliceSystemPoly f α` in the Euclidean topology (`main.tex:342`). -/
theorem IsSimpleSliceSolution.isIsolatedZero {N : ℕ} {f : MvPolynomial (Fin N) ℂ} {α : ℂ}
    {x : Fin N → ℂ} (hx : IsSimpleSliceSolution f α x) :
    PaperLib.AlgebraicGeometry.IsIsolatedZero (sliceSystemPoly f α) x := by
  rcases hx with ⟨hmap0, hunit⟩
  let F : Unit × (Fin N → ℂ) → (Fin N → ℂ) := fun p ↦ sliceSystemMap f α p.2
  have hcdf : ContDiffAt ℂ (⊤ : ℕ∞ω) F ((), x) :=
    ((contDiff_sliceSystemMap f α).comp contDiff_snd).contDiffAt
  have hpn : (⊤ : ℕ∞ω) ≠ 0 := by simp
  have hfderiv :
      fderiv ℂ F ((), x) ∘L ContinuousLinearMap.inr ℂ Unit (Fin N → ℂ) =
        (sliceJacobiMatrix f α x).mulVecLin.toContinuousLinearMap := by
    have hF_df : HasFDerivAt F (fderiv ℂ F ((), x)) ((), x) :=
      (hcdf.differentiableAt hpn).hasFDerivAt
    have hinr : HasFDerivAt (fun y : Fin N → ℂ ↦ ((), y))
        (ContinuousLinearMap.inr ℂ Unit (Fin N → ℂ)) x :=
      (hasFDerivAt_const () x).prodMk (hasFDerivAt_id x)
    exact (hF_df.comp x hinr).unique (hasFDerivAt_sliceSystemMap f α x)
  have hinv : (fderiv ℂ F ((), x) ∘L ContinuousLinearMap.inr ℂ Unit (Fin N → ℂ)).IsInvertible := by
    rw [hfderiv]
    exact isInvertible_sliceJacobiCLM hunit
  have hev := hcdf.eventually_apply_eq_iff_implicitFunction hpn hinv
  have hself := hcdf.implicitFunction_apply_self hpn hinv
  have hcont : Continuous (fun y : Fin N → ℂ ↦ ((), y)) := continuous_const.prodMk continuous_id
  have hev_x : ∀ᶠ y in 𝓝 x,
      F ((), y) = F ((), x) ↔ hcdf.implicitFunction hpn hinv () = y :=
    hcont.continuousAt hev
  refine PaperLib.AlgebraicGeometry.isIsolatedZero_iff.mpr
    ⟨fun r ↦ by rw [← sliceSystemMap_apply, hmap0]; rfl,
      {y | F ((), y) = F ((), x) ↔ hcdf.implicitFunction hpn hinv () = y}, hev_x,
      fun y hy hy_zero ↦ ?_⟩
  have hy_map : sliceSystemMap f α y = 0 :=
    funext fun r ↦ by rw [sliceSystemMap_apply]; exact hy_zero r
  have heq : F ((), y) = F ((), x) := by simp [F, hy_map, hmap0]
  have hψ : hcdf.implicitFunction hpn hinv () = y := (hy.mp heq)
  rw [← hψ, hself]

/-- The finite index type of exponent multi-indices in `N` variables of total degree at most `D`. -/
@[ext]
structure MonomialsLe (N D : ℕ) where
  /-- Underlying exponent multi-index in `Fin N →₀ ℕ`. -/
  val : Fin N →₀ ℕ
  /-- Total-degree upper bound `≤ D`. -/
  deg_le : val.sum (fun _ k ↦ k) ≤ D

/-- Equivalence between bounded-sum `Fin N → Fin (D + 1)` tuples and `MonomialsLe N D`. -/
noncomputable def monomialsLeEquiv (N D : ℕ) :
    {e : Fin N → Fin (D + 1) // (∑ i : Fin N, (e i).1) ≤ D} ≃ MonomialsLe N D where
  toFun e :=
    ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (e.1 i).1), by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      simpa using e.2⟩
  invFun s :=
    ⟨fun i ↦ ⟨s.val i, by
        have hsum : (∑ j : Fin N, s.val j) ≤ D := by
          have h := s.deg_le
          rwa [Finsupp.sum_fintype s.val (fun _ k ↦ k) (fun _ ↦ rfl)] at h
        have hle : s.val i ≤ ∑ j : Fin N, s.val j :=
          Finset.single_le_sum (fun j _ ↦ Nat.zero_le (s.val j)) (Finset.mem_univ i)
        omega⟩,
      by
        have h := s.deg_le
        rwa [Finsupp.sum_fintype s.val (fun _ k ↦ k) (fun _ ↦ rfl)] at h⟩
  left_inv e := by
    ext i
    simp
  right_inv s := by
    apply MonomialsLe.ext
    ext i
    simp

noncomputable instance instFintypeMonomialsLe (N D : ℕ) : Fintype (MonomialsLe N D) :=
  Fintype.ofEquiv _ (monomialsLeEquiv N D)

/-- The finite-dimensional complex coefficient vector space of polynomials in `N` variables of
total degree at most `D` (`main.tex:728-735`). -/
abbrev BoundedDegCoeffs (N D : ℕ) : Type :=
  MonomialsLe N D → ℂ

/-- Reconstructs `f : MvPolynomial (Fin N) ℂ` of total degree at most `D` from its coefficient
vector `c : BoundedDegCoeffs N D`. -/
noncomputable def polyOfBoundedCoeffs {N D : ℕ} (c : BoundedDegCoeffs N D) :
    MvPolynomial (Fin N) ℂ :=
  ∑ s : MonomialsLe N D, MvPolynomial.monomial s.val (c s)

/-- Extracts the coefficient vector `BoundedDegCoeffs N D` of `f : MvPolynomial (Fin N) ℂ` on
monomials of total degree at most `D`. -/
noncomputable def boundedCoeffsOfPoly {N : ℕ} (D : ℕ) (f : MvPolynomial (Fin N) ℂ) :
    BoundedDegCoeffs N D :=
  fun s ↦ f.coeff s.val

@[simp]
theorem coeff_polyOfBoundedCoeffs {N D : ℕ} (c : BoundedDegCoeffs N D) (s : Fin N →₀ ℕ) :
    (polyOfBoundedCoeffs c).coeff s =
      if hs : s.sum (fun _ k ↦ k) ≤ D then c ⟨s, hs⟩ else 0 := by
  classical
  unfold polyOfBoundedCoeffs
  rw [coeff_sum]
  by_cases hs : s.sum (fun _ k ↦ k) ≤ D
  · simp only [hs, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨s, hs⟩]
    · simp
    · intro t _ hts
      have hne : t.val ≠ s := fun heq ↦ hts (MonomialsLe.ext heq)
      simp [coeff_monomial, hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · simp only [hs, ↓reduceDIte]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hne : t.val ≠ s := fun heq ↦ hs (heq ▸ t.deg_le)
    simp [coeff_monomial, hne]

@[simp]
theorem boundedCoeffsOfPoly_polyOfBoundedCoeffs {N D : ℕ} (c : BoundedDegCoeffs N D) :
    boundedCoeffsOfPoly D (polyOfBoundedCoeffs c) = c := by
  ext s
  simp [boundedCoeffsOfPoly, s.deg_le]

theorem totalDegree_polyOfBoundedCoeffs_le {N D : ℕ} (c : BoundedDegCoeffs N D) :
    (polyOfBoundedCoeffs c).totalDegree ≤ D := by
  rw [totalDegree, Finset.sup_le_iff]
  intro s hs
  rw [mem_support_iff, coeff_polyOfBoundedCoeffs] at hs
  by_cases hle : s.sum (fun _ k ↦ k) ≤ D
  · exact hle
  · simp [hle] at hs

theorem polyOfBoundedCoeffs_boundedCoeffsOfPoly {N D : ℕ} {f : MvPolynomial (Fin N) ℂ}
    (hf : f.totalDegree ≤ D) :
    polyOfBoundedCoeffs (boundedCoeffsOfPoly D f) = f := by
  ext s
  rw [coeff_polyOfBoundedCoeffs]
  by_cases hs : s.sum (fun _ k ↦ k) ≤ D
  · simp [boundedCoeffsOfPoly, hs]
  · simp only [hs, ↓reduceDIte]
    symm
    by_contra hne
    have hmem : s ∈ f.support := mem_support_iff.mpr hne
    exact hs ((Finset.le_sup (f := fun t : Fin N →₀ ℕ ↦ t.sum fun _ k ↦ k) hmem).trans hf)

private lemma polyOfBoundedCoeffs_eq_sum_C_mul {N D : ℕ} (c : BoundedDegCoeffs N D) :
    polyOfBoundedCoeffs c =
      ∑ s : MonomialsLe N D, C (c s) * MvPolynomial.monomial s.val (1 : ℂ) := by
  unfold polyOfBoundedCoeffs
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [C_mul_monomial, mul_one]

private lemma contDiff_joint_sliceSystemMap {N D : ℕ} (α : ℂ) :
    ContDiff ℂ (⊤ : ℕ∞ω)
      (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
        sliceSystemMap (polyOfBoundedCoeffs p.1) α p.2) := by
  refine contDiff_pi.mpr fun r ↦ ?_
  by_cases hr0 : r.1 = 0
  · have hfun :
        (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
            sliceSystemMap (polyOfBoundedCoeffs p.1) α p.2 r) =
          fun p ↦ ∑ s : MonomialsLe N D,
            p.1 s * eval p.2 (MvPolynomial.monomial s.val (1 : ℂ)) := by
      ext p
      rw [sliceSystemMap_apply, sliceSystemPoly_of_val_eq_zero _ _ hr0,
        polyOfBoundedCoeffs_eq_sum_C_mul]
      simp
    rw [hfun]
    refine ContDiff.sum fun s _ ↦ ?_
    exact ((contDiff_apply ℂ (fun _ : MonomialsLe N D ↦ ℂ) s).comp contDiff_fst).mul
      ((contDiff_eval_mvPolynomial _).comp contDiff_snd)
  · by_cases hr1 : r.1 = 1
    · have hN2 : N - 2 < N := by have := r.2; omega
      have hfun :
          (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
              sliceSystemMap (polyOfBoundedCoeffs p.1) α p.2 r) =
            fun p ↦ p.2 ⟨N - 2, hN2⟩ - 1 := by
        ext p
        rw [sliceSystemMap_apply, sliceSystemPoly_of_val_eq_one _ _ hr1]
        simp
      rw [hfun]
      exact ((contDiff_apply ℂ (fun _ : Fin N ↦ ℂ) (⟨N - 2, hN2⟩ : Fin N)).comp
        contDiff_snd).sub contDiff_const
    · have hr_lt : r.1 < N := r.2
      let i : Fin (N - 2) := ⟨r.1 - 2, by omega⟩
      have hfun :
          (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
              sliceSystemMap (polyOfBoundedCoeffs p.1) α p.2 r) =
            fun p ↦ ∑ s : MonomialsLe N D,
              p.1 s * eval p.2 (derivDiffPoly (MvPolynomial.monomial s.val (1 : ℂ)) α i) := by
        ext p
        rw [sliceSystemMap_apply, sliceSystemPoly_of_two_le _ _ (by omega),
          polyOfBoundedCoeffs_eq_sum_C_mul, derivDiffPoly_sum_C_mul]
        simp [i]
      rw [hfun]
      refine ContDiff.sum fun s _ ↦ ?_
      exact ((contDiff_apply ℂ (fun _ : MonomialsLe N D ↦ ℂ) s).comp contDiff_fst).mul
        ((contDiff_eval_mvPolynomial _).comp contDiff_snd)

private lemma continuous_sum_finset {X α : Type*} [TopologicalSpace X] (t : Finset α)
    (g : α → X → ℂ) (hg : ∀ a ∈ t, Continuous (g a)) :
    Continuous (fun x ↦ ∑ a ∈ t, g a x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma continuous_prod_finset {X α : Type*} [TopologicalSpace X] (t : Finset α)
    (g : α → X → ℂ) (hg : ∀ a ∈ t, Continuous (g a)) :
    Continuous (fun x ↦ ∏ a ∈ t, g a x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a t)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma continuous_joint_sliceJacobiMatrix_det {N D : ℕ} (α : ℂ) :
    Continuous (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
      (sliceJacobiMatrix (polyOfBoundedCoeffs p.1) α p.2).det) := by
  have hentry :
      ∀ r k : Fin N,
        Continuous (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
          sliceJacobiMatrix (polyOfBoundedCoeffs p.1) α p.2 r k) := fun r k ↦ by
    by_cases hr0 : r.1 = 0
    · have hfun :
          (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
              sliceJacobiMatrix (polyOfBoundedCoeffs p.1) α p.2 r k) =
            fun p ↦ ∑ s : MonomialsLe N D,
              p.1 s * eval p.2 (pderiv k (MvPolynomial.monomial s.val (1 : ℂ))) := by
        ext p
        rw [sliceJacobiMatrix_apply, sliceSystemPoly_of_val_eq_zero _ _ hr0,
          polyOfBoundedCoeffs_eq_sum_C_mul]
        simp
      rw [hfun]
      exact continuous_sum_finset _ _ fun s _ ↦
        ((continuous_apply s).comp continuous_fst).mul
          ((contDiff_eval_mvPolynomial _).continuous.comp continuous_snd)
    · by_cases hr1 : r.1 = 1
      · have hN2 : 2 ≤ N := by have := r.2; omega
        have hfun :
            (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
                sliceJacobiMatrix (polyOfBoundedCoeffs p.1) α p.2 r k) =
              fun p ↦ eval p.2 (pderiv k (X (⟨N - 2, by omega⟩ : Fin N) - 1)) := by
          ext p
          rw [sliceJacobiMatrix_apply, sliceSystemPoly_of_val_eq_one _ _ hr1]
        rw [hfun]
        exact (contDiff_eval_mvPolynomial _).continuous.comp continuous_snd
      · have hr_lt : r.1 < N := r.2
        let i : Fin (N - 2) := ⟨r.1 - 2, by omega⟩
        have hfun :
            (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
                sliceJacobiMatrix (polyOfBoundedCoeffs p.1) α p.2 r k) =
              fun p ↦ ∑ s : MonomialsLe N D,
                p.1 s *
                  eval p.2
                    (pderiv k (derivDiffPoly (MvPolynomial.monomial s.val (1 : ℂ)) α i)) := by
          ext p
          rw [sliceJacobiMatrix_apply, sliceSystemPoly_of_two_le _ _ (by omega),
            polyOfBoundedCoeffs_eq_sum_C_mul, derivDiffPoly_sum_C_mul, map_sum]
          simp [i]
        rw [hfun]
        exact continuous_sum_finset _ _ fun s _ ↦
          ((continuous_apply s).comp continuous_fst).mul
            ((contDiff_eval_mvPolynomial _).continuous.comp continuous_snd)
  have hdet_eq :
      (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
          (sliceJacobiMatrix (polyOfBoundedCoeffs p.1) α p.2).det) =
        fun p ↦ ∑ σ : Equiv.Perm (Fin N),
          (↑↑(Equiv.Perm.sign σ) : ℂ) * ∏ k : Fin N,
            sliceJacobiMatrix (polyOfBoundedCoeffs p.1) α p.2 (σ k) k :=
    funext fun p ↦ Matrix.det_apply' _
  rw [hdet_eq]
  refine continuous_sum_finset _ _ fun σ _ ↦ continuous_const.mul ?_
  exact continuous_prod_finset _ _ fun k _ ↦ hentry (σ k) k

private lemma exists_disjoint_balls_finset {X : Type*} [MetricSpace X] (S : Finset X) :
    ∃ ε : ℝ, 0 < ε ∧
      (↑S : Set X).PairwiseDisjoint fun a ↦ Metric.ball a ε := by
  classical
  by_cases hne : S.offDiag.Nonempty
  · let dmin : ℝ := S.offDiag.inf' hne fun p ↦ dist p.1 p.2
    have hdmin_pos : 0 < dmin := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      exact dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2
    refine ⟨dmin / 2, by linarith, fun a ha b hb hab ↦ ?_⟩
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hmem : (a, b) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
    have hd_le : dmin ≤ dist a b := Finset.inf'_le (fun p ↦ dist p.1 p.2) hmem
    have htri : dist a b < dmin := by
      calc
        dist a b ≤ dist a x + dist x b := dist_triangle a x b
        _ = dist x a + dist x b := by rw [dist_comm a x]
        _ < dmin / 2 + dmin / 2 := add_lt_add (Metric.mem_ball.mp hxa) (Metric.mem_ball.mp hxb)
        _ = dmin := by ring
    linarith
  · refine ⟨1, zero_lt_one, fun a ha b hb hab ↦ ?_⟩
    exfalso
    exact hne ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩

private lemma exists_implicit_simpleSliceSolution {N D : ℕ} (c₀ : BoundedDegCoeffs N D)
    (α : ℂ) (a : Fin N → ℂ) (ha_simple : IsSimpleSliceSolution (polyOfBoundedCoeffs c₀) α a)
    {ε : ℝ} (hε_pos : 0 < ε) :
    ∀ᶠ c in 𝓝 c₀,
      ∃ x ∈ Metric.ball a ε, IsSimpleSliceSolution (polyOfBoundedCoeffs c) α x := by
  have hΦ : ContDiff ℂ (⊤ : ℕ∞ω)
      (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
        sliceSystemMap (polyOfBoundedCoeffs p.1) α p.2) :=
    contDiff_joint_sliceSystemMap α
  have hpn : (⊤ : ℕ∞ω) ≠ 0 := by simp
  have hcdf := hΦ.contDiffAt (x := (c₀, a))
  have hfderiv :
      fderiv ℂ (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
          sliceSystemMap (polyOfBoundedCoeffs p.1) α p.2) (c₀, a) ∘L
          ContinuousLinearMap.inr ℂ (BoundedDegCoeffs N D) (Fin N → ℂ) =
        (sliceJacobiMatrix (polyOfBoundedCoeffs c₀) α a).mulVecLin.toContinuousLinearMap := by
    have hΦ_df := (hcdf.differentiableAt hpn).hasFDerivAt
    have hinr : HasFDerivAt (fun y : Fin N → ℂ ↦ (c₀, y))
        (ContinuousLinearMap.inr ℂ (BoundedDegCoeffs N D) (Fin N → ℂ)) a :=
      (hasFDerivAt_const c₀ a).prodMk (hasFDerivAt_id a)
    exact (hΦ_df.comp a hinr).unique (hasFDerivAt_sliceSystemMap (polyOfBoundedCoeffs c₀) α a)
  have hinv :
      (fderiv ℂ (fun p : BoundedDegCoeffs N D × (Fin N → ℂ) ↦
          sliceSystemMap (polyOfBoundedCoeffs p.1) α p.2) (c₀, a) ∘L
        ContinuousLinearMap.inr ℂ (BoundedDegCoeffs N D) (Fin N → ℂ)).IsInvertible := by
    rw [hfderiv]
    exact isInvertible_sliceJacobiCLM ha_simple.2
  obtain ⟨ψ, hψ_self, hψ_cont, hψ_apply⟩ :
      ∃ ψ : BoundedDegCoeffs N D → (Fin N → ℂ),
        ψ c₀ = a ∧ ContinuousAt ψ c₀ ∧
          ∀ᶠ c in 𝓝 c₀,
            sliceSystemMap (polyOfBoundedCoeffs c) α (ψ c) =
              sliceSystemMap (polyOfBoundedCoeffs c₀) α a :=
    ⟨hcdf.implicitFunction hpn hinv, hcdf.implicitFunction_apply_self hpn hinv,
      (hcdf.contDiffAt_implicitFunction hpn hinv).continuousAt,
      hcdf.eventually_apply_implicitFunction hpn hinv⟩
  have hψ_ball : ∀ᶠ c in 𝓝 c₀, ψ c ∈ Metric.ball a ε := by
    have hmem : ψ c₀ ∈ Metric.ball a ε := by
      rw [hψ_self]
      exact Metric.mem_ball_self hε_pos
    exact hψ_cont.eventually (Metric.isOpen_ball.mem_nhds hmem)
  have hdet_cont := continuous_joint_sliceJacobiMatrix_det (N := N) (D := D) α
  let g : BoundedDegCoeffs N D × (Fin N → ℂ) → ℂ :=
    fun p ↦ (sliceJacobiMatrix (polyOfBoundedCoeffs p.1) α p.2).det
  have hg_open : IsOpen {p | g p ≠ 0} := isOpen_ne.preimage hdet_cont
  have hg_mem : (c₀, ψ c₀) ∈ {p | g p ≠ 0} := by
    dsimp [g]
    rw [hψ_self]
    exact ha_simple.2.ne_zero
  have hpair_cont : ContinuousAt (fun c ↦ (c, ψ c)) c₀ :=
    continuousAt_id.prodMk hψ_cont
  have hψ_det : ∀ᶠ c in 𝓝 c₀,
      IsUnit (sliceJacobiMatrix (polyOfBoundedCoeffs c) α (ψ c)).det :=
    (hpair_cont.eventually (hg_open.mem_nhds hg_mem)).mono fun _ hc ↦ Ne.isUnit hc
  exact ((hψ_ball.and hψ_apply).and hψ_det).mono fun c ⟨⟨h1, h2⟩, h3⟩ ↦
    ⟨ψ c, h1, h2.trans ha_simple.1, h3⟩

private lemma eventually_forall_mem_finset {X α : Type*} [TopologicalSpace X] {x₀ : X}
    (s : Finset α) {P : X → α → Prop} (h : ∀ a ∈ s, ∀ᶠ x in 𝓝 x₀, P x a) :
    ∀ᶠ x in 𝓝 x₀, ∀ a ∈ s, P x a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact Filter.Eventually.of_forall fun _ a ha ↦ (Finset.notMem_empty a ha).elim
  | insert a t ha ih =>
    have ha_ev := h a (Finset.mem_insert_self a t)
    have ht_ev := ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    exact (ha_ev.and ht_ev).mono fun x ⟨hxa, hxt⟩ b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hbt
      · exact hxa
      · exact hxt b hbt

/-- **General Persistence of Simple Slice Solutions**: for any polynomial
`f₀ : MvPolynomial (Fin N) ℂ` of total degree at most `D` and any finite set `S₀` of simple
solutions of `sliceSystemPoly f₀ α`, there exists an open neighborhood `𝒰` of
`boundedCoeffsOfPoly D f₀` in `BoundedDegCoeffs N D` such that for every `c ∈ 𝒰`,
`polyOfBoundedCoeffs c` admits a finite set `S` of at least `S₀.card` distinct simple solutions of
`sliceSystemPoly (polyOfBoundedCoeffs c) α` (`main.tex:741-757`). -/
theorem persistence_of_simpleSliceSolutions {N D : ℕ} {f₀ : MvPolynomial (Fin N) ℂ}
    (hf₀ : f₀.totalDegree ≤ D) (α : ℂ) (S₀ : Finset (Fin N → ℂ))
    (hS₀ : ∀ a ∈ S₀, IsSimpleSliceSolution f₀ α a) :
    ∃ 𝒰 : Set (BoundedDegCoeffs N D),
      IsOpen 𝒰 ∧ boundedCoeffsOfPoly D f₀ ∈ 𝒰 ∧
        ∀ c ∈ 𝒰, ∃ S : Finset (Fin N → ℂ),
          S₀.card ≤ S.card ∧
            ∀ x ∈ S, IsSimpleSliceSolution (polyOfBoundedCoeffs c) α x := by
  classical
  have hc₀_poly : polyOfBoundedCoeffs (boundedCoeffsOfPoly D f₀) = f₀ :=
    polyOfBoundedCoeffs_boundedCoeffsOfPoly hf₀
  obtain ⟨ε, hε_pos, hdisj⟩ := exists_disjoint_balls_finset S₀
  have hper_pt :
      ∀ a ∈ S₀, ∀ᶠ c in 𝓝 (boundedCoeffsOfPoly D f₀),
        ∃ x ∈ Metric.ball a ε, IsSimpleSliceSolution (polyOfBoundedCoeffs c) α x := by
    intro a ha
    have ha_simple :
        IsSimpleSliceSolution (polyOfBoundedCoeffs (boundedCoeffsOfPoly D f₀)) α a := by
      rw [hc₀_poly]
      exact hS₀ a ha
    exact exists_implicit_simpleSliceSolution (boundedCoeffsOfPoly D f₀) α a ha_simple hε_pos
  have hall := eventually_forall_mem_finset S₀ hper_pt
  rw [Filter.Eventually, mem_nhds_iff] at hall
  obtain ⟨𝒰, h𝒰_sub, h𝒰_open, hc₀_mem⟩ := hall
  refine ⟨𝒰, h𝒰_open, hc₀_mem, fun c hc ↦ ?_⟩
  have hc_prop := h𝒰_sub hc
  let pick : (Fin N → ℂ) → (Fin N → ℂ) := fun a ↦
    if ha : a ∈ S₀ then (hc_prop a ha).choose else 0
  have hpick_ball : ∀ a ∈ S₀, pick a ∈ Metric.ball a ε := fun a ha ↦ by
    simp only [pick, ha, ↓reduceDIte]
    exact (hc_prop a ha).choose_spec.1
  have hpick_sol : ∀ a ∈ S₀, IsSimpleSliceSolution (polyOfBoundedCoeffs c) α (pick a) :=
    fun a ha ↦ by
      simp only [pick, ha, ↓reduceDIte]
      exact (hc_prop a ha).choose_spec.2
  have hinj : Set.InjOn pick (↑S₀ : Set (Fin N → ℂ)) := by
    intro a₁ ha₁ a₂ ha₂ heq
    by_contra hne
    have hd := hdisj ha₁ ha₂ hne
    refine Set.disjoint_left.mp hd (hpick_ball a₁ ha₁) ?_
    rw [heq]
    exact hpick_ball a₂ ha₂
  refine ⟨S₀.image pick, ?_, fun x hx ↦ ?_⟩
  · rw [Finset.card_image_of_injOn hinj]
  · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact hpick_sol a ha

/-- **Persistence for general diagonal power sums $F_{N,d}$ (`main.tex:995-996`)**: for
$N \ge 3$, $2 \le d \le D$, $\rho > 0$ with $(N - 2)\rho^d < 1$, and $\alpha = \rho^{d-1}$, there
is an open neighborhood `𝒰` of `boundedCoeffsOfPoly D (diagonalPowerSum ℂ N d)` in
`BoundedDegCoeffs N D` such that every `c ∈ 𝒰` has at least $d(d - 1)^{N - 2}$ distinct simple
solutions of `sliceSystemPoly (polyOfBoundedCoeffs c) α`, each a smooth zero. -/
theorem persistence_diagonalPowerSum {N d D : ℕ} (hN : 3 ≤ N) (hd : 2 ≤ d) (hdD : d ≤ D)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_small : ((N : ℝ) - 2) * ρ ^ d < 1) {α : ℂ}
    (hα : α = (ρ : ℂ) ^ (d - 1)) :
    ∃ 𝒰 : Set (BoundedDegCoeffs N D),
      IsOpen 𝒰 ∧ boundedCoeffsOfPoly D (diagonalPowerSum ℂ N d) ∈ 𝒰 ∧
        ∀ c ∈ 𝒰, ∃ S : Finset (Fin N → ℂ),
          d * (d - 1) ^ (N - 2) ≤ S.card ∧
            ∀ x ∈ S, IsSimpleSliceSolution (polyOfBoundedCoeffs c) α x ∧
              IsSmoothZero (polyOfBoundedCoeffs c) x := by
  have hdeg : (diagonalPowerSum ℂ N d).totalDegree ≤ D := by
    rw [totalDegree_diagonalPowerSum (by omega) d]
    exact hdD
  obtain ⟨𝒰, hopen, hmem, hpers⟩ :=
    persistence_of_simpleSliceSolutions hdeg α (powerSumSliceSolutions N d α) fun a ha ↦
      isSimpleSliceSolution_of_mem_powerSumSliceSolutions hN hd hρ_pos hρ_small hα ha
  refine ⟨𝒰, hopen, hmem, fun c hc ↦ ?_⟩
  obtain ⟨S, hcard, hS⟩ := hpers c hc
  rw [card_powerSumSliceSolutions hN hd hρ_pos hρ_small hα] at hcard
  exact ⟨S, hcard, fun x hx ↦ ⟨hS x hx, (hS x hx).isSmoothZero (by omega)⟩⟩

/-- **Lemma 6.1 (`\label{lem:persistence}`, `main.tex:732-739`)**: for $3 \le n \le d$, there is
an open neighborhood $\mathcal{U}$ of $F_n$ in the coefficient space `BoundedDegCoeffs n d` of
polynomials of total degree at most $d$ such that, for every polynomial $f$ of degree at most $d$
whose coefficient vector lies in $\mathcal{U}$, the system $\Phi_f(x) = 0$ has at least
$N = n(n - 1)^{n - 2}$ distinct simple solutions, each a smooth zero of $f$. -/
theorem lemma_6_1_persistence {n d : ℕ} (hn : 3 ≤ n) (hnd : n ≤ d) :
    ∃ 𝒰 : Set (BoundedDegCoeffs n d),
      IsOpen 𝒰 ∧ boundedCoeffsOfPoly d (fermatPowerSum ℂ n) ∈ 𝒰 ∧
        ∀ f : MvPolynomial (Fin n) ℂ,
          f.totalDegree ≤ d → boundedCoeffsOfPoly d f ∈ 𝒰 →
            ∃ S : Finset (Fin n → ℂ),
              n * (n - 1) ^ (n - 2) ≤ S.card ∧
                ∀ x ∈ S, IsSimpleSliceSolution f (fermatAlpha n) x ∧ IsSmoothZero f x := by
  obtain ⟨𝒰, hopen, hmem, hpers⟩ :=
    persistence_diagonalPowerSum hn (by omega) hnd (by norm_num : (0 : ℝ) < 1 / 2)
      (sub_two_mul_half_pow_lt_one hn) (fermatAlpha_eq_half_pow n)
  refine ⟨𝒰, hopen, hmem, fun f hf_deg hf_mem ↦ ?_⟩
  obtain ⟨S, hcard, hS⟩ := hpers (boundedCoeffsOfPoly d f) hf_mem
  rw [polyOfBoundedCoeffs_boundedCoeffsOfPoly hf_deg] at hS
  exact ⟨S, hcard, hS⟩

end CalculusAndPersistence

end Papers.arxiv_2606_11090
