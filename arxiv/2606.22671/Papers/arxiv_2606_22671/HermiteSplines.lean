module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronick Arutyunov, Nikolay Korgin,
   "Interpolations: a linear algebra approach", arXiv:2606.22671,
   https://arxiv.org/abs/2606.22671. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2606_22671.DualScheme

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Two-Point Hermite Interpolation, Global Hermite Splines, and Affine Solution Spaces

Formalization of Sections 1.1, 3.1, and 3.2 of Arutyunov and Korgin (`arXiv:2606.22671v1`,
`splines-eng.tex`) under standard Lean axioms.

## Main declarations

* `pow_X_sub_C_dvd_iff_polyDerivEval_eq_zero`, `mul_pow_X_sub_C_dvd_iff`,
  `eq_zero_of_mem_polySpace_of_hermite_eq_zero`: root-multiplicity divisibility and vanishing in
  $\mathbb{R}_{2n+1}[t]$.
* `hermiteFunctional`, `linearIndependent_hermiteFunctional`, `hermiteDualBasis`,
  `hermitePrimalBasis`, `hermiteBasis₁`, `hermiteBasis₂`,
  `hermiteBasis₁_eq_of_polyDerivEval`, `hermiteBasis₂_eq_of_polyDerivEval`,
  `hermiteDualSubspace₁`, `hermiteDualSubspace₂`, `isCompl_hermiteDualSubspace`,
  `isCompl_hermitePrimalSubspace`: two-point Hermite dual/primal bases, uniqueness
  characterization, and direct sums $\mathbb{R}_{2n+1}[t]^* = R_1 \oplus R_2$,
  $\mathbb{R}_{2n+1}[t] = V_1 \oplus V_2$.
* `hermiteInterpolant`, `hermiteInterpolant_eq_sum`, `existsUnique_hermite_polySpace`,
  `existsUnique_hermite_iteratedDeriv`, `hermiteScheme`,
  `existsUnique_hermiteScheme_interpolant`, `globalHermiteSpline`,
  `contDiff_globalHermiteSpline`, `iteratedDeriv_globalHermiteSpline_node`: two-point Hermite
  interpolation, scheme well-posedness, and global $C^n$ piecewise Hermite splines on finite grids.
* `hermiteHomogeneousSubspace`, `hermiteSolutionAffine`, `mem_hermiteHomogeneousSubspace_iff`,
  `hermiteSolutionSet_eq_vadd`, `direction_hermiteSolutionAffine`,
  `finrank_hermiteHomogeneous_inf_polySpace`, `degree_hermiteInterpolant_le`: homogeneous
  subspace $\mathcal{A}_0$, affine coset $\mathcal{A} = p_* + \mathcal{A}_0$, bounded-degree
  dimension $m - (2n + 1)$, and minimal-degree optimality.

## Source correspondence

* Section 1.1 & Section 3.1: `\label{ex-ermit}` (`globalHermiteSpline`,
  `globalHermiteSpline_eq_panel`, `contDiff_globalHermiteSpline`,
  `iteratedDeriv_globalHermiteSpline_node`), `\label{th-Rnt1t2}` (`existsUnique_hermite_polySpace`,
  `hermiteScheme`, `existsUnique_hermiteScheme_interpolant`), `\label{eq-p_*Rn}`
  (`hermiteInterpolant`, `hermiteInterpolant_eq_sum`, `hermiteBasis₁_eq_of_polyDerivEval`,
  `hermiteBasis₂_eq_of_polyDerivEval`), lines 723–751 (`isCompl_hermiteDualSubspace`,
  `isCompl_hermitePrimalSubspace`).
* Section 3.2: `\label{prop-aff}` (`mem_hermiteHomogeneousSubspace_iff`,
  `hermiteSolutionSet_eq_vadd`, `direction_hermiteSolutionAffine`), `\label{schem-Rm}` and
  lines 829–831 (`hermiteBoundedScheme`, `finrank_hermiteHomogeneous_inf_polySpace`,
  `degree_hermiteInterpolant_le`).

## Formalization Notes

* Section 3.2 (`splines-eng.tex`, line 829, `arXiv:2606.22671v1`) prints the dimension of the
  bounded-degree solution affine space for scheme `\eqref{schem-Rm}` ($m \ge 2n + 1$) as $m - 2n$
  rather than $(m + 1) - (2n + 2) = m - (2n + 1)$ (`finrank_hermiteHomogeneous_inf_polySpace`,
  witnessed at $n = 0, m = 1$ in `hermiteBoundedAffineDim_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2606_22671

open scoped Polynomial
open Polynomial

section TwoPointHermite

/-- Root-multiplicity criterion over $\mathbb{R}$: $(X - t_0)^{n+1}$ divides $p$ if and only if
$p^{(k)}(t_0) = 0$ for all $0 \le k \le n$. -/
theorem pow_X_sub_C_dvd_iff_polyDerivEval_eq_zero (t₀ : ℝ) (n : ℕ) (p : ℝ[X]) :
    (X - C t₀) ^ (n + 1) ∣ p ↔ ∀ k : Fin (n + 1), polyDerivEval k t₀ p = 0 := by
  have hdvd : (X - C t₀) ^ (n + 1) ∣ p ↔ X ^ (n + 1) ∣ Polynomial.taylor t₀ p := by
    refine ⟨fun ⟨q, hq⟩ ↦ ⟨Polynomial.taylor t₀ q, ?_⟩,
      fun ⟨q, hq⟩ ↦ ⟨Polynomial.taylor (-t₀) q, ?_⟩⟩
    · subst hq; simp [Polynomial.taylor_mul, Polynomial.taylor_pow, map_sub]
    · simpa [Polynomial.taylor_taylor, Polynomial.taylor_mul, Polynomial.taylor_pow,
        sub_eq_add_neg] using congr_arg (Polynomial.taylor (-t₀)) hq
  have hcoeff : ∀ k : ℕ, (Polynomial.taylor t₀ p).coeff k = 0 ↔ polyDerivEval k t₀ p = 0 := by
    intro k; rw [Polynomial.taylor_coeff, polyDerivEval_apply]
    have hfac : Polynomial.derivative^[k] p = k.factorial • Polynomial.hasseDeriv k p := by
      rw [← Polynomial.factorial_smul_hasseDeriv]; rfl
    rw [hfac, Polynomial.eval_smul, nsmul_eq_mul, mul_eq_zero]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (Nat.cast_ne_zero.mpr k.factorial_ne_zero)⟩
  rw [hdvd, Polynomial.X_pow_dvd_iff, Fin.forall_iff]
  exact ⟨fun h k hk ↦ (hcoeff k).mp (h k hk), fun h k hk ↦ (hcoeff k).mpr (h k hk)⟩

/-- Two-point root-multiplicity divisibility: for $t_1 \neq t_2$, $(X - t_1)^{n+1}(X - t_2)^{n+1}$
divides $p$ if and only if $p^{(k)}(t_1) = 0$ and $p^{(k)}(t_2) = 0$ for all $0 \le k \le n$. -/
theorem mul_pow_X_sub_C_dvd_iff {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) (p : ℝ[X]) :
    (X - C t₁) ^ (n + 1) * (X - C t₂) ^ (n + 1) ∣ p ↔
      (∀ k : Fin (n + 1), polyDerivEval k t₁ p = 0) ∧
        (∀ k : Fin (n + 1), polyDerivEval k t₂ p = 0) := by
  have hcop : IsCoprime ((X - C t₁) ^ (n + 1)) ((X - C t₂) ^ (n + 1)) :=
    (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit).pow
  rw [← pow_X_sub_C_dvd_iff_polyDerivEval_eq_zero, ← pow_X_sub_C_dvd_iff_polyDerivEval_eq_zero]
  exact ⟨fun hp ↦ ⟨dvd_of_mul_right_dvd hp, dvd_of_mul_left_dvd hp⟩,
    fun ⟨h1, h2⟩ ↦ hcop.mul_dvd h1 h2⟩

/-- Any polynomial in $\mathbb{R}_{2n+1}[t]$ whose derivatives of order $0, \dots, n$ vanish at two
distinct nodes $t_1 \neq t_2$ is identically zero. -/
theorem eq_zero_of_mem_polySpace_of_hermite_eq_zero {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) {n : ℕ} {p : ℝ[X]}
    (hp : p ∈ polySpace (2 * n + 1)) (h₁ : ∀ k : Fin (n + 1), polyDerivEval k t₁ p = 0)
    (h₂ : ∀ k : Fin (n + 1), polyDerivEval k t₂ p = 0) : p = 0 := by
  obtain ⟨q, rfl⟩ := (mul_pow_X_sub_C_dvd_iff h n p).mpr ⟨h₁, h₂⟩
  by_contra hne
  have hq : q ≠ 0 := right_ne_zero_of_mul hne
  have hmon : ((X - C t₁) ^ (n + 1) * (X - C t₂) ^ (n + 1)).Monic :=
    ((Polynomial.monic_X_sub_C t₁).pow (n + 1)).mul ((Polynomial.monic_X_sub_C t₂).pow (n + 1))
  have hdegB : ((X - C t₁) ^ (n + 1) * (X - C t₂) ^ (n + 1)).natDegree = 2 * n + 2 := by
    rw [((Polynomial.monic_X_sub_C t₁).pow (n + 1)).natDegree_mul
      ((Polynomial.monic_X_sub_C t₂).pow (n + 1)),
      (Polynomial.monic_X_sub_C t₁).natDegree_pow, (Polynomial.monic_X_sub_C t₂).natDegree_pow,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]; omega
  have hdeg := mem_polySpace_iff_natDegree.mp hp
  rw [Polynomial.natDegree_mul hmon.ne_zero hq, hdegB] at hdeg; omega

/-- Left-node index embedding $k \mapsto k$ into `Fin (2 * n + 2)` for two-point Hermite data. -/
def hermiteIdx₁ (n : ℕ) (k : Fin (n + 1)) : Fin (2 * n + 2) :=
  ⟨k.val, Nat.lt_of_lt_of_le k.isLt (by omega)⟩

/-- Right-node index embedding $k \mapsto n + 1 + k$ into `Fin (2 * n + 2)`. -/
def hermiteIdx₂ (n : ℕ) (k : Fin (n + 1)) : Fin (2 * n + 2) :=
  ⟨n + 1 + k.val, by have := k.isLt; omega⟩

@[simp, grind =]
theorem val_hermiteIdx₁ (n : ℕ) (k : Fin (n + 1)) : (hermiteIdx₁ n k).val = k.val := rfl

@[simp, grind =]
theorem val_hermiteIdx₂ (n : ℕ) (k : Fin (n + 1)) : (hermiteIdx₂ n k).val = n + 1 + k.val := rfl

private lemma hermiteIdx₁_injective (n : ℕ) : Function.Injective (hermiteIdx₁ n) :=
  fun _ _ h ↦ Fin.ext (by simpa [hermiteIdx₁] using congr_arg Fin.val h)

private lemma hermiteIdx₂_injective (n : ℕ) : Function.Injective (hermiteIdx₂ n) :=
  fun _ _ h ↦ Fin.ext (by
    have hv := congr_arg Fin.val h; simp only [val_hermiteIdx₂] at hv; omega)

private lemma hermiteIdx₁_ne_hermiteIdx₂ (n : ℕ) (k l : Fin (n + 1)) :
    hermiteIdx₁ n k ≠ hermiteIdx₂ n l := by
  intro h; have hv := congr_arg Fin.val h; simp only [val_hermiteIdx₁, val_hermiteIdx₂] at hv; omega

/-- Family of $2n + 2$ Hermite derivative functionals
$(\delta_{t_1}^0, \dots, \delta_{t_1}^n, \delta_{t_2}^0, \dots, \delta_{t_2}^n)$ in
$\mathbb{R}_{2n+1}[t]^*$. -/
noncomputable def hermiteFunctional (n : ℕ) (t₁ t₂ : ℝ) (i : Fin (2 * n + 2)) :
    Module.Dual ℝ (polySpace (2 * n + 1)) :=
  if i.val < n + 1 then polySpaceDerivEval (2 * n + 1) i.val t₁
  else polySpaceDerivEval (2 * n + 1) (i.val - (n + 1)) t₂

theorem hermiteFunctional_def (n : ℕ) (t₁ t₂ : ℝ) (i : Fin (2 * n + 2)) :
    hermiteFunctional n t₁ t₂ i =
      if i.val < n + 1 then polySpaceDerivEval (2 * n + 1) i.val t₁
      else polySpaceDerivEval (2 * n + 1) (i.val - (n + 1)) t₂ := rfl

@[simp, grind =]
theorem hermiteFunctional_hermiteIdx₁ (n : ℕ) (t₁ t₂ : ℝ) (k : Fin (n + 1)) :
    hermiteFunctional n t₁ t₂ (hermiteIdx₁ n k) = polySpaceDerivEval (2 * n + 1) k.val t₁ := by
  simp [hermiteFunctional_def, k.isLt]

@[simp, grind =]
theorem hermiteFunctional_hermiteIdx₂ (n : ℕ) (t₁ t₂ : ℝ) (k : Fin (n + 1)) :
    hermiteFunctional n t₁ t₂ (hermiteIdx₂ n k) = polySpaceDerivEval (2 * n + 1) k.val t₂ := by
  simp [hermiteFunctional_def, show ¬(n + 1 + k.val < n + 1) by omega]

/-- At any single node $t_0 \in \mathbb{R}$, $\delta_{t_0}^0, \dots, \delta_{t_0}^n$ in
$\mathbb{R}_m[t]^*$ are linearly independent whenever $n \le m$. -/
theorem linearIndependent_polySpaceDerivEval_le {n m : ℕ} (hnm : n ≤ m) (t₀ : ℝ) :
    LinearIndependent ℝ (fun k : Fin (n + 1) ↦ polySpaceDerivEval m k.val t₀) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hmem : (shiftedMonomialBasis n t₀ j : ℝ[X]) ∈ polySpace m :=
    Polynomial.degreeLE_mono (Nat.cast_le.mpr hnm) (shiftedMonomialBasis n t₀ j).2
  have heval := LinearMap.congr_fun hc ⟨(shiftedMonomialBasis n t₀ j : ℝ[X]), hmem⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, polySpaceDerivEval_apply, smul_eq_mul,
    LinearMap.zero_apply] at heval
  have hterm : ∀ k : Fin (n + 1), polyDerivEval k.val t₀ (shiftedMonomialBasis n t₀ j : ℝ[X]) =
      if k = j then (j.val.factorial : ℝ) else 0 := fun k ↦ by
    have hrepr := shiftedMonomialBasis_repr_apply n t₀ (shiftedMonomialBasis n t₀ j) k
    rw [Module.Basis.repr_self, Finsupp.single_apply] at hrepr
    rw [(div_eq_iff (Nat.cast_ne_zero.mpr k.val.factorial_ne_zero)).mp hrepr.symm]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  simp only [hterm, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_eq_zero] at heval
  exact heval.resolve_right (Nat.cast_ne_zero.mpr j.val.factorial_ne_zero)

/-- For distinct endpoints $t_1 \neq t_2$, the $2n + 2$ Hermite functionals form a linearly
independent family in $\mathbb{R}_{2n+1}[t]^*$. -/
theorem linearIndependent_hermiteFunctional {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) :
    LinearIndependent ℝ (hermiteFunctional n t₁ t₂) := by
  let Φ : polySpace (2 * n + 1) →ₗ[ℝ] (Fin (2 * n + 2) → ℝ) :=
    LinearMap.pi (hermiteFunctional n t₁ t₂)
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro p hp; ext1
    exact eq_zero_of_mem_polySpace_of_hermite_eq_zero h p.2
      (fun k ↦ by simpa [Φ] using congr_fun hp (hermiteIdx₁ n k))
      (fun k ↦ by simpa [Φ] using congr_fun hp (hermiteIdx₂ n k))
  have hfin : Module.finrank ℝ (polySpace (2 * n + 1)) =
      Module.finrank ℝ (Fin (2 * n + 2) → ℝ) := by
    rw [finrank_polySpace, Module.finrank_fin_fun]
  have hΦ_surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hΦ_inj
  rw [Fintype.linearIndependent_iff]; intro c hc j
  let ej : Fin (2 * n + 2) → ℝ := Pi.single j 1
  obtain ⟨p, hp⟩ := hΦ_surj ej
  have heval := LinearMap.congr_fun hc p
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at heval
  have hterm : ∀ i : Fin (2 * n + 2), hermiteFunctional n t₁ t₂ i p = ej i := congr_fun hp
  simpa [hterm, ej, Pi.single_apply] using heval

/-- Basis of $\mathbb{R}_{2n+1}[t]^*$ formed by `hermiteFunctional n t₁ t₂` when $t_1 \neq t_2$. -/
noncomputable def hermiteDualBasis {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) :
    Module.Basis (Fin (2 * n + 2)) ℝ (Module.Dual ℝ (polySpace (2 * n + 1))) :=
  basisOfLinearIndependentOfCardEqFinrank' (hermiteFunctional n t₁ t₂)
    (linearIndependent_hermiteFunctional h n)
    (by rw [Fintype.card_fin, finrank_dual_eq, finrank_polySpace])

@[simp, grind =]
theorem hermiteDualBasis_apply {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) (i : Fin (2 * n + 2)) :
    hermiteDualBasis h n i = hermiteFunctional n t₁ t₂ i :=
  congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank' (hermiteFunctional n t₁ t₂)
    (linearIndependent_hermiteFunctional h n)
    (by rw [Fintype.card_fin, finrank_dual_eq, finrank_polySpace])) i

/-- Primal basis of $\mathbb{R}_{2n+1}[t]$ biorthogonal to `hermiteDualBasis h n`. -/
noncomputable def hermitePrimalBasis {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) :
    Module.Basis (Fin (2 * n + 2)) ℝ (polySpace (2 * n + 1)) :=
  primalBasisOfDual (hermiteDualBasis h n)

theorem hermitePrimalBasis_def {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) :
    hermitePrimalBasis h n = primalBasisOfDual (hermiteDualBasis h n) := rfl

/-- Left-endpoint Hermite basis polynomials $p_{t_1,0}, \dots, p_{t_1,n} \in
\mathbb{R}_{2n+1}[t]$. -/
noncomputable def hermiteBasis₁ {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) (k : Fin (n + 1)) :
    polySpace (2 * n + 1) := hermitePrimalBasis h n (hermiteIdx₁ n k)

/-- Right-endpoint Hermite basis polynomials $p_{t_2,0}, \dots, p_{t_2,n} \in
\mathbb{R}_{2n+1}[t]$. -/
noncomputable def hermiteBasis₂ {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) (k : Fin (n + 1)) :
    polySpace (2 * n + 1) := hermitePrimalBasis h n (hermiteIdx₂ n k)

theorem hermiteBasis₁_def {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) (k : Fin (n + 1)) :
    hermiteBasis₁ h n k = hermitePrimalBasis h n (hermiteIdx₁ n k) := rfl

theorem hermiteBasis₂_def {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) (k : Fin (n + 1)) :
    hermiteBasis₂ h n k = hermitePrimalBasis h n (hermiteIdx₂ n k) := rfl

/-- Biorthogonality of $p_{t_1,k}$ at the left node $t_1$:
$\delta_{t_1}^l(p_{t_1,k}) = \delta_{l,k}$. -/
theorem polyDerivEval_hermiteBasis₁_left {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) (k l : Fin (n + 1)) :
    polyDerivEval l.val t₁ (hermiteBasis₁ h n k).1 = if l = k then 1 else 0 := by
  rw [hermiteBasis₁_def, hermitePrimalBasis_def]
  have hb := apply_primalBasisOfDual (hermiteDualBasis h n) (hermiteIdx₁ n l) (hermiteIdx₁ n k)
  rw [hermiteDualBasis_apply, hermiteFunctional_hermiteIdx₁, polySpaceDerivEval_apply] at hb
  simpa only [(hermiteIdx₁_injective n).eq_iff] using hb

/-- Vanishing of $p_{t_1,k}$ and its first $n$ derivatives at the right node $t_2$. -/
theorem polyDerivEval_hermiteBasis₁_right {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) (k l : Fin (n + 1)) :
    polyDerivEval l.val t₂ (hermiteBasis₁ h n k).1 = 0 := by
  rw [hermiteBasis₁_def, hermitePrimalBasis_def]
  have hb := apply_primalBasisOfDual (hermiteDualBasis h n) (hermiteIdx₂ n l) (hermiteIdx₁ n k)
  rw [hermiteDualBasis_apply, hermiteFunctional_hermiteIdx₂, polySpaceDerivEval_apply] at hb
  simpa only [(hermiteIdx₁_ne_hermiteIdx₂ n k l).symm, ↓reduceIte] using hb

/-- Vanishing of $p_{t_2,k}$ and its first $n$ derivatives at the left node $t_1$. -/
theorem polyDerivEval_hermiteBasis₂_left {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) (k l : Fin (n + 1)) :
    polyDerivEval l.val t₁ (hermiteBasis₂ h n k).1 = 0 := by
  rw [hermiteBasis₂_def, hermitePrimalBasis_def]
  have hb := apply_primalBasisOfDual (hermiteDualBasis h n) (hermiteIdx₁ n l) (hermiteIdx₂ n k)
  rw [hermiteDualBasis_apply, hermiteFunctional_hermiteIdx₁, polySpaceDerivEval_apply] at hb
  simpa only [hermiteIdx₁_ne_hermiteIdx₂ n l k, ↓reduceIte] using hb

/-- Biorthogonality of $p_{t_2,k}$ at the right node $t_2$:
$\delta_{t_2}^l(p_{t_2,k}) = \delta_{l,k}$. -/
theorem polyDerivEval_hermiteBasis₂_right {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) (k l : Fin (n + 1)) :
    polyDerivEval l.val t₂ (hermiteBasis₂ h n k).1 = if l = k then 1 else 0 := by
  rw [hermiteBasis₂_def, hermitePrimalBasis_def]
  have hb := apply_primalBasisOfDual (hermiteDualBasis h n) (hermiteIdx₂ n l) (hermiteIdx₂ n k)
  rw [hermiteDualBasis_apply, hermiteFunctional_hermiteIdx₂, polySpaceDerivEval_apply] at hb
  simpa only [(hermiteIdx₂_injective n).eq_iff] using hb

/-- Dual subspace $R_1 = \langle \delta_{t_1}^0, \dots, \delta_{t_1}^n \rangle \le
\mathbb{R}_{2n+1}[t]^*$. -/
noncomputable def hermiteDualSubspace₁ (n : ℕ) (t₁ : ℝ) :
    Submodule ℝ (Module.Dual ℝ (polySpace (2 * n + 1))) :=
  Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ polySpaceDerivEval (2 * n + 1) k.val t₁)

/-- Dual subspace $R_2 = \langle \delta_{t_2}^0, \dots, \delta_{t_2}^n \rangle \le
\mathbb{R}_{2n+1}[t]^*$. -/
noncomputable def hermiteDualSubspace₂ (n : ℕ) (t₂ : ℝ) :
    Submodule ℝ (Module.Dual ℝ (polySpace (2 * n + 1))) :=
  Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ polySpaceDerivEval (2 * n + 1) k.val t₂)

theorem hermiteDualSubspace₁_def (n : ℕ) (t₁ : ℝ) :
    hermiteDualSubspace₁ n t₁ =
      Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ polySpaceDerivEval (2 * n + 1) k.val t₁) :=
  rfl

theorem hermiteDualSubspace₂_def (n : ℕ) (t₂ : ℝ) :
    hermiteDualSubspace₂ n t₂ =
      Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ polySpaceDerivEval (2 * n + 1) k.val t₂) :=
  rfl

/-- Left-node dual subspace $R_1$ has dimension $n + 1$ in $\mathbb{R}_{2n+1}[t]^*$. -/
theorem finrank_hermiteDualSubspace₁ (n : ℕ) (t₁ : ℝ) :
    Module.finrank ℝ (hermiteDualSubspace₁ n t₁) = n + 1 := by
  have hli := linearIndependent_polySpaceDerivEval_le (n := n) (m := 2 * n + 1) (by omega) t₁
  rw [hermiteDualSubspace₁_def, finrank_span_eq_card hli, Fintype.card_fin]

/-- Right-node dual subspace $R_2$ has dimension $n + 1$ in $\mathbb{R}_{2n+1}[t]^*$. -/
theorem finrank_hermiteDualSubspace₂ (n : ℕ) (t₂ : ℝ) :
    Module.finrank ℝ (hermiteDualSubspace₂ n t₂) = n + 1 := finrank_hermiteDualSubspace₁ n t₂

private lemma isCompl_span_hermiteIdx {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Module.Basis (Fin (2 * n + 2)) ℝ V) :
    IsCompl (Submodule.span ℝ (Set.range (b ∘ hermiteIdx₁ n)))
      (Submodule.span ℝ (Set.range (b ∘ hermiteIdx₂ n))) := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [Submodule.eq_bot_iff]; intro x ⟨hx1, hx2⟩
    have h1 : ∀ j : Fin (2 * n + 2), n + 1 ≤ j.val → b.repr x j = 0 :=
      Submodule.span_induction
        (fun y hy j hj ↦ by
          rcases hy with ⟨k, rfl⟩
          simp [show hermiteIdx₁ n k ≠ j by
            intro he; have hv := congr_arg Fin.val he; simp at hv; omega])
        (fun _ _ ↦ by simp) (fun _ _ _ _ hf hg j hj ↦ by simp [hf j hj, hg j hj])
        (fun _ _ _ hf j hj ↦ by simp [hf j hj]) hx1
    have h2 : ∀ j : Fin (2 * n + 2), j.val < n + 1 → b.repr x j = 0 :=
      Submodule.span_induction
        (fun y hy j hj ↦ by
          rcases hy with ⟨k, rfl⟩
          simp [show hermiteIdx₂ n k ≠ j by
            intro he; have hv := congr_arg Fin.val he; simp at hv; omega])
        (fun _ _ ↦ by simp) (fun _ _ _ _ hf hg j hj ↦ by simp [hf j hj, hg j hj])
        (fun _ _ _ hf j hj ↦ by simp [hf j hj]) hx2
    exact b.repr.injective (by
      ext j; by_cases hj : j.val < n + 1
      · simp [h2 j hj]
      · simp [h1 j (Nat.not_lt.mp hj)])
  · rw [eq_top_iff]; intro x _; rw [← b.sum_repr x]
    refine sum_mem fun i _ ↦ ?_
    by_cases hi : i.val < n + 1
    · exact Submodule.mem_sup_left (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨i.val, hi⟩, rfl⟩))
    · refine Submodule.mem_sup_right (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨i.val - (n + 1), by omega⟩, congr_arg b ?_⟩))
      ext; simp; omega

/-- Direct-sum decomposition $\mathbb{R}_{2n+1}[t]^* = R_1 \oplus R_2$ for $t_1 \neq t_2$. -/
theorem isCompl_hermiteDualSubspace {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) :
    IsCompl (hermiteDualSubspace₁ n t₁) (hermiteDualSubspace₂ n t₂) := by
  have h1 : (⇑(hermiteDualBasis h n) ∘ hermiteIdx₁ n) =
      fun k : Fin (n + 1) ↦ polySpaceDerivEval (2 * n + 1) k.val t₁ := by ext k p; simp
  have h2 : (⇑(hermiteDualBasis h n) ∘ hermiteIdx₂ n) =
      fun k : Fin (n + 1) ↦ polySpaceDerivEval (2 * n + 1) k.val t₂ := by ext k p; simp
  rw [hermiteDualSubspace₁_def, hermiteDualSubspace₂_def, ← h1, ← h2]
  exact isCompl_span_hermiteIdx (hermiteDualBasis h n)

/-- Primal subspace $V_1 = \langle p_{t_1,0}, \dots, p_{t_1,n} \rangle \le \mathbb{R}_{2n+1}[t]$. -/
noncomputable def hermitePrimalSubspace₁ {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) :
    Submodule ℝ (polySpace (2 * n + 1)) := Submodule.span ℝ (Set.range (hermiteBasis₁ h n))

/-- Primal subspace $V_2 = \langle p_{t_2,0}, \dots, p_{t_2,n} \rangle \le \mathbb{R}_{2n+1}[t]$. -/
noncomputable def hermitePrimalSubspace₂ {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) :
    Submodule ℝ (polySpace (2 * n + 1)) := Submodule.span ℝ (Set.range (hermiteBasis₂ h n))

/-- Direct-sum decomposition $\mathbb{R}_{2n+1}[t] = V_1 \oplus V_2$ of the Hermite primal
subspaces associated with $R_1$ and $R_2$. -/
theorem isCompl_hermitePrimalSubspace {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ) :
    IsCompl (hermitePrimalSubspace₁ h n) (hermitePrimalSubspace₂ h n) :=
  isCompl_span_hermiteIdx (hermitePrimalBasis h n)

/-- Two-point order-$n$ Hermite interpolating polynomial $p_* \in \mathbb{R}_{2n+1}[t]$ for
prescribed derivatives $\alpha_1, \alpha_2 : \{0, \dots, n\} \to \mathbb{R}$ at $t_1 \neq t_2$. -/
noncomputable def hermiteInterpolant {n : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → ℝ) : polySpace (2 * n + 1) :=
  (∑ k : Fin (n + 1), α₁ k • hermiteBasis₁ h n k) + (∑ k : Fin (n + 1), α₂ k • hermiteBasis₂ h n k)

theorem hermiteInterpolant_def {n : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (α₁ α₂ : Fin (n + 1) → ℝ) :
    hermiteInterpolant h α₁ α₂ = (∑ k : Fin (n + 1), α₁ k • hermiteBasis₁ h n k) +
      (∑ k : Fin (n + 1), α₂ k • hermiteBasis₂ h n k) := rfl

/-- Explicit expansion of `hermiteInterpolant` in the left and right Hermite dual bases. -/
theorem hermiteInterpolant_eq_sum {n : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (α₁ α₂ : Fin (n + 1) → ℝ) :
    hermiteInterpolant h α₁ α₂ = (∑ k : Fin (n + 1), α₁ k • hermiteBasis₁ h n k) +
      (∑ k : Fin (n + 1), α₂ k • hermiteBasis₂ h n k) := rfl

/-- Pointwise expansion $p_*(t) = \sum_{k=0}^n \alpha_{1,k} p_{t_1,k}(t) +
\sum_{k=0}^n \alpha_{2,k} p_{t_2,k}(t)$. -/
theorem hermiteInterpolant_eval_eq_sum {n : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → ℝ) (t : ℝ) :
    (hermiteInterpolant h α₁ α₂).1.eval t =
      (∑ k : Fin (n + 1), α₁ k * (hermiteBasis₁ h n k).1.eval t) +
        (∑ k : Fin (n + 1), α₂ k * (hermiteBasis₂ h n k).1.eval t) := by
  simp [hermiteInterpolant_def, Polynomial.eval_finsetSum]

/-- Left-endpoint derivative evaluation of `hermiteInterpolant`:
$p_*^{(k)}(t_1) = \alpha_{1,k}$. -/
theorem polyDerivEval_hermiteInterpolant_left {n : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    polyDerivEval k.val t₁ (hermiteInterpolant h α₁ α₂).1 = α₁ k := by
  rw [hermiteInterpolant_def, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum, map_add,
    map_sum, map_sum]
  simp only [Submodule.coe_smul, map_smul, smul_eq_mul, polyDerivEval_hermiteBasis₁_left,
    polyDerivEval_hermiteBasis₂_left, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]

/-- Right-endpoint derivative evaluation of `hermiteInterpolant`:
$p_*^{(k)}(t_2) = \alpha_{2,k}$. -/
theorem polyDerivEval_hermiteInterpolant_right {n : ℕ} {t₁ t₂ : ℝ} (h : t₁ ≠ t₂)
    (α₁ α₂ : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    polyDerivEval k.val t₂ (hermiteInterpolant h α₁ α₂).1 = α₂ k := by
  rw [hermiteInterpolant_def, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_sum, map_add,
    map_sum, map_sum]
  simp only [Submodule.coe_smul, map_smul, smul_eq_mul, polyDerivEval_hermiteBasis₁_right,
    polyDerivEval_hermiteBasis₂_right, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add]

/-- Existence and uniqueness of the Hermite interpolating polynomial in $\mathbb{R}_{2n+1}[t]$
matching prescribed derivatives of orders $0, \dots, n$ at distinct endpoints $t_1 \neq t_2$. -/
theorem existsUnique_hermite_polySpace {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ)
    (α₁ α₂ : Fin (n + 1) → ℝ) :
    ∃! p : polySpace (2 * n + 1),
      (∀ k : Fin (n + 1), polyDerivEval k.val t₁ p.1 = α₁ k) ∧
        (∀ k : Fin (n + 1), polyDerivEval k.val t₂ p.1 = α₂ k) := by
  refine ⟨hermiteInterpolant h α₁ α₂, ⟨polyDerivEval_hermiteInterpolant_left h α₁ α₂,
    polyDerivEval_hermiteInterpolant_right h α₁ α₂⟩, fun p hp ↦ ?_⟩
  ext1; rw [← sub_eq_zero]
  refine eq_zero_of_mem_polySpace_of_hermite_eq_zero h
    (Submodule.sub_mem _ p.2 (hermiteInterpolant h α₁ α₂).2) (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [map_sub, hp.1 k, polyDerivEval_hermiteInterpolant_left, sub_self]
  · rw [map_sub, hp.2 k, polyDerivEval_hermiteInterpolant_right, sub_self]

/-- Analytic `iteratedDeriv` formulation of two-point Hermite existence and uniqueness in
$\mathbb{R}_{2n+1}[t]$. -/
theorem existsUnique_hermite_iteratedDeriv {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ)
    (α₁ α₂ : Fin (n + 1) → ℝ) :
    ∃! p : polySpace (2 * n + 1),
      (∀ k : Fin (n + 1), iteratedDeriv k.val (fun t ↦ p.1.eval t) t₁ = α₁ k) ∧
        (∀ k : Fin (n + 1), iteratedDeriv k.val (fun t ↦ p.1.eval t) t₂ = α₂ k) := by
  simp_rw [iteratedDeriv_eval_eq_polyDerivEval]; exact existsUnique_hermite_polySpace h n α₁ α₂

/-- Uniqueness characterization of the left-endpoint Hermite basis polynomial $p_{t_1,k}$ by its
degree bound $\mathrm{natDegree}(p) \le 2n + 1$ and Kronecker-delta derivative conditions at $t_1$
and $t_2$. -/
theorem hermiteBasis₁_eq_of_polyDerivEval {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) {n : ℕ}
    (k : Fin (n + 1)) {p : ℝ[X]} (hd : p.natDegree ≤ 2 * n + 1)
    (h₁ : ∀ l : Fin (n + 1), polyDerivEval l.val t₁ p = if l = k then 1 else 0)
    (h₂ : ∀ l : Fin (n + 1), polyDerivEval l.val t₂ p = 0) :
    (hermiteBasis₁ h n k : ℝ[X]) = p :=
  let q : polySpace (2 * n + 1) := ⟨p, mem_polySpace_iff_natDegree.mpr hd⟩
  congr_arg Subtype.val ((existsUnique_hermite_polySpace h n
    (fun l ↦ if l = k then 1 else 0) (fun _ ↦ 0)).unique
    ⟨polyDerivEval_hermiteBasis₁_left h n k, polyDerivEval_hermiteBasis₁_right h n k⟩
    (y₂ := q) ⟨h₁, h₂⟩)

/-- Uniqueness characterization of the right-endpoint Hermite basis polynomial $p_{t_2,k}$ by its
degree bound $\mathrm{natDegree}(p) \le 2n + 1$ and Kronecker-delta derivative conditions at $t_1$
and $t_2$. -/
theorem hermiteBasis₂_eq_of_polyDerivEval {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) {n : ℕ}
    (k : Fin (n + 1)) {p : ℝ[X]} (hd : p.natDegree ≤ 2 * n + 1)
    (h₁ : ∀ l : Fin (n + 1), polyDerivEval l.val t₁ p = 0)
    (h₂ : ∀ l : Fin (n + 1), polyDerivEval l.val t₂ p = if l = k then 1 else 0) :
    (hermiteBasis₂ h n k : ℝ[X]) = p :=
  let q : polySpace (2 * n + 1) := ⟨p, mem_polySpace_iff_natDegree.mpr hd⟩
  congr_arg Subtype.val ((existsUnique_hermite_polySpace h n
    (fun _ ↦ 0) (fun l ↦ if l = k then 1 else 0)).unique
    ⟨polyDerivEval_hermiteBasis₂_left h n k, polyDerivEval_hermiteBasis₂_right h n k⟩
    (y₂ := q) ⟨h₁, h₂⟩)

/-- Pointwise interpolation scheme $\{t_1, t_2 \mid \dots \mid t_1, t_2 \mid \mathbb{R}_{2n+1}[t]\}$
of order $n$ for two-point Hermite splines. -/
noncomputable def hermiteScheme (n : ℕ) (t₁ t₂ : ℝ) : PointwiseInterpScheme where
  order := n
  numConstraints := 2 * n + 2
  nodes i := if i.val % 2 = 0 then t₁ else t₂
  cutoffs r := 2 * (r.val + 1)
  cutoffs_mono _ _ hab := Nat.mul_le_mul_left 2 (Nat.add_le_add_right hab 1)
  cutoffs_le r := (Nat.mul_le_mul_left 2 r.isLt).trans (Nat.le_add_right (2 * n) 2)
  space := polyFuncSpace (2 * n + 1)
  smooth _ hf := contDiff_of_mem_polyFuncSpace hf

@[simp, grind =]
theorem hermiteScheme_order (n : ℕ) (t₁ t₂ : ℝ) : (hermiteScheme n t₁ t₂).order = n := rfl

@[simp, grind =]
theorem hermiteScheme_numConstraints (n : ℕ) (t₁ t₂ : ℝ) :
    (hermiteScheme n t₁ t₂).numConstraints = 2 * n + 2 := rfl

@[simp, grind =]
theorem hermiteScheme_space (n : ℕ) (t₁ t₂ : ℝ) :
    (hermiteScheme n t₁ t₂).space = polyFuncSpace (2 * n + 1) := rfl

/-- The derivative order of constraint $i$ in `hermiteScheme n t₁ t₂` is $\lfloor i / 2 \rfloor$. -/
theorem hermiteScheme_derivOrder (n : ℕ) (t₁ t₂ : ℝ) (i : Fin (2 * n + 2)) :
    (hermiteScheme n t₁ t₂).derivOrder i = i.val / 2 := by
  change (Finset.univ.filter fun r : Fin n ↦ 2 * (r.val + 1) ≤ i.val).card = i.val / 2
  have hle : i.val / 2 ≤ n := by omega
  have heq : (Finset.univ.filter fun r : Fin n ↦ 2 * (r.val + 1) ≤ i.val) =
      (Finset.range (i.val / 2)).attach.map
        ⟨fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le hle⟩,
          fun _ _ h ↦ Subtype.ext (congr_arg Fin.val h)⟩ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    exact ⟨fun hr ↦ ⟨r.val, by omega, Fin.ext rfl⟩,
      fun ⟨w, hw, hr⟩ ↦ by have hv : w = r.val := congr_arg Fin.val hr; omega⟩
  rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- Well-posedness of `hermiteScheme n t₁ t₂` for any distinct endpoints $t_1 \neq t_2$. -/
theorem existsUnique_hermiteScheme_interpolant {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) (n : ℕ)
    (α : Fin (2 * n + 2) → ℝ) :
    ∃! f : ℝ → ℝ, (hermiteScheme n t₁ t₂).IsInterpolant α f := by
  let σ : Fin (2 * n + 2) → Fin (2 * n + 2) := fun i ↦
    if i.val % 2 = 0 then hermiteIdx₁ n ⟨i.val / 2, by omega⟩
    else hermiteIdx₂ n ⟨i.val / 2, by omega⟩
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    have hv := congr_arg Fin.val hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0 <;>
      simp only [σ, ha, hb, ↓reduceIte, val_hermiteIdx₁, val_hermiteIdx₂] at hv <;>
      exact Fin.ext (by omega)
  have heval : (hermiteScheme n t₁ t₂).evalFunctional =
      (polySpaceEquivFuncSpace (2 * n + 1)).symm.dualMap ∘ (hermiteFunctional n t₁ t₂ ∘ σ) := by
    ext i f
    have hord : (hermiteScheme n t₁ t₂).derivOrder i = i.val / 2 :=
      hermiteScheme_derivOrder n t₁ t₂ i
    change iteratedDeriv ((hermiteScheme n t₁ t₂).derivOrder i) f.1
        ((hermiteScheme n t₁ t₂).nodes i) =
      hermiteFunctional n t₁ t₂ (σ i) ((polySpaceEquivFuncSpace (2 * n + 1)).symm f)
    rw [hord]
    change iteratedDeriv (i.val / 2) f.1 (if i.val % 2 = 0 then t₁ else t₂) =
      hermiteFunctional n t₁ t₂ (σ i) ((polySpaceEquivFuncSpace (2 * n + 1)).symm f)
    have hf_eq : f.1 = fun x ↦ (((polySpaceEquivFuncSpace (2 * n + 1)).symm f :
        polySpace (2 * n + 1)) : ℝ[X]).eval x :=
      funext fun x ↦ (polySpaceEquivFuncSpace_symm_eval (2 * n + 1) f x).symm
    rw [hf_eq, iteratedDeriv_eval_eq_polyDerivEval]
    by_cases hmod : i.val % 2 = 0 <;> simp [σ, hmod]
  have hli : LinearIndependent ℝ (hermiteScheme n t₁ t₂).evalFunctional := by
    rw [heval]
    exact ((linearIndependent_hermiteFunctional h n).comp σ hσ_inj).map' _ (LinearEquiv.ker _)
  have _ : FiniteDimensional ℝ (hermiteScheme n t₁ t₂).space :=
    Module.Finite.of_basis ((monomialBasis (2 * n + 1)).map (polySpaceEquivFuncSpace (2 * n + 1)))
  exact existsUnique_isInterpolant_of_linearIndependent (hermiteScheme n t₁ t₂)
    (finrank_polyFuncSpace (2 * n + 1)) hli α

end TwoPointHermite

section GlobalHermiteSpline

private lemma hasDerivAt_if_le {f g : ℝ → ℝ} {c : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h0 : f c = g c) (h1 : deriv f c = deriv g c) (x : ℝ) :
    HasDerivAt (fun y ↦ if y ≤ c then f y else g y)
      (if x ≤ c then deriv f x else deriv g x) x := by
  rcases lt_trichotomy x c with hlt | hxc | hgt
  · split_ifs with hxc_le
    · exact (hf x).hasDerivAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hlt) fun y hy ↦ by
          simp [le_of_lt (Set.mem_Iio.mp hy)])
    · exact absurd hlt.le hxc_le
  · subst hxc; simp only [le_rfl, ↓reduceIte]
    have hleft : HasDerivWithinAt (fun y ↦ if y ≤ x then f y else g y)
        (deriv f x) (Set.Iic x) x :=
      (hf x).hasDerivAt.hasDerivWithinAt.congr
        (fun y hy ↦ by simp [Set.mem_Iic.mp hy]) (by simp)
    have hright : HasDerivWithinAt (fun y ↦ if y ≤ x then f y else g y)
        (deriv f x) (Set.Ici x) x := by
      rw [h1]
      refine (hg x).hasDerivAt.hasDerivWithinAt.congr (fun y hy ↦ ?_) (by simp [h0])
      rcases (Set.mem_Ici.mp hy).lt_or_eq with hxy | hyx
      · simp [not_le.mpr hxy]
      · subst hyx; simp [h0]
    have hunion := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · split_ifs with hxc_le
    · linarith
    · exact (hg x).hasDerivAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hgt) fun y hy ↦ by
          simp [not_le.mpr (Set.mem_Ioi.mp hy)])

private lemma deriv_if_le {f g : ℝ → ℝ} {c : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h0 : f c = g c) (h1 : deriv f c = deriv g c) :
    deriv (fun y ↦ if y ≤ c then f y else g y) =
      fun x ↦ if x ≤ c then deriv f x else deriv g x :=
  funext fun x ↦ (hasDerivAt_if_le hf hg h0 h1 x).deriv

private lemma iteratedDeriv_if_le {n : ℕ} {f g : ℝ → ℝ} {c : ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hmatch : ∀ k ≤ n, iteratedDeriv k f c = iteratedDeriv k g c) :
    ∀ k ≤ n, iteratedDeriv k (fun y ↦ if y ≤ c then f y else g y) =
      fun x ↦ if x ≤ c then iteratedDeriv k f x else iteratedDeriv k g x := by
  intro k hk; induction k with
  | zero => ext x; simp
  | succ k ih =>
    have hlt : (k : WithTop ℕ∞) < (n : WithTop ℕ∞) := by exact_mod_cast Nat.lt_of_succ_le hk
    have hdf := hf.differentiable_iteratedDeriv k hlt
    have hdg := hg.differentiable_iteratedDeriv k hlt
    have h1 : deriv (iteratedDeriv k f) c = deriv (iteratedDeriv k g) c := by
      rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]; exact hmatch (k + 1) hk
    rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hk),
      deriv_if_le hdf hdg (hmatch k (Nat.le_of_succ_le hk)) h1]
    ext x; simp [iteratedDeriv_succ]

private lemma contDiff_if_le {n : ℕ} {f g : ℝ → ℝ} {c : ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (hmatch : ∀ k ≤ n, iteratedDeriv k f c = iteratedDeriv k g c) :
    ContDiff ℝ n (fun y ↦ if y ≤ c then f y else g y) := by
  rw [contDiff_nat_iff_iteratedDeriv]
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [iteratedDeriv_if_le hf hg hmatch m hm]
    refine Continuous.if_le (hf.continuous_iteratedDeriv m (by exact_mod_cast hm))
      (hg.continuous_iteratedDeriv m (by exact_mod_cast hm)) continuous_id continuous_const ?_
    intro x hx; subst hx; exact hmatch m hm
  · rw [iteratedDeriv_if_le hf hg hmatch m hm.le]
    have hlt : (m : WithTop ℕ∞) < (n : WithTop ℕ∞) := by exact_mod_cast hm
    have h1 : deriv (iteratedDeriv m f) c = deriv (iteratedDeriv m g) c := by
      rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]; exact hmatch (m + 1) hm
    exact fun x ↦ (hasDerivAt_if_le (hf.differentiable_iteratedDeriv m hlt)
      (hg.differentiable_iteratedDeriv m hlt) (hmatch m hm.le) h1 x).differentiableAt

/-- Totalized two-point Hermite panel evaluator: evaluates `hermiteInterpolant h α₁ α₂` when
$u \neq v$, and returns $0$ when $u = v$. -/
noncomputable def hermitePanelEval {n : ℕ} (u v : ℝ) (α₁ α₂ : Fin (n + 1) → ℝ) (x : ℝ) : ℝ :=
  if h : u ≠ v then (hermiteInterpolant h α₁ α₂).1.eval x else 0

private lemma hermitePanelEval_of_ne {n : ℕ} {u v : ℝ} (h : u ≠ v) (α₁ α₂ : Fin (n + 1) → ℝ) :
    hermitePanelEval u v α₁ α₂ = fun x ↦ (hermiteInterpolant h α₁ α₂).1.eval x := by
  ext x; simp [hermitePanelEval, h]

/-- Global piecewise Hermite spline of order $n$ on a finite grid $t_0, \dots, t_{M+1}$ matching
prescribed node derivatives $\alpha_{i,k}$ ($0 \le k \le n$) and coinciding on each panel
$[t_i, t_{i+1}]$ with the two-point Hermite interpolant in $\mathbb{R}_{2n+1}[t]$. -/
noncomputable def globalHermiteSpline :
    {M n : ℕ} → (Fin (M + 2) → ℝ) → (Fin (M + 2) → Fin (n + 1) → ℝ) → ℝ → ℝ
  | 0, _, t, α, x => hermitePanelEval (t 0) (t 1) (α 0) (α 1) x
  | M + 1, _, t, α, x =>
    let m : Fin (M + 3) := (Fin.last (M + 1)).castSucc
    if x ≤ t m then globalHermiteSpline (t ∘ Fin.castSucc) (α ∘ Fin.castSucc) x
    else hermitePanelEval (t m) (t (Fin.last (M + 2))) (α m) (α (Fin.last (M + 2))) x

private lemma globalHermiteSpline_package {M n : ℕ} {t : Fin (M + 2) → ℝ} (ht : IsGrid t)
    (α : Fin (M + 2) → Fin (n + 1) → ℝ) :
    ContDiff ℝ n (globalHermiteSpline t α) ∧
      (∀ i : Fin (M + 2), ∀ k : Fin (n + 1),
        iteratedDeriv k.val (globalHermiteSpline t α) (t i) = α i k) ∧
      (∀ i : Fin (M + 1), ∀ x ∈ Set.Icc (t i.castSucc) (t i.succ),
        globalHermiteSpline t α x =
          (hermiteInterpolant ((isGrid_iff _).mp ht (Fin.castSucc_lt_succ (i := i))).ne
            (α i.castSucc) (α i.succ)).1.eval x) := by
  induction M with
  | zero =>
    have hne : t 0 ≠ t 1 := ((isGrid_iff _).mp ht (by decide : (0 : Fin 2) < 1)).ne
    have hfn : globalHermiteSpline t α = fun x ↦ (hermiteInterpolant hne (α 0) (α 1)).1.eval x :=
      hermitePanelEval_of_ne hne (α 0) (α 1)
    refine ⟨by
        rw [hfn]
        simpa using (hermiteInterpolant hne (α 0) (α 1)).1.contDiff_aeval (𝕜 := ℝ) (n := n),
      fun i k ↦ ?_, fun i x _ ↦ by rw [hfn]; fin_cases i; rfl⟩
    rw [hfn, iteratedDeriv_eval_eq_polyDerivEval]
    fin_cases i
    · exact polyDerivEval_hermiteInterpolant_left hne (α 0) (α 1) k
    · exact polyDerivEval_hermiteInterpolant_right hne (α 0) (α 1) k
  | succ M ih =>
    let m : Fin (M + 3) := (Fin.last (M + 1)).castSucc
    have ht_mono : StrictMono t := (isGrid_iff _).mp ht
    have ht' : IsGrid (t ∘ Fin.castSucc) :=
      (isGrid_iff _).mpr fun a b hab ↦ ht_mono (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hlast : t m ≠ t (Fin.last (M + 2)) :=
      (ht_mono (Fin.castSucc_lt_last (Fin.last (M + 1)))).ne
    obtain ⟨hcd_left, hnode_left, hpanel_left⟩ := ih ht' (α ∘ Fin.castSucc)
    let pLast := hermiteInterpolant hlast (α m) (α (Fin.last (M + 2)))
    let g : ℝ → ℝ := hermitePanelEval (t m) (t (Fin.last (M + 2))) (α m) (α (Fin.last (M + 2)))
    have hg_eq : g = fun x ↦ pLast.1.eval x := hermitePanelEval_of_ne hlast _ _
    have hcd_right : ContDiff ℝ n g := by
      rw [hg_eq]; simpa using pLast.1.contDiff_aeval (𝕜 := ℝ) (n := n)
    have hmatch : ∀ k ≤ n,
        iteratedDeriv k (globalHermiteSpline (t ∘ Fin.castSucc) (α ∘ Fin.castSucc)) (t m) =
          iteratedDeriv k g (t m) := fun k hk ↦ by
      let kf : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      have hl := hnode_left (Fin.last (M + 1)) kf
      rw [hg_eq, iteratedDeriv_eval_eq_polyDerivEval]
      exact hl.trans (polyDerivEval_hermiteInterpolant_left hlast _ _ kf).symm
    have hcd : ContDiff ℝ n (globalHermiteSpline t α) := contDiff_if_le hcd_left hcd_right hmatch
    have hiter : ∀ k ≤ n, ∀ x : ℝ, iteratedDeriv k (globalHermiteSpline t α) x =
        if x ≤ t m then
          iteratedDeriv k (globalHermiteSpline (t ∘ Fin.castSucc) (α ∘ Fin.castSucc)) x
        else iteratedDeriv k g x :=
      fun k hk x ↦ congr_fun (iteratedDeriv_if_le hcd_left hcd_right hmatch k hk) x
    refine ⟨hcd, fun i k ↦ ?_, fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [hiter k.val (Nat.lt_succ_iff.mp k.isLt)]
        have hlt : t m < t (Fin.last (M + 2)) := ht_mono (Fin.castSucc_lt_last (Fin.last (M + 1)))
        split_ifs
        · linarith
        · rw [hg_eq, iteratedDeriv_eval_eq_polyDerivEval]
          exact polyDerivEval_hermiteInterpolant_right hlast _ _ k
      · rw [hiter k.val (Nat.lt_succ_iff.mp k.isLt)]
        have hle : t j.castSucc ≤ t m :=
          ht_mono.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
        split_ifs
        exact hnode_left j k
    · intro x hx
      change (if x ≤ t m then
          globalHermiteSpline (t ∘ Fin.castSucc) (α ∘ Fin.castSucc) x else g x) = pLast.1.eval x
      split_ifs with hle
      · have hxm : x = t m := le_antisymm hle hx.1
        subst hxm; simpa [hg_eq] using hmatch 0 (Nat.zero_le n)
      · rw [hg_eq]
    · intro x hx
      have hxm : x ≤ t m :=
        hx.2.trans (ht_mono.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j.succ)))
      change (if x ≤ t m then
          globalHermiteSpline (t ∘ Fin.castSucc) (α ∘ Fin.castSucc) x else g x) = _
      split_ifs
      exact hpanel_left j x hx

/-- The global piecewise Hermite spline of order $n$ is globally $C^n$ on $\mathbb{R}$. -/
theorem contDiff_globalHermiteSpline {M n : ℕ} {t : Fin (M + 2) → ℝ} (ht : IsGrid t)
    (α : Fin (M + 2) → Fin (n + 1) → ℝ) : ContDiff ℝ n (globalHermiteSpline t α) :=
  (globalHermiteSpline_package ht α).1

/-- At every grid node $t_i$, `globalHermiteSpline t α` matches all prescribed derivatives
$\alpha_{i,k}$ for $0 \le k \le n$. -/
theorem iteratedDeriv_globalHermiteSpline_node {M n : ℕ} {t : Fin (M + 2) → ℝ} (ht : IsGrid t)
    (α : Fin (M + 2) → Fin (n + 1) → ℝ) (i : Fin (M + 2)) (k : Fin (n + 1)) :
    iteratedDeriv k.val (globalHermiteSpline t α) (t i) = α i k :=
  (globalHermiteSpline_package ht α).2.1 i k

/-- On every panel $[t_i, t_{i+1}]$, `globalHermiteSpline t α` coincides with the two-point Hermite
polynomial interpolant in $\mathbb{R}_{2n+1}[t]$. -/
theorem globalHermiteSpline_eq_panel {M n : ℕ} {t : Fin (M + 2) → ℝ} (ht : IsGrid t)
    (α : Fin (M + 2) → Fin (n + 1) → ℝ) (i : Fin (M + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (t i.castSucc) (t i.succ)) :
    globalHermiteSpline t α x =
      (hermiteInterpolant ((isGrid_iff _).mp ht (Fin.castSucc_lt_succ (i := i))).ne
        (α i.castSucc) (α i.succ)).1.eval x :=
  (globalHermiteSpline_package ht α).2.2 i x hx

end GlobalHermiteSpline

section AffineBoundarySpace

/-- Homogeneous Hermite subspace
$\mathcal{A}_0 = \{p \in \mathbb{R}[X] \mid p^{(k)}(t_1) = p^{(k)}(t_2) = 0,\; 0 \le k \le n\}$. -/
noncomputable def hermiteHomogeneousSubspace (n : ℕ) (t₁ t₂ : ℝ) : Submodule ℝ ℝ[X] where
  carrier := {p : ℝ[X] | (∀ k : Fin (n + 1), polyDerivEval k.val t₁ p = 0) ∧
    (∀ k : Fin (n + 1), polyDerivEval k.val t₂ p = 0)}
  add_mem' {p q} hp hq := by
    exact ⟨fun k ↦ by rw [map_add, hp.1 k, hq.1 k, add_zero],
      fun k ↦ by rw [map_add, hp.2 k, hq.2 k, add_zero]⟩
  zero_mem' := by exact ⟨fun _ ↦ map_zero _, fun _ ↦ map_zero _⟩
  smul_mem' c {p} hp := by
    exact ⟨fun k ↦ by rw [map_smul, hp.1 k, smul_zero],
      fun k ↦ by rw [map_smul, hp.2 k, smul_zero]⟩

@[simp, grind =]
theorem mem_hermiteHomogeneousSubspace {n : ℕ} {t₁ t₂ : ℝ} {p : ℝ[X]} :
    p ∈ hermiteHomogeneousSubspace n t₁ t₂ ↔
      (∀ k : Fin (n + 1), polyDerivEval k.val t₁ p = 0) ∧
        (∀ k : Fin (n + 1), polyDerivEval k.val t₂ p = 0) := Iff.rfl

/-- Affine subspace $\mathcal{A} \subseteq \mathbb{R}[X]$ of all polynomials satisfying the
two-point order-$n$ Hermite boundary conditions $\alpha_1, \alpha_2$ at $t_1, t_2$. -/
noncomputable def hermiteSolutionAffine (n : ℕ) (t₁ t₂ : ℝ)
    (α₁ α₂ : Fin (n + 1) → ℝ) : AffineSubspace ℝ ℝ[X] where
  carrier := {p : ℝ[X] | (∀ k : Fin (n + 1), polyDerivEval k.val t₁ p = α₁ k) ∧
    (∀ k : Fin (n + 1), polyDerivEval k.val t₂ p = α₂ k)}
  smul_vsub_vadd_mem' c {p₁ p₂ p₃} hp₁ hp₂ hp₃ := by
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · change polyDerivEval k.val t₁ (c • (p₁ - p₂) + p₃) = α₁ k
      rw [map_add, map_smul, map_sub, hp₁.1 k, hp₂.1 k, hp₃.1 k, sub_self, smul_zero, zero_add]
    · change polyDerivEval k.val t₂ (c • (p₁ - p₂) + p₃) = α₂ k
      rw [map_add, map_smul, map_sub, hp₁.2 k, hp₂.2 k, hp₃.2 k, sub_self, smul_zero, zero_add]

@[simp, grind =]
theorem mem_hermiteSolutionAffine {n : ℕ} {t₁ t₂ : ℝ} {α₁ α₂ : Fin (n + 1) → ℝ} {p : ℝ[X]} :
    p ∈ hermiteSolutionAffine n t₁ t₂ α₁ α₂ ↔
      (∀ k : Fin (n + 1), polyDerivEval k.val t₁ p = α₁ k) ∧
        (∀ k : Fin (n + 1), polyDerivEval k.val t₂ p = α₂ k) := Iff.rfl

/-- Factorization characterization of $\mathcal{A}_0$ when $t_1 \neq t_2$:
$p \in \mathcal{A}_0 \iff \exists q \in \mathbb{R}[X],\; p = (X - t_1)^{n+1}(X - t_2)^{n+1} q$. -/
theorem mem_hermiteHomogeneousSubspace_iff {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) {n : ℕ} {p : ℝ[X]} :
    p ∈ hermiteHomogeneousSubspace n t₁ t₂ ↔
      ∃ q : ℝ[X], p = (X - C t₁) ^ (n + 1) * (X - C t₂) ^ (n + 1) * q := by
  rw [mem_hermiteHomogeneousSubspace, ← mul_pow_X_sub_C_dvd_iff h n p]; rfl

/-- Affine coset presentation $\mathcal{A} = p_* + \mathcal{A}_0$. -/
theorem hermiteSolutionAffine_eq_mk' {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) {n : ℕ}
    (α₁ α₂ : Fin (n + 1) → ℝ) :
    hermiteSolutionAffine n t₁ t₂ α₁ α₂ =
      AffineSubspace.mk' (hermiteInterpolant h α₁ α₂).1
        (hermiteHomogeneousSubspace n t₁ t₂) := by
  ext p
  rw [mem_hermiteSolutionAffine, AffineSubspace.mem_mk', vsub_eq_sub,
    mem_hermiteHomogeneousSubspace]
  simp only [map_sub, polyDerivEval_hermiteInterpolant_left,
    polyDerivEval_hermiteInterpolant_right, sub_eq_zero]

/-- Direction subspace of $\mathcal{A}$: $\mathrm{direction}(\mathcal{A}) = \mathcal{A}_0$ whenever
$t_1 \neq t_2$. -/
theorem direction_hermiteSolutionAffine {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) {n : ℕ}
    (α₁ α₂ : Fin (n + 1) → ℝ) :
    (hermiteSolutionAffine n t₁ t₂ α₁ α₂).direction = hermiteHomogeneousSubspace n t₁ t₂ := by
  rw [hermiteSolutionAffine_eq_mk' h α₁ α₂, AffineSubspace.direction_mk']

/-- Explicit polynomial parametrization of $\mathcal{A} = p_* + \mathcal{A}_0$ for
$t_1 \neq t_2$. -/
theorem hermiteSolutionSet_eq_vadd {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) {n : ℕ}
    (α₁ α₂ : Fin (n + 1) → ℝ) :
    (hermiteSolutionAffine n t₁ t₂ α₁ α₂ : Set ℝ[X]) =
      {p : ℝ[X] | ∃ q : ℝ[X],
        p = (hermiteInterpolant h α₁ α₂).1 +
          (X - C t₁) ^ (n + 1) * (X - C t₂) ^ (n + 1) * q} := by
  ext p
  rw [SetLike.mem_coe, hermiteSolutionAffine_eq_mk' h α₁ α₂, AffineSubspace.mem_mk', vsub_eq_sub,
    mem_hermiteHomogeneousSubspace_iff h]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, eq_add_of_sub_eq' hq⟩, fun ⟨q, hq⟩ ↦ ⟨q, by subst hq; simp⟩⟩

/-- Bounded-degree Hermite interpolation scheme
$\{t_1, t_2 \mid \dots \mid t_1, t_2 \mid \mathbb{R}_m[t]\}$ in $\mathbb{R}_m[t]$. -/
noncomputable def hermiteBoundedScheme (n m : ℕ) (t₁ t₂ : ℝ) : PointwiseInterpScheme where
  order := n
  numConstraints := 2 * n + 2
  nodes i := if i.val % 2 = 0 then t₁ else t₂
  cutoffs r := 2 * (r.val + 1)
  cutoffs_mono _ _ hab := Nat.mul_le_mul_left 2 (Nat.add_le_add_right hab 1)
  cutoffs_le r := (Nat.mul_le_mul_left 2 r.isLt).trans (Nat.le_add_right (2 * n) 2)
  space := polyFuncSpace m
  smooth _ hf := contDiff_of_mem_polyFuncSpace hf

/-- For $t_1 \neq t_2$ and $2n + 1 \le m$, `hermiteBoundedScheme n m t₁ t₂` admits an interpolant
in $\mathbb{R}_m[t]$ for any data $\alpha \in \mathbb{R}^{2n+2}$. -/
theorem exists_hermiteBoundedScheme_interpolant {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) {n m : ℕ}
    (hm : 2 * n + 1 ≤ m) (α : Fin (2 * n + 2) → ℝ) :
    ∃ f : ℝ → ℝ, (hermiteBoundedScheme n m t₁ t₂).IsInterpolant α f := by
  obtain ⟨f, hf, _⟩ := existsUnique_hermiteScheme_interpolant h n α
  change f ∈ polyFuncSpace (2 * n + 1) ∧
    ∀ i : Fin (hermiteScheme n t₁ t₂).numConstraints,
      iteratedDeriv ((hermiteScheme n t₁ t₂).derivOrder i) f
        ((hermiteScheme n t₁ t₂).nodes i) = α i at hf
  rw [mem_polyFuncSpace_iff] at hf
  rcases hf with ⟨⟨p, hp, rfl⟩, hcond⟩
  refine ⟨fun t ↦ p.eval t,
    mem_polyFuncSpace_iff.mpr ⟨p, Polynomial.degreeLE_mono (Nat.cast_le.mpr hm) hp, rfl⟩, hcond⟩

/-- Exact dimension of the bounded-degree homogeneous Hermite subspace: for $t_1 \neq t_2$ and
$2n + 1 \le m$, $\dim_{\mathbb{R}}(\mathcal{A}_0 \cap \mathbb{R}_m[t]) = m - (2n + 1)$. -/
theorem finrank_hermiteHomogeneous_inf_polySpace {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) {n m : ℕ}
    (hm : 2 * n + 1 ≤ m) :
    Module.finrank ℝ ↥(hermiteHomogeneousSubspace n t₁ t₂ ⊓ polySpace m) = m - (2 * n + 1) := by
  let Φ : polySpace m →ₗ[ℝ] ((Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) :=
    (LinearMap.pi fun k : Fin (n + 1) ↦ polySpaceDerivEval m k.val t₁).prod
      (LinearMap.pi fun k : Fin (n + 1) ↦ polySpaceDerivEval m k.val t₂)
  have hsurj : Function.Surjective Φ := fun ⟨α₁, α₂⟩ ↦
    ⟨⟨(hermiteInterpolant h α₁ α₂).1,
        Polynomial.degreeLE_mono (Nat.cast_le.mpr hm) (hermiteInterpolant h α₁ α₂).2⟩,
      Prod.ext (funext (polyDerivEval_hermiteInterpolant_left h α₁ α₂))
        (funext (polyDerivEval_hermiteInterpolant_right h α₁ α₂))⟩
  have hrange : Module.finrank ℝ (LinearMap.range Φ) = 2 * n + 2 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
      Module.finrank_fin_fun]; omega
  have hker_map : (LinearMap.ker Φ).map (polySpace m).subtype =
      hermiteHomogeneousSubspace n t₁ t₂ ⊓ polySpace m := by
    ext p
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
      mem_hermiteHomogeneousSubspace, Φ, LinearMap.coe_prod, Function.prod_apply, Prod.mk_eq_zero,
      funext_iff, LinearMap.pi_apply, polySpaceDerivEval_apply, Pi.zero_apply]
    exact ⟨fun ⟨q, hq, hp⟩ ↦ by subst hp; exact ⟨hq, q.2⟩, fun ⟨hq, hpm⟩ ↦ ⟨⟨p, hpm⟩, hq, rfl⟩⟩
  have hker_finrank : Module.finrank ℝ (LinearMap.ker Φ) =
      Module.finrank ℝ ↥(hermiteHomogeneousSubspace n t₁ t₂ ⊓ polySpace m) := by
    rw [← hker_map]
    exact (Submodule.equivMapOfInjective (polySpace m).subtype Subtype.val_injective
      (LinearMap.ker Φ)).finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hrange, hker_finrank, finrank_polySpace] at hrn; omega

/-- Concrete witness for the bounded-degree dimension discrepancy noted in the module header: at
$n = 0, m = 1$ with nodes $0 \neq 1$,
$\dim(\mathcal{A}_0 \cap \mathbb{R}_1[t]) = 0 \neq 1 - 2\cdot 0$. -/
theorem hermiteBoundedAffineDim_discrepancy :
    Module.finrank ℝ ↥(hermiteHomogeneousSubspace 0 0 1 ⊓ polySpace 1) = 0 ∧
      1 - 2 * 0 = 1 ∧
      Module.finrank ℝ ↥(hermiteHomogeneousSubspace 0 0 1 ⊓ polySpace 1) ≠ 1 - 2 * 0 := by
  have hdim := finrank_hermiteHomogeneous_inf_polySpace (by norm_num : (0 : ℝ) ≠ 1)
    (show 2 * 0 + 1 ≤ 1 by decide)
  exact ⟨hdim, rfl, by omega⟩

/-- Minimal-degree optimality of `hermiteInterpolant`: among all polynomials $q \in \mathcal{A}$,
$p_*$ minimizes both $\deg$ and $\mathrm{natDegree}$, and any $q \in \mathcal{A}$ with $q \neq p_*$
satisfies $\mathrm{natDegree}(q) \ge 2n + 2$. -/
theorem degree_hermiteInterpolant_le {t₁ t₂ : ℝ} (h : t₁ ≠ t₂) {n : ℕ}
    (α₁ α₂ : Fin (n + 1) → ℝ) {q : ℝ[X]} (hq : q ∈ hermiteSolutionAffine n t₁ t₂ α₁ α₂) :
    (hermiteInterpolant h α₁ α₂).1.degree ≤ q.degree ∧
      (hermiteInterpolant h α₁ α₂).1.natDegree ≤ q.natDegree ∧
      (q ≠ (hermiteInterpolant h α₁ α₂).1 → 2 * n + 1 < q.natDegree) := by
  by_cases hqdeg : q.natDegree ≤ 2 * n + 1
  · let q₀ : polySpace (2 * n + 1) := ⟨q, mem_polySpace_iff_natDegree.mpr hqdeg⟩
    have hp_eq := (existsUnique_hermite_polySpace h n α₁ α₂).unique
      (y₁ := q₀) (mem_hermiteSolutionAffine.mp hq)
      ⟨polyDerivEval_hermiteInterpolant_left h α₁ α₂,
        polyDerivEval_hermiteInterpolant_right h α₁ α₂⟩
    have hqe : q = (hermiteInterpolant h α₁ α₂).1 := congr_arg Subtype.val hp_eq
    subst hqe; exact ⟨le_rfl, le_rfl, fun hne ↦ absurd rfl hne⟩
  · push Not at hqdeg
    have hq_ne : q ≠ 0 := by rintro rfl; simp at hqdeg
    have hp_le := mem_polySpace_iff_natDegree.mp (hermiteInterpolant h α₁ α₂).2
    have hdeg_lt : ((2 * n + 1 : ℕ) : WithBot ℕ) < q.degree := by
      rw [Polynomial.degree_eq_natDegree hq_ne, Nat.cast_lt]; exact hqdeg
    exact ⟨(Polynomial.mem_degreeLE.mp (hermiteInterpolant h α₁ α₂).2).trans hdeg_lt.le,
      hp_le.trans hqdeg.le, fun _ ↦ hqdeg⟩

end AffineBoundarySpace

end Papers.arxiv_2606_22671
