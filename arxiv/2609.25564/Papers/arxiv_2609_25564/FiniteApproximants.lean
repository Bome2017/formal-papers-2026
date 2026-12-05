module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alisson M. Silva, "Finite
   Rodriguez-Villegas Approximants to the Riemann $ξ$-Function", arXiv:2609.25564 (v1),
   https://arxiv.org/abs/2609.25564. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25564.ThetaLogisticProfile
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Finite Rodríguez-Villegas Approximants

This module formalizes the theory of finite Rodríguez-Villegas approximants to the Riemann
$\xi$-function constructed from the Bernstein polynomials of the theta--logistic profile $P_\xi$
in Alisson M. Silva, *Finite Rodríguez-Villegas Approximants to the Riemann $\xi$-Function*
(`arXiv:2609.25564v1`), under standard Lean axioms:

1. **Bernstein polynomials and symmetry**: explicit real and complex evaluations of
   `bernsteinProfilePoly E`, agreement with Mathlib's `bernsteinApproximation E` on
   `unitInterval`, and reflection symmetry $B_E P_\xi(1 - x) = B_E P_\xi(x)$.
2. **Numerator polynomials, Möbius--Bernstein identity, reciprocity, and Hilbert--Poincaré
   series**: explicit evaluation of `rvNumeratorPoly E` and `genBinomPoly a E`, the rational
   Möbius--Bernstein identity $U_E(q) = (1 - q)^E B_E P_\xi(-q / (1 - q))$ for $q \ne 1$,
   coefficient symmetry $u_{E, E - j} = u_{E, j}$ and reciprocity $U_E(q) = q^E U_E(q^{-1})$
   for even $E$ and $q \ne 0$, the relation $Z_E(s) = H_E(-s)$, and the Hilbert--Poincaré
   power-series identity matching the $n$-th coefficient of $U_E(q) / (1 - q)^{E + 1}$ with
   $H_E(n)$ for all $n \ge 0$.
3. **Exact Beta expansion and integral representation**: termwise Euler Beta expansion of
   $\frac{\sin(\pi s)}{\pi} \int_0^1 B_E P_\xi(x) x^{s - 1} (1 - x)^{-s}\,\mathrm{d}x$,
   Euler's reflection identity reducing the $j$-th Beta summand to
   $u_{E, j} \binom{E - j - s}{E}$, and the exact Beta-type integral representation of
   `finiteRVTransform E s` on $0 < \mathrm{Re}\,s < 1$.
4. **Finite functional equation**: symmetry $Z_E(1 - s) = Z_E(s)$ proved on the critical strip
   by substituting $x \mapsto 1 - x$ into the integral formula and extended to a global
   polynomial identity $(Z_E \circ (1 - X)) = Z_E$ over $\mathbb{C}$.
5. **Bernstein uniform approximation and local uniform convergence**: uniform convergence
   $\|B_E P_\xi - P_\xi\|_\infty \to 0$ on $[0, 1]$, the explicit compact-subset error bound in
   $0 < \mathrm{Re}\,s < 1$, and local uniform convergence $Z_E(s) \to \xi(s)$ across the open
   critical strip (both along all $E \to \infty$ and along even degrees $E = 2m$).

## Main declarations

- `bernsteinProfilePoly_eval`, `bernsteinProfilePoly_aeval`,
  `bernsteinProfilePoly_eval_eq_bernsteinApproximation`, `bernsteinProfilePoly_comp_one_sub`,
  `bernsteinProfilePoly_eval_one_sub`, `bernsteinProfilePoly_aeval_one_sub`
- `rvNumeratorPoly_eval`, `rvNumeratorPoly_aeval`, `rvNumeratorPoly_eval_eq_mobius_bernstein`,
  `rvNumeratorPoly_aeval_eq_mobius_bernstein`, `rvNumeratorCoeff_symm`,
  `rvNumeratorPoly_eval_reciprocity`, `rvNumeratorPoly_reciprocity`
- `genBinomPoly_eval`, `finiteRVTransform_eq_sum`, `finiteRVTransform_eq_hilbertPoly_eval_neg`,
  `coeff_rvGeneratingSeries_eq_hilbertPoly`, `eventually_coeff_rvGeneratingSeries_eq_hilbertPoly`
- `bernsteinProfilePoly_beta_expansion`, `gamma_reflection_eq_genBinomPoly`,
  `finiteRVTransform_eq_integral`, `finiteRVTransform_eq_intervalIntegral`
- `finiteRVTransform_one_sub_of_mem_strip`, `finiteRVPoly_comp_one_sub`,
  `finiteRVTransform_one_sub`
- `tendstoUniformlyOn_bernsteinProfilePoly`, `sSup_abs_bernsteinProfilePoly_sub_eq_norm`,
  `tendsto_sSup_bernsteinProfilePoly_sub_zero`, `exists_compact_strip_uniform_bound`,
  `tendstoUniformlyOn_finiteRVTransform_of_isCompact`,
  `tendstoLocallyUniformlyOn_finiteRVTransform`,
  `tendstoLocallyUniformlyOn_finiteRVTransform_even`, `finite_approximants_properties`

## Source correspondence

- `main.tex` (`arXiv:2609.25564v1`, Section 3, lines 217--307):
  - Equation `(eq:bernstein-polynomial)` (lines 219--226): `bernsteinProfilePoly_eval`,
    `bernsteinProfilePoly_aeval`, `bernsteinProfilePoly_eval_eq_bernsteinApproximation`
  - Equations `(eq:numerator)`, `(eq:finite-rv-transform)`, and Hilbert--Poincaré series
    representation `(eq:rv-generating-function)` (lines 55--61, 227--241):
    `rvNumeratorPoly_eval`, `rvNumeratorPoly_aeval`, `genBinomPoly_eval`,
    `finiteRVTransform_eq_sum`, `finiteRVTransform_eq_hilbertPoly_eval_neg`,
    `coeff_rvGeneratingSeries_eq_hilbertPoly`,
    `eventually_coeff_rvGeneratingSeries_eq_hilbertPoly`
  - Theorem 3.1 (`\label{thm:finite-approximants}`, lines 243--272) and Proof (lines 274--307):
    - `(eq:mobius-bernstein)`: `rvNumeratorPoly_eval_eq_mobius_bernstein`,
      `rvNumeratorPoly_aeval_eq_mobius_bernstein`
    - `(eq:reciprocity)` and $u_{E, j} = u_{E, E - j}$: `rvNumeratorCoeff_symm`,
      `rvNumeratorPoly_eval_reciprocity`, `rvNumeratorPoly_reciprocity`
    - `(eq:beta-expansion)` and Gamma reflection: `bernsteinProfilePoly_beta_expansion`,
      `gamma_reflection_eq_genBinomPoly`
    - `(eq:finite-integral)`: `finiteRVTransform_eq_integral`,
      `finiteRVTransform_eq_intervalIntegral`
    - $B_E P_\xi(1 - x) = B_E P_\xi(x)$ and `(eq:finite-functional-equation)`:
      `bernsteinProfilePoly_comp_one_sub`, `bernsteinProfilePoly_eval_one_sub`,
      `finiteRVTransform_one_sub_of_mem_strip`, `finiteRVPoly_comp_one_sub`,
      `finiteRVTransform_one_sub`
    - $\|B_E P_\xi - P_\xi\|_\infty \to 0$, compact-subset uniform bound, and
      `(eq:local-uniform-limit)`: `tendstoUniformlyOn_bernsteinProfilePoly`,
      `sSup_abs_bernsteinProfilePoly_sub_eq_norm`,
      `tendsto_sSup_bernsteinProfilePoly_sub_zero`, `exists_compact_strip_uniform_bound`,
      `tendstoLocallyUniformlyOn_finiteRVTransform`,
      `tendstoLocallyUniformlyOn_finiteRVTransform_even`, `finite_approximants_properties`
-/

public section

namespace Papers.arxiv_2609_25564

open Complex Real Filter MeasureTheory Set Topology Polynomial
open scoped BigOperators Topology unitInterval

/-! ### 1. Bernstein polynomial evaluations, `bernsteinApproximation` bridge, and symmetry -/

/-- Explicit real evaluation of the Bernstein polynomial $B_E P_\xi(x)$. -/
theorem bernsteinProfilePoly_eval (E : ℕ) (x : ℝ) :
    (bernsteinProfilePoly E).eval x =
      ∑ j ∈ Finset.range (E + 1),
        thetaLogisticProfile ((j : ℝ) / (E : ℝ)) * (E.choose j : ℝ) *
          x ^ j * (1 - x) ^ (E - j) := by
  rw [bernsteinProfilePoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.coe_evalRingHom, bernsteinPolynomial, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_natCast]
  ring

private lemma aeval_ofReal_eq_eval (p : ℝ[X]) (x : ℝ) :
    Polynomial.aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
  simpa using Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (R := ℝ) (A := ℂ) x p

private lemma aeval_C_real (z : ℂ) (r : ℝ) :
    Polynomial.aeval z (C r : ℝ[X]) = (r : ℂ) := by
  rw [Polynomial.aeval_C]
  rfl

/-- Explicit complex evaluation of the Bernstein polynomial $B_E P_\xi(z)$. -/
theorem bernsteinProfilePoly_aeval (E : ℕ) (z : ℂ) :
    Polynomial.aeval z (bernsteinProfilePoly E) =
      ∑ j ∈ Finset.range (E + 1),
        (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ) *
          z ^ j * (1 - z) ^ (E - j) := by
  rw [bernsteinProfilePoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C_real]
  simp only [bernsteinPolynomial, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X,
    map_natCast]
  ring

private lemma bernsteinProfilePoly_aeval_ofReal (E : ℕ) (x : ℝ) :
    Polynomial.aeval (x : ℂ) (bernsteinProfilePoly E) =
      (((bernsteinProfilePoly E).eval x : ℝ) : ℂ) :=
  aeval_ofReal_eq_eval (bernsteinProfilePoly E) x

/-- On $[0, 1]$ (`unitInterval`), `bernsteinProfilePoly E` agrees pointwise with Mathlib's
`bernsteinApproximation E` applied to `thetaLogisticProfileContinuousMap`. -/
theorem bernsteinProfilePoly_eval_eq_bernsteinApproximation (E : ℕ) (x : unitInterval) :
    (bernsteinProfilePoly E).eval (x : ℝ) =
      bernsteinApproximation E thetaLogisticProfileContinuousMap x := by
  rw [bernsteinProfilePoly_eval, bernsteinApproximation.apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernstein_apply, smul_eq_mul, thetaLogisticProfileContinuousMap_apply]
  simp only [bernstein.z]
  ring

private lemma sum_range_succ_reflect {α : Type*} [AddCommMonoid α] (E : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.range (E + 1), f (E - j) = ∑ j ∈ Finset.range (E + 1), f j :=
  Finset.sum_bij (fun j _ ↦ E - j)
    (fun j _ ↦ Finset.mem_range_succ_iff.mpr (Nat.sub_le E j))
    (fun i hi j hj hij ↦ by
      have hi' := Finset.mem_range_succ_iff.mp hi
      have hj' := Finset.mem_range_succ_iff.mp hj
      omega)
    (fun j hj ↦ by
      have hj' := Finset.mem_range_succ_iff.mp hj
      exact ⟨E - j, Finset.mem_range_succ_iff.mpr (Nat.sub_le E j), by omega⟩)
    (fun _ _ ↦ rfl)

private lemma thetaLogisticProfile_sub_div {E j : ℕ} (hj : j ≤ E) :
    thetaLogisticProfile (((E - j : ℕ) : ℝ) / (E : ℝ)) =
      thetaLogisticProfile ((j : ℝ) / (E : ℝ)) := by
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    rfl
  · have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
    have hj_mem : (j : ℝ) / (E : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg j) hE_pos.le,
        (div_le_one hE_pos).mpr (Nat.cast_le.mpr hj)⟩
    have hdiv : ((E - j : ℕ) : ℝ) / (E : ℝ) = 1 - (j : ℝ) / (E : ℝ) := by
      rw [Nat.cast_sub hj, sub_div, div_self hE_pos.ne']
    rw [hdiv, thetaLogisticProfile_symm hj_mem]

/-- Polynomial reflection identity $(B_E P_\xi)(1 - X) = B_E P_\xi(X)$ in $\mathbb{R}[X]$. -/
theorem bernsteinProfilePoly_comp_one_sub (E : ℕ) :
    (bernsteinProfilePoly E).comp (1 - X) = bernsteinProfilePoly E := by
  rw [bernsteinProfilePoly_def, Polynomial.sum_comp]
  have hflip :
      ∑ j ∈ Finset.range (E + 1),
          (C (thetaLogisticProfile ((j : ℝ) / (E : ℝ))) *
            bernsteinPolynomial ℝ E j).comp (1 - X) =
        ∑ j ∈ Finset.range (E + 1),
          C (thetaLogisticProfile (((E - (E - j) : ℕ) : ℝ) / (E : ℝ))) *
            bernsteinPolynomial ℝ E (E - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ E := Finset.mem_range_succ_iff.mp hj
    rw [Polynomial.mul_comp, Polynomial.C_comp, bernsteinPolynomial.flip ℝ E j hj_le,
      Nat.sub_sub_self hj_le]
  rw [hflip, sum_range_succ_reflect E
    (fun k ↦ C (thetaLogisticProfile (((E - k : ℕ) : ℝ) / (E : ℝ))) * bernsteinPolynomial ℝ E k)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [thetaLogisticProfile_sub_div (Finset.mem_range_succ_iff.mp hj)]

/-- Real reflection symmetry $B_E P_\xi(1 - x) = B_E P_\xi(x)$ for all $x \in \mathbb{R}$. -/
theorem bernsteinProfilePoly_eval_one_sub (E : ℕ) (x : ℝ) :
    (bernsteinProfilePoly E).eval (1 - x) = (bernsteinProfilePoly E).eval x := by
  have h := congrArg (Polynomial.eval x) (bernsteinProfilePoly_comp_one_sub E)
  simpa [Polynomial.eval_comp] using h

/-- Complex reflection symmetry $B_E P_\xi(1 - z) = B_E P_\xi(z)$ for all $z \in \mathbb{C}$. -/
theorem bernsteinProfilePoly_aeval_one_sub (E : ℕ) (z : ℂ) :
    Polynomial.aeval (1 - z) (bernsteinProfilePoly E) =
      Polynomial.aeval z (bernsteinProfilePoly E) := by
  have h := congrArg (Polynomial.aeval z) (bernsteinProfilePoly_comp_one_sub E)
  simpa [Polynomial.aeval_comp] using h

/-! ### 2. Numerator identities, reciprocity, generalized binomials, and Hilbert series -/

/-- Explicit real evaluation of the numerator polynomial $U_E(q)$. -/
theorem rvNumeratorPoly_eval (E : ℕ) (q : ℝ) :
    (rvNumeratorPoly E).eval q =
      ∑ j ∈ Finset.range (E + 1), rvNumeratorCoeff E j * q ^ j := by
  rw [rvNumeratorPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Explicit complex evaluation of the numerator polynomial $U_E(q)$. -/
theorem rvNumeratorPoly_aeval (E : ℕ) (q : ℂ) :
    Polynomial.aeval q (rvNumeratorPoly E) =
      ∑ j ∈ Finset.range (E + 1), (rvNumeratorCoeff E j : ℂ) * q ^ j := by
  rw [rvNumeratorPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C_real]
  simp

/-- Complex Möbius--Bernstein identity
$$U_E(q) = (1 - q)^E B_E P_\xi\!\left(-\frac{q}{1 - q}\right)$$
for every $E \in \mathbb{N}$ and $q \in \mathbb{C} \setminus \{1\}$. -/
theorem rvNumeratorPoly_aeval_eq_mobius_bernstein (E : ℕ) {q : ℂ} (hq : q ≠ 1) :
    Polynomial.aeval q (rvNumeratorPoly E) =
      (1 - q) ^ E * Polynomial.aeval (-q / (1 - q)) (bernsteinProfilePoly E) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq.symm
  rw [rvNumeratorPoly_aeval, bernsteinProfilePoly_aeval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ E := Finset.mem_range_succ_iff.mp hj
  have hsub : 1 - -q / (1 - q) = (1 - q)⁻¹ := by
    field_simp [h1q]
    ring
  have hsplit : (1 - q) ^ E = (1 - q) ^ j * (1 - q) ^ (E - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj_le]
  have hpow1 : (1 - q) ^ j * (-q / (1 - q)) ^ j = (-1 : ℂ) ^ j * q ^ j := by
    rw [← mul_pow, mul_div_cancel₀ _ h1q, neg_eq_neg_one_mul, mul_pow]
  have hpow2 : (1 - q) ^ (E - j) * ((1 - q)⁻¹) ^ (E - j) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ h1q, one_pow]
  rw [rvNumeratorCoeff_apply, hsub, hsplit]
  push_cast
  symm
  calc (1 - q) ^ j * (1 - q) ^ (E - j) *
          ((thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ) *
            (-q / (1 - q)) ^ j * ((1 - q)⁻¹) ^ (E - j))
      = (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ) *
          ((1 - q) ^ j * (-q / (1 - q)) ^ j) *
          ((1 - q) ^ (E - j) * ((1 - q)⁻¹) ^ (E - j)) := by ring
    _ = (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ) *
          ((-1 : ℂ) ^ j * q ^ j) * 1 := by rw [hpow1, hpow2]
    _ = (-1 : ℂ) ^ j * (E.choose j : ℂ) *
          (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * q ^ j := by ring

/-- Real Möbius--Bernstein identity
$$U_E(q) = (1 - q)^E B_E P_\xi\!\left(-\frac{q}{1 - q}\right)$$
for every $E \in \mathbb{N}$ and $q \in \mathbb{R} \setminus \{1\}$. -/
theorem rvNumeratorPoly_eval_eq_mobius_bernstein (E : ℕ) {q : ℝ} (hq : q ≠ 1) :
    (rvNumeratorPoly E).eval q =
      (1 - q) ^ E * (bernsteinProfilePoly E).eval (-q / (1 - q)) := by
  apply Complex.ofReal_injective
  have hqC : (q : ℂ) ≠ 1 := by exact_mod_cast hq
  have h := rvNumeratorPoly_aeval_eq_mobius_bernstein E hqC
  have ha1 : Polynomial.aeval (q : ℂ) (rvNumeratorPoly E) =
      (((rvNumeratorPoly E).eval q : ℝ) : ℂ) :=
    aeval_ofReal_eq_eval (rvNumeratorPoly E) q
  have harg : (-(q : ℂ) / (1 - (q : ℂ))) = ((-q / (1 - q) : ℝ) : ℂ) := by push_cast; rfl
  rw [ha1, harg, bernsteinProfilePoly_aeval_ofReal] at h
  exact_mod_cast h

/-- Coefficient symmetry $u_{E, E - j} = u_{E, j}$ of `rvNumeratorCoeff` for even $E$ and
$j \le E$. -/
theorem rvNumeratorCoeff_symm {E j : ℕ} (hEven : Even E) (hj : j ≤ E) :
    rvNumeratorCoeff E (E - j) = rvNumeratorCoeff E j := by
  rw [rvNumeratorCoeff_apply, rvNumeratorCoeff_apply, Nat.choose_symm hj,
    thetaLogisticProfile_sub_div hj]
  have hsign : (-1 : ℝ) ^ (E - j) = (-1 : ℝ) ^ j := by
    have hprod : (-1 : ℝ) ^ (E - j) * (-1 : ℝ) ^ j = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hj, hEven.neg_one_pow]
    have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
      rw [← mul_pow]
      norm_num
    calc (-1 : ℝ) ^ (E - j) = ((-1 : ℝ) ^ (E - j) * (-1 : ℝ) ^ j) * (-1 : ℝ) ^ j := by
          rw [mul_assoc, hsq, mul_one]
      _ = (-1 : ℝ) ^ j := by rw [hprod, one_mul]
  rw [hsign]

/-- Complex reciprocity identity $U_E(q) = q^E U_E(q^{-1})$ for even $E$ and $q \ne 0$. -/
theorem rvNumeratorPoly_reciprocity {E : ℕ} (hEven : Even E) {q : ℂ} (hq : q ≠ 0) :
    Polynomial.aeval q (rvNumeratorPoly E) =
      q ^ E * Polynomial.aeval q⁻¹ (rvNumeratorPoly E) := by
  rw [rvNumeratorPoly_aeval, rvNumeratorPoly_aeval, Finset.mul_sum]
  have hrhs :
      ∑ j ∈ Finset.range (E + 1), q ^ E * ((rvNumeratorCoeff E j : ℂ) * (q⁻¹) ^ j) =
        ∑ j ∈ Finset.range (E + 1), (rvNumeratorCoeff E (E - j) : ℂ) * q ^ (E - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ E := Finset.mem_range_succ_iff.mp hj
    have hpow : q ^ E * (q⁻¹) ^ j = q ^ (E - j) := by
      have hsplit : q ^ E = q ^ (E - j) * q ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq, one_pow, mul_one]
    rw [rvNumeratorCoeff_symm hEven hj_le]
    calc q ^ E * ((rvNumeratorCoeff E j : ℂ) * (q⁻¹) ^ j)
        = (rvNumeratorCoeff E j : ℂ) * (q ^ E * (q⁻¹) ^ j) := by ring
      _ = (rvNumeratorCoeff E j : ℂ) * q ^ (E - j) := by rw [hpow]
  rw [hrhs, sum_range_succ_reflect E (fun k ↦ (rvNumeratorCoeff E k : ℂ) * q ^ k)]

/-- Real reciprocity identity $U_E(q) = q^E U_E(q^{-1})$ for even $E$ and $q \ne 0$. -/
theorem rvNumeratorPoly_eval_reciprocity {E : ℕ} (hEven : Even E) {q : ℝ} (hq : q ≠ 0) :
    (rvNumeratorPoly E).eval q = q ^ E * (rvNumeratorPoly E).eval q⁻¹ := by
  apply Complex.ofReal_injective
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq
  have h := rvNumeratorPoly_reciprocity hEven hqC
  have ha1 : Polynomial.aeval (q : ℂ) (rvNumeratorPoly E) =
      (((rvNumeratorPoly E).eval q : ℝ) : ℂ) :=
    aeval_ofReal_eq_eval (rvNumeratorPoly E) q
  have ha2 : Polynomial.aeval ((q⁻¹ : ℝ) : ℂ) (rvNumeratorPoly E) =
      (((rvNumeratorPoly E).eval q⁻¹ : ℝ) : ℂ) :=
    aeval_ofReal_eq_eval (rvNumeratorPoly E) q⁻¹
  rw [Complex.ofReal_inv] at ha2
  rw [ha1, ha2] at h
  exact_mod_cast h

/-- Product expansion of the generalized binomial polynomial $\binom{a - s}{E}$. -/
theorem genBinomPoly_eval (a s : ℂ) (E : ℕ) :
    (genBinomPoly a E).eval s =
      (E.factorial : ℂ)⁻¹ * ∏ k ∈ Finset.range E, (a - s - (k : ℂ)) := by
  rw [genBinomPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, descPochhammer_eval_eq_prod_range]

/-- Explicit summation formula for `finiteRVTransform E s`. -/
theorem finiteRVTransform_eq_sum (E : ℕ) (s : ℂ) :
    finiteRVTransform E s =
      ∑ j ∈ Finset.range (E + 1),
        (rvNumeratorCoeff E j : ℂ) * (genBinomPoly ((E : ℂ) - (j : ℂ)) E).eval s := by
  rw [finiteRVTransform_apply, finiteRVPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma coeff_invOneSubPow_succ (d m : ℕ) :
    PowerSeries.coeff m (PowerSeries.invOneSubPow ℂ (d + 1) : PowerSeries ℂ) =
      ((m + d).choose d : ℂ) := by
  rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk, add_comm]

/-- Equivalence between `PowerSeries.invOneSubPow` and `((1 - X)⁻¹) ^ (E + 1)` in the
Hilbert--Poincaré generating series `rvGeneratingSeries E`. -/
theorem rvGeneratingSeries_eq_mul_inv (E : ℕ) :
    rvGeneratingSeries E =
      (((rvNumeratorPoly E).map (Complex.ofRealHom : ℝ →+* ℂ) : ℂ[X]) : PowerSeries ℂ) *
        ((1 - PowerSeries.X : PowerSeries ℂ)⁻¹) ^ (E + 1) := by
  rw [rvGeneratingSeries_def]
  congr 1
  have hconst : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℂ) ≠ 0 := by
    simp
  have hmk1 : (1 - PowerSeries.X : PowerSeries ℂ)⁻¹ = PowerSeries.mk 1 := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one hconst]
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℂ
  rw [hmk1, PowerSeries.mk_one_pow_eq_mk_choose_add,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]

private lemma genBinomPoly_eval_neg_natCast {E j : ℕ} (hj : j ≤ E) (n : ℕ) :
    (genBinomPoly ((E : ℂ) - (j : ℂ)) E).eval (-(n : ℂ)) =
      if j ≤ n then ((n - j + E).choose E : ℂ) else 0 := by
  rw [genBinomPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  split_ifs with hjn
  · have harg : (E : ℂ) - (j : ℂ) - -(n : ℂ) = ((n - j + E : ℕ) : ℂ) := by
      rw [Nat.cast_add, Nat.cast_sub hjn]
      ring
    rw [harg, Nat.cast_choose_eq_descPochhammer_div (K := ℂ) (n - j + E) E, div_eq_inv_mul]
  · have harg : (E : ℂ) - (j : ℂ) - -(n : ℂ) = ((n + (E - j) : ℕ) : ℂ) := by
      rw [Nat.cast_add, Nat.cast_sub hj]
      ring
    have hlt : n + (E - j) < E := by omega
    rw [harg, descPochhammer_eval_natCast_of_lt hlt, mul_zero]

private lemma coe_poly_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    ((∑ i ∈ s, f i : ℂ[X]) : PowerSeries ℂ) = ∑ i ∈ s, (f i : PowerSeries ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Direct coefficient evaluation of $U_E(q) / (1 - q)^{E + 1}$ in terms of the finite
Rodríguez-Villegas transform $Z_E(-n)$ for every integer $n \ge 0$. -/
theorem coeff_rvGeneratingSeries_eq_finiteRVTransform_neg (E n : ℕ) :
    PowerSeries.coeff n (rvGeneratingSeries E) = finiteRVTransform E (-(n : ℂ)) := by
  rw [rvGeneratingSeries_def, finiteRVTransform_eq_sum]
  set ψ : PowerSeries ℂ := (PowerSeries.invOneSubPow ℂ (E + 1) : PowerSeries ℂ)
  have hpoly :
      (((rvNumeratorPoly E).map (Complex.ofRealHom : ℝ →+* ℂ) : ℂ[X]) : PowerSeries ℂ) =
        ∑ j ∈ Finset.range (E + 1),
          PowerSeries.C (rvNumeratorCoeff E j : ℂ) * PowerSeries.X ^ j := by
    rw [rvNumeratorPoly_def, Polynomial.map_sum, coe_poly_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [-rvNumeratorCoeff_apply]
  rw [hpoly, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ E := Finset.mem_range_succ_iff.mp hj
  have hcomm :
      PowerSeries.C (rvNumeratorCoeff E j : ℂ) * PowerSeries.X ^ j * ψ =
        PowerSeries.C (rvNumeratorCoeff E j : ℂ) * (ψ * PowerSeries.X ^ j) := by
    rw [mul_assoc, mul_comm (PowerSeries.X ^ j) ψ]
  rw [hcomm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow' ψ j n,
    genBinomPoly_eval_neg_natCast hj_le n]
  congr 1
  split_ifs with hjn
  · exact coeff_invOneSubPow_succ E (n - j)
  · rfl

/-- Polynomial identity identifying Mathlib's canonical eventual Hilbert polynomial
`rvHilbertPoly E` (`Polynomial.hilbertPoly`) of $U_E(q) / (1 - q)^{E + 1}$ with $Z_E(-X)$. -/
theorem rvHilbertPoly_eq_finiteRVPoly_comp_neg (E : ℕ) :
    rvHilbertPoly E = (finiteRVPoly E).comp (-X) := by
  symm
  rw [rvHilbertPoly_def]
  refine Polynomial.eq_hilbertPoly_of_forall_coeff_eq_eval 0 fun n _ ↦ ?_
  rw [← rvGeneratingSeries_def, coeff_rvGeneratingSeries_eq_finiteRVTransform_neg,
    finiteRVTransform_apply, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]

/-- Polynomial identity $Z_E(X) = H_E(-X)$ expressing `finiteRVPoly E` as the reflection of the
canonical Hilbert polynomial `rvHilbertPoly E`. -/
theorem finiteRVPoly_eq_rvHilbertPoly_comp_neg (E : ℕ) :
    finiteRVPoly E = (rvHilbertPoly E).comp (-X) := by
  rw [rvHilbertPoly_eq_finiteRVPoly_comp_neg, Polynomial.comp_assoc, Polynomial.neg_comp,
    Polynomial.X_comp, neg_neg, Polynomial.comp_X]

/-- Relation $Z_E(s) = H_E(-s)$ between the finite Rodríguez-Villegas transform and Mathlib's
canonical eventual Hilbert polynomial `rvHilbertPoly E` of $U_E(q) / (1 - q)^{E + 1}$. -/
theorem finiteRVTransform_eq_hilbertPoly_eval_neg (E : ℕ) (s : ℂ) :
    finiteRVTransform E s = (rvHilbertPoly E).eval (-s) := by
  rw [finiteRVTransform_apply, finiteRVPoly_eq_rvHilbertPoly_comp_neg, Polynomial.eval_comp,
    Polynomial.eval_neg, Polynomial.eval_X]

/-- Evaluation identity $H_E(s) = Z_E(-s)$ for `rvHilbertPoly E`. -/
theorem rvHilbertPoly_eval (E : ℕ) (s : ℂ) :
    (rvHilbertPoly E).eval s = finiteRVTransform E (-s) := by
  rw [finiteRVTransform_eq_hilbertPoly_eval_neg, neg_neg]

/-- Hilbert--Poincaré power-series identity: because $\deg U_E \le E < E + 1$, the $n$-th
power-series coefficient of $U_E(q) / (1 - q)^{E + 1}$ equals $H_E(n) = Z_E(-n)$ for every
integer $n \ge 0$. -/
theorem coeff_rvGeneratingSeries_eq_hilbertPoly (E n : ℕ) :
    PowerSeries.coeff n (rvGeneratingSeries E) = (rvHilbertPoly E).eval (n : ℂ) := by
  rw [coeff_rvGeneratingSeries_eq_finiteRVTransform_neg, rvHilbertPoly_eval]

/-- Eventual Hilbert-polynomial representation of the coefficients of `rvGeneratingSeries E`. -/
theorem eventually_coeff_rvGeneratingSeries_eq_hilbertPoly (E : ℕ) :
    ∀ᶠ n in atTop,
      PowerSeries.coeff n (rvGeneratingSeries E) = (rvHilbertPoly E).eval (n : ℂ) :=
  Filter.Eventually.of_forall (coeff_rvGeneratingSeries_eq_hilbertPoly E)

/-! ### 3. Exact Beta expansion, Gamma reflection, and integral representation -/

private lemma sin_pi_mul_ne_zero_of_strip {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
  intro hzero
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  rw [hzero, div_zero] at hrefl
  have h1 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have h2 : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hs1])
  exact mul_ne_zero h1 h2 hrefl

private lemma monomial_beta_integrand_eq {E j : ℕ} (hj : j ≤ E) (s : ℂ)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ) *
        (x : ℂ) ^ j * (1 - (x : ℂ)) ^ (E - j) * (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s) =
      ((thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ)) *
        ((x : ℂ) ^ (s + (j : ℂ) - 1) *
          (1 - (x : ℂ)) ^ (((E : ℂ) - (j : ℂ) + 1 - s) - 1)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hx1 : 1 - (x : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.2.ne.symm)
  have hpow_x : (x : ℂ) ^ j * (x : ℂ) ^ (s - 1) = (x : ℂ) ^ (s + (j : ℂ) - 1) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hx0]
    congr 1
    ring
  have hpow_1x :
      (1 - (x : ℂ)) ^ (E - j) * (1 - (x : ℂ)) ^ (-s) =
        (1 - (x : ℂ)) ^ (((E : ℂ) - (j : ℂ) + 1 - s) - 1) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hx1, Nat.cast_sub hj]
    congr 1
    ring
  calc (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ) *
          (x : ℂ) ^ j * (1 - (x : ℂ)) ^ (E - j) * (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)
      = ((thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ)) *
          (((x : ℂ) ^ j * (x : ℂ) ^ (s - 1)) *
            ((1 - (x : ℂ)) ^ (E - j) * (1 - (x : ℂ)) ^ (-s))) := by ring
    _ = ((thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ)) *
          ((x : ℂ) ^ (s + (j : ℂ) - 1) *
            (1 - (x : ℂ)) ^ (((E : ℂ) - (j : ℂ) + 1 - s) - 1)) := by rw [hpow_x, hpow_1x]

private lemma integrableOn_monomial_beta {E j : ℕ} (hj : j ≤ E) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    IntegrableOn
      (fun x : ℝ ↦
        (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ) *
          (x : ℂ) ^ j * (1 - (x : ℂ)) ^ (E - j) * (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s))
      (Ioo (0 : ℝ) 1) volume := by
  have hu : 0 < (s + (j : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hv : 0 < ((E : ℂ) - (j : ℂ) + 1 - s).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    have hj_le : (j : ℝ) ≤ (E : ℝ) := Nat.cast_le.mpr hj
    linarith
  have hbeta : IntegrableOn
      (fun x : ℝ ↦
        ((thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ)) *
          ((x : ℂ) ^ (s + (j : ℂ) - 1) *
            (1 - (x : ℂ)) ^ (((E : ℂ) - (j : ℂ) + 1 - s) - 1)))
      (Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hu hv)).const_mul
      ((thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ))
  exact hbeta.congr_fun (fun x hx ↦ (monomial_beta_integrand_eq hj s hx).symm) measurableSet_Ioo

private lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

/-- Termwise Euler Beta-function expansion of the Bernstein Rodríguez-Villegas integral for
$0 < \mathrm{Re}\,s < 1$. -/
theorem bernsteinProfilePoly_beta_expansion (E : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        (∫ x in Ioo (0 : ℝ) 1,
          Polynomial.aeval (x : ℂ) (bernsteinProfilePoly E) *
            (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)) =
      ∑ j ∈ Finset.range (E + 1),
        (E.choose j : ℂ) * (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) *
          (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
          (Complex.Gamma (s + (j : ℂ)) * Complex.Gamma ((E : ℂ) - (j : ℂ) + 1 - s) /
            Complex.Gamma ((E : ℂ) + 1)) := by
  have hint_expand :
      (∫ x in Ioo (0 : ℝ) 1,
          Polynomial.aeval (x : ℂ) (bernsteinProfilePoly E) *
            (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)) =
        ∫ x in Ioo (0 : ℝ) 1,
          ∑ j ∈ Finset.range (E + 1),
            (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ) *
              (x : ℂ) ^ j * (1 - (x : ℂ)) ^ (E - j) *
              (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [bernsteinProfilePoly_aeval, Finset.sum_mul, Finset.sum_mul]
  rw [hint_expand, (integral_finset_sum_aux (Finset.range (E + 1))
    (fun j hj ↦ integrableOn_monomial_beta (Finset.mem_range_succ_iff.mp hj) hs0 hs1)).2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ E := Finset.mem_range_succ_iff.mp hj
  have hu : 0 < (s + (j : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hv : 0 < ((E : ℂ) - (j : ℂ) + 1 - s).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    have hj_cast : (j : ℝ) ≤ (E : ℝ) := Nat.cast_le.mpr hj_le
    linarith
  have hterm :
      (∫ x in Ioo (0 : ℝ) 1,
          (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ) *
            (x : ℂ) ^ j * (1 - (x : ℂ)) ^ (E - j) *
            (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)) =
        ((thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) * (E.choose j : ℂ)) *
          Complex.betaIntegral (s + (j : ℂ)) ((E : ℂ) - (j : ℂ) + 1 - s) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ monomial_beta_integrand_eq hj_le s hx),
      integral_const_mul, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have huv : (s + (j : ℂ)) + ((E : ℂ) - (j : ℂ) + 1 - s) = (E : ℂ) + 1 := by ring
  rw [hterm, Complex.betaIntegral_eq_Gamma_mul_div _ _ hu hv, huv]
  ring

/-- Euler Gamma-reflection reduction of the $j$-th Beta summand to
$(-1)^j \binom{E - j - s}{E}$ on $0 < \mathrm{Re}\,s < 1$. -/
theorem gamma_reflection_eq_genBinomPoly {E j : ℕ} (hj : j ≤ E) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        (Complex.Gamma (s + (j : ℂ)) * Complex.Gamma ((E : ℂ) - (j : ℂ) + 1 - s) /
          Complex.Gamma ((E : ℂ) + 1)) =
      (-1 : ℂ) ^ j * (genBinomPoly ((E : ℂ) - (j : ℂ)) E).eval s := by
  have hs_ne : ∀ k : ℕ, s ≠ -(k : ℂ) := by
    intro k hk
    have hre := congrArg Complex.re hk
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1s_pos : 0 < (1 - s).re := by simp [hs1]
  have h1s_ne : ∀ k : ℕ, 1 - s ≠ -(k : ℂ) := by
    intro k hk
    have hre := congrArg Complex.re hk
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hGs : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hG1s : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1s_pos
  have hG_s_add : Complex.Gamma (s + (j : ℂ)) = (ascPochhammer ℂ j).eval s * Complex.Gamma s :=
    (div_eq_iff hGs).mp (Complex.Gamma_add_nat_div_Gamma_eq s hs_ne)
  have hG_1s_add :
      Complex.Gamma ((E : ℂ) - (j : ℂ) + 1 - s) =
        (ascPochhammer ℂ (E - j)).eval (1 - s) * Complex.Gamma (1 - s) := by
    have harg : (E : ℂ) - (j : ℂ) + 1 - s = (1 - s) + ((E - j : ℕ) : ℂ) := by
      rw [Nat.cast_sub hj]
      ring
    rw [harg]
    exact (div_eq_iff hG1s).mp (Complex.Gamma_add_nat_div_Gamma_eq (1 - s) h1s_ne)
  have hGE : Complex.Gamma ((E : ℂ) + 1) = (E.factorial : ℂ) :=
    Complex.Gamma_nat_eq_factorial E
  set r : ℂ := (E : ℂ) - (j : ℂ) - s
  have hpoch_split :
      (descPochhammer ℂ E).eval r =
        (descPochhammer ℂ (E - j)).eval r * (descPochhammer ℂ j).eval (-s) := by
    have hm := congrArg (Polynomial.eval r) (descPochhammer_mul (R := ℂ) (E - j) j)
    rw [Nat.sub_add_cancel hj, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast] at hm
    have hr_sub : r - ((E - j : ℕ) : ℂ) = -s := by
      dsimp only [r]
      rw [Nat.cast_sub hj]
      ring
    rw [hr_sub] at hm
    exact hm.symm
  have hpoch1 : (descPochhammer ℂ (E - j)).eval r = (ascPochhammer ℂ (E - j)).eval (1 - s) := by
    rw [descPochhammer_eval_eq_ascPochhammer]
    congr 1
    dsimp only [r]
    rw [Nat.cast_sub hj]
    ring
  have hpoch2 : (ascPochhammer ℂ j).eval s = (-1 : ℂ) ^ j * (descPochhammer ℂ j).eval (-s) := by
    simpa using ascPochhammer_eval_neg_eq_descPochhammer ℂ (-s) j
  have hpoch_prod :
      (ascPochhammer ℂ j).eval s * (ascPochhammer ℂ (E - j)).eval (1 - s) =
        (-1 : ℂ) ^ j * (descPochhammer ℂ E).eval r := by
    rw [hpoch_split, hpoch1, hpoch2]
    ring
  have hrefl :
      (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
          (Complex.Gamma s * Complex.Gamma (1 - s)) = 1 := by
    rw [Complex.Gamma_mul_Gamma_one_sub]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := sin_pi_mul_ne_zero_of_strip hs0 hs1
    field_simp [hpi, hsin]
  rw [hG_s_add, hG_1s_add, hGE, genBinomPoly_def, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  change (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
      (((ascPochhammer ℂ j).eval s * Complex.Gamma s) *
        ((ascPochhammer ℂ (E - j)).eval (1 - s) * Complex.Gamma (1 - s)) / (E.factorial : ℂ)) =
    (-1 : ℂ) ^ j * ((E.factorial : ℂ)⁻¹ * (descPochhammer ℂ E).eval r)
  calc (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
          (((ascPochhammer ℂ j).eval s * Complex.Gamma s) *
            ((ascPochhammer ℂ (E - j)).eval (1 - s) * Complex.Gamma (1 - s)) /
            (E.factorial : ℂ))
      = ((Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
          (Complex.Gamma s * Complex.Gamma (1 - s))) *
          (((ascPochhammer ℂ j).eval s * (ascPochhammer ℂ (E - j)).eval (1 - s)) *
            (E.factorial : ℂ)⁻¹) := by
          rw [div_eq_mul_inv]
          ring
    _ = 1 * (((-1 : ℂ) ^ j * (descPochhammer ℂ E).eval r) * (E.factorial : ℂ)⁻¹) := by
          rw [hrefl, hpoch_prod]
    _ = (-1 : ℂ) ^ j * ((E.factorial : ℂ)⁻¹ * (descPochhammer ℂ E).eval r) := by ring

/-- Exact Beta-type integral representation of the finite Rodríguez-Villegas transform $Z_E(s)$
on the open critical strip $0 < \mathrm{Re}\,s < 1$:
$$Z_E(s) = \frac{\sin(\pi s)}{\pi} \int_0^1 B_E P_\xi(x)\, x^{s - 1} (1 - x)^{-s}\,\mathrm{d}x.$$ -/
theorem finiteRVTransform_eq_integral (E : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    finiteRVTransform E s =
      (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        ∫ x in Ioo (0 : ℝ) 1,
          Polynomial.aeval (x : ℂ) (bernsteinProfilePoly E) *
            (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s) := by
  rw [bernsteinProfilePoly_beta_expansion E hs0 hs1, finiteRVTransform_eq_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ E := Finset.mem_range_succ_iff.mp hj
  have hrefl := gamma_reflection_eq_genBinomPoly hj_le hs0 hs1
  rw [rvNumeratorCoeff_apply]
  push_cast
  calc (-1 : ℂ) ^ j * (E.choose j : ℂ) * (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) *
          (genBinomPoly ((E : ℂ) - (j : ℂ)) E).eval s
      = (E.choose j : ℂ) * (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) *
          ((-1 : ℂ) ^ j * (genBinomPoly ((E : ℂ) - (j : ℂ)) E).eval s) := by ring
    _ = (E.choose j : ℂ) * (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) *
          ((Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
            (Complex.Gamma (s + (j : ℂ)) * Complex.Gamma ((E : ℂ) - (j : ℂ) + 1 - s) /
              Complex.Gamma ((E : ℂ) + 1))) := by rw [← hrefl]
    _ = (E.choose j : ℂ) * (thetaLogisticProfile ((j : ℝ) / (E : ℝ)) : ℂ) *
          (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
          (Complex.Gamma (s + (j : ℂ)) * Complex.Gamma ((E : ℂ) - (j : ℂ) + 1 - s) /
            Complex.Gamma ((E : ℂ) + 1)) := by ring

/-- Interval-integral form of the exact Beta-type formula for `finiteRVTransform E s` on
$0 < \mathrm{Re}\,s < 1$. -/
theorem finiteRVTransform_eq_intervalIntegral (E : ℕ) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    finiteRVTransform E s =
      (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        ∫ x in (0 : ℝ)..1,
          Polynomial.aeval (x : ℂ) (bernsteinProfilePoly E) *
            (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s) := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact finiteRVTransform_eq_integral E hs0 hs1

/-! ### 4. Finite functional equation $Z_E(1 - s) = Z_E(s)$ -/

/-- Functional equation $Z_E(1 - s) = Z_E(s)$ on $0 < \mathrm{Re}\,s < 1$, proved directly from
the symmetry $B_E P_\xi(1 - x) = B_E P_\xi(x)$ and the substitution $x \mapsto 1 - x$ in the
Beta-type integral representation. -/
theorem finiteRVTransform_one_sub_of_mem_strip (E : ℕ) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    finiteRVTransform E (1 - s) = finiteRVTransform E s := by
  have h1s0 : 0 < (1 - s).re := by simp [hs1]
  have h1s1 : (1 - s).re < 1 := by simp [hs0]
  rw [finiteRVTransform_eq_integral E h1s0 h1s1, finiteRVTransform_eq_integral E hs0 hs1]
  have hsin : Complex.sin ((Real.pi : ℂ) * (1 - s)) = Complex.sin ((Real.pi : ℂ) * s) := by
    rw [mul_sub, mul_one, Complex.sin_pi_sub]
  rw [hsin]
  congr 1
  have himage : (fun x : ℝ ↦ 1 - x) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext y
    simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun hy ↦ ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ 1 - u) (-1) (Ioo (0 : ℝ) 1) x :=
    fun x _ ↦ ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).hasDerivWithinAt.congr_deriv
      (by ring)
  have hinj : InjOn (fun u : ℝ ↦ 1 - u) (Ioo (0 : ℝ) 1) :=
    fun x₁ _ x₂ _ h ↦ by linarith
  conv_lhs =>
    rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  rw [abs_neg, abs_one, one_smul]
  have hcast1 : ((1 - x : ℝ) : ℂ) = 1 - (x : ℂ) := by push_cast; rfl
  have hcast2 : (1 - ((1 - x : ℝ) : ℂ)) = (x : ℂ) := by push_cast; ring
  have hexp1 : (1 - s) - 1 = -s := by ring
  have hexp2 : -(1 - s) = s - 1 := by ring
  rw [hcast2, hcast1, bernsteinProfilePoly_aeval_one_sub, hexp1, hexp2]
  ring

/-- Polynomial functional equation $(Z_E)(1 - X) = Z_E(X)$ in $\mathbb{C}[X]$, deduced from
agreement on the critical line $\frac{1}{2} + i \mathbb{R}$. -/
theorem finiteRVPoly_comp_one_sub (E : ℕ) :
    (finiteRVPoly E).comp (1 - X) = finiteRVPoly E := by
  apply Polynomial.eq_of_infinite_eval_eq
  let g : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) + Complex.I * (t : ℂ)
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ h
    have him := congrArg Complex.im h
    simpa [g] using him
  refine (Set.infinite_univ.image hg_inj.injOn).mono ?_
  rintro s ⟨t, -, rfl⟩
  have hs0 : 0 < (g t).re := by simp [g]
  have hs1 : (g t).re < 1 := by simp [g]; norm_num
  have h := finiteRVTransform_one_sub_of_mem_strip E hs0 hs1
  simpa [finiteRVTransform_apply, Polynomial.eval_comp] using h

/-- Global finite functional equation $Z_E(1 - s) = Z_E(s)$ for all $E \in \mathbb{N}$ and all
$s \in \mathbb{C}$. -/
theorem finiteRVTransform_one_sub (E : ℕ) (s : ℂ) :
    finiteRVTransform E (1 - s) = finiteRVTransform E s := by
  have h := congrArg (Polynomial.eval s) (finiteRVPoly_comp_one_sub E)
  simpa [finiteRVTransform_apply, Polynomial.eval_comp] using h

/-! ### 5. Bernstein uniform convergence, compact-strip bound, and local uniform limit -/

/-- Norm convergence $\|B_E P_\xi - P_\xi\|_{C([0, 1])} \to 0$ as $E \to \infty$. -/
theorem tendsto_norm_bernsteinApproximation_sub_zero :
    Tendsto
      (fun E : ℕ ↦
        ‖bernsteinApproximation E thetaLogisticProfileContinuousMap -
          thetaLogisticProfileContinuousMap‖)
      atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp
    (bernsteinApproximation_uniform thetaLogisticProfileContinuousMap)

/-- Uniform convergence $B_E P_\xi \to P_\xi$ on the closed unit interval $[0, 1]$ as
$E \to \infty$. -/
theorem tendstoUniformlyOn_bernsteinProfilePoly :
    TendstoUniformlyOn (fun E : ℕ ↦ (bernsteinProfilePoly E).eval)
      thetaLogisticProfile atTop (Icc (0 : ℝ) 1) := by
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have hfun :
      (fun (E : ℕ) (x : unitInterval) ↦ (bernsteinProfilePoly E).eval (x : ℝ)) =
        fun (E : ℕ) (x : unitInterval) ↦
          bernsteinApproximation E thetaLogisticProfileContinuousMap x := by
    ext E x
    exact bernsteinProfilePoly_eval_eq_bernsteinApproximation E x
  have hrhs :
      thetaLogisticProfile ∘ Subtype.val = ⇑thetaLogisticProfileContinuousMap := by
    ext x
    exact (thetaLogisticProfileContinuousMap_apply x).symm
  rw [hfun, hrhs]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp
    (bernsteinApproximation_uniform thetaLogisticProfileContinuousMap)

/-- Identification of the supremum $\sup_{x \in [0, 1]} |B_E P_\xi(x) - P_\xi(x)|$ with the
$C([0, 1], \mathbb{R})$ norm of `bernsteinApproximation E thetaLogisticProfileContinuousMap -
thetaLogisticProfileContinuousMap`. -/
theorem sSup_abs_bernsteinProfilePoly_sub_eq_norm (E : ℕ) :
    sSup ((fun x : ℝ ↦ |(bernsteinProfilePoly E).eval x - thetaLogisticProfile x|) ''
        Icc (0 : ℝ) 1) =
      ‖bernsteinApproximation E thetaLogisticProfileContinuousMap -
        thetaLogisticProfileContinuousMap‖ := by
  rw [ContinuousMap.norm_eq_iSup_norm, iSup]
  congr 1
  ext y
  simp only [mem_image, Set.mem_range, ContinuousMap.sub_apply, Real.norm_eq_abs,
    ← bernsteinProfilePoly_eval_eq_bernsteinApproximation, thetaLogisticProfileContinuousMap_apply]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, hxy⟩, fun ⟨x, hxy⟩ ↦ ⟨x.1, x.2, hxy⟩⟩

/-- Convergence $\sup_{x \in [0, 1]} |B_E P_\xi(x) - P_\xi(x)| \to 0$ as $E \to \infty$. -/
theorem tendsto_sSup_bernsteinProfilePoly_sub_zero :
    Tendsto
      (fun E : ℕ ↦
        sSup ((fun x : ℝ ↦ |(bernsteinProfilePoly E).eval x - thetaLogisticProfile x|) ''
          Icc (0 : ℝ) 1))
      atTop (𝓝 0) := by
  simp_rw [sSup_abs_bernsteinProfilePoly_sub_eq_norm]
  exact tendsto_norm_bernsteinApproximation_sub_zero

private lemma integrableOn_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)) (Ioo (0 : ℝ) 1) volume := by
  have hu : 0 < (a : ℂ).re := by simp [ha]
  have hv : 0 < (b : ℂ).re := by simp [hb]
  have hbeta : IntegrableOn
      (fun x : ℝ ↦ ‖(x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)‖)
      (Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hu hv)).norm
  refine hbeta.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  dsimp only
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hsub : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_mul, hsub, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
    Complex.norm_cpow_eq_rpow_re_of_pos hx1]
  simp

private lemma integrableOn_continuousOn_mul_beta {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) 1)) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    IntegrableOn
      (fun x : ℝ ↦ (g x : ℂ) * (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s))
      (Ioo (0 : ℝ) 1) volume := by
  let G : C(unitInterval, ℝ) :=
    ⟨fun x : unitInterval ↦ g (x : ℝ), continuousOn_iff_continuous_domRestrict.mp hg⟩
  have hdom : IntegrableOn
      (fun x : ℝ ↦ ‖G‖ * (x ^ (s.re - 1) * (1 - x) ^ ((1 - s.re) - 1)))
      (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_rpow_mul_one_sub_rpow hs0 (sub_pos.mpr hs1)).const_mul ‖G‖
  have hcont : ContinuousOn
      (fun x : ℝ ↦ (g x : ℂ) * (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s))
      (Ioo (0 : ℝ) 1) := by
    have hc_g : ContinuousOn (fun x : ℝ ↦ (g x : ℂ)) (Ioo (0 : ℝ) 1) :=
      Complex.continuous_ofReal.comp_continuousOn (hg.mono Ioo_subset_Icc_self)
    have hc_x0 : ContinuousOn
        (fun x : ℝ ↦ Complex.exp ((Real.log x : ℂ) * (s - 1))) (Ioo (0 : ℝ) 1) :=
      Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.mono fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne')).mul
          continuousOn_const)
    have hc_x : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) (Ioo (0 : ℝ) 1) :=
      hc_x0.congr fun x hx ↦ by
        dsimp only
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.1.ne'),
          ← Complex.ofReal_log hx.1.le]
    have hc_1x0 : ContinuousOn
        (fun x : ℝ ↦ Complex.exp ((Real.log (1 - x) : ℂ) * (-s))) (Ioo (0 : ℝ) 1) :=
      Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn
          (Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
            fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ (sub_pos.mpr hx.2).ne')).mul
          continuousOn_const)
    have hc_1x : ContinuousOn (fun x : ℝ ↦ (1 - (x : ℂ)) ^ (-s)) (Ioo (0 : ℝ) 1) :=
      hc_1x0.congr fun x hx ↦ by
        dsimp only
        have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
        have hsub : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
        rw [hsub, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx1.ne'),
          ← Complex.ofReal_log hx1.le]
    exact (hc_g.mul hc_x).mul hc_1x
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hsub : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  have hG_le : ‖g x‖ ≤ ‖G‖ := ContinuousMap.norm_coe_le_norm G ⟨x, Ioo_subset_Icc_self hx⟩
  rw [norm_mul, norm_mul, Complex.norm_real, hsub,
    Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_cpow_eq_rpow_re_of_pos hx1]
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, show 1 - s.re - 1 = -s.re by ring,
    mul_assoc]
  exact mul_le_mul_of_nonneg_right hG_le
    (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hx1.le _))

/-- Compact-subset uniform approximation bound in the open critical strip: for every compact set
$K \subseteq \{s \in \mathbb{C} \mid 0 < \mathrm{Re}\,s < 1\}$, there exist $\delta > 0$ and
$C_K > 0$ such that $\delta \le \mathrm{Re}\,s \le 1 - \delta$ on $K$, and for every $E \in
\mathbb{N}$,
$$\sup_{s \in K} |Z_E(s) - \xi(s)| \le C_K \|B_E P_\xi - P_\xi\|_\infty
  \int_0^1 x^{\delta - 1} (1 - x)^{\delta - 1}\,\mathrm{d}x.$$ -/
theorem exists_compact_strip_uniform_bound {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ {s : ℂ | 0 < s.re ∧ s.re < 1}) :
    ∃ δ > 0, ∃ C_K > 0,
      (∀ s ∈ K, δ ≤ s.re ∧ s.re ≤ 1 - δ) ∧
      ∀ E : ℕ,
        (∀ s ∈ K,
          ‖finiteRVTransform E s - riemannXi s‖ ≤
            C_K *
              sSup ((fun x : ℝ ↦ |(bernsteinProfilePoly E).eval x - thetaLogisticProfile x|) ''
                Icc (0 : ℝ) 1) *
              ∫ x in Ioo (0 : ℝ) 1, x ^ (δ - 1) * (1 - x) ^ (δ - 1)) ∧
        sSup ((fun s : ℂ ↦ ‖finiteRVTransform E s - riemannXi s‖) '' K) ≤
          C_K *
            sSup ((fun x : ℝ ↦ |(bernsteinProfilePoly E).eval x - thetaLogisticProfile x|) ''
              Icc (0 : ℝ) 1) *
            ∫ x in Ioo (0 : ℝ) 1, x ^ (δ - 1) * (1 - x) ^ (δ - 1) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1 / 4, by positivity, 1, by positivity, fun _ h ↦ False.elim h, fun E ↦ ⟨?_, ?_⟩⟩
    · intro _ h
      exact False.elim h
    · rw [Set.image_empty, Real.sSup_empty, sSup_abs_bernsteinProfilePoly_sub_eq_norm]
      have hint_nn :
          0 ≤ ∫ x in Ioo (0 : ℝ) 1,
            x ^ ((1 / 4 : ℝ) - 1) * (1 - x) ^ ((1 / 4 : ℝ) - 1) :=
        setIntegral_nonneg measurableSet_Ioo fun x hx ↦
          mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_pos.mpr hx.2).le _)
      positivity
  · let φ : ℂ → ℝ := fun s ↦ min s.re (1 - s.re)
    have hφ_cont : Continuous φ :=
      Complex.continuous_re.min (continuous_const.sub Complex.continuous_re)
    obtain ⟨s₀, hs₀K, hs₀_min⟩ := hK.exists_isMinOn hKne hφ_cont.continuousOn
    let ψ : ℂ → ℝ := fun s ↦ ‖Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)‖
    have hψ_cont : Continuous ψ :=
      ((Complex.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _).norm
    obtain ⟨s₁, hs₁K, hs₁_max⟩ := hK.exists_isMaxOn hKne hψ_cont.continuousOn
    set δ : ℝ := φ s₀
    set C_K : ℝ := ψ s₁
    have hs₀_strip := hK_sub hs₀K
    have hδ_pos : 0 < δ := lt_min hs₀_strip.1 (sub_pos.mpr hs₀_strip.2)
    have hs₁_strip := hK_sub hs₁K
    have hCK_pos : 0 < C_K := norm_pos_iff.mpr <|
      div_ne_zero (sin_pi_mul_ne_zero_of_strip hs₁_strip.1 hs₁_strip.2)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hstrip_K : ∀ s ∈ K, δ ≤ s.re ∧ s.re ≤ 1 - δ := by
      intro s hsK
      have hle : δ ≤ min s.re (1 - s.re) := hs₀_min hsK
      exact ⟨hle.trans (min_le_left _ _), by linarith [hle.trans (min_le_right s.re (1 - s.re))]⟩
    have hpt : ∀ (E : ℕ), ∀ s ∈ K,
        ‖finiteRVTransform E s - riemannXi s‖ ≤
          C_K *
            sSup ((fun x : ℝ ↦ |(bernsteinProfilePoly E).eval x - thetaLogisticProfile x|) ''
              Icc (0 : ℝ) 1) *
            ∫ x in Ioo (0 : ℝ) 1, x ^ (δ - 1) * (1 - x) ^ (δ - 1) := by
      intro E s hsK
      have hs_strip := hK_sub hsK
      have hs_δ := hstrip_K s hsK
      set M_E : ℝ :=
        ‖bernsteinApproximation E thetaLogisticProfileContinuousMap -
          thetaLogisticProfileContinuousMap‖
      rw [sSup_abs_bernsteinProfilePoly_sub_eq_norm]
      have hB_int : IntegrableOn
          (fun x : ℝ ↦
            (((bernsteinProfilePoly E).eval x : ℝ) : ℂ) *
              (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s))
          (Ioo (0 : ℝ) 1) volume :=
        integrableOn_continuousOn_mul_beta (bernsteinProfilePoly E).continuous.continuousOn
          hs_strip.1 hs_strip.2
      have hP_int : IntegrableOn
          (fun x : ℝ ↦ (thetaLogisticProfile x : ℂ) * (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s))
          (Ioo (0 : ℝ) 1) volume :=
        integrableOn_continuousOn_mul_beta continuousOn_thetaLogisticProfile
          hs_strip.1 hs_strip.2
      have hdiff :
          finiteRVTransform E s - riemannXi s =
            (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
              ∫ x in Ioo (0 : ℝ) 1,
                ((((bernsteinProfilePoly E).eval x - thetaLogisticProfile x : ℝ) : ℂ) *
                  (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)) := by
        rw [finiteRVTransform_eq_integral E hs_strip.1 hs_strip.2,
          riemannXi_eq_continuum_rv_integral hs_strip.1 hs_strip.2, ← mul_sub]
        congr 1
        have hB_aeval :
            (∫ x in Ioo (0 : ℝ) 1,
                Polynomial.aeval (x : ℂ) (bernsteinProfilePoly E) *
                  (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)) =
              ∫ x in Ioo (0 : ℝ) 1,
                (((bernsteinProfilePoly E).eval x : ℝ) : ℂ) *
                  (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
          rw [bernsteinProfilePoly_aeval_ofReal]
        rw [hB_aeval, ← integral_sub hB_int hP_int]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        push_cast
        ring
      have hψ_le : ψ s ≤ C_K := hs₁_max hsK
      have hint_dom : IntegrableOn
          (fun x : ℝ ↦ M_E * (x ^ (δ - 1) * (1 - x) ^ (δ - 1))) (Ioo (0 : ℝ) 1) volume :=
        (integrableOn_rpow_mul_one_sub_rpow hδ_pos hδ_pos).const_mul M_E
      have hsub_norm : IntegrableOn
          (fun x : ℝ ↦
            ‖(((bernsteinProfilePoly E).eval x : ℝ) : ℂ) *
                (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s) -
              (thetaLogisticProfile x : ℂ) * (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)‖)
          (Ioo (0 : ℝ) 1) volume :=
        (hB_int.sub hP_int).norm
      have hint_norm : IntegrableOn
          (fun x : ℝ ↦
            ‖(((bernsteinProfilePoly E).eval x - thetaLogisticProfile x : ℝ) : ℂ) *
              (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)‖)
          (Ioo (0 : ℝ) 1) volume := by
        refine hsub_norm.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
        dsimp only
        congr 1
        push_cast
        ring
      have hint_le :
          (∫ x in Ioo (0 : ℝ) 1,
              ‖(((bernsteinProfilePoly E).eval x - thetaLogisticProfile x : ℝ) : ℂ) *
                (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)‖) ≤
            M_E * ∫ x in Ioo (0 : ℝ) 1, x ^ (δ - 1) * (1 - x) ^ (δ - 1) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint_norm hint_dom measurableSet_Ioo fun x hx ↦ ?_
        have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
        have hsub : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
        have hM_le : |(bernsteinProfilePoly E).eval x - thetaLogisticProfile x| ≤ M_E := by
          have hc := ContinuousMap.norm_coe_le_norm
            (bernsteinApproximation E thetaLogisticProfileContinuousMap -
              thetaLogisticProfileContinuousMap) ⟨x, Ioo_subset_Icc_self hx⟩
          simpa [ContinuousMap.sub_apply, Real.norm_eq_abs,
            ← bernsteinProfilePoly_eval_eq_bernsteinApproximation,
            thetaLogisticProfileContinuousMap_apply] using hc
        have hr1 : x ^ (s.re - 1) ≤ x ^ (δ - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith [hs_δ.1])
        have hr2 : (1 - x) ^ (-s.re) ≤ (1 - x) ^ (δ - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hx1 (by linarith [hx.1]) (by linarith [hs_δ.2])
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsub,
          Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_cpow_eq_rpow_re_of_pos hx1]
        simp only [Complex.sub_re, Complex.one_re, Complex.neg_re]
        calc |(bernsteinProfilePoly E).eval x - thetaLogisticProfile x| *
                x ^ (s.re - 1) * (1 - x) ^ (-s.re)
            = |(bernsteinProfilePoly E).eval x - thetaLogisticProfile x| *
                (x ^ (s.re - 1) * (1 - x) ^ (-s.re)) := by ring
          _ ≤ M_E * (x ^ (δ - 1) * (1 - x) ^ (δ - 1)) :=
              mul_le_mul hM_le
                (mul_le_mul hr1 hr2 (Real.rpow_nonneg hx1.le _) (Real.rpow_nonneg hx.1.le _))
                (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg hx1.le _))
                (norm_nonneg _)
      rw [hdiff, norm_mul]
      calc ψ s *
              ‖∫ x in Ioo (0 : ℝ) 1,
                (((bernsteinProfilePoly E).eval x - thetaLogisticProfile x : ℝ) : ℂ) *
                  (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)‖
          ≤ C_K *
              ∫ x in Ioo (0 : ℝ) 1,
                ‖(((bernsteinProfilePoly E).eval x - thetaLogisticProfile x : ℝ) : ℂ) *
                  (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)‖ :=
            mul_le_mul hψ_le (MeasureTheory.norm_integral_le_integral_norm _)
              (norm_nonneg _) hCK_pos.le
        _ ≤ C_K * (M_E * ∫ x in Ioo (0 : ℝ) 1, x ^ (δ - 1) * (1 - x) ^ (δ - 1)) :=
            mul_le_mul_of_nonneg_left hint_le hCK_pos.le
        _ = C_K * M_E * ∫ x in Ioo (0 : ℝ) 1, x ^ (δ - 1) * (1 - x) ^ (δ - 1) := by ring
    refine ⟨δ, hδ_pos, C_K, hCK_pos, hstrip_K, fun E ↦ ⟨hpt E, ?_⟩⟩
    exact csSup_le (hKne.image _) (by rintro _ ⟨s, hsK, rfl⟩; exact hpt E s hsK)

/-- Uniform convergence $Z_E(s) \to \xi(s)$ on every compact subset $K$ of the open critical strip
$0 < \mathrm{Re}\,s < 1$. -/
theorem tendstoUniformlyOn_finiteRVTransform_of_isCompact {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ {s : ℂ | 0 < s.re ∧ s.re < 1}) :
    TendstoUniformlyOn finiteRVTransform riemannXi atTop K := by
  obtain ⟨δ, _, C_K, _, _, hbd⟩ := exists_compact_strip_uniform_bound hK hK_sub
  set I_δ : ℝ := ∫ x in Ioo (0 : ℝ) 1, x ^ (δ - 1) * (1 - x) ^ (δ - 1)
  have hlim :
      Tendsto
        (fun E : ℕ ↦
          C_K *
            sSup ((fun x : ℝ ↦ |(bernsteinProfilePoly E).eval x - thetaLogisticProfile x|) ''
              Icc (0 : ℝ) 1) *
            I_δ)
        atTop (𝓝 0) := by
    have h0 : C_K * (0 : ℝ) * I_δ = 0 := by ring
    conv_rhs => rw [← h0]
    exact (tendsto_sSup_bernsteinProfilePoly_sub_zero.const_mul C_K).mul_const I_δ
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.mp hlim).2 ε hε] with E hE s hsK
  rw [dist_comm, dist_eq_norm]
  exact (hbd E).1 s hsK |>.trans_lt hE

/-- Local uniform convergence $Z_E(s) \to \xi(s)$ as $E \to \infty$ throughout the open critical
strip $0 < \mathrm{Re}\,s < 1$. -/
theorem tendstoLocallyUniformlyOn_finiteRVTransform :
    TendstoLocallyUniformlyOn finiteRVTransform riemannXi atTop
      {s : ℂ | 0 < s.re ∧ s.re < 1} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
  exact fun _ hK_sub hK ↦ tendstoUniformlyOn_finiteRVTransform_of_isCompact hK hK_sub

/-- Local uniform convergence $Z_{2m}(s) \to \xi(s)$ along even degrees $E = 2m$ throughout the
open critical strip $0 < \mathrm{Re}\,s < 1$. -/
theorem tendstoLocallyUniformlyOn_finiteRVTransform_even :
    TendstoLocallyUniformlyOn (fun m : ℕ ↦ finiteRVTransform (2 * m)) riemannXi atTop
      {s : ℂ | 0 < s.re ∧ s.re < 1} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hopen]
  intro K hK_sub hK
  have hunif := tendstoUniformlyOn_finiteRVTransform_of_isCompact hK hK_sub
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  have h2m : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by dsimp; omega) tendsto_id
  exact h2m.eventually (hunif ε hε)

/-- Combined summary of the algebraic, integral, symmetry, and local-uniform-convergence
properties of the finite Rodríguez-Villegas approximants for even degrees $E$. -/
theorem finite_approximants_properties :
    (∀ {E : ℕ}, Even E →
      (∀ {q : ℂ}, q ≠ 1 →
        Polynomial.aeval q (rvNumeratorPoly E) =
          (1 - q) ^ E * Polynomial.aeval (-q / (1 - q)) (bernsteinProfilePoly E)) ∧
      (∀ {q : ℂ}, q ≠ 0 →
        Polynomial.aeval q (rvNumeratorPoly E) =
          q ^ E * Polynomial.aeval q⁻¹ (rvNumeratorPoly E)) ∧
      (∀ {s : ℂ}, 0 < s.re → s.re < 1 →
        finiteRVTransform E s =
          (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
            ∫ x in Ioo (0 : ℝ) 1,
              Polynomial.aeval (x : ℂ) (bernsteinProfilePoly E) *
                (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (-s)) ∧
      (∀ s : ℂ, finiteRVTransform E (1 - s) = finiteRVTransform E s)) ∧
    TendstoLocallyUniformlyOn (fun m : ℕ ↦ finiteRVTransform (2 * m)) riemannXi atTop
      {s : ℂ | 0 < s.re ∧ s.re < 1} :=
  ⟨fun hEven ↦
    ⟨fun hq ↦ rvNumeratorPoly_aeval_eq_mobius_bernstein _ hq,
      fun hq ↦ rvNumeratorPoly_reciprocity hEven hq,
      fun hs0 hs1 ↦ finiteRVTransform_eq_integral _ hs0 hs1,
      finiteRVTransform_one_sub _⟩,
    tendstoLocallyUniformlyOn_finiteRVTransform_even⟩

end Papers.arxiv_2609_25564
