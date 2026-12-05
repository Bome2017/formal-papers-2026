module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván Area, "Bernstein-type bases on
   $q$-quadratic lattices and Askey--Wilson\slash $q$-Racah connection coefficients",
   arXiv:2608.04802, https://arxiv.org/abs/2608.04802. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Orthogonality
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2608_04802.SpectralLadder
public import Papers.arxiv_2608_04802.TridiagonalBand

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized-Power Bernstein Basis, Weight-Shift Lemma, and Tridiagonal Operator Action

This module formalizes the generalized-power Bernstein family, its endpoint binomial-sum
evaluations, the lower-
triangular evaluation matrix and determinant formula,
the connection expansions and weight-shift integral formulas, the structural failure of the
weight-shift mechanism for the affine spectral
Bernstein basis,
and the polynomial tridiagonal action of the Askey--Wilson divided-difference operator under
standard Lean axioms.

## Main declarations

* `unnormGenPower`, `genPowerBernstein`, `binomialGenPowerSum`: the unnormalized generalized-power
  products $\Phi_k$, the generalized-power Bernstein polynomials $\widetilde{\mathcal{B}}^n_k$,
  and their binomial sum $S_n$.
* `genPowerEvalNode`, `genPowerEvalMatrix`, `isLowerTriangular_genPowerEvalMatrix`,
  `det_genPowerEvalMatrix`, `BasisHypotheses.det_genPowerEvalMatrix_ne_zero`,
  `det_genPowerEvalMatrix_ne_zero_iff`, `BasisHypotheses.genPowerBasis`: Lemma 4.4.
* `connC`, `BasisHypotheses.connA`, `HypothesesH.connA`, `shiftedMoment`,
  `askeyWilsonPairing_genPowerBernstein_askeyWilsonPoly`,
  `connC_eq_choose_div_normSq_mul_shiftedMoment`: connection expansions,
  weight-shift lemma, and closed-form integral formula.
* `barycentricU_eq_quarter_askeyWilsonMonomial_neg_one`,
  `barycentricV_eq_quarter_askeyWilsonMonomial_one`, `spectralBernsteinPoly_eq_askeyWilsonMonomial`,
  `prop_spectralnotOP_poly_not_smul`, `prop_spectralnotOP_no_weight_shift`,
  `spectralNotOPConjecture_iff`, `exists_askeyWilson_spectralBernstein_orthogonal_eval_one`:
  Proposition 4.2 and Conjecture 4.3.
* `HypothesesH.askeyWilsonOp_unnormGenPower`: Step 1 polynomial tridiagonal action.

## Source correspondence

`Bernstein_qquadratic_v2.tex`:
* Section 3
* Section 4.2--4.3
* Section 5.1--5.3

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_04802

open Finset Polynomial

/-! ### 1. Generalized-Power Bernstein Polynomials and Endpoint Sums -/

/-- Unnormalized generalized-power product
$\Phi_k(X; a, b \mid q) = \varphi_k(X; a \mid q)\,\varphi_{n-k}(X; b \mid q)$. -/
noncomputable def unnormGenPower {R : Type*} [CommRing R] (a b q : R) (n k : ℕ) : R[X] :=
  askeyWilsonMonomial a q k * askeyWilsonMonomial b q (n - k)

/-- Definitional expansion of `unnormGenPower`. -/
theorem unnormGenPower_def {R : Type*} [CommRing R] (a b q : R) (n k : ℕ) :
    unnormGenPower a b q n k = askeyWilsonMonomial a q k * askeyWilsonMonomial b q (n - k) := by
  rfl

/-- Generalized-power Bernstein polynomial
$\widetilde{\mathcal{B}}^n_k(X; a, b \mid q) = \binom{n}{k}\varphi_k(X; a \mid q)
\varphi_{n-k}(X; b \mid q)$. -/
noncomputable def genPowerBernstein {R : Type*} [CommRing R] (a b q : R) (n k : ℕ) : R[X] :=
  C (n.choose k : R) * unnormGenPower a b q n k

/-- Definitional expansion of `genPowerBernstein`. -/
theorem genPowerBernstein_def {R : Type*} [CommRing R] (a b q : R) (n k : ℕ) :
    genPowerBernstein a b q n k = C (n.choose k : R) * unnormGenPower a b q n k := by
  rfl

/-- Scalar-multiple form $\widetilde{\mathcal{B}}^n_k = \binom{n}{k} \cdot \Phi_k$. -/
theorem genPowerBernstein_eq_smul {R : Type*} [CommRing R] (a b q : R) (n k : ℕ) :
    genPowerBernstein a b q n k = (n.choose k : R) • unnormGenPower a b q n k := by
  rw [genPowerBernstein_def, smul_eq_C_mul]

/-- Vanishing of `genPowerBernstein` when `n < k`. -/
@[simp]
theorem genPowerBernstein_eq_zero_of_lt {R : Type*} [CommRing R] (a b q : R) {n k : ℕ}
    (hk : n < k) : genPowerBernstein a b q n k = 0 := by
  rw [genPowerBernstein_def, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, map_zero, zero_mul]

/-- Binomial generalized-power sum
$S_n(X; a, b \mid q) = \sum_{k=0}^n \widetilde{\mathcal{B}}^n_k(X; a, b \mid q)$. -/
noncomputable def binomialGenPowerSum {R : Type*} [CommRing R] (a b q : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), genPowerBernstein a b q n k

/-- Definitional expansion of `binomialGenPowerSum`. -/
theorem binomialGenPowerSum_def {R : Type*} [CommRing R] (a b q : R) (n : ℕ) :
    binomialGenPowerSum a b q n = ∑ k ∈ Finset.range (n + 1), genPowerBernstein a b q n k := by
  rfl

/-- Joukowsky evaluation of `unnormGenPower` at `x_0(z) = (z + z⁻¹) / 2`. -/
theorem eval_unnormGenPower_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    (a b q : K) (n k : ℕ) {z : K} (hz : z ≠ 0) :
    (unnormGenPower a b q n k).eval (joukowsky z) =
      TauCeti.qPochhammer (a * z) q k * TauCeti.qPochhammer (a * z⁻¹) q k *
        (TauCeti.qPochhammer (b * z) q (n - k) * TauCeti.qPochhammer (b * z⁻¹) q (n - k)) := by
  rw [unnormGenPower_def, eval_mul, joukowsky_def, eval_askeyWilsonMonomial_joukowsky a q k hz,
    eval_askeyWilsonMonomial_joukowsky b q (n - k) hz]

/-- Joukowsky evaluation of `genPowerBernstein` at `x_0(z) = (z + z⁻¹) / 2`. -/
theorem eval_genPowerBernstein_joukowsky {K : Type*} [Field K] [NeZero (2 : K)]
    (a b q : K) (n k : ℕ) {z : K} (hz : z ≠ 0) :
    (genPowerBernstein a b q n k).eval (joukowsky z) =
      (n.choose k : K) *
        (TauCeti.qPochhammer (a * z) q k * TauCeti.qPochhammer (a * z⁻¹) q k *
          (TauCeti.qPochhammer (b * z) q (n - k) * TauCeti.qPochhammer (b * z⁻¹) q (n - k))) := by
  rw [genPowerBernstein_def, eval_mul, eval_C, eval_unnormGenPower_joukowsky a b q n k hz]

private lemma askeyWilsonMonomial_ne_zero_of_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [NeZero (2 : R)] {a q : R} (ha : a ≠ 0) (hq : q ≠ 0) (k : ℕ) :
    askeyWilsonMonomial a q k ≠ 0 := by
  intro h0
  have hlc := leadingCoeff_askeyWilsonMonomial ha hq k
  rw [h0, leadingCoeff_zero] at hlc
  exact mul_ne_zero (pow_ne_zero k (mul_ne_zero (neg_ne_zero.mpr (NeZero.ne (2 : R))) ha))
    (pow_ne_zero _ hq) hlc.symm

/-- Exact `WithBot ℕ` degree `n` of `unnormGenPower a b q n k` for `k ≤ n`. -/
theorem degree_unnormGenPower {R : Type*} [CommRing R] [IsDomain R] [NeZero (2 : R)]
    {a b q : R} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    (unnormGenPower a b q n k).degree = (n : WithBot ℕ) := by
  have h1 := askeyWilsonMonomial_ne_zero_of_ne_zero ha hq k
  have h2 := askeyWilsonMonomial_ne_zero_of_ne_zero hb hq (n - k)
  rw [unnormGenPower_def, degree_eq_natDegree (mul_ne_zero h1 h2), natDegree_mul h1 h2,
    natDegree_askeyWilsonMonomial ha hq k, natDegree_askeyWilsonMonomial hb hq (n - k),
    Nat.add_sub_of_le hk]

/-- Exact `WithBot ℕ` degree `n` of `genPowerBernstein a b q n k` over a characteristic-zero
field for `k ≤ n`. -/
theorem degree_genPowerBernstein {K : Type*} [Field K] [CharZero K]
    {a b q : K} (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    (genPowerBernstein a b q n k).degree = (n : WithBot ℕ) := by
  have hch : (n.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  rw [genPowerBernstein_def, degree_C_mul hch, degree_unnormGenPower ha hb hq hk]

/-- Membership `unnormGenPower a b q n k ∈ Polynomial.degreeLE R n` for `k ≤ n`. -/
theorem unnormGenPower_mem_degreeLE {R : Type*} [CommRing R] (a b q : R) {n k : ℕ} (hk : k ≤ n) :
    unnormGenPower a b q n k ∈ Polynomial.degreeLE R n := by
  rw [mem_degreeLE, unnormGenPower_def]
  refine (degree_mul_le _ _).trans ?_
  calc
    (askeyWilsonMonomial a q k).degree + (askeyWilsonMonomial b q (n - k)).degree
      ≤ (k : WithBot ℕ) + ((n - k : ℕ) : WithBot ℕ) :=
        add_le_add (degree_askeyWilsonMonomial_le a q k)
          (degree_askeyWilsonMonomial_le b q (n - k))
    _ = (n : WithBot ℕ) := by norm_cast; exact Nat.add_sub_of_le hk

/-- Membership `genPowerBernstein a b q n k ∈ Polynomial.degreeLE R n` for all `k : ℕ`. -/
theorem genPowerBernstein_mem_degreeLE {R : Type*} [CommRing R] (a b q : R) (n k : ℕ) :
    genPowerBernstein a b q n k ∈ Polynomial.degreeLE R n := by
  by_cases hk : k ≤ n
  · rw [genPowerBernstein_eq_smul]
    exact Submodule.smul_mem _ _ (unnormGenPower_mem_degreeLE a b q hk)
  · rw [genPowerBernstein_eq_zero_of_lt a b q (Nat.lt_of_not_ge hk)]
    exact Submodule.zero_mem _

/-- Strict positivity of `genPowerBernstein` on `[-1, 1]` over `ℝ` when `0 < a, b < 1` and
`0 ≤ q ≤ 1` (`0 ≤ k ≤ n`). -/
theorem eval_genPowerBernstein_pos_on_Icc {a b q : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {n k : ℕ} (hk : k ≤ n)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (genPowerBernstein a b q n k).eval x := by
  rw [genPowerBernstein_def, unnormGenPower_def, eval_mul, eval_mul, eval_C]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk))
    (mul_pos (eval_askeyWilsonMonomial_pos_on_Icc ha0 ha1 hq0 hq1 k hx)
      (eval_askeyWilsonMonomial_pos_on_Icc hb0 hb1 hq0 hq1 (n - k) hx))

/-- Left anchor evaluation $\Phi_k(x_0(a)) = \delta_{k,0}\,(ab; q)_n\,(b/a; q)_n$. -/
theorem eval_unnormGenPower_anchor_left {K : Type*} [Field K] [NeZero (2 : K)]
    {a : K} (ha : a ≠ 0) (b q : K) (n k : ℕ) :
    (unnormGenPower a b q n k).eval (joukowsky a) =
      if k = 0 then TauCeti.qPochhammer (a * b) q n * TauCeti.qPochhammer (b / a) q n else 0 := by
  rw [unnormGenPower_def, eval_mul, joukowsky_def, eval_askeyWilsonMonomial_anchor ha q k]
  split_ifs with hk
  · subst hk
    rw [Nat.sub_zero, one_mul, eval_askeyWilsonMonomial_joukowsky b q n ha, mul_comm b a,
      div_eq_mul_inv]
  · rw [zero_mul]

/-- Right anchor evaluation $\Phi_k(x_0(b)) = \delta_{k,n}\,(ab; q)_n\,(a/b; q)_n$ for `k ≤ n`. -/
theorem eval_unnormGenPower_anchor_right {K : Type*} [Field K] [NeZero (2 : K)]
    (a : K) {b : K} (hb : b ≠ 0) (q : K) {n k : ℕ} (hk : k ≤ n) :
    (unnormGenPower a b q n k).eval (joukowsky b) =
      if k = n then TauCeti.qPochhammer (a * b) q n * TauCeti.qPochhammer (a / b) q n else 0 := by
  rw [unnormGenPower_def, eval_mul, joukowsky_def, eval_askeyWilsonMonomial_anchor hb q (n - k)]
  have hiff : n - k = 0 ↔ k = n := ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [if_congr hiff rfl rfl]
  split_ifs with hkn
  · subst hkn
    rw [mul_one, eval_askeyWilsonMonomial_joukowsky a q k hb, div_eq_mul_inv]
  · rw [mul_zero]

/-- Left anchor evaluation of `binomialGenPowerSum`:
$S_n(x_0(a); a, b) = (ab; q)_n\,(b/a; q)_n$. -/
theorem eval_binomialGenPowerSum_left {K : Type*} [Field K] [NeZero (2 : K)]
    {a : K} (ha : a ≠ 0) (b q : K) (n : ℕ) :
    (binomialGenPowerSum a b q n).eval (joukowsky a) =
      TauCeti.qPochhammer (a * b) q n * TauCeti.qPochhammer (b / a) q n := by
  rw [binomialGenPowerSum_def, eval_finsetSum,
    Finset.sum_eq_single 0
      (fun k _ hk0 ↦ by
        rw [genPowerBernstein_def, eval_mul, eval_C, eval_unnormGenPower_anchor_left ha b q n k,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), mul_zero])
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)]
  rw [genPowerBernstein_def, eval_mul, eval_C, Nat.choose_zero_right, Nat.cast_one, one_mul,
    eval_unnormGenPower_anchor_left ha b q n 0]
  simp

/-- Right anchor evaluation of `binomialGenPowerSum`:
$S_n(x_0(b); a, b) = (ab; q)_n\,(a/b; q)_n$. -/
theorem eval_binomialGenPowerSum_right {K : Type*} [Field K] [NeZero (2 : K)]
    (a : K) {b : K} (hb : b ≠ 0) (q : K) (n : ℕ) :
    (binomialGenPowerSum a b q n).eval (joukowsky b) =
      TauCeti.qPochhammer (a * b) q n * TauCeti.qPochhammer (a / b) q n := by
  rw [binomialGenPowerSum_def, eval_finsetSum,
    Finset.sum_eq_single n
      (fun k hk hkn ↦ by
        have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [genPowerBernstein_def, eval_mul, eval_C, eval_unnormGenPower_anchor_right a hb q hkle,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hkn), mul_zero])
      (fun hn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn)]
  rw [genPowerBernstein_def, eval_mul, eval_C, Nat.choose_self, Nat.cast_one, one_mul,
    eval_unnormGenPower_anchor_right a hb q le_rfl]
  simp

/-! ### 2. Lower-Triangular Evaluation Matrix and Basis Theorem (Lemma 4.4) -/

/-- Lattice evaluation node $x_j = x_0(a q^j) = \frac{1}{2}(a q^j + a^{-1} q^{-j})$. -/
noncomputable def genPowerEvalNode {K : Type*} [Field K] (a q : K) (j : ℕ) : K :=
  joukowsky (a * q ^ j)

/-- Definitional expansion of `genPowerEvalNode`. -/
theorem genPowerEvalNode_def {K : Type*} [Field K] (a q : K) (j : ℕ) :
    genPowerEvalNode a q j = joukowsky (a * q ^ j) := by
  rfl

/-- Evaluation matrix $E = (\widetilde{\mathcal{B}}^n_k(x_j))_{j,k=0}^n$. -/
noncomputable def genPowerEvalMatrix {K : Type*} [Field K] (a b q : K) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun j k ↦ (genPowerBernstein a b q n k.val).eval (genPowerEvalNode a q j.val)

/-- Definitional entry of `genPowerEvalMatrix`. -/
theorem genPowerEvalMatrix_def {K : Type*} [Field K] (a b q : K) (n : ℕ)
    (j k : Fin (n + 1)) :
    genPowerEvalMatrix a b q n j k =
      (genPowerBernstein a b q n k.val).eval (genPowerEvalNode a q j.val) := by
  rfl

/-- Closed-form $q$-Pochhammer entry of `genPowerEvalMatrix`. -/
theorem genPowerEvalMatrix_apply {K : Type*} [Field K] [NeZero (2 : K)]
    {a : K} (ha : a ≠ 0) (b : K) {q : K} (hq : q ≠ 0) (n : ℕ) (j k : Fin (n + 1)) :
    genPowerEvalMatrix a b q n j k =
      (n.choose k.val : K) *
        TauCeti.qPochhammer (a ^ 2 * q ^ j.val) q k.val *
        TauCeti.qPochhammer (q ^ (-(j.val : ℤ))) q k.val *
        TauCeti.qPochhammer (a * b * q ^ j.val) q (n - k.val) *
        TauCeti.qPochhammer ((b / a) * q ^ (-(j.val : ℤ))) q (n - k.val) := by
  have hz : a * q ^ j.val ≠ 0 := mul_ne_zero ha (pow_ne_zero j.val hq)
  rw [genPowerEvalMatrix_def, genPowerEvalNode_def,
    eval_genPowerBernstein_joukowsky a b q n k.val hz]
  have h1 : a * (a * q ^ j.val) = a ^ 2 * q ^ j.val := by ring
  have h2 : a * (a * q ^ j.val)⁻¹ = q ^ (-(j.val : ℤ)) := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, zpow_neg, zpow_natCast]
  have h3 : b * (a * q ^ j.val) = a * b * q ^ j.val := by ring
  have h4 : b * (a * q ^ j.val)⁻¹ = (b / a) * q ^ (-(j.val : ℤ)) := by
    rw [mul_inv, zpow_neg, zpow_natCast, div_eq_mul_inv]; ring
  rw [h1, h2, h3, h4]
  ring

/-- Lower triangularity of `genPowerEvalMatrix`. -/
theorem isLowerTriangular_genPowerEvalMatrix {K : Type*} [Field K] [NeZero (2 : K)]
    {a : K} (ha : a ≠ 0) (b : K) {q : K} (hq : q ≠ 0) (n : ℕ) :
    (genPowerEvalMatrix a b q n).IsLowerTriangular := by
  intro j k hjk
  have hjlt : j.val < k.val := Fin.lt_def.mp hjk
  rw [genPowerEvalMatrix_apply ha b hq n j k]
  have hz0 : TauCeti.qPochhammer (q ^ (-(j.val : ℤ))) q k.val = 0 := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hjlt) ?_
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero j.val hq), sub_self]
  rw [hz0]
  ring

/-- Explicit determinant formula for `genPowerEvalMatrix`. -/
theorem det_genPowerEvalMatrix {K : Type*} [Field K] [NeZero (2 : K)]
    {a : K} (ha : a ≠ 0) (b : K) {q : K} (hq : q ≠ 0) (n : ℕ) :
    (genPowerEvalMatrix a b q n).det =
      ∏ j ∈ Finset.range (n + 1),
        (n.choose j : K) *
          TauCeti.qPochhammer (a ^ 2 * q ^ j) q j *
          TauCeti.qPochhammer (q ^ (-(j : ℤ))) q j *
          TauCeti.qPochhammer (a * b * q ^ j) q (n - j) *
          TauCeti.qPochhammer ((b / a) * q ^ (-(j : ℤ))) q (n - j) := by
  let F : ℕ → K := fun j ↦
    (n.choose j : K) *
      TauCeti.qPochhammer (a ^ 2 * q ^ j) q j *
      TauCeti.qPochhammer (q ^ (-(j : ℤ))) q j *
      TauCeti.qPochhammer (a * b * q ^ j) q (n - j) *
      TauCeti.qPochhammer ((b / a) * q ^ (-(j : ℤ))) q (n - j)
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_genPowerEvalMatrix ha b hq n),
    show (∏ i : Fin (n + 1), genPowerEvalMatrix a b q n i i) = ∏ i : Fin (n + 1), F i.val from
      Finset.prod_congr rfl fun i _ ↦ genPowerEvalMatrix_apply ha b hq n i i,
    Fin.prod_univ_eq_prod_range F (n + 1)]

private lemma qPochhammer_q_neg_self_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    TauCeti.qPochhammer ((q : ℂ) ^ (-(j : ℤ))) (q : ℂ) j ≠ 0 := by
  rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
  intro r hr
  have hrlt : r < j := Finset.mem_range.mp hr
  have hqn0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [← zpow_natCast (q : ℂ) r, ← zpow_add₀ hqn0]
  intro h0
  have heq : q ^ (-(j : ℤ) + (r : ℤ)) = 1 := by
    have hc : (q : ℂ) ^ (-(j : ℤ) + (r : ℤ)) = 1 := (sub_eq_zero.mp h0).symm
    rw [← Complex.ofReal_zpow] at hc
    exact Complex.ofReal_injective hc
  have hexp := zpow_right_injective₀ hq0 hq1.ne (heq.trans (zpow_zero q).symm)
  omega

/-- Every diagonal entry of `genPowerEvalMatrix` is nonzero under `BasisHypotheses`. -/
theorem BasisHypotheses.genPowerEvalMatrix_diag_ne_zero {a b : ℂ} {q : ℝ} {n : ℕ}
    (h : BasisHypotheses a b q n) (j : Fin (n + 1)) :
    genPowerEvalMatrix a b (q : ℂ) n j j ≠ 0 := by
  have hqn0 := h.q_ne_zero
  have hjle : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  rw [genPowerEvalMatrix_apply h.ha b hqn0 n j j]
  have hch : (n.choose j.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjle).ne'
  have h1 : TauCeti.qPochhammer (a ^ 2 * (q : ℂ) ^ j.val) (q : ℂ) j.val ≠ 0 := by
    rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
    intro r hr
    have hrlt : r < j.val := Finset.mem_range.mp hr
    rw [mul_assoc, ← pow_add]
    intro h0
    apply h.ha_sq (j.val + r) (by omega) (by omega)
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h0).symm
  have h2 : TauCeti.qPochhammer ((q : ℂ) ^ (-(j.val : ℤ))) (q : ℂ) j.val ≠ 0 :=
    qPochhammer_q_neg_self_ne_zero h.hq_pos h.hq_lt_one j.val
  have h3 : TauCeti.qPochhammer (a * b * (q : ℂ) ^ j.val) (q : ℂ) (n - j.val) ≠ 0 := by
    rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
    intro r hr
    have hrlt : r < n - j.val := Finset.mem_range.mp hr
    rw [mul_assoc, ← pow_add]
    intro h0
    apply h.hab (j.val + r) (by omega)
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h0).symm
  have h4 :
      TauCeti.qPochhammer ((b / a) * (q : ℂ) ^ (-(j.val : ℤ))) (q : ℂ) (n - j.val) ≠ 0 := by
    rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
    intro r hr
    have hrlt : r < n - j.val := Finset.mem_range.mp hr
    rw [mul_assoc, ← zpow_natCast (q : ℂ) r, ← zpow_add₀ hqn0]
    intro h0
    apply h.hb_div_a ((j.val : ℤ) - (r : ℤ)) (by omega) (by omega)
    have hmul := eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h0).symm
    rw [← zpow_neg] at hmul
    convert hmul using 2
    ring
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hch h1) h2) h3) h4

/-- Nonvanishing of `(genPowerEvalMatrix a b (q : ℂ) n).det` under `BasisHypotheses`. -/
theorem BasisHypotheses.det_genPowerEvalMatrix_ne_zero {a b : ℂ} {q : ℝ} {n : ℕ}
    (h : BasisHypotheses a b q n) :
    (genPowerEvalMatrix a b (q : ℂ) n).det ≠ 0 := by
  rw [(isLowerTriangular_genPowerEvalMatrix h.ha b h.q_ne_zero n).det_ne_zero_iff]
  exact h.genPowerEvalMatrix_diag_ne_zero

/-- Exact equivalence between `BasisHypotheses` and nonvanishing of
`(genPowerEvalMatrix a b (q : ℂ) n).det` for `0 < q < 1` and `a, b ≠ 0`. -/
theorem det_genPowerEvalMatrix_ne_zero_iff {a b : ℂ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    (genPowerEvalMatrix a b (q : ℂ) n).det ≠ 0 ↔ BasisHypotheses a b q n := by
  refine ⟨fun hdet ↦ ?_, fun h ↦ h.det_genPowerEvalMatrix_ne_zero⟩
  have hqn0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  rw [(isLowerTriangular_genPowerEvalMatrix ha b hqn0 n).det_ne_zero_iff] at hdet
  refine ⟨hq0, hq1, ha, hb, ?_, ?_, ?_⟩
  · intro t ht1 ht2 heq
    let j : ℕ := min n t
    let r : ℕ := t - j
    have hj_le : j ≤ n := Nat.min_le_left n t
    have hr_lt : r < j := by dsimp only [j, r]; omega
    have hjr : j + r = t := by dsimp only [j, r]; omega
    have hdiag := hdet ⟨j, Nat.lt_succ_of_le hj_le⟩
    change genPowerEvalMatrix a b (q : ℂ) n ⟨j, _⟩ ⟨j, _⟩ ≠ 0 at hdiag
    rw [genPowerEvalMatrix_apply ha b hqn0 n] at hdiag
    have hp0 : TauCeti.qPochhammer (a ^ 2 * (q : ℂ) ^ j) (q : ℂ) j = 0 := by
      rw [TauCeti.qPochhammer_def]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hr_lt) ?_
      rw [mul_assoc, ← pow_add, hjr, heq, zpow_neg, zpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero t hqn0), sub_self]
    rw [hp0] at hdiag
    exact hdiag (by ring)
  · intro t ht heq
    have hdiag := hdet ⟨0, Nat.succ_pos n⟩
    change genPowerEvalMatrix a b (q : ℂ) n ⟨0, _⟩ ⟨0, _⟩ ≠ 0 at hdiag
    rw [genPowerEvalMatrix_apply ha b hqn0 n] at hdiag
    have hp0 : TauCeti.qPochhammer (a * b * (q : ℂ) ^ 0) (q : ℂ) (n - 0) = 0 := by
      rw [pow_zero, mul_one, Nat.sub_zero, TauCeti.qPochhammer_def]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr ht) ?_
      rw [heq, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero t hqn0), sub_self]
    rw [hp0] at hdiag
    exact hdiag (by ring)
  · intro s hs1 hs2 heq
    have hba : b / a = (q : ℂ) ^ (-s) := by rw [← inv_div, heq, zpow_neg]
    rcases le_or_gt 0 s with hs0 | hs0
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, s = (r : ℤ) := ⟨s.toNat, by omega⟩
      have hr_lt : r < n := by omega
      have hdiag := hdet ⟨0, Nat.succ_pos n⟩
      change genPowerEvalMatrix a b (q : ℂ) n ⟨0, _⟩ ⟨0, _⟩ ≠ 0 at hdiag
      rw [genPowerEvalMatrix_apply ha b hqn0 n] at hdiag
      have hp0 : TauCeti.qPochhammer ((b / a) * (q : ℂ) ^ (-(0 : ℕ) : ℤ)) (q : ℂ) (n - 0) = 0 := by
        rw [Nat.cast_zero, neg_zero, zpow_zero, mul_one, Nat.sub_zero, TauCeti.qPochhammer_def]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr hr_lt) ?_
        rw [hba, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero r hqn0), sub_self]
      rw [hp0] at hdiag
      exact hdiag (by ring)
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, s = -(j : ℤ) := ⟨(-s).toNat, by omega⟩
      subst hj
      have hj_lt : j < n := by omega
      have hdiag := hdet ⟨j, Nat.lt_succ_of_le hj_lt.le⟩
      change genPowerEvalMatrix a b (q : ℂ) n ⟨j, _⟩ ⟨j, _⟩ ≠ 0 at hdiag
      rw [genPowerEvalMatrix_apply ha b hqn0 n] at hdiag
      have hp0 :
          TauCeti.qPochhammer ((b / a) * (q : ℂ) ^ (-(j : ℤ))) (q : ℂ) (n - j) = 0 := by
        rw [TauCeti.qPochhammer_def]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.sub_pos_of_lt hj_lt)) ?_
        rw [pow_zero, mul_one, hba, neg_neg, ← zpow_add₀ hqn0, add_neg_cancel, zpow_zero, sub_self]
      rw [hp0] at hdiag
      exact hdiag (by ring)

/-- Linear independence of `genPowerBernstein` in `Polynomial.degreeLE ℂ n` under
`BasisHypotheses`. -/
theorem BasisHypotheses.linearIndependent_genPowerBernstein {a b : ℂ} {q : ℝ} {n : ℕ}
    (h : BasisHypotheses a b q n) :
    LinearIndependent ℂ (fun k : Fin (n + 1) ↦
      (⟨genPowerBernstein a b (q : ℂ) n k.val,
        genPowerBernstein_mem_degreeLE a b (q : ℂ) n k.val⟩ : Polynomial.degreeLE ℂ n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hpoly : ∑ k : Fin (n + 1), c k • genPowerBernstein a b (q : ℂ) n k.val = 0 := by
    simpa [map_sum, map_smul] using congrArg (Polynomial.degreeLE ℂ n).subtype hc
  have hrow : ∀ j : Fin (n + 1),
      ∑ k : Fin (n + 1), c k * genPowerEvalMatrix a b (q : ℂ) n j k = 0 := fun j ↦ by
    have hev := congrArg (fun P : ℂ[X] ↦ P.eval (genPowerEvalNode a (q : ℂ) j.val)) hpoly
    simpa only [eval_finsetSum, eval_smul, smul_eq_mul, eval_zero, genPowerEvalMatrix_def]
      using hev
  have hlow := isLowerTriangular_genPowerEvalMatrix h.ha b h.q_ne_zero n
  have hall : ∀ m ≤ n, ∀ j : Fin (n + 1), j.val = m → c j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm j hjm
      have hjr := hrow j
      rw [Finset.sum_eq_single j
        (fun k _ hkj ↦ by
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · have hck : c k = 0 := ih k.val (by omega) (by omega) k rfl
            rw [hck, zero_mul]
          · rw [hlow hgt, mul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)] at hjr
      exact (mul_eq_zero.mp hjr).resolve_right (h.genPowerEvalMatrix_diag_ne_zero j)
  exact fun k ↦ hall k.val (Nat.lt_succ_iff.mp k.isLt) k rfl

private lemma finrank_degreeLE_complex (n : ℕ) :
    Module.finrank ℂ (Polynomial.degreeLE ℂ n) = n + 1 := by
  have h1 := LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℂ (n + 1))
  rw [Module.finrank_fin_fun, Polynomial.degreeLT_succ_eq_degreeLE] at h1
  exact h1

/-- The generalized-power Bernstein family $\{\widetilde{\mathcal{B}}^n_k\}_{k=0}^n$ forms a
`ℂ`-basis of `Polynomial.degreeLE ℂ n` under `BasisHypotheses`. -/
noncomputable def BasisHypotheses.genPowerBasis {a b : ℂ} {q : ℝ} {n : ℕ}
    (h : BasisHypotheses a b q n) :
    Module.Basis (Fin (n + 1)) ℂ (Polynomial.degreeLE ℂ n) :=
  basisOfLinearIndependentOfCardEqFinrank h.linearIndependent_genPowerBernstein
    (by rw [Fintype.card_fin, finrank_degreeLE_complex])

/-- The `k`-th basis vector of `BasisHypotheses.genPowerBasis` is `genPowerBernstein`. -/
@[simp]
theorem BasisHypotheses.coe_genPowerBasis_apply {a b : ℂ} {q : ℝ} {n : ℕ}
    (h : BasisHypotheses a b q n) (k : Fin (n + 1)) :
    ((h.genPowerBasis k : Polynomial.degreeLE ℂ n) : ℂ[X]) =
      genPowerBernstein a b (q : ℂ) n k.val := by
  simp [BasisHypotheses.genPowerBasis]

/-- Linear independence of `unnormGenPower` in `Polynomial.degreeLE ℂ n` under `BasisHypotheses`. -/
theorem BasisHypotheses.linearIndependent_unnormGenPower {a b : ℂ} {q : ℝ} {n : ℕ}
    (h : BasisHypotheses a b q n) :
    LinearIndependent ℂ (fun k : Fin (n + 1) ↦
      (⟨unnormGenPower a b (q : ℂ) n k.val,
        unnormGenPower_mem_degreeLE a b (q : ℂ) (Nat.lt_succ_iff.mp k.isLt)⟩ :
        Polynomial.degreeLE ℂ n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : ∑ k : Fin (n + 1),
      (c k / (n.choose k.val : ℂ)) •
        (⟨genPowerBernstein a b (q : ℂ) n k.val,
          genPowerBernstein_mem_degreeLE a b (q : ℂ) n k.val⟩ : Polynomial.degreeLE ℂ n) = 0 := by
    rw [← hc]
    refine Finset.sum_congr rfl fun k _ ↦ Subtype.ext ?_
    have hch : (n.choose k.val : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)).ne'
    change (c k / (n.choose k.val : ℂ)) • genPowerBernstein a b (q : ℂ) n k.val =
      c k • unnormGenPower a b (q : ℂ) n k.val
    rw [genPowerBernstein_eq_smul, smul_smul, div_mul_cancel₀ _ hch]
  have h0 := Fintype.linearIndependent_iff.mp h.linearIndependent_genPowerBernstein _ hc'
  intro k
  have hch : (n.choose k.val : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.isLt)).ne'
  exact (div_eq_zero_iff.mp (h0 k)).resolve_right hch

/-- The unnormalized products $\{\Phi_k\}_{k=0}^n$ form a `ℂ`-basis of `Polynomial.degreeLE ℂ n`
under `BasisHypotheses`. -/
noncomputable def BasisHypotheses.unnormGenPowerBasis {a b : ℂ} {q : ℝ} {n : ℕ}
    (h : BasisHypotheses a b q n) :
    Module.Basis (Fin (n + 1)) ℂ (Polynomial.degreeLE ℂ n) :=
  basisOfLinearIndependentOfCardEqFinrank h.linearIndependent_unnormGenPower
    (by rw [Fintype.card_fin, finrank_degreeLE_complex])

/-- The `k`-th basis vector of `BasisHypotheses.unnormGenPowerBasis` is `unnormGenPower`. -/
@[simp]
theorem BasisHypotheses.coe_unnormGenPowerBasis_apply {a b : ℂ} {q : ℝ} {n : ℕ}
    (h : BasisHypotheses a b q n) (k : Fin (n + 1)) :
    ((h.unnormGenPowerBasis k : Polynomial.degreeLE ℂ n) : ℂ[X]) =
      unnormGenPower a b (q : ℂ) n k.val := by
  simp [BasisHypotheses.unnormGenPowerBasis]

/-! ### 3. Connection Expansions, Weight-Shift Lemma, and Shifted Moments -/

/-- Direct connection coefficient $C_m(n, k)$ expanding $\widetilde{\mathcal{B}}^n_k(\cdot; a, b)$
in the Askey--Wilson polynomial basis $\{p_m(\cdot; a, b, c, d \mid q)\}_{m=0}^n$. -/
noncomputable def connC {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c d q : K) (n : ℕ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hqq : ∀ r ≤ n, TauCeti.qPochhammer q q r ≠ 0)
    (habcd : ∀ r, 1 ≤ r → r ≤ n →
      TauCeti.qPochhammer (a * b * c * d * q ^ ((r : ℤ) - 1)) q r ≠ 0)
    (k m : ℕ) : K :=
  if hm : m ≤ n then
    (askeyWilsonBasis a b c d q n ha hq hqq habcd).repr
      ⟨genPowerBernstein a b q n k, genPowerBernstein_mem_degreeLE a b q n k⟩
      ⟨m, Nat.lt_succ_of_le hm⟩
  else 0

/-- Direct connection expansion
$\widetilde{\mathcal{B}}^n_k = \sum_{m=0}^n C_m(n, k)\,p_m$. -/
theorem genPowerBernstein_eq_sum_connC {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c d q : K) (n : ℕ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hqq : ∀ r ≤ n, TauCeti.qPochhammer q q r ≠ 0)
    (habcd : ∀ r, 1 ≤ r → r ≤ n →
      TauCeti.qPochhammer (a * b * c * d * q ^ ((r : ℤ) - 1)) q r ≠ 0)
    (k : ℕ) :
    genPowerBernstein a b q n k =
      ∑ m ∈ Finset.range (n + 1),
        connC a b c d q n ha hq hqq habcd k m • askeyWilsonPoly a b c d q m := by
  let B := askeyWilsonBasis a b c d q n ha hq hqq habcd
  let v : Polynomial.degreeLE K n :=
    ⟨genPowerBernstein a b q n k, genPowerBernstein_mem_degreeLE a b q n k⟩
  have hsum := congrArg (Polynomial.degreeLE K n).subtype (B.sum_repr v)
  simp only [map_sum, map_smul, Submodule.coe_subtype, B, coe_askeyWilsonBasis_apply, v] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : m.val ≤ n := Nat.lt_succ_iff.mp m.isLt
  simp [connC, hm]

/-- Uniqueness of the direct connection coefficients `connC`. -/
theorem connC_unique {K : Type*} [Field K] [NeZero (2 : K)]
    (a b c d q : K) (n : ℕ) (ha : a ≠ 0) (hq : q ≠ 0)
    (hqq : ∀ r ≤ n, TauCeti.qPochhammer q q r ≠ 0)
    (habcd : ∀ r, 1 ≤ r → r ≤ n →
      TauCeti.qPochhammer (a * b * c * d * q ^ ((r : ℤ) - 1)) q r ≠ 0)
    (k : ℕ) {γ : ℕ → K}
    (hγ : genPowerBernstein a b q n k =
      ∑ m ∈ Finset.range (n + 1), γ m • askeyWilsonPoly a b c d q m)
    {m : ℕ} (hm : m ≤ n) :
    γ m = connC a b c d q n ha hq hqq habcd k m := by
  let B := askeyWilsonBasis a b c d q n ha hq hqq habcd
  have heq_sub : ∑ i : Fin (n + 1), γ i.val • B i =
      ∑ i : Fin (n + 1), connC a b c d q n ha hq hqq habcd k i.val • B i := by
    apply (Polynomial.degreeLE K n).subtype_injective
    simp only [map_sum, map_smul, Submodule.coe_subtype, B, coe_askeyWilsonBasis_apply]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ γ r • askeyWilsonPoly a b c d q r),
      Fin.sum_univ_eq_sum_range
        (fun r ↦ connC a b c d q n ha hq hqq habcd k r • askeyWilsonPoly a b c d q r),
      ← hγ, genPowerBernstein_eq_sum_connC a b c d q n ha hq hqq habcd k]
  have hfun := Fintype.linearIndependent_iff.mp B.linearIndependent
    (fun i : Fin (n + 1) ↦ γ i.val - connC a b c d q n ha hq hqq habcd k i.val)
    (by simp_rw [sub_smul, Finset.sum_sub_distrib, heq_sub, sub_self])
  exact sub_eq_zero.mp (hfun ⟨m, Nat.lt_succ_of_le hm⟩)

/-- Inverse connection coefficient $A_k(n, m)$ expanding $p_m(\cdot; a, b, c, d \mid q)$ in the
generalized-power Bernstein basis $\widetilde{\mathcal{B}}^n_k(\cdot; a, b \mid q)$ under
`BasisHypotheses`. -/
noncomputable def BasisHypotheses.connA {a b : ℂ} {q : ℝ} {n : ℕ}
    (hb : BasisHypotheses a b q n) (c d : ℂ) (k m : ℕ) : ℂ :=
  if h : k ≤ n ∧ m ≤ n then
    hb.genPowerBasis.repr
      ⟨askeyWilsonPoly a b c d (q : ℂ) m,
        mem_degreeLE.mpr ((degree_askeyWilsonPoly_le a b c d (q : ℂ) m).trans
          (WithBot.coe_le_coe.mpr h.2))⟩
      ⟨k, Nat.lt_succ_of_le h.1⟩
  else 0

/-- Definitional specialization of `connA` under `HypothesesH`. -/
noncomputable abbrev HypothesesH.connA {a b c d : ℂ} {q : ℝ} {n : ℕ}
    (h : HypothesesH a b c d q n) (k m : ℕ) : ℂ :=
  h.toBasisHypotheses.connA c d k m

/-- Inverse connection expansion
$p_m = \sum_{k=0}^n A_k(n, m)\,\widetilde{\mathcal{B}}^n_k$ for `m ≤ n`. -/
theorem BasisHypotheses.askeyWilsonPoly_eq_sum_connA {a b : ℂ} {q : ℝ} {n : ℕ}
    (hb : BasisHypotheses a b q n) (c d : ℂ) {m : ℕ} (hm : m ≤ n) :
    askeyWilsonPoly a b c d (q : ℂ) m =
      ∑ k ∈ Finset.range (n + 1),
        hb.connA c d k m • genPowerBernstein a b (q : ℂ) n k := by
  let v : Polynomial.degreeLE ℂ n :=
    ⟨askeyWilsonPoly a b c d (q : ℂ) m,
      mem_degreeLE.mpr ((degree_askeyWilsonPoly_le a b c d (q : ℂ) m).trans
        (WithBot.coe_le_coe.mpr hm))⟩
  have hsum := congrArg (Polynomial.degreeLE ℂ n).subtype (hb.genPowerBasis.sum_repr v)
  simp only [map_sum, map_smul, Submodule.coe_subtype, hb.coe_genPowerBasis_apply, v] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  simp [BasisHypotheses.connA, hk, hm]

/-- Uniqueness of the inverse connection coefficients `BasisHypotheses.connA`. -/
theorem BasisHypotheses.connA_unique {a b : ℂ} {q : ℝ} {n : ℕ}
    (hb : BasisHypotheses a b q n) (c d : ℂ) {m : ℕ} (hm : m ≤ n) {α : ℕ → ℂ}
    (hα : askeyWilsonPoly a b c d (q : ℂ) m =
      ∑ k ∈ Finset.range (n + 1), α k • genPowerBernstein a b (q : ℂ) n k)
    {k : ℕ} (hk : k ≤ n) :
    α k = hb.connA c d k m := by
  have heq_sub : ∑ i : Fin (n + 1), α i.val • hb.genPowerBasis i =
      ∑ i : Fin (n + 1), hb.connA c d i.val m • hb.genPowerBasis i := by
    apply (Polynomial.degreeLE ℂ n).subtype_injective
    simp only [map_sum, map_smul, Submodule.coe_subtype, hb.coe_genPowerBasis_apply]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ α r • genPowerBernstein a b (q : ℂ) n r),
      Fin.sum_univ_eq_sum_range (fun r ↦ hb.connA c d r m • genPowerBernstein a b (q : ℂ) n r),
      ← hα, hb.askeyWilsonPoly_eq_sum_connA c d hm]
  have hfun := Fintype.linearIndependent_iff.mp hb.genPowerBasis.linearIndependent
    (fun i : Fin (n + 1) ↦ α i.val - hb.connA c d i.val m)
    (by simp_rw [sub_smul, Finset.sum_sub_distrib, heq_sub, sub_self])
  exact sub_eq_zero.mp (hfun ⟨k, Nat.lt_succ_of_le hk⟩)

/-- Meromorphic Laurent weight-shift identity:
$\varphi_k(x_0(z); a)\,\varphi_{n-k}(x_0(z); b)\,w(z; a, b, c, d \mid q) =
w(z; a q^k, b q^{n-k}, c, d \mid q)$. -/
theorem unnormGenPower_mul_askeyWilsonLaurentWeight {a b c d q z : ℂ}
    (hq : ‖q‖ < 1) {n k : ℕ} (hz : z ≠ 0)
    (haz : TauCeti.qPochhammer (a * z) q k ≠ 0)
    (hazi : TauCeti.qPochhammer (a * z⁻¹) q k ≠ 0)
    (hbz : TauCeti.qPochhammer (b * z) q (n - k) ≠ 0)
    (hbzi : TauCeti.qPochhammer (b * z⁻¹) q (n - k) ≠ 0) :
    (unnormGenPower a b q n k).eval (joukowsky z) *
        askeyWilsonLaurentWeight a b c d q z =
      askeyWilsonLaurentWeight (a * q ^ k) (b * q ^ (n - k)) c d q z := by
  rw [unnormGenPower_def, eval_mul, joukowsky_def]
  exact mul_askeyWilsonMonomial_askeyWilsonLaurentWeight a b c d hq k (n - k) hz haz hazi hbz hbzi

/-- Trigonometric weight-shift identity on `ℝ`:
for `‖a‖ < 1`, `‖b‖ < 1`, and `‖q‖ < 1`,
$\varphi_k(\cos\theta; a)\,\varphi_{n-k}(\cos\theta; b)\,w(\cos\theta; a, b, c, d \mid q) =
w(\cos\theta; a q^k, b q^{n-k}, c, d \mid q)$. -/
theorem unnormGenPower_mul_askeyWilsonTrigWeight {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (c d : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (n k : ℕ) (θ : ℝ) :
    (unnormGenPower a b q n k).eval (Real.cos θ : ℂ) *
        askeyWilsonTrigWeight a b c d q θ =
      askeyWilsonTrigWeight (a * q ^ k) (b * q ^ (n - k)) c d q θ := by
  rw [unnormGenPower_def, eval_mul]
  exact mul_askeyWilsonMonomial_askeyWilsonTrigWeight ha hb c d hq k (n - k) θ

/-- Shifted Askey--Wilson moment
$J_m(k) = \frac{1}{2\pi}\int_0^\pi p_m(\cos\theta; a, b, c, d)\,
w(\cos\theta; a q^k, b q^{n-k}, c, d)\,d\theta$. -/
noncomputable def shiftedMoment (a b c d q : ℂ) (n k m : ℕ) : ℂ :=
  askeyWilsonPairing (a * q ^ k) (b * q ^ (n - k)) c d q (askeyWilsonPoly a b c d q m) 1

/-- Explicit integral formula for `shiftedMoment`. -/
theorem shiftedMoment_def (a b c d q : ℂ) (n k m : ℕ) :
    shiftedMoment a b c d q n k m =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi,
          (askeyWilsonPoly a b c d q m).eval (Real.cos θ : ℂ) *
            askeyWilsonTrigWeight (a * q ^ k) (b * q ^ (n - k)) c d q θ := by
  rw [shiftedMoment, askeyWilsonPairing_def]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [eval_one, mul_one]

/-- First identity of Corollary 5.2:
$\langle \widetilde{\mathcal{B}}^n_k, p_m \rangle_{a,b,c,d} = \binom{n}{k} J_m(k)$. -/
theorem askeyWilsonPairing_genPowerBernstein_askeyWilsonPoly {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (c d : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (n k m : ℕ) :
    askeyWilsonPairing a b c d q
        (genPowerBernstein a b q n k) (askeyWilsonPoly a b c d q m) =
      (n.choose k : ℂ) * shiftedMoment a b c d q n k m := by
  rw [genPowerBernstein_eq_smul, askeyWilsonPairing_smul_left]
  congr 1
  rw [askeyWilsonPairing_def, shiftedMoment_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [mul_right_comm _ _ (askeyWilsonTrigWeight a b c d q θ),
    unnormGenPower_mul_askeyWilsonTrigWeight ha hb c d hq n k θ, mul_comm]

private lemma askeyWilsonPairing_sum_left {a b c d q : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) (hq : ‖q‖ < 1)
    {ι : Type*} (s : Finset ι) (f : ι → ℂ) (P : ι → ℂ[X]) (Q : ℂ[X]) :
    askeyWilsonPairing a b c d q (∑ i ∈ s, f i • P i) Q =
      ∑ i ∈ s, f i * askeyWilsonPairing a b c d q (P i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul ℂ (1 : ℂ[X]),
      askeyWilsonPairing_smul_left, zero_mul]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      askeyWilsonPairing_add_left ha hb hc hd hq, askeyWilsonPairing_smul_left, ih]

/-- Nonvanishing of `(q; q)_r` in `ℂ` for `0 < q < 1`. -/
theorem qPochhammer_q_ne_zero_of_Ioo {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r : ℕ) :
    TauCeti.qPochhammer (q : ℂ) (q : ℂ) r ≠ 0 := by
  have hpos : 0 < TauCeti.qPochhammer q q r := TauCeti.qPochhammer_pos hq1 hq0.le hq1.le r
  have hcast : ((TauCeti.qPochhammer q q r : ℝ) : ℂ) = TauCeti.qPochhammer (q : ℂ) (q : ℂ) r := by
    simpa using TauCeti.map_qPochhammer Complex.ofRealHom q q r
  rw [← hcast]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- Nonvanishing of `(abcd q^{r-1}; q)_r` for `r ≥ 1` in the open unit disk. -/
theorem qPochhammer_abcd_ne_zero_of_norm_lt_one {a b c d : ℂ} {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (r : ℕ) (hr : 1 ≤ r) :
    TauCeti.qPochhammer (a * b * c * d * (q : ℂ) ^ ((r : ℤ) - 1)) (q : ℂ) r ≠ 0 := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hab : ‖a * b‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg a) hb.le).trans_lt ha
  have habc : ‖a * b * c‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hc.le).trans_lt hab
  have habcd : ‖a * b * c * d‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hd.le).trans_lt habc
  have hpow : (q : ℂ) ^ ((r : ℤ) - 1) = (q : ℂ) ^ (r - 1) := by
    rw [← zpow_natCast]; congr 1; omega
  have hw : ‖a * b * c * d * (q : ℂ) ^ ((r : ℤ) - 1)‖ < 1 := by
    rw [hpow, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hq0.le hq1.le)).trans_lt habcd
  exact left_ne_zero_of_mul
    (TauCeti.qPochhammerInf_eq_qPochhammer_mul hqc _ r ▸
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc hw)

/-- Second identity of Corollary 5.2:
in the absolutely continuous regime `‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1`, `0 < q < 1`, `a ≠ 0`,
$C_m(n, k) = \frac{\binom{n}{k}}{h_m}\,J_m(k)$ for `0 ≤ m ≤ n`. -/
theorem connC_eq_choose_div_normSq_mul_shiftedMoment {a b c d : ℂ} (ha0 : a ≠ 0) {q : ℝ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    (hq0 : 0 < q) (hq1 : q < 1) (n k : ℕ) {m : ℕ} (hm : m ≤ n) :
    connC a b c d (q : ℂ) n ha0 (Complex.ofReal_ne_zero.mpr hq0.ne')
        (fun r _ ↦ qPochhammer_q_ne_zero_of_Ioo hq0 hq1 r)
        (fun r hr1 _ ↦ qPochhammer_abcd_ne_zero_of_norm_lt_one ha hb hc hd hq0 hq1 r hr1) k m =
      ((n.choose k : ℂ) / askeyWilsonNormSq a b c d (q : ℂ) m) *
        shiftedMoment a b c d (q : ℂ) n k m := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hqn0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  let hqq := fun r (_ : r ≤ n) ↦ qPochhammer_q_ne_zero_of_Ioo hq0 hq1 r
  let habcd := fun r (hr1 : 1 ≤ r) (_ : r ≤ n) ↦
    qPochhammer_abcd_ne_zero_of_norm_lt_one ha hb hc hd hq0 hq1 r hr1
  have hpair := askeyWilsonPairing_genPowerBernstein_askeyWilsonPoly ha hb c d hqc n k m
  rw [genPowerBernstein_eq_sum_connC a b c d (q : ℂ) n ha0 hqn0 hqq habcd k,
    askeyWilsonPairing_sum_left ha hb hc hd hqc,
    Finset.sum_eq_single m
      (fun r _ hrm ↦ by
        rw [askeyWilsonPairing_askeyWilsonPoly_eq_zero_of_ne ha hb hc hd hq0 hq1 hrm, mul_zero])
      (fun hm' ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hm'),
    ← askeyWilsonNormSq_def] at hpair
  have hnorm := askeyWilsonNormSq_ne_zero ha0 ha hb hc hd hq0 hq1 m
  rw [div_mul_eq_mul_div, eq_div_iff hnorm]
  exact hpair

/-! ### 4. Structural Failure of Weight-Shift on the Affine Basis (Prop. 4.2 & Conj. 4.3) -/

/-- Left barycentric coordinate identity $u(x) = \frac{1 + x}{2} = \frac{1}{4}\varphi_1(x; -1)$. -/
theorem barycentricU_eq_quarter_askeyWilsonMonomial_neg_one (q x : ℂ) :
    barycentricU (-1 : ℂ) 1 x = (1 + x) / 2 ∧
      barycentricU (-1 : ℂ) 1 x = (4 : ℂ)⁻¹ * (askeyWilsonMonomial (-1 : ℂ) q 1).eval x := by
  rw [barycentricU_def, askeyWilsonMonomial_one]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  constructor <;> ring

/-- Right barycentric coordinate identity $v(x) = \frac{1 - x}{2} = \frac{1}{4}\varphi_1(x; 1)$. -/
theorem barycentricV_eq_quarter_askeyWilsonMonomial_one (q x : ℂ) :
    barycentricV (-1 : ℂ) 1 x = (1 - x) / 2 ∧
      barycentricV (-1 : ℂ) 1 x = (4 : ℂ)⁻¹ * (askeyWilsonMonomial (1 : ℂ) q 1).eval x := by
  rw [barycentricV_def, askeyWilsonMonomial_one]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  constructor <;> ring

/-- Representation $\mathcal{B}^n_k(X) = 4^{-n}\binom{n}{k}\varphi_1(X; -1)^k
\varphi_1(X; 1)^{n-k}$ for `k ≤ n`. -/
theorem spectralBernsteinPoly_eq_askeyWilsonMonomial (q : ℂ) {n k : ℕ} (hk : k ≤ n) :
    spectralBernsteinPoly n k =
      C ((4 : ℂ)⁻¹ ^ n * (n.choose k : ℂ)) *
        askeyWilsonMonomial (-1 : ℂ) q 1 ^ k *
        askeyWilsonMonomial (1 : ℂ) q 1 ^ (n - k) := by
  have hp1 : askeyWilsonMonomial (-1 : ℂ) q 1 = C (2 : ℂ) * (1 + X) := by
    rw [askeyWilsonMonomial_one]
    ext r; simp only [coeff_sub, coeff_C, coeff_C_mul, coeff_add, coeff_one, coeff_X]
    rcases r with _ | _ | r <;> norm_num
  have hm1 : askeyWilsonMonomial (1 : ℂ) q 1 = C (2 : ℂ) * (1 - X) := by
    rw [askeyWilsonMonomial_one]
    ext r; simp only [coeff_sub, coeff_C, coeff_C_mul, coeff_one, coeff_X]
    rcases r with _ | _ | r <;> norm_num
  rw [spectralBernsteinPoly_eq hk, hp1, hm1, mul_pow, mul_pow]
  have hc :
      C ((4 : ℂ)⁻¹ ^ n * (n.choose k : ℂ)) * C (2 : ℂ) ^ k * C (2 : ℂ) ^ (n - k) =
        C ((2⁻¹ : ℂ) ^ n * (n.choose k : ℂ)) := by
    rw [← map_pow C, ← map_pow C, ← map_mul, ← map_mul]
    congr 1
    have hpow : (2 : ℂ) ^ k * (2 : ℂ) ^ (n - k) = (2 : ℂ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    calc
      (4 : ℂ)⁻¹ ^ n * (n.choose k : ℂ) * (2 : ℂ) ^ k * (2 : ℂ) ^ (n - k)
        = (4 : ℂ)⁻¹ ^ n * ((2 : ℂ) ^ k * (2 : ℂ) ^ (n - k)) * (n.choose k : ℂ) := by ring
      _ = ((4 : ℂ)⁻¹ * 2) ^ n * (n.choose k : ℂ) := by rw [hpow, ← mul_pow]
      _ = (2⁻¹ : ℂ) ^ n * (n.choose k : ℂ) := by norm_num
  rw [← hc]
  ring

/-- Algebraic root-multiplicity obstruction in Proposition 4.2:
for `a ≠ 0`, `q ≠ 0`, `q ≠ 1`, `a^2 q ≠ 1`, and `k ≥ 2`, the affine power $\varphi_1(X; a)^k$
is not proportional to the genuine generalized power $\varphi_k(X; a \mid q)$. -/
theorem prop_spectralnotOP_poly_not_smul {a q : ℂ} (ha : a ≠ 0) (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (ha2q : a ^ 2 * q ≠ 1) {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ κ : ℂ, askeyWilsonMonomial a q 1 ^ k = C κ * askeyWilsonMonomial a q k := by
  rintro ⟨κ, hκ⟩
  have hev := congrArg (fun P : ℂ[X] ↦ P.eval (joukowsky (a * q))) hκ
  have haq : a * q ≠ 0 := mul_ne_zero ha hq0
  rw [eval_pow, eval_mul, eval_C, joukowsky_def, eval_askeyWilsonMonomial_joukowsky a q 1 haq,
    eval_askeyWilsonMonomial_joukowsky a q k haq] at hev
  have hrhs : TauCeti.qPochhammer (a * (a * q)⁻¹) q k = 0 := by
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < k)) ?_
    rw [pow_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, inv_mul_cancel₀ hq0, sub_self]
  rw [hrhs, mul_zero, mul_zero] at hev
  have hlhs1 : TauCeti.qPochhammer (a * (a * q)) q 1 ≠ 0 := by
    rw [TauCeti.qPochhammer_one, show a * (a * q) = a ^ 2 * q by ring]
    exact sub_ne_zero.mpr ha2q.symm
  have hlhs2 : TauCeti.qPochhammer (a * (a * q)⁻¹) q 1 ≠ 0 := by
    rw [TauCeti.qPochhammer_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    exact sub_ne_zero.mpr (fun h1 ↦ hq1 (inv_eq_one.mp h1.symm))
  exact pow_ne_zero k (mul_ne_zero hlhs1 hlhs2) hev

/-- Specialization of `prop_spectralnotOP_poly_not_smul` to the two affine spectral factors
`a = -1` and `a = 1` for every `q ∉ {0, 1}` and `k ≥ 2`. -/
theorem prop_spectralnotOP_affine_factors_not_smul {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    {k : ℕ} (hk : 2 ≤ k) :
    (¬ ∃ κ : ℂ, askeyWilsonMonomial (-1 : ℂ) q 1 ^ k = C κ * askeyWilsonMonomial (-1 : ℂ) q k) ∧
      (¬ ∃ κ : ℂ, askeyWilsonMonomial (1 : ℂ) q 1 ^ k = C κ * askeyWilsonMonomial (1 : ℂ) q k) :=
  ⟨prop_spectralnotOP_poly_not_smul (by norm_num) hq0 hq1 (by simpa using hq1) hk,
   prop_spectralnotOP_poly_not_smul (by norm_num) hq0 hq1 (by simpa using hq1) hk⟩

/-- Proposition 4.2: for `0 < q < 1`, `a ≠ 0`,
`‖a‖, ‖b‖, ‖c‖, ‖d‖ < 1`, and `k ≥ 2`, multiplication of the Askey--Wilson trigonometric weight by
$\varphi_1(\cos\theta; a)^k$ satisfies no parameter-shift identity
$\varphi_1(\cos\theta; a)^k w(\cos\theta; a, b, c, d \mid q) =
\kappa\,w(\cos\theta; a q^k, b, c, d \mid q)$ on `(0, π)`. -/
theorem prop_spectralnotOP_no_weight_shift {a b c d : ℂ} (ha0 : a ≠ 0)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ κ : ℂ, ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      (askeyWilsonMonomial a (q : ℂ) 1 ^ k).eval (Real.cos θ : ℂ) *
          askeyWilsonTrigWeight a b c d (q : ℂ) θ =
        κ * askeyWilsonTrigWeight (a * (q : ℂ) ^ k) b c d (q : ℂ) θ := by
  have hqc : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hq0.le]; exact hq1
  have hqn0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hqn1 : (q : ℂ) ≠ 1 := fun h ↦ hq1.ne (Complex.ofReal_injective h)
  have ha2q : a ^ 2 * (q : ℂ) ≠ 1 := by
    intro h1
    have hn : ‖a ^ 2 * (q : ℂ)‖ = 1 := by rw [h1, norm_one]
    have ha2 : ‖a ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg a) ha (by decide)
    have hlt : ‖a ^ 2 * (q : ℂ)‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hqc.le).trans_lt ha2
    exact hlt.ne hn
  rintro ⟨κ, hshift⟩
  have hw_ne : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, askeyWilsonTrigWeight a b c d (q : ℂ) θ ≠ 0 := by
    intro θ hθ
    rw [askeyWilsonTrigWeight_def, askeyWilsonLaurentWeight_def]
    set z := Complex.exp ((θ : ℂ) * Complex.I)
    have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hzi_norm : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz_norm, inv_one]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hz2_re : (z ^ 2).re = Real.cos (2 * θ) := by
      have hexp : z ^ 2 = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
        dsimp only [z]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp, Complex.exp_ofReal_mul_I_re]
    have hz2_ne : z ^ 2 ≠ 1 := by
      intro h1
      have hre := congrArg Complex.re h1
      rw [hz2_re, Complex.one_re, Real.cos_two_mul, Real.cos_sq'] at hre
      nlinarith [sq_pos_of_pos hsin_pos]
    have hzm2_ne : z ^ (-2 : ℤ) ≠ 1 := by
      rw [zpow_neg, zpow_ofNat]
      exact fun h1 ↦ hz2_ne (inv_eq_one.mp h1)
    have hnum1 : TauCeti.qPochhammerInf (z ^ 2) (q : ℂ) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_le_one hqc (by rw [norm_pow, hz_norm, one_pow]) hz2_ne
    have hnum2 : TauCeti.qPochhammerInf (z ^ (-2 : ℤ)) (q : ℂ) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_le_one hqc
        (by rw [zpow_neg, zpow_ofNat, norm_inv, norm_pow, hz_norm, one_pow, inv_one]) hzm2_ne
    have hden_u : ∀ {u w : ℂ}, ‖u‖ < 1 → ‖w‖ = 1 → TauCeti.qPochhammerInf (u * w) (q : ℂ) ≠ 0 :=
      fun {u w} hu hw ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hqc
        (by rw [norm_mul, hw, mul_one]; exact hu)
    exact div_ne_zero (mul_ne_zero hnum1 hnum2)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (hden_u ha hz_norm) (hden_u ha hzi_norm))
        (hden_u hb hz_norm)) (hden_u hb hzi_norm))
        (hden_u hc hz_norm)) (hden_u hc hzi_norm))
        (hden_u hd hz_norm)) (hden_u hd hzi_norm))
  have hpoly_eq : askeyWilsonMonomial a (q : ℂ) 1 ^ k =
      C κ * askeyWilsonMonomial a (q : ℂ) k := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    let f : ℝ → ℂ := fun θ ↦ (Real.cos θ : ℂ)
    have hinj : Set.InjOn f (Set.Ioo 0 Real.pi) := fun θ₁ h₁ θ₂ h₂ hf ↦
      Real.injOn_cos ⟨h₁.1.le, h₁.2.le⟩ ⟨h₂.1.le, h₂.2.le⟩ (Complex.ofReal_injective hf)
    have hinf : (f '' Set.Ioo 0 Real.pi).Infinite :=
      (Set.Ioo_infinite Real.pi_pos).image hinj
    refine hinf.mono ?_
    rintro x ⟨θ, hθ, rfl⟩
    change (askeyWilsonMonomial a (q : ℂ) 1 ^ k).eval (Real.cos θ : ℂ) =
      (C κ * askeyWilsonMonomial a (q : ℂ) k).eval (Real.cos θ : ℂ)
    rw [eval_mul, eval_C]
    apply mul_right_cancel₀ (hw_ne θ hθ)
    have h1 := hshift θ hθ
    have h2 := mul_askeyWilsonMonomial_askeyWilsonTrigWeight ha hb c d hqc k 0 θ
    simp only [askeyWilsonMonomial_zero, eval_one, mul_one, pow_zero] at h2
    rw [h1, ← h2, mul_assoc]
  exact prop_spectralnotOP_poly_not_smul ha0 hqn0 hqn1 ha2q hk ⟨κ, hpoly_eq⟩

private lemma spectralBernsteinPoly_eq_comp_bernstein (n k : ℕ) :
    spectralBernsteinPoly n k =
      (bernsteinPolynomial ℂ n k).comp (C (2 : ℂ)⁻¹ * (X + 1)) := by
  rw [spectralBernsteinPoly_def, affineBernsteinPoly_def]
  have h2 : (1 : ℂ) - (-1 : ℂ) = 2 := by norm_num
  have hx : (X : ℂ[X]) - C (-1 : ℂ) = X + 1 := by rw [map_neg, map_one, sub_neg_eq_add]
  rw [h2, hx]

/-- Conjecture 4.3: equivalence between
`Polynomial.AskeyWilsonSpectralConnectionConjecture` and the non-existence of a discrete
quasi-definite orthogonal-polynomial node-evaluation representation for the affine spectral
Bernstein connection coefficients `spectralBernsteinPoly n k`. -/
theorem spectralNotOPConjecture_iff :
    AskeyWilsonSpectralConnectionConjecture ↔
      ∀ n : ℕ, 2 ≤ n →
        ∃ F : MvPolynomial (Fin 5) ℂ, F ≠ 0 ∧
          ∀ a b c d q : ℂ, MvPolynomial.eval ![a, b, c, d, q] F ≠ 0 →
            ¬ ∃ (ξ κ w : Fin (n + 1) → ℂ) (P : ℕ → ℂ[X]),
              Function.Injective ξ ∧
              (∀ k : Fin (n + 1), κ k ≠ 0) ∧
              (∀ m ≤ n, (P m).degree = (m : WithBot ℕ)) ∧
              (∀ m ≤ n, ∀ m' ≤ n, m ≠ m' →
                ∑ k : Fin (n + 1), w k * (P m).eval (ξ k) * (P m').eval (ξ k) = 0) ∧
              (∀ m ≤ n, ∑ k : Fin (n + 1), w k * (P m).eval (ξ k) * (P m).eval (ξ k) ≠ 0) ∧
              (∀ m ≤ n, askeyWilsonPoly a b c d q m =
                ∑ k : Fin (n + 1),
                  (κ k * (P m).eval (ξ k)) • spectralBernsteinPoly n k.val) := by
  rw [askeyWilsonSpectralConnectionConjecture_iff]
  simp_rw [spectralBernsteinPoly_eq_comp_bernstein]

/-- Sharpness of the threshold `n ≥ 2` in Conjecture 4.3: at `n = 1`,
`spectralBernsteinPoly 1 k` does admit a discrete quasi-definite orthogonal-polynomial
node-evaluation connection expansion on the generic locus. -/
theorem exists_askeyWilson_spectralBernstein_orthogonal_eval_one {a b c d q : ℂ}
    (ha : a ≠ 0) (hq : q ≠ 0) (h1q : 1 - q ≠ 0) (habcd : 1 - a * b * c * d ≠ 0)
    (hm1 : (askeyWilsonPoly a b c d q 1).eval (-1) ≠ 0)
    (hp1 : (askeyWilsonPoly a b c d q 1).eval 1 ≠ 0) :
    ∃ (ξ κ w : Fin 2 → ℂ) (P : ℕ → ℂ[X]),
      Function.Injective ξ ∧
      (∀ k : Fin 2, κ k ≠ 0) ∧
      (∀ m ≤ 1, (P m).degree = (m : WithBot ℕ)) ∧
      (∀ m ≤ 1, ∀ m' ≤ 1, m ≠ m' →
        ∑ k : Fin 2, w k * (P m).eval (ξ k) * (P m').eval (ξ k) = 0) ∧
      (∀ m ≤ 1, ∑ k : Fin 2, w k * (P m).eval (ξ k) * (P m).eval (ξ k) ≠ 0) ∧
      (∀ m ≤ 1, askeyWilsonPoly a b c d q m =
        ∑ k : Fin 2, (κ k * (P m).eval (ξ k)) • spectralBernsteinPoly 1 k.val) := by
  simp_rw [spectralBernsteinPoly_eq_comp_bernstein]
  exact exists_askeyWilson_affineBernstein_orthogonal_eval_one ha hq h1q habcd hm1 hp1

/-! ### 5. Step 1 Polynomial Tridiagonal Action -/

private lemma qPochhammer_shift_mul_left (u q z : ℂ) (m : ℕ) :
    (1 - u * z) * TauCeti.qPochhammer (u * (q * z)) q m =
      (1 - u * q ^ m * z) * TauCeti.qPochhammer (u * z) q m := by
  have h1 := (TauCeti.qPochhammer_succ_left (u * z) q m).symm.trans
    (TauCeti.qPochhammer_succ (u * z) q m)
  rw [show u * z * q = u * (q * z) by ring, show u * z * q ^ m = u * q ^ m * z by ring] at h1
  linear_combination h1

private lemma qPochhammer_shift_mul_inv (u : ℂ) {q z : ℂ} (hq : q ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    (1 - u * q ^ ((m : ℤ) - 1) * z⁻¹) * TauCeti.qPochhammer (u * (q * z)⁻¹) q m =
      (1 - (u / q) * z⁻¹) * TauCeti.qPochhammer (u * z⁻¹) q m := by
  have h1 := (TauCeti.qPochhammer_succ_left ((u / q) * z⁻¹) q m).symm.trans
    (TauCeti.qPochhammer_succ ((u / q) * z⁻¹) q m)
  have hw1 : (u / q) * z⁻¹ * q = u * z⁻¹ := by field_simp [hq]
  have hw2 : (u / q) * z⁻¹ = u * (q * z)⁻¹ := by field_simp [hq, hz]
  have hw3 : u * (q * z)⁻¹ * q ^ m = u * q ^ ((m : ℤ) - 1) * z⁻¹ := by
    rw [zpow_sub_one₀ hq m, zpow_natCast]; field_simp [hq, hz]
  rw [hw1] at h1
  conv at h1 => rhs; rw [hw2, hw3]
  linear_combination -h1

private lemma one_sub_mul_inv_ne_zero {w z : ℂ} (hz0 : z ≠ 0) (hzw : z ≠ w) :
    1 - w * z⁻¹ ≠ 0 := fun heq ↦ hzw <| by
  have h1 := congr_arg (· * z) heq
  rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hz0, mul_one, zero_mul] at h1
  exact sub_eq_zero.mp h1

private lemma one_sub_div_ne_zero {w z : ℂ} (hz0 : z ≠ 0) (hzw : z ≠ w) :
    1 - w / z ≠ 0 := by
  rw [div_eq_mul_inv]
  exact one_sub_mul_inv_ne_zero hz0 hzw

private lemma one_sub_mul_ne_zero_of_inv {w z : ℂ} (hz0 : z ≠ 0) (hziw : z⁻¹ ≠ w) :
    1 - w * z ≠ 0 := fun heq ↦ hziw <| by
  have h1 := congr_arg (· * z⁻¹) heq
  rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hz0, mul_one, zero_mul] at h1
  exact sub_eq_zero.mp h1

private lemma step1R_mul_eval_unnormGenPower {a b q : ℂ} (hq : q ≠ 0) {n k : ℕ} (hk : k ≤ n)
    {z : ℂ} (hz0 : z ≠ 0) (haz : a * z ≠ 1) (hbz : b * z ≠ 1)
    (hz_ak : z ≠ a * q ^ ((k : ℤ) - 1)) (hz_bk : z ≠ b * q ^ ((n : ℤ) - (k : ℤ) - 1)) :
    step1R a b q n k z * (unnormGenPower a b q n k).eval (joukowsky z) =
      (unnormGenPower a b q n k).eval (joukowsky (q * z)) := by
  have hc1 : 1 - a * z ≠ 0 := sub_ne_zero.mpr haz.symm
  have hc3 : 1 - b * z ≠ 0 := sub_ne_zero.mpr hbz.symm
  have hc2 := one_sub_mul_inv_ne_zero hz0 hz_ak
  have hc4 := one_sub_mul_inv_ne_zero hz0 hz_bk
  have hsub : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := (Int.ofNat_sub hk).symm
  rw [step1R_def, eval_unnormGenPower_joukowsky a b q n k hz0,
    eval_unnormGenPower_joukowsky a b q n k (mul_ne_zero hq hz0), div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1 hc2) hc3) hc4)]
  have e1 := qPochhammer_shift_mul_left a q z k
  have e2 := qPochhammer_shift_mul_inv a hq hz0 k
  have e3 := qPochhammer_shift_mul_left b q z (n - k)
  have e4 := qPochhammer_shift_mul_inv b hq hz0 (n - k)
  rw [zpow_natCast q k, hsub, zpow_natCast q (n - k)]
  calc
    (1 - a * q ^ k * z) * (1 - a / q * z⁻¹) * (1 - b * q ^ (n - k) * z) * (1 - b / q * z⁻¹) *
        (TauCeti.qPochhammer (a * z) q k * TauCeti.qPochhammer (a * z⁻¹) q k *
          (TauCeti.qPochhammer (b * z) q (n - k) * TauCeti.qPochhammer (b * z⁻¹) q (n - k)))
      = ((1 - a * q ^ k * z) * TauCeti.qPochhammer (a * z) q k) *
          ((1 - a / q * z⁻¹) * TauCeti.qPochhammer (a * z⁻¹) q k) *
          ((1 - b * q ^ (n - k) * z) * TauCeti.qPochhammer (b * z) q (n - k)) *
          ((1 - b / q * z⁻¹) * TauCeti.qPochhammer (b * z⁻¹) q (n - k)) := by ring
    _ = ((1 - a * z) * TauCeti.qPochhammer (a * (q * z)) q k) *
          ((1 - a * q ^ ((k : ℤ) - 1) * z⁻¹) * TauCeti.qPochhammer (a * (q * z)⁻¹) q k) *
          ((1 - b * z) * TauCeti.qPochhammer (b * (q * z)) q (n - k)) *
          ((1 - b * q ^ (((n - k : ℕ) : ℤ) - 1) * z⁻¹) *
            TauCeti.qPochhammer (b * (q * z)⁻¹) q (n - k)) := by
        rw [← e1, ← e2, ← e3, ← e4]
    _ = _ := by ring

private lemma step1TPlus_mul_eval_unnormGenPower (a b q : ℂ) {n k : ℕ} (hk : k < n)
    {z : ℂ} (hz0 : z ≠ 0) (hz_bk : z ≠ b * q ^ ((n : ℤ) - (k : ℤ) - 1))
    (hzi_bk : z⁻¹ ≠ b * q ^ ((n : ℤ) - (k : ℤ) - 1)) :
    step1TPlus a b q n k z * (unnormGenPower a b q n k).eval (joukowsky z) =
      (unnormGenPower a b q n (k + 1)).eval (joukowsky z) := by
  have hd1 := one_sub_mul_ne_zero_of_inv hz0 hzi_bk
  have hd2 := one_sub_div_ne_zero hz0 hz_bk
  have hn_sub : n - k = (n - (k + 1)) + 1 := by omega
  have hexp : (n : ℤ) - (k : ℤ) - 1 = ((n - (k + 1) : ℕ) : ℤ) := by omega
  rw [step1TPlus_def, eval_unnormGenPower_joukowsky a b q n k hz0,
    eval_unnormGenPower_joukowsky a b q n (k + 1) hz0, hn_sub,
    TauCeti.qPochhammer_succ (a * z) q k, TauCeti.qPochhammer_succ (a * z⁻¹) q k,
    TauCeti.qPochhammer_succ (b * z) q (n - (k + 1)),
    TauCeti.qPochhammer_succ (b * z⁻¹) q (n - (k + 1)),
    div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hd1 hd2), zpow_natCast q k, hexp, zpow_natCast]
  simp only [div_eq_mul_inv]
  ring

private lemma step1TMinus_mul_eval_unnormGenPower (a b q : ℂ) {n k : ℕ} (hk0 : 1 ≤ k)
    (hk : k ≤ n) {z : ℂ} (hz0 : z ≠ 0) (hz_ak : z ≠ a * q ^ ((k : ℤ) - 1))
    (hzi_ak : z⁻¹ ≠ a * q ^ ((k : ℤ) - 1)) :
    step1TMinus a b q n k z * (unnormGenPower a b q n k).eval (joukowsky z) =
      (unnormGenPower a b q n (k - 1)).eval (joukowsky z) := by
  have hd1 := one_sub_mul_ne_zero_of_inv hz0 hzi_ak
  have hd2 := one_sub_div_ne_zero hz0 hz_ak
  have hk_sub : k = (k - 1) + 1 := by omega
  have hn_sub : n - (k - 1) = (n - k) + 1 := by omega
  have hexp1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  have hexp2 : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
  have hp1 : TauCeti.qPochhammer (a * z) q k =
      TauCeti.qPochhammer (a * z) q (k - 1) * (1 - a * z * q ^ (k - 1)) := by
    conv_lhs => rw [hk_sub]
    exact TauCeti.qPochhammer_succ (a * z) q (k - 1)
  have hp2 : TauCeti.qPochhammer (a * z⁻¹) q k =
      TauCeti.qPochhammer (a * z⁻¹) q (k - 1) * (1 - a * z⁻¹ * q ^ (k - 1)) := by
    conv_lhs => rw [hk_sub]
    exact TauCeti.qPochhammer_succ (a * z⁻¹) q (k - 1)
  rw [step1TMinus_def, eval_unnormGenPower_joukowsky a b q n k hz0,
    eval_unnormGenPower_joukowsky a b q n (k - 1) hz0, hn_sub, hp1, hp2,
    TauCeti.qPochhammer_succ (b * z) q (n - k), TauCeti.qPochhammer_succ (b * z⁻¹) q (n - k),
    div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hd1 hd2), hexp1, hexp2, zpow_natCast, zpow_natCast]
  simp only [div_eq_mul_inv]
  ring

/-- **Step 1 polynomial tridiagonal action**:
under `HypothesesH`, for `0 ≤ k ≤ n` (with $\Phi_{-1} = \Phi_{n+1} = 0$),
$\mathcal{L}\,\Phi_k = \mathfrak{b}_k\,\Phi_{k+1} + \mathfrak{a}_k\,\Phi_k +
\mathfrak{d}_k\,\Phi_{k-1}$. -/
theorem HypothesesH.askeyWilsonOp_unnormGenPower {a b c d : ℂ} {q : ℝ} {n k : ℕ}
    (h : HypothesesH a b c d q n) (hk : k ≤ n) :
    askeyWilsonOp a b c d (q : ℂ) (unnormGenPower a b (q : ℂ) n k) =
      bandB a b c d (q : ℂ) n k •
          (if k < n then unnormGenPower a b (q : ℂ) n (k + 1) else 0) +
        bandA a b c d (q : ℂ) n k • unnormGenPower a b (q : ℂ) n k +
        bandD a b c d (q : ℂ) n k •
          (if 1 ≤ k then unnormGenPower a b (q : ℂ) n (k - 1) else 0) := by
  symm
  have hqc := h.q_ne_zero
  let S_bad : Finset ℂ :=
    {a⁻¹, b⁻¹, a, b, a * (q : ℂ) ^ ((k : ℤ) - 1), (a * (q : ℂ) ^ ((k : ℤ) - 1))⁻¹,
      b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1), (b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1))⁻¹}
  refine eq_askeyWilsonOp_of_cofinite_eval_joukowsky a b c d hqc _ _ ?_
  filter_upwards [S_bad.finite_toSet.compl_mem_cofinite] with z hz_good
    hz0 hz2 hqz2 hz2q
  simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
    not_or, S_bad] at hz_good
  obtain ⟨hna_inv, hnb_inv, hna, hnb, hz_ak, hna_k_inv, hz_bk, hnb_k_inv⟩ := hz_good
  have hqzi2 : (q : ℂ) * (z⁻¹) ^ 2 ≠ 1 := fun heq ↦ hz2q <| by
    have h1 := congr_arg (· * z ^ 2) heq
    rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hz0), mul_one, one_mul] at h1
    exact h1.symm
  have haz : a * z ≠ 1 := fun heq ↦ hna_inv (eq_inv_of_mul_eq_one_right heq)
  have hbz : b * z ≠ 1 := fun heq ↦ hnb_inv (eq_inv_of_mul_eq_one_right heq)
  have hazi : a * z⁻¹ ≠ 1 := fun heq ↦ one_sub_mul_inv_ne_zero hz0 hna (sub_eq_zero.mpr heq.symm)
  have hbzi : b * z⁻¹ ≠ 1 := fun heq ↦ one_sub_mul_inv_ne_zero hz0 hnb (sub_eq_zero.mpr heq.symm)
  have hzi_ak : z⁻¹ ≠ a * (q : ℂ) ^ ((k : ℤ) - 1) := fun heq ↦ hna_k_inv (inv_eq_iff_eq_inv.mp heq)
  have hzi_bk : z⁻¹ ≠ b * (q : ℂ) ^ ((n : ℤ) - (k : ℤ) - 1) :=
    fun heq ↦ hnb_k_inv (inv_eq_iff_eq_inv.mp heq)
  have hrat := congrArg (· * (unnormGenPower a b (q : ℂ) n k).eval (joukowsky z))
    (step1H_eq_tridiag_rat h hk hz0 hz2 hqz2 hqzi2 haz hbz hazi hbzi hz_ak hzi_ak hz_bk hzi_bk)
  have hR_pos := step1R_mul_eval_unnormGenPower hqc hk hz0 haz hbz hz_ak hz_bk
  have hR_neg := step1R_mul_eval_unnormGenPower hqc hk (inv_ne_zero hz0) hazi hbzi hzi_ak hzi_bk
  have hj_inv : joukowsky z⁻¹ = joukowsky z := joukowsky_inv z
  have hj_qinv : joukowsky ((q : ℂ) * z⁻¹) = (z / (q : ℂ) + (z / (q : ℂ))⁻¹) / 2 := by
    rw [← joukowsky_inv ((q : ℂ) * z⁻¹), mul_inv, inv_inv, mul_comm (q : ℂ)⁻¹ z,
      ← div_eq_mul_inv, joukowsky_def]
  rw [hj_inv, hj_qinv] at hR_neg
  have hlhs : step1H a b c d (q : ℂ) n k z * (unnormGenPower a b (q : ℂ) n k).eval (joukowsky z) =
      askeyWilsonPotential a b c d (q : ℂ) z *
          ((unnormGenPower a b (q : ℂ) n k).eval (((q : ℂ) * z + ((q : ℂ) * z)⁻¹) / 2) -
            (unnormGenPower a b (q : ℂ) n k).eval ((z + z⁻¹) / 2)) +
        askeyWilsonPotential a b c d (q : ℂ) z⁻¹ *
          ((unnormGenPower a b (q : ℂ) n k).eval ((z / (q : ℂ) + (z / (q : ℂ))⁻¹) / 2) -
            (unnormGenPower a b (q : ℂ) n k).eval ((z + z⁻¹) / 2)) := by
    rw [step1H_def, step1G_def, step1G_def, step1A_def, step1A_def, ← askeyWilsonPotential_def,
      ← askeyWilsonPotential_def, add_mul, mul_assoc, mul_assoc, sub_one_mul, sub_one_mul,
      hR_pos, hR_neg, joukowsky_def, joukowsky_def]
  have hB_term :
      bandB a b c d (q : ℂ) n k * step1TPlus a b (q : ℂ) n k z *
          (unnormGenPower a b (q : ℂ) n k).eval (joukowsky z) =
        (bandB a b c d (q : ℂ) n k •
          (if k < n then unnormGenPower a b (q : ℂ) n (k + 1) else 0)).eval (joukowsky z) := by
    by_cases hkn : k < n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkn h), eval_smul, smul_eq_mul, mul_assoc,
        step1TPlus_mul_eval_unnormGenPower a b (q : ℂ) hkn hz0 hz_bk hzi_bk]
    · have hkeq : k = n := by omega
      subst hkeq
      simp [bandB_self]
  have hD_term :
      bandD a b c d (q : ℂ) n k * step1TMinus a b (q : ℂ) n k z *
          (unnormGenPower a b (q : ℂ) n k).eval (joukowsky z) =
        (bandD a b c d (q : ℂ) n k •
          (if 1 ≤ k then unnormGenPower a b (q : ℂ) n (k - 1) else 0)).eval (joukowsky z) := by
    by_cases hk1 : 1 ≤ k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h), eval_smul, smul_eq_mul, mul_assoc,
        step1TMinus_mul_eval_unnormGenPower a b (q : ℂ) hk1 hk hz0 hz_ak hzi_ak]
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [bandD_zero]
  rw [add_mul, add_mul, hB_term, hD_term, hlhs] at hrat
  simp only [eval_add, eval_smul, smul_eq_mul, joukowsky_def] at hrat ⊢
  exact hrat.symm

end Papers.arxiv_2608_04802
