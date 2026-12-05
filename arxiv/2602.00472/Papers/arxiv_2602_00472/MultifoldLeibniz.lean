module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "A note on
   Leibniz rule for difference quotient", arXiv:2602.00472, https://arxiv.org/abs/2602.00472.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.PowerSeries.Exp
public import Papers.arxiv_2602_00472.LeibnizRule

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shift Operator, Multifold Leibniz Rule, and Exponential Generating Functions

Formalization of the operator $L_\lambda = I + \lambda \delta_\lambda$, its multiplicativity and
equivalence with the difference-quotient product rule, operator power identities for
$\delta_\lambda^r$ and $L_\lambda^k$, the $r$-th order Leibniz rule for arbitrary finite products
$f_1 f_2 \cdots f_n$ (including explicit and fully expanded evaluations for $(r,n) = (1,3)$ and
$(2,3)$), two-way binomial inversion relating $\lambda^r \delta_\lambda^r$ and $L_\lambda^r$, and
the formal and analytic exponential generating function characterization
$\bar{A}_n(t) = e^t A_n(t)$.

## Main declarations

- `Papers.arxiv_2602_00472.shiftOp`: the operator $L_\lambda = I + \lambda \delta_\lambda$.
- `Papers.arxiv_2602_00472.shiftOp_mul_eq_iff_diffQuot_mul`: equivalence between multiplicativity
  $L_\lambda(fg) = L_\lambda(f) L_\lambda(g)$ and the product rule for $\delta_\lambda$ when
  $\lambda \neq 0$.
- `Papers.arxiv_2602_00472.iterate_shiftOp_prod`: $L_\lambda^r(\prod_{i} f_i) =
  \prod_{i} L_\lambda^r(f_i)$.
- `Papers.arxiv_2602_00472.diffQuotLinearMap_pow_eq_inv_pow_smul_sub_one_pow`,
  `Papers.arxiv_2602_00472.shiftOpLinearMap_eq_one_add_smul`,
  `Papers.arxiv_2602_00472.shiftOpLinearMap_pow_eq_one_add_smul_pow`: operator power identities
  $\delta_\lambda^r = \lambda^{-r}(L_\lambda - I)^r$ and
  $L_\lambda^k = (I + \lambda \delta_\lambda)^k$.
- `Papers.arxiv_2602_00472.iterate_diffQuot_prod`: Theorem 1.3,
  $\delta_\lambda^r(\prod_{i=0}^{n-1} f_i) = \lambda^{-r} \sum_{k=0}^r \binom{r}{k} (-1)^{r-k}
  \prod_{i=0}^{n-1} L_\lambda^k(f_i)$, together with the $(2,3)$ expanded form
  `Papers.arxiv_2602_00472.iterate_diffQuot_two_prod_three_expanded`.
- `Papers.arxiv_2602_00472.lam_pow_smul_iterate_diffQuot_prod_eq_sum_shiftOp_prod`,
  `Papers.arxiv_2602_00472.binomial_inversion`,
  `Papers.arxiv_2602_00472.binomial_inversion_iff`,
  `Papers.arxiv_2602_00472.iterate_shiftOp_prod_eq_sum_choose`: two-way binomial inversion
  between equations `(12)` and `(13)`.
- `Papers.arxiv_2602_00472.coeff_diffQuotProdEGF`,
  `Papers.arxiv_2602_00472.coeff_shiftOpProdEGF`,
  `Papers.arxiv_2602_00472.shiftOpProdEGF_eq_exp_mul_diffQuotProdEGF`,
  `Papers.arxiv_2602_00472.egf_eq_exp_mul_iff_binomial`,
  `Papers.arxiv_2602_00472.hasSum_shiftOp_egf_of_summable_norm`,
  `Papers.arxiv_2602_00472.tsum_shiftOp_egf_of_bounded`: formal characterization and analytic
  exponential generating function identity $\bar{A}_n(t) = e^t A_n(t)$.

## Source correspondence

Corresponds to `NoteLeibniz3.tex` (`arXiv:2602.00472`):
- Section 1, equation `(8)` (lines 133–142): `shiftOp`, `shiftOp_def`, `shiftOp_apply`,
  `shiftOp_eq_translate`, `shiftOp_mul_eq_iff_diffQuot_mul`, `shiftOp_mul`.
- Section 1, equation `(9)` (lines 142–145): `iterate_shiftOp_mul`, `iterate_shiftOp_prod`.
- Section 1, equation `(10)` and examples `(r=1, n=3)`, `(r=2, n=3)` (lines 146–166):
  `diffQuotLinearMap_eq_inv_smul_sub_one`, `diffQuotLinearMap_pow_eq_inv_pow_smul_sub_one_pow`,
  `shiftOpLinearMap_eq_one_add_smul`, `shiftOpLinearMap_pow_eq_one_add_smul_pow`,
  `iterate_diffQuot_eq_inv_pow_smul_sum_shiftOp`, `iterate_shiftOp_eq_sum_choose`,
  `diffQuot_prod_three`, `iterate_diffQuot_two_prod_three`,
  `iterate_diffQuot_two_prod_three_expanded`.
- Section 1, Theorem 1.3 and equation `(11)` (lines 167–177): `iterate_diffQuot_prod`,
  `iterate_diffQuot_prod_apply`, `iterate_diffQuot_prod_expanded`.
- Section 1, Remark 1.4 and equations `(12)`–`(13)` (lines 179–197):
  `lam_pow_smul_iterate_diffQuot_prod`, `lam_pow_smul_iterate_diffQuot_prod_eq_sum_shiftOp_prod`,
  `binomial_inversion`, `binomial_inversion_iff`, `iterate_shiftOp_prod_eq_sum_choose`,
  `diffQuotProdEGF`, `shiftOpProdEGF`, `coeff_diffQuotProdEGF`, `coeff_shiftOpProdEGF`,
  `shiftOpProdEGF_eq_exp_mul_diffQuotProdEGF`, `egf_eq_exp_mul_iff_binomial`,
  `hasSum_shiftOp_egf_of_summable_norm`, `tsum_shiftOp_egf_of_bounded`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_00472

open Finset Filter Topology

section ShiftOperator

/-- The operator $L_\lambda = I + \lambda \delta_\lambda$ on complex-valued functions on
$\mathbb{R}$. -/
noncomputable def shiftOp (lam : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  f + (lam : ℂ) • diffQuot lam f

/-- Unfolding identity for `shiftOp`. -/
theorem shiftOp_def (lam : ℝ) (f : ℝ → ℂ) :
    shiftOp lam f = f + (lam : ℂ) • diffQuot lam f :=
  rfl

/-- Pointwise evaluation of `shiftOp`. -/
@[simp, grind =]
theorem shiftOp_apply (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    shiftOp lam f x = f x + (lam : ℂ) * diffQuot lam f x :=
  rfl

/-- For $\lambda \neq 0$, $L_\lambda$ acts as the forward translation $(L_\lambda f)(x) =
f(x + \lambda)$. -/
theorem shiftOp_eq_translate (lam : ℝ) (hlam : lam ≠ 0) (f : ℝ → ℂ) (x : ℝ) :
    shiftOp lam f x = f (x + lam) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  simp only [shiftOp_apply, diffQuot_apply]
  field_simp [hlamC]
  ring

/-- `shiftOp lam` commutes with function addition. -/
@[simp]
theorem shiftOp_add (lam : ℝ) (f g : ℝ → ℂ) :
    shiftOp lam (f + g) = shiftOp lam f + shiftOp lam g := by
  simp only [shiftOp_def, diffQuot_add, smul_add]
  abel

/-- `shiftOp lam` commutes with complex scalar multiplication. -/
@[simp]
theorem shiftOp_smul (lam : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    shiftOp lam (c • f) = c • shiftOp lam f := by
  simp only [shiftOp_def, diffQuot_smul, smul_add, smul_comm (lam : ℂ) c]

/-- `shiftOp lam` fixes the constant unit function $1$. -/
@[simp]
theorem shiftOp_one (lam : ℝ) :
    shiftOp lam 1 = 1 := by
  ext x
  simp [shiftOp_apply, diffQuot_apply]

/-- `shiftOp lam` bundled as a $\mathbb{C}$-linear endomorphism of $\mathbb{R} \to \mathbb{C}$. -/
noncomputable def shiftOpLinearMap (lam : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun := shiftOp lam
  map_add' := shiftOp_add lam
  map_smul' := shiftOp_smul lam

/-- Pointwise application of `shiftOpLinearMap`. -/
@[simp, grind =]
theorem shiftOpLinearMap_apply (lam : ℝ) (f : ℝ → ℂ) :
    shiftOpLinearMap lam f = shiftOp lam f :=
  rfl

/-- Powers of `shiftOpLinearMap` coincide with iterates of `shiftOp`. -/
@[simp, grind =]
theorem shiftOpLinearMap_pow_apply (lam : ℝ) (k : ℕ) (f : ℝ → ℂ) :
    (shiftOpLinearMap lam ^ k) f = (shiftOp lam)^[k] f :=
  pow_apply_eq_iterate (shiftOpLinearMap lam) k f

/-- Algebraic identity relating $L_\lambda(fg) - L_\lambda(f)L_\lambda(g)$ to the defect of the
difference-quotient product rule. -/
theorem shiftOp_mul_sub_mul_shiftOp (lam : ℝ) (f g : ℝ → ℂ) :
    shiftOp lam (f * g) - shiftOp lam f * shiftOp lam g =
      (lam : ℂ) • (diffQuot lam (f * g) -
        ((lam : ℂ) • (diffQuot lam f * diffQuot lam g) +
          diffQuot lam f * g + f * diffQuot lam g)) := by
  ext x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, shiftOp_apply, smul_eq_mul]
  ring

/-- For $\lambda \neq 0$, multiplicativity of $L_\lambda$ is equivalent to the product rule
`(3)` for $\delta_\lambda$. -/
theorem shiftOp_mul_eq_iff_diffQuot_mul (lam : ℝ) (hlam : lam ≠ 0) (f g : ℝ → ℂ) :
    shiftOp lam (f * g) = shiftOp lam f * shiftOp lam g ↔
      diffQuot lam (f * g) =
        (lam : ℂ) • (diffQuot lam f * diffQuot lam g) +
          diffQuot lam f * g + f * diffQuot lam g := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  rw [← sub_eq_zero, shiftOp_mul_sub_mul_shiftOp, smul_eq_zero, or_iff_right hlamC, sub_eq_zero]

/-- Multiplicativity of $L_\lambda$: $L_\lambda(fg) = L_\lambda(f) L_\lambda(g)$ for
$\lambda \neq 0$. -/
theorem shiftOp_mul (lam : ℝ) (hlam : lam ≠ 0) (f g : ℝ → ℂ) :
    shiftOp lam (f * g) = shiftOp lam f * shiftOp lam g :=
  (shiftOp_mul_eq_iff_diffQuot_mul lam hlam f g).mpr (diffQuot_mul lam hlam f g)

/-- Multiplicativity of iterates $L_\lambda^r(fg) = L_\lambda^r(f) L_\lambda^r(g)$ for all
$r \in \mathbb{N}$ when $\lambda \neq 0$. -/
theorem iterate_shiftOp_mul (lam : ℝ) (hlam : lam ≠ 0) (r : ℕ) (f g : ℝ → ℂ) :
    (shiftOp lam)^[r] (f * g) = (shiftOp lam)^[r] f * (shiftOp lam)^[r] g := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, shiftOp_mul lam hlam]

/-- Equation `(9)`: for any $r \in \mathbb{N}$ and any finite family of functions $(f_i)_{i \in s}$,
$L_\lambda^r(\prod_{i \in s} f_i) = \prod_{i \in s} L_\lambda^r(f_i)$ when $\lambda \neq 0$. -/
theorem iterate_shiftOp_prod {ι : Type*} (s : Finset ι) (lam : ℝ) (hlam : lam ≠ 0)
    (r : ℕ) (f : ι → ℝ → ℂ) :
    (shiftOp lam)^[r] (∏ i ∈ s, f i) = ∏ i ∈ s, (shiftOp lam)^[r] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    induction r with
    | zero => simp
    | succ r ih => rw [Function.iterate_succ_apply', ih, shiftOp_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, iterate_shiftOp_mul lam hlam, ih]

/-- Pointwise evaluation of $L_\lambda^k(f)(x) = f(x + k\lambda)$ for $\lambda \neq 0$. -/
theorem iterate_shiftOp_eq_translate (lam : ℝ) (hlam : lam ≠ 0) (k : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    (shiftOp lam)^[k] f x = f (x + (k : ℝ) * lam) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', shiftOp_eq_translate lam hlam, ih]
    push_cast
    ring_nf

end ShiftOperator

section MultifoldLeibniz

/-- Operator identity $\delta_\lambda = \lambda^{-1} (L_\lambda - I)$ for $\lambda \neq 0$. -/
theorem diffQuotLinearMap_eq_inv_smul_sub_one (lam : ℝ) (hlam : lam ≠ 0) :
    diffQuotLinearMap lam = (lam : ℂ)⁻¹ • (shiftOpLinearMap lam - 1) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  ext f x
  have h1 : (1 : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)) f = f := rfl
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, h1,
    diffQuotLinearMap_apply, shiftOpLinearMap_apply, shiftOp_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  field_simp [hlamC]
  ring

/-- Operator power identity $\delta_\lambda^r = \lambda^{-r} (L_\lambda - I)^r$ for
$\lambda \neq 0$. -/
theorem diffQuotLinearMap_pow_eq_inv_pow_smul_sub_one_pow (lam : ℝ) (hlam : lam ≠ 0) (r : ℕ) :
    diffQuotLinearMap lam ^ r = ((lam : ℂ)⁻¹ ^ r) • (shiftOpLinearMap lam - 1) ^ r := by
  rw [diffQuotLinearMap_eq_inv_smul_sub_one lam hlam, smul_pow]

/-- Operator identity $L_\lambda = I + \lambda \delta_\lambda$. -/
theorem shiftOpLinearMap_eq_one_add_smul (lam : ℝ) :
    shiftOpLinearMap lam = 1 + (lam : ℂ) • diffQuotLinearMap lam := by
  ext f x
  rfl

/-- Operator power identity $L_\lambda^k = (I + \lambda \delta_\lambda)^k$. -/
theorem shiftOpLinearMap_pow_eq_one_add_smul_pow (lam : ℝ) (k : ℕ) :
    shiftOpLinearMap lam ^ k = (1 + (lam : ℂ) • diffQuotLinearMap lam) ^ k := by
  rw [shiftOpLinearMap_eq_one_add_smul lam]

private lemma diffQuot_eq_inv_smul_shiftOp_sub (lam : ℝ) (hlam : lam ≠ 0) (F : ℝ → ℂ) :
    diffQuot lam F = (lam : ℂ)⁻¹ • (shiftOp lam F - F) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  ext x
  simp only [Pi.smul_apply, Pi.sub_apply, shiftOp_apply, smul_eq_mul]
  field_simp [hlamC]
  ring

private lemma iterate_shiftOp_sub_self_smul (lam : ℝ) (r : ℕ) (c : ℂ) (F : ℝ → ℂ) :
    (fun g ↦ shiftOp lam g - g)^[r] (c • F) = c • (fun g ↦ shiftOp lam g - g)^[r] F := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, shiftOp_smul, ← smul_sub, Function.iterate_succ_apply']

private lemma iterate_shiftOp_sub_self_eq_sum_choose (lam : ℝ) (r : ℕ) (F : ℝ → ℂ) :
    (fun g ↦ shiftOp lam g - g)^[r] F =
      ∑ k ∈ Finset.range (r + 1),
        ((r.choose k : ℂ) * (-1 : ℂ) ^ (r - k)) • (shiftOp lam)^[k] F := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    have hsub :
        shiftOp lam (∑ k ∈ Finset.range (r + 1),
            ((r.choose k : ℂ) * (-1 : ℂ) ^ (r - k)) • (shiftOp lam)^[k] F) -
          ∑ k ∈ Finset.range (r + 1),
            ((r.choose k : ℂ) * (-1 : ℂ) ^ (r - k)) • (shiftOp lam)^[k] F =
        (∑ k ∈ Finset.range (r + 1),
            ((r.choose k : ℂ) * (-1 : ℂ) ^ (r - k)) • (shiftOp lam)^[k + 1] F) +
          ∑ k ∈ Finset.range (r + 1),
            ((r.choose k : ℂ) * (-1 : ℂ) ^ (r + 1 - k)) • (shiftOp lam)^[k] F := by
      rw [← shiftOpLinearMap_apply, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, shiftOpLinearMap_apply, Function.iterate_succ_apply']
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub_idx : r + 1 - k = (r - k) + 1 := by omega
        rw [← neg_smul, hsub_idx, pow_succ', neg_one_mul, mul_neg]
    rw [hsub, Finset.sum_range_succ' (fun k ↦
      (((r + 1).choose k : ℂ) * (-1 : ℂ) ^ (r + 1 - k)) • (shiftOp lam)^[k] F) (r + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero]
    have hsplit :
        (∑ k ∈ Finset.range (r + 1),
          (((r + 1).choose (k + 1) : ℂ) * (-1 : ℂ) ^ (r + 1 - (k + 1))) •
            (shiftOp lam)^[k + 1] F) =
        (∑ k ∈ Finset.range (r + 1),
          ((r.choose k : ℂ) * (-1 : ℂ) ^ (r - k)) • (shiftOp lam)^[k + 1] F) +
        ∑ k ∈ Finset.range (r + 1),
          ((r.choose (k + 1) : ℂ) * (-1 : ℂ) ^ (r - k)) • (shiftOp lam)^[k + 1] F := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ' r k, Nat.cast_add, add_mul, add_smul,
        show r + 1 - (k + 1) = r - k by omega]
    rw [hsplit, Finset.sum_range_succ (fun k ↦
      ((r.choose (k + 1) : ℂ) * (-1 : ℂ) ^ (r - k)) • (shiftOp lam)^[k + 1] F) r,
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_smul, add_zero]
    rw [Finset.sum_range_succ' (fun k ↦
      ((r.choose k : ℂ) * (-1 : ℂ) ^ (r + 1 - k)) • (shiftOp lam)^[k] F) r]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, tsub_zero]
    have hshift_idx :
        (∑ k ∈ Finset.range r,
          ((r.choose (k + 1) : ℂ) * (-1 : ℂ) ^ (r + 1 - (k + 1))) • (shiftOp lam)^[k + 1] F) =
        ∑ k ∈ Finset.range r,
          ((r.choose (k + 1) : ℂ) * (-1 : ℂ) ^ (r - k)) • (shiftOp lam)^[k + 1] F := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show r + 1 - (k + 1) = r - k by omega]
    rw [hshift_idx]
    abel

/-- Binomial expansion of $\delta_\lambda^r(F)$ in terms of $L_\lambda^k(F)$ for $\lambda \neq 0$:
$\delta_\lambda^r(F) = \lambda^{-r} \sum_{k=0}^r \binom{r}{k} (-1)^{r-k} L_\lambda^k(F)$. -/
theorem iterate_diffQuot_eq_inv_pow_smul_sum_shiftOp (lam : ℝ) (hlam : lam ≠ 0)
    (r : ℕ) (F : ℝ → ℂ) :
    (diffQuot lam)^[r] F =
      (lam : ℂ)⁻¹ ^ r •
        ∑ k ∈ Finset.range (r + 1),
          ((r.choose k : ℂ) * (-1 : ℂ) ^ (r - k)) • (shiftOp lam)^[k] F := by
  rw [← iterate_shiftOp_sub_self_eq_sum_choose lam r F]
  induction r generalizing F with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, diffQuot_eq_inv_smul_shiftOp_sub lam hlam, ih,
      iterate_shiftOp_sub_self_smul, smul_smul, Function.iterate_succ_apply, pow_succ',
      mul_comm ((lam : ℂ)⁻¹ ^ r) (lam : ℂ)⁻¹]

/-- Binomial expansion of $L_\lambda^k(f) = (I + \lambda \delta_\lambda)^k(f)$:
$L_\lambda^k(f) = \sum_{j=0}^k \binom{k}{j} \lambda^j \delta_\lambda^j(f)$. -/
theorem iterate_shiftOp_eq_sum_choose (lam : ℝ) (k : ℕ) (f : ℝ → ℂ) :
    (shiftOp lam)^[k] f =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℂ) * (lam : ℂ) ^ j) • (diffQuot lam)^[j] f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, shiftOp_def, ← diffQuotLinearMap_apply, map_sum]
    have h2 :
        (lam : ℂ) • ∑ j ∈ Finset.range (k + 1),
          diffQuotLinearMap lam (((k.choose j : ℂ) * (lam : ℂ) ^ j) • (diffQuot lam)^[j] f) =
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * (lam : ℂ) ^ (j + 1)) • (diffQuot lam)^[j + 1] f := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, diffQuotLinearMap_apply, Function.iterate_succ_apply', smul_smul, pow_succ]
      ring_nf
    rw [h2, Finset.sum_range_succ' (fun j ↦
      (((k + 1).choose j : ℂ) * (lam : ℂ) ^ j) • (diffQuot lam)^[j] f) (k + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_smul,
      Function.iterate_zero_apply]
    have hsplit :
        (∑ j ∈ Finset.range (k + 1),
          (((k + 1).choose (j + 1) : ℂ) * (lam : ℂ) ^ (j + 1)) • (diffQuot lam)^[j + 1] f) =
        (∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * (lam : ℂ) ^ (j + 1)) • (diffQuot lam)^[j + 1] f) +
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose (j + 1) : ℂ) * (lam : ℂ) ^ (j + 1)) • (diffQuot lam)^[j + 1] f := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ' k j, Nat.cast_add, add_mul, add_smul]
    rw [hsplit, Finset.sum_range_succ (fun j ↦
      ((k.choose (j + 1) : ℂ) * (lam : ℂ) ^ (j + 1)) • (diffQuot lam)^[j + 1] f) k,
      Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_smul, add_zero]
    rw [Finset.sum_range_succ' (fun j ↦
      ((k.choose j : ℂ) * (lam : ℂ) ^ j) • (diffQuot lam)^[j] f) k]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_smul,
      Function.iterate_zero_apply]
    abel

/-- Theorem 1.3 (`(11)`): $r$-th order Leibniz rule for the difference quotient of an $n$-fold
product $f_0 f_1 \cdots f_{n-1}$ for any $r, n \in \mathbb{N}$ and $\lambda \neq 0$:
$\delta_\lambda^r(\prod_{i=0}^{n-1} f_i) = \lambda^{-r} \sum_{k=0}^r \binom{r}{k} (-1)^{r-k}
\prod_{i=0}^{n-1} L_\lambda^k(f_i)$. -/
theorem iterate_diffQuot_prod (lam : ℝ) (hlam : lam ≠ 0) (r n : ℕ) (f : ℕ → ℝ → ℂ) :
    (diffQuot lam)^[r] (∏ i ∈ Finset.range n, f i) =
      (lam : ℂ)⁻¹ ^ r •
        ∑ k ∈ Finset.range (r + 1),
          ((r.choose k : ℂ) * (-1 : ℂ) ^ (r - k)) •
            ∏ i ∈ Finset.range n, (shiftOp lam)^[k] (f i) := by
  rw [iterate_diffQuot_eq_inv_pow_smul_sum_shiftOp lam hlam]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [iterate_shiftOp_prod (Finset.range n) lam hlam k f]

/-- Pointwise evaluation of Theorem 1.3 (`(11)`). -/
theorem iterate_diffQuot_prod_apply (lam : ℝ) (hlam : lam ≠ 0) (r n : ℕ)
    (f : ℕ → ℝ → ℂ) (x : ℝ) :
    (diffQuot lam)^[r] (∏ i ∈ Finset.range n, f i) x =
      (lam : ℂ)⁻¹ ^ r *
        ∑ k ∈ Finset.range (r + 1),
          (r.choose k : ℂ) * (-1 : ℂ) ^ (r - k) *
            ∏ i ∈ Finset.range n, (shiftOp lam)^[k] (f i) x := by
  rw [iterate_diffQuot_prod lam hlam r n f]
  simp only [Pi.smul_apply, Finset.sum_apply, Finset.prod_apply, smul_eq_mul, mul_assoc]

/-- Expanded form of Theorem 1.3 substituting $L_\lambda^k(f_i) = \sum_{j=0}^k \binom{k}{j}
\lambda^j \delta_\lambda^j(f_i)$. -/
theorem iterate_diffQuot_prod_expanded (lam : ℝ) (hlam : lam ≠ 0) (r n : ℕ) (f : ℕ → ℝ → ℂ) :
    (diffQuot lam)^[r] (∏ i ∈ Finset.range n, f i) =
      (lam : ℂ)⁻¹ ^ r •
        ∑ k ∈ Finset.range (r + 1),
          ((r.choose k : ℂ) * (-1 : ℂ) ^ (r - k)) •
            ∏ i ∈ Finset.range n,
              ∑ j ∈ Finset.range (k + 1),
                ((k.choose j : ℂ) * (lam : ℂ) ^ j) • (diffQuot lam)^[j] (f i) := by
  rw [iterate_diffQuot_prod lam hlam r n f]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_)
  refine Finset.prod_congr rfl fun i _ ↦ iterate_shiftOp_eq_sum_choose lam k (f i)

/-- Special case $r = 1, n = 3$ of Theorem 1.3:
$\delta_\lambda(f_1 f_2 f_3) = \lambda^{-1} [(f_1 + \lambda \delta_\lambda f_1)
(f_2 + \lambda \delta_\lambda f_2)(f_3 + \lambda \delta_\lambda f_3) - f_1 f_2 f_3]$. -/
theorem diffQuot_prod_three (lam : ℝ) (hlam : lam ≠ 0) (f₁ f₂ f₃ : ℝ → ℂ) :
    diffQuot lam (f₁ * f₂ * f₃) =
      (lam : ℂ)⁻¹ •
        ((f₁ + (lam : ℂ) • diffQuot lam f₁) *
          (f₂ + (lam : ℂ) • diffQuot lam f₂) *
          (f₃ + (lam : ℂ) • diffQuot lam f₃) - f₁ * f₂ * f₃) := by
  let f : ℕ → ℝ → ℂ := fun i ↦ match i with | 0 => f₁ | 1 => f₂ | _ => f₃
  have h := iterate_diffQuot_prod lam hlam 1 3 f
  simp only [Function.iterate_one, pow_one, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
    tsub_zero, Nat.sub_self, pow_zero, Function.iterate_zero_apply, Finset.prod_range_succ,
    Finset.prod_empty] at h
  dsimp only [f] at h
  simpa only [shiftOp_def, neg_one_smul, neg_add_eq_sub, one_mul, one_smul] using h

/-- Special case $r = 2, n = 3$ of Theorem 1.3 in terms of $L_\lambda^2$ and $L_\lambda$:
$\delta_\lambda^2(f_1 f_2 f_3) = \lambda^{-2}[L_\lambda^2(f_1) L_\lambda^2(f_2) L_\lambda^2(f_3) -
2 L_\lambda(f_1) L_\lambda(f_2) L_\lambda(f_3) + f_1 f_2 f_3]$. -/
theorem iterate_diffQuot_two_prod_three (lam : ℝ) (hlam : lam ≠ 0) (f₁ f₂ f₃ : ℝ → ℂ) :
    (diffQuot lam)^[2] (f₁ * f₂ * f₃) =
      (lam : ℂ)⁻¹ ^ 2 •
        ((shiftOp lam)^[2] f₁ * (shiftOp lam)^[2] f₂ * (shiftOp lam)^[2] f₃ -
          (2 : ℂ) • (shiftOp lam f₁ * shiftOp lam f₂ * shiftOp lam f₃) + f₁ * f₂ * f₃) := by
  let f : ℕ → ℝ → ℂ := fun i ↦ match i with | 0 => f₁ | 1 => f₂ | _ => f₃
  have h := iterate_diffQuot_prod lam hlam 2 3 f
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
    one_mul, Function.iterate_zero_apply, Function.iterate_one, Finset.prod_range_succ,
    Finset.prod_empty] at h
  simp only [f] at h
  rw [h]
  congr 1
  norm_num [neg_one_smul]
  abel

/-- Fully expanded special case $r = 2, n = 3$ of Theorem 1.3:
$\delta_\lambda^2(f_1 f_2 f_3) = \lambda^{-2} \bigl[\prod_{i=1}^3 (f_i + 2\lambda \delta_\lambda f_i
+ \lambda^2 \delta_\lambda^2 f_i) - 2 \prod_{i=1}^3 (f_i + \lambda \delta_\lambda f_i) +
f_1 f_2 f_3\bigr]$. -/
theorem iterate_diffQuot_two_prod_three_expanded (lam : ℝ) (hlam : lam ≠ 0)
    (f₁ f₂ f₃ : ℝ → ℂ) :
    (diffQuot lam)^[2] (f₁ * f₂ * f₃) =
      (lam : ℂ)⁻¹ ^ 2 •
        ((f₁ + (2 * (lam : ℂ)) • diffQuot lam f₁ +
            ((lam : ℂ) ^ 2) • (diffQuot lam)^[2] f₁) *
          (f₂ + (2 * (lam : ℂ)) • diffQuot lam f₂ +
            ((lam : ℂ) ^ 2) • (diffQuot lam)^[2] f₂) *
          (f₃ + (2 * (lam : ℂ)) • diffQuot lam f₃ +
            ((lam : ℂ) ^ 2) • (diffQuot lam)^[2] f₃) -
          (2 : ℂ) •
            ((f₁ + (lam : ℂ) • diffQuot lam f₁) *
              (f₂ + (lam : ℂ) • diffQuot lam f₂) *
              (f₃ + (lam : ℂ) • diffQuot lam f₃)) +
          f₁ * f₂ * f₃) := by
  have h2 : ∀ g : ℝ → ℂ, (shiftOp lam)^[2] g =
      g + (2 * (lam : ℂ)) • diffQuot lam g + ((lam : ℂ) ^ 2) • (diffQuot lam)^[2] g := by
    intro g
    have hg := iterate_shiftOp_eq_sum_choose lam 2 g
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
      pow_zero, pow_one, mul_one, one_mul, one_smul, Function.iterate_zero_apply,
      Function.iterate_one] at hg
    exact hg
  rw [iterate_diffQuot_two_prod_three lam hlam, h2 f₁, h2 f₂, h2 f₃,
    shiftOp_def, shiftOp_def, shiftOp_def]

end MultifoldLeibniz

section BinomialInversionAndEGF

/-- Equation `(12)` in Remark 1.4:
$\lambda^r \delta_\lambda^r(\prod_{i=0}^{n-1} f_i) = \sum_{k=0}^r \binom{r}{k} (-1)^{r-k}
\prod_{i=0}^{n-1} L_\lambda^k(f_i)$. -/
theorem lam_pow_smul_iterate_diffQuot_prod (lam : ℝ) (hlam : lam ≠ 0) (r n : ℕ)
    (f : ℕ → ℝ → ℂ) :
    ((lam : ℂ) ^ r) • (diffQuot lam)^[r] (∏ i ∈ Finset.range n, f i) =
      ∑ k ∈ Finset.range (r + 1),
        ((r.choose k : ℂ) * (-1 : ℂ) ^ (r - k)) •
          ∏ i ∈ Finset.range n, (shiftOp lam)^[k] (f i) := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  rw [iterate_diffQuot_prod lam hlam r n f, smul_smul, ← mul_pow, mul_inv_cancel₀ hlamC,
    one_pow, one_smul]

/-- Equation `(12)` in Remark 1.4 in its unfactored product form:
$\lambda^r \delta_\lambda^r(\prod_{i=0}^{n-1} f_i) = \sum_{k=0}^r \binom{r}{k} (-1)^{r-k}
L_\lambda^k(\prod_{i=0}^{n-1} f_i)$. -/
theorem lam_pow_smul_iterate_diffQuot_prod_eq_sum_shiftOp_prod (lam : ℝ) (hlam : lam ≠ 0)
    (r n : ℕ) (f : ℕ → ℝ → ℂ) :
    ((lam : ℂ) ^ r) • (diffQuot lam)^[r] (∏ i ∈ Finset.range n, f i) =
      ∑ k ∈ Finset.range (r + 1),
        ((r.choose k : ℂ) * (-1 : ℂ) ^ (r - k)) •
          (shiftOp lam)^[k] (∏ i ∈ Finset.range n, f i) := by
  rw [lam_pow_smul_iterate_diffQuot_prod lam hlam r n f]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
  exact (iterate_shiftOp_prod (Finset.range n) lam hlam k f).symm

/-- Forward direction of binomial inversion in any commutative ring $R$ and $R$-module $M$:
if $a_r = \sum_{k=0}^r \binom{r}{k} (-1)^{r-k} b_k$ for all $r$, then
$b_r = \sum_{k=0}^r \binom{r}{k} a_k$ for all $r$. -/
theorem binomial_inversion {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a b : ℕ → M)
    (ha : ∀ r : ℕ, a r = ∑ k ∈ Finset.range (r + 1), ((r.choose k : R) * (-1 : R) ^ (r - k)) • b k)
    (r : ℕ) :
    b r = ∑ k ∈ Finset.range (r + 1), (r.choose k : R) • a k := by
  have hsum :
      (∑ k ∈ Finset.range (r + 1), (r.choose k : R) • a k) =
        ∑ j ∈ Finset.range (r + 1),
          ((r.choose j : R) *
            ∑ m ∈ Finset.range (r - j + 1), (((r - j).choose m : R) * (-1 : R) ^ m)) • b j := by
    calc
      (∑ k ∈ Finset.range (r + 1), (r.choose k : R) • a k)
        = ∑ k ∈ Finset.range (r + 1),
            ∑ j ∈ Finset.range (k + 1),
              ((r.choose k : R) * ((k.choose j : R) * (-1 : R) ^ (k - j))) • b j := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ha k, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul]
      _ = ∑ x ∈ (Finset.range (r + 1)).sigma (fun k ↦ Finset.range (k + 1)),
            ((r.choose x.1 : R) * ((x.1.choose x.2 : R) * (-1 : R) ^ (x.1 - x.2))) • b x.2 := by
          rw [Finset.sum_sigma]
      _ = ∑ x ∈ (Finset.range (r + 1)).sigma (fun j ↦ Finset.Ico j (r + 1)),
            ((r.choose x.2 : R) * ((x.2.choose x.1 : R) * (-1 : R) ^ (x.2 - x.1))) • b x.1 := by
          refine Finset.sum_bij (fun x _ ↦ ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
          · rintro ⟨k, j⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_range] at hx
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
            omega
          · rintro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ h
            simp only [Sigma.mk.inj_iff] at h
            rcases h with ⟨rfl, h2⟩
            cases eq_of_heq h2
            rfl
          · rintro ⟨j, k⟩ hx
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx
            refine ⟨⟨k, j⟩, ?_, rfl⟩
            simp only [Finset.mem_sigma, Finset.mem_range]
            omega
          · intro _ _
            rfl
      _ = ∑ j ∈ Finset.range (r + 1),
            ∑ k ∈ Finset.Ico j (r + 1),
              ((r.choose k : R) * ((k.choose j : R) * (-1 : R) ^ (k - j))) • b j := by
          rw [Finset.sum_sigma]
      _ = ∑ j ∈ Finset.range (r + 1),
            ((r.choose j : R) *
              ∑ m ∈ Finset.range (r - j + 1), (((r - j).choose m : R) * (-1 : R) ^ m)) • b j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum, Finset.sum_smul]
          have hidx : r + 1 - j = r - j + 1 := by omega
          rw [hidx]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmr : m ≤ r - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hsub : j + m - j = m := Nat.add_sub_cancel_left j m
          have hbinom : r.choose (j + m) * (j + m).choose j = r.choose j * (r - j).choose m := by
            have h1 := Nat.choose_mul (n := r) (k := j + m) (s := j) (by omega)
            simpa [hsub] using h1
          have hbinomR : (r.choose (j + m) : R) * ((j + m).choose j : R) =
              (r.choose j : R) * ((r - j).choose m : R) := by
            simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → R) hbinom
          rw [hsub, ← mul_assoc, hbinomR, mul_assoc]
  rw [hsum, Finset.sum_eq_single r]
  · simp
  · intro j hj hne
    have hjr : j < r := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
    have hpos : 0 < r - j := Nat.sub_pos_of_lt hjr
    have halt : (∑ m ∈ Finset.range (r - j + 1), (((r - j).choose m : R) * (-1 : R) ^ m)) = 0 := by
      have h := Int.alternating_sum_range_choose_of_ne (Nat.ne_of_gt hpos)
      have hcast := congrArg (Int.castRingHom R) h
      simpa [mul_comm] using hcast
    simp [halt]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hmem

/-- Two-way binomial inversion in any commutative ring $R$ and $R$-module $M$:
$a_r = \sum_{k=0}^r \binom{r}{k} (-1)^{r-k} b_k$ for all $r$ if and only if
$b_r = \sum_{k=0}^r \binom{r}{k} a_k$ for all $r$. -/
theorem binomial_inversion_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a b : ℕ → M) :
    (∀ r : ℕ, a r =
        ∑ k ∈ Finset.range (r + 1), ((r.choose k : R) * (-1 : R) ^ (r - k)) • b k) ↔
      (∀ r : ℕ, b r = ∑ k ∈ Finset.range (r + 1), (r.choose k : R) • a k) := by
  constructor
  · intro ha r
    exact binomial_inversion a b ha r
  · intro hb r
    let a' : ℕ → M := fun k ↦ (-1 : R) ^ k • b k
    let b' : ℕ → M := fun k ↦ (-1 : R) ^ k • a k
    have hsign_sq : ∀ m : ℕ, (-1 : R) ^ m * (-1 : R) ^ m = 1 := by
      intro m
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    have ha' : ∀ m : ℕ, a' m =
        ∑ k ∈ Finset.range (m + 1), ((m.choose k : R) * (-1 : R) ^ (m - k)) • b' k := by
      intro m
      dsimp only [a', b']
      rw [hb m, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [smul_smul, smul_smul, mul_assoc, ← pow_add, Nat.sub_add_cancel hkm, mul_comm]
    have hinv := congrArg (((-1 : R) ^ r) • ·) (binomial_inversion a' b' ha' r)
    dsimp only [a', b'] at hinv
    rw [smul_smul, hsign_sq r, one_smul, Finset.smul_sum] at hinv
    rw [hinv]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [smul_smul, smul_smul]
    congr 1
    have hpow : (-1 : R) ^ r * (-1 : R) ^ k = (-1 : R) ^ (r - k) := by
      calc
        (-1 : R) ^ r * (-1 : R) ^ k
          = (-1 : R) ^ ((r - k) + k) * (-1 : R) ^ k := by rw [Nat.sub_add_cancel hkr]
        _ = (-1 : R) ^ (r - k) * ((-1 : R) ^ k * (-1 : R) ^ k) := by rw [pow_add, mul_assoc]
        _ = (-1 : R) ^ (r - k) := by rw [hsign_sq k, mul_one]
    calc
      (-1 : R) ^ r * (r.choose k : R) * (-1 : R) ^ k
        = (r.choose k : R) * ((-1 : R) ^ r * (-1 : R) ^ k) := by ring
      _ = (r.choose k : R) * (-1 : R) ^ (r - k) := by rw [hpow]

/-- Equation `(13)` in Remark 1.4, obtained by binomial inversion from `(12)`:
$L_\lambda^r(\prod_{i=0}^{n-1} f_i) = \sum_{k=0}^r \binom{r}{k} \lambda^k \delta_\lambda^k
(\prod_{i=0}^{n-1} f_i)$. -/
theorem iterate_shiftOp_prod_eq_sum_choose (lam : ℝ) (hlam : lam ≠ 0) (r n : ℕ)
    (f : ℕ → ℝ → ℂ) :
    (shiftOp lam)^[r] (∏ i ∈ Finset.range n, f i) =
      ∑ k ∈ Finset.range (r + 1),
        ((r.choose k : ℂ) * (lam : ℂ) ^ k) •
          (diffQuot lam)^[k] (∏ i ∈ Finset.range n, f i) := by
  let a : ℕ → ℝ → ℂ := fun k ↦ ((lam : ℂ) ^ k) • (diffQuot lam)^[k] (∏ i ∈ Finset.range n, f i)
  let b : ℕ → ℝ → ℂ := fun k ↦ (shiftOp lam)^[k] (∏ i ∈ Finset.range n, f i)
  have ha : ∀ m : ℕ, a m =
      ∑ k ∈ Finset.range (m + 1), ((m.choose k : ℂ) * (-1 : ℂ) ^ (m - k)) • b k := by
    intro m
    dsimp only [a, b]
    rw [lam_pow_smul_iterate_diffQuot_prod lam hlam m n f]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
    exact (iterate_shiftOp_prod (Finset.range n) lam hlam k f).symm
  have hinv := binomial_inversion a b ha r
  dsimp only [a, b] at hinv
  rw [hinv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul]

/-- Formal exponential generating function
$A_n(t) = \sum_{r=0}^\infty \lambda^r \delta_\lambda^r(f_0 \cdots f_{n-1}) \frac{t^r}{r!}$
in `PowerSeries (ℝ → ℂ)`. -/
noncomputable def diffQuotProdEGF (lam : ℝ) (f : ℕ → ℝ → ℂ) (n : ℕ) : PowerSeries (ℝ → ℂ) :=
  PowerSeries.mk fun r ↦
    ((lam : ℂ) ^ r * ((Nat.factorial r : ℂ)⁻¹)) •
      (diffQuot lam)^[r] (∏ i ∈ Finset.range n, f i)

/-- Formal exponential generating function
$\bar{A}_n(t) = \sum_{r=0}^\infty L_\lambda^r(f_0 \cdots f_{n-1}) \frac{t^r}{r!}$
in `PowerSeries (ℝ → ℂ)`. -/
noncomputable def shiftOpProdEGF (lam : ℝ) (f : ℕ → ℝ → ℂ) (n : ℕ) : PowerSeries (ℝ → ℂ) :=
  PowerSeries.mk fun r ↦
    ((Nat.factorial r : ℂ)⁻¹) • (shiftOp lam)^[r] (∏ i ∈ Finset.range n, f i)

/-- The $r$-th coefficient of `diffQuotProdEGF`. -/
@[simp]
theorem coeff_diffQuotProdEGF (lam : ℝ) (f : ℕ → ℝ → ℂ) (n r : ℕ) :
    PowerSeries.coeff r (diffQuotProdEGF lam f n) =
      ((lam : ℂ) ^ r * ((Nat.factorial r : ℂ)⁻¹)) •
        (diffQuot lam)^[r] (∏ i ∈ Finset.range n, f i) :=
  PowerSeries.coeff_mk r _

/-- The $r$-th coefficient of `shiftOpProdEGF`. -/
@[simp]
theorem coeff_shiftOpProdEGF (lam : ℝ) (f : ℕ → ℝ → ℂ) (n r : ℕ) :
    PowerSeries.coeff r (shiftOpProdEGF lam f n) =
      ((Nat.factorial r : ℂ)⁻¹) • (shiftOp lam)^[r] (∏ i ∈ Finset.range n, f i) :=
  PowerSeries.coeff_mk r _

/-- Formal exponential generating function identity $\bar{A}_n(t) = e^t A_n(t)$ in
`PowerSeries (ℝ → ℂ)` (Remark 1.4). -/
theorem shiftOpProdEGF_eq_exp_mul_diffQuotProdEGF (lam : ℝ) (hlam : lam ≠ 0)
    (f : ℕ → ℝ → ℂ) (n : ℕ) :
    shiftOpProdEGF lam f n = PowerSeries.exp (ℝ → ℂ) * diffQuotProdEGF lam f n := by
  ext r x
  rw [shiftOpProdEGF, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [iterate_shiftOp_prod_eq_sum_choose lam hlam r n f,
    ← Finset.sum_range_reflect (fun k ↦
      ((r.choose k : ℂ) * (lam : ℂ) ^ k) • (diffQuot lam)^[k] (∏ i ∈ Finset.range n, f i)) (r + 1)]
  simp only [Nat.succ_sub_one, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_exp, diffQuotProdEGF, PowerSeries.coeff_mk, Pi.mul_apply,
    Pi.smul_apply, Pi.algebraMap_apply, smul_eq_mul, Nat.choose_symm hkr]
  have hfac : (Nat.factorial r : ℂ) =
      (r.choose k : ℂ) * (Nat.factorial k : ℂ) * (Nat.factorial (r - k) : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkr).symm
  have hfac_ne : (Nat.factorial r : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hfack_ne : (Nat.factorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfacrk_ne : (Nat.factorial (r - k) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - k))
  have hchoose_ne : (r.choose k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkr).ne'
  have hrat : (algebraMap ℚ ℂ (1 / (k.factorial : ℚ))) =
      ((Nat.factorial k : ℂ))⁻¹ := by
    rw [one_div, map_inv₀, map_natCast]
  rw [hrat, hfac]
  field_simp [hfac_ne, hfack_ne, hfacrk_ne, hchoose_ne]

/-- Formal exponential generating function characterization of Remark 1.4: over any
$\mathbb{Q}$-algebra $R$, $\sum_{r=0}^\infty b_r \frac{t^r}{r!} = e^t \sum_{r=0}^\infty a_r
\frac{t^r}{r!}$ holds in `PowerSeries R` if and only if $(a_r)$ and $(b_r)$ satisfy both binomial
inversion relations. -/
theorem egf_eq_exp_mul_iff_binomial {R : Type*} [CommRing R] [Algebra ℚ R] (a b : ℕ → R) :
    PowerSeries.mk (fun r ↦ algebraMap ℚ R (r.factorial : ℚ)⁻¹ * b r) =
      PowerSeries.exp R *
        PowerSeries.mk (fun r ↦ algebraMap ℚ R (r.factorial : ℚ)⁻¹ * a r) ↔
      (∀ r : ℕ, a r =
          ∑ k ∈ Finset.range (r + 1), ((r.choose k : R) * (-1 : R) ^ (r - k)) * b k) ∧
        (∀ r : ℕ, b r = ∑ k ∈ Finset.range (r + 1), (r.choose k : R) * a k) := by
  have hinv := binomial_inversion_iff (R := R) (M := R) a b
  simp only [smul_eq_mul] at hinv
  have hcoeff : ∀ r : ℕ,
      PowerSeries.coeff r (PowerSeries.mk fun k ↦ algebraMap ℚ R (k.factorial : ℚ)⁻¹ * b k) =
        PowerSeries.coeff r
          (PowerSeries.exp R *
            PowerSeries.mk fun k ↦ algebraMap ℚ R (k.factorial : ℚ)⁻¹ * a k) ↔
      b r = ∑ k ∈ Finset.range (r + 1), (r.choose k : R) * a k := by
    intro r
    have hfac_rhs :
        algebraMap ℚ R (r.factorial : ℚ) *
          PowerSeries.coeff r
            (PowerSeries.exp R *
              PowerSeries.mk fun k ↦ algebraMap ℚ R (k.factorial : ℚ)⁻¹ * a k) =
        ∑ k ∈ Finset.range (r + 1), (r.choose k : R) * a k := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.mul_sum,
        ← Finset.sum_range_reflect (fun k ↦ (r.choose k : R) * a k) (r + 1)]
      simp only [Nat.succ_sub_one]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [PowerSeries.coeff_exp, PowerSeries.coeff_mk, Nat.choose_symm hkr]
      have hq :
          (r.factorial : ℚ) * ((1 / (k.factorial : ℚ)) * ((r - k).factorial : ℚ)⁻¹) =
            (r.choose k : ℚ) := by
        have hfac : (r.factorial : ℚ) =
            (r.choose k : ℚ) * (k.factorial : ℚ) * ((r - k).factorial : ℚ) := by
          exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkr).symm
        have hfack_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hfacrk_ne : ((r - k).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - k))
        rw [hfac]
        field_simp [hfack_ne, hfacrk_ne]
      have hR :
          algebraMap ℚ R (r.factorial : ℚ) *
            (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
              algebraMap ℚ R ((r - k).factorial : ℚ)⁻¹) =
          (r.choose k : R) := by
        rw [← map_mul, ← map_mul, hq, map_natCast]
      calc
        algebraMap ℚ R (r.factorial : ℚ) *
            (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
              (algebraMap ℚ R ((r - k).factorial : ℚ)⁻¹ * a (r - k)))
          = (algebraMap ℚ R (r.factorial : ℚ) *
              (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
                algebraMap ℚ R ((r - k).factorial : ℚ)⁻¹)) * a (r - k) := by ring
        _ = (r.choose k : R) * a (r - k) := by rw [hR]
    have hmul_inv :
        algebraMap ℚ R (r.factorial : ℚ) * algebraMap ℚ R (r.factorial : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), map_one]
    have hinv_mul :
        algebraMap ℚ R (r.factorial : ℚ)⁻¹ * algebraMap ℚ R (r.factorial : ℚ) = 1 := by
      rw [mul_comm, hmul_inv]
    constructor
    · intro h
      have h' := congrArg (algebraMap ℚ R (r.factorial : ℚ) * ·) h
      rw [PowerSeries.coeff_mk, ← mul_assoc, hmul_inv, one_mul, hfac_rhs] at h'
      exact h'
    · intro h
      have h' := congrArg (algebraMap ℚ R (r.factorial : ℚ)⁻¹ * ·) h
      rw [← hfac_rhs, ← mul_assoc, hinv_mul, one_mul] at h'
      rw [PowerSeries.coeff_mk]
      exact h'
  rw [PowerSeries.ext_iff]
  constructor
  · intro h
    have hb : ∀ r : ℕ, b r = ∑ k ∈ Finset.range (r + 1), (r.choose k : R) * a k :=
      fun r ↦ (hcoeff r).mp (h r)
    exact ⟨hinv.mpr hb, hb⟩
  · rintro ⟨_, hb⟩ r
    exact (hcoeff r).mpr (hb r)

/-- Analytic exponential generating function identity $\bar{A}_n(t)(x) = e^t A_n(t)(x)$ for any
$t \in \mathbb{C}$ and $x \in \mathbb{R}$ whenever the series $A_n(t)(x)$ converges absolutely
(Remark 1.4). -/
theorem hasSum_shiftOp_egf_of_summable_norm (lam : ℝ) (hlam : lam ≠ 0) (F : ℝ → ℂ) (x : ℝ)
    (t : ℂ)
    (ha : Summable
      (fun r : ℕ ↦ ‖((lam : ℂ) ^ r * (diffQuot lam)^[r] F x) * (t ^ r / r.factorial)‖)) :
    HasSum (fun r : ℕ ↦ ((shiftOp lam)^[r] F x) * (t ^ r / r.factorial))
      (Complex.exp t *
        ∑' r : ℕ, ((lam : ℂ) ^ r * (diffQuot lam)^[r] F x) * (t ^ r / r.factorial)) := by
  have hexp : HasSum (fun r : ℕ ↦ t ^ r / (r.factorial : ℂ)) (Complex.exp t) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have hnorm_exp : Summable (fun r : ℕ ↦ ‖t ^ r / (r.factorial : ℂ)‖) := by
    simpa [norm_div] using Real.summable_pow_div_factorial ‖t‖
  have hcauchy := hasSum_sum_range_mul_of_summable_norm ha hnorm_exp
  rw [hexp.tsum_eq, mul_comm _ (Complex.exp t)] at hcauchy
  refine hcauchy.congr_fun fun r ↦ ?_
  have hshift1 : (shiftOp lam)^[r] F x =
      ∑ k ∈ Finset.range (r + 1),
        (r.choose k : ℂ) * (lam : ℂ) ^ k * (diffQuot lam)^[k] F x := by
    have h1 := iterate_shiftOp_prod_eq_sum_choose lam hlam r 1 (fun _ ↦ F)
    simp only [Finset.prod_range_one] at h1
    have hx := congrFun h1 x
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using hx
  rw [hshift1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac : (Nat.factorial r : ℂ) =
      (r.choose k : ℂ) * (Nat.factorial k : ℂ) * (Nat.factorial (r - k) : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkr).symm
  have hpow : t ^ r = t ^ k * t ^ (r - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkr]
  have hfac_ne : (Nat.factorial r : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hfack_ne : (Nat.factorial k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfacrk_ne : (Nat.factorial (r - k) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - k))
  have hchoose_ne : (r.choose k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkr).ne'
  rw [hfac, hpow]
  field_simp [hfac_ne, hfack_ne, hfacrk_ne, hchoose_ne]

/-- Unconditional analytic convergence and $\bar{A}_n(t)(x) = e^t A_n(t)(x)$ for any bounded
product $F = \prod_{i=0}^{n-1} f_i$ on $\mathbb{R}$ and every $t \in \mathbb{C}$,
$x \in \mathbb{R}$. -/
theorem tsum_shiftOp_egf_of_bounded (lam : ℝ) (hlam : lam ≠ 0) (n : ℕ) (f : ℕ → ℝ → ℂ)
    {C : ℝ} (hC : ∀ x : ℝ, ‖(∏ i ∈ Finset.range n, f i) x‖ ≤ C) (x : ℝ) (t : ℂ) :
    (∑' r : ℕ, ((shiftOp lam)^[r] (∏ i ∈ Finset.range n, f i) x) * (t ^ r / r.factorial)) =
      Complex.exp t *
        ∑' r : ℕ, ((lam : ℂ) ^ r * (diffQuot lam)^[r] (∏ i ∈ Finset.range n, f i) x) *
          (t ^ r / r.factorial) := by
  set F : ℝ → ℂ := ∏ i ∈ Finset.range n, f i
  have hbound_shift : ∀ r : ℕ, ‖(shiftOp lam)^[r] F x‖ ≤ C := by
    intro r
    rw [iterate_shiftOp_eq_translate lam hlam]
    exact hC _
  have hbound_diff : ∀ r : ℕ, ‖(lam : ℂ) ^ r * (diffQuot lam)^[r] F x‖ ≤ (2 : ℝ) ^ r * C := by
    intro r
    have h1 := lam_pow_smul_iterate_diffQuot_prod lam hlam r 1 (fun _ ↦ F)
    simp only [Finset.prod_range_one] at h1
    have hx := congrFun h1 x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hx
    rw [hx]
    calc
      ‖∑ k ∈ Finset.range (r + 1),
          (r.choose k : ℂ) * (-1 : ℂ) ^ (r - k) * (shiftOp lam)^[k] F x‖
        ≤ ∑ k ∈ Finset.range (r + 1),
            ‖(r.choose k : ℂ) * (-1 : ℂ) ^ (r - k) * (shiftOp lam)^[k] F x‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * C := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow,
            mul_one]
          exact mul_le_mul_of_nonneg_left (hbound_shift k) (Nat.cast_nonneg _)
      _ = (∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ)) * C := by rw [Finset.sum_mul]
      _ = (2 : ℝ) ^ r * C := by
          have hsum2 : (∑ k ∈ Finset.range (r + 1), r.choose k) = 2 ^ r := Nat.sum_range_choose r
          have hsum2R : (∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ)) = (2 : ℝ) ^ r := by
            exact_mod_cast hsum2
          rw [hsum2R]
  have hsumm_norm : Summable (fun r : ℕ ↦ ‖((lam : ℂ) ^ r * (diffQuot lam)^[r] F x) *
      (t ^ r / r.factorial)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      ((Real.summable_pow_div_factorial (2 * ‖t‖)).mul_left C)
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    calc
      ‖(lam : ℂ) ^ r * (diffQuot lam)^[r] F x‖ * (‖t‖ ^ r / r.factorial)
        ≤ ((2 : ℝ) ^ r * C) * (‖t‖ ^ r / r.factorial) := by
          gcongr
          exact hbound_diff r
      _ = C * ((2 * ‖t‖) ^ r / r.factorial) := by
          rw [mul_pow]
          ring
  exact (hasSum_shiftOp_egf_of_summable_norm lam hlam F x t hsumm_norm).tsum_eq

end BinomialInversionAndEGF

section IntendedDomainWitness

/-- Concrete intended-domain non-vacuity check: on smooth bounded complex oscillatory functions
$f_k(x) = e^{i(k+1)x}$ on $\mathbb{R}$ with step $\lambda = 1 \neq 0$, all hypotheses of
Theorem 1.1 (`iterate_diffQuot_mul`), Remark 1.2 (`classical_leibniz_of_diffQuot_limit`),
Theorem 1.3 (`iterate_diffQuot_prod`), and Remark 1.4 (`tsum_shiftOp_egf_of_bounded`) are jointly
satisfied, and both sides of Theorem 1.3 evaluate to the concrete nonzero value $(e^{6i} - 1)$ at
$x = 0, r = 1, n = 3$. -/
theorem intended_domain_oscillatory_witness :
    let lam : ℝ := 1
    let f : ℕ → ℝ → ℂ := fun k x ↦ Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (x : ℂ))
    lam ≠ 0 ∧
      ContDiff ℝ ⊤ (f 0) ∧
      ContDiff ℝ ⊤ (f 1) ∧
      (∀ x : ℝ, ‖(∏ i ∈ Finset.range 3, f i) x‖ ≤ 1) ∧
      (diffQuot lam)^[1] (∏ i ∈ Finset.range 3, f i) 0 =
        Complex.exp (6 * Complex.I) - 1 ∧
      Complex.exp (6 * Complex.I) - 1 ≠ 0 := by
  intro lam f
  have hsmooth : ∀ k : ℕ, ContDiff ℝ ⊤ (f k) := fun k ↦
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  refine ⟨one_ne_zero, hsmooth 0, hsmooth 1, ?_, ?_, ?_⟩
  · intro x
    simp only [Finset.prod_apply, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, f]
    rw [norm_mul, norm_mul]
    have h1 : ∀ k : ℕ, ‖Complex.exp (Complex.I * ((k + 1 : ℕ) : ℂ) * (x : ℂ))‖ = 1 := by
      intro k
      have harg : Complex.I * ((k + 1 : ℕ) : ℂ) * (x : ℂ) =
          (((k + 1 : ℕ) : ℝ) * x : ℝ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [h1 0, h1 1, h1 2, mul_one, mul_one]
  · rw [iterate_diffQuot_prod_apply lam one_ne_zero 1 3 f 0]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero,
      pow_one, inv_one, Function.iterate_zero_apply, Function.iterate_one,
      Finset.prod_range_succ, Finset.prod_empty, shiftOp_eq_translate lam one_ne_zero,
      zero_add, Complex.ofReal_one, Complex.ofReal_zero, f, lam]
    simp only [mul_zero, Complex.exp_zero]
    rw [← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  · intro hzero
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hzero)
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, zero_mul, add_zero, sub_zero, Complex.intCast_re,
      Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im] at him
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rcases le_or_gt n 0 with hn0 | hn1
    · have hn0R : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
      nlinarith
    · have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith

end IntendedDomainWitness

end Papers.arxiv_2602_00472
