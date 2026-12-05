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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.Algebra.Group.ForwardDiff

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Difference Quotient Operator and Leibniz Rule for Two Functions

Formalization of the difference quotient operator $\delta_\lambda$, its linearity and product rule,
the higher-order Leibniz rule for products of two complex-valued functions on $\mathbb{R}$, its
equivalence with the unshifted discrete Leibniz rule for forward differences, and its
$\lambda \to 0$ limit recovering the classical Leibniz rule for iterated derivatives.

## Main declarations

- `Papers.arxiv_2602_00472.diffQuot`: the difference quotient operator
  $(\delta_\lambda f)(x) = (f(x + \lambda) - f(x)) / \lambda$.
- `Papers.arxiv_2602_00472.diffQuotLinearMap`: $\delta_\lambda$ bundled as a $\mathbb{C}$-linear
  endomorphism of $\mathbb{R} \to \mathbb{C}$.
- `Papers.arxiv_2602_00472.diffQuot_mul_apply`, `Papers.arxiv_2602_00472.diffQuot_mul`:
  the product rule $\delta_\lambda(fg) = \lambda(\delta_\lambda f)(\delta_\lambda g) +
  (\delta_\lambda f)g + f(\delta_\lambda g)$.
- `Papers.arxiv_2602_00472.diffQuot_mul_iterate_term`,
  `Papers.arxiv_2602_00472.sum_choose_diffQuot_mul_step`: intermediate inductive identities for
  products of iterated difference quotients.
- `Papers.arxiv_2602_00472.iterate_diffQuot_mul`,
  `Papers.arxiv_2602_00472.iterate_diffQuot_mul_apply`: the $r$-th order Leibniz rule
  $\delta_\lambda^r(fg) = \sum_{l=0}^r \lambda^{r-l} \binom{r}{l} \sum_{k=0}^l \binom{l}{k}
  (\delta_\lambda^{r-k} f)(\delta_\lambda^{k+r-l} g)$.
- `Papers.arxiv_2602_00472.tendsto_iterate_diffQuot_nhdsWithin_zero`,
  `Papers.arxiv_2602_00472.tendsto_leibniz_diffQuot_sum`,
  `Papers.arxiv_2602_00472.classical_leibniz_of_diffQuot_limit`: convergence
  $\delta_\lambda^m f(x) \to f^{(m)}(x)$ as $\lambda \to 0$ ($\lambda \neq 0$) for $C^m$ functions
  and recovery of the classical Leibniz rule.

## Source correspondence

Corresponds to `NoteLeibniz3.tex` (`arXiv:2602.00472`):
- Section 1, equation `(1)` (lines 66–71): `diffQuot`, `diffQuot_def`, `diffQuot_apply`,
  `diffQuotLinearMap`, `diffQuot_add`, `diffQuot_smul`.
- Section 1, equations `(2)`–`(3)` (lines 71–85): `diffQuot_mul_apply`,
  `diffQuot_mul_apply_expand`, `diffQuot_mul`.
- Section 1, Theorem 1.1 and equations `(4)`–`(7)` (lines 86–125):
  `diffQuot_mul_iterate_term`, `sum_choose_diffQuot_mul_step`, `iterate_diffQuot_mul`,
  `iterate_diffQuot_mul_apply`.
- Section 1, Remark 1.2 (lines 126–131): `tendsto_iterate_diffQuot_nhdsWithin_zero`,
  `tendsto_leibniz_diffQuot_sum`, `classical_leibniz_of_diffQuot_limit`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_00472

open Finset Filter Topology
open scoped fwdDiff

section Definitions

/-- The difference quotient operator $(\delta_\lambda f)(x) = \frac{f(x + \lambda) - f(x)}{\lambda}$
for a real step $\lambda$ and a complex-valued function $f : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def diffQuot (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (f (x + lam) - f x) / (lam : ℂ)

/-- Unfolding identity for `diffQuot`. -/
theorem diffQuot_def (lam : ℝ) (f : ℝ → ℂ) :
    diffQuot lam f = fun x ↦ (f (x + lam) - f x) / (lam : ℂ) :=
  rfl

/-- Pointwise evaluation of `diffQuot`. -/
@[simp, grind =]
theorem diffQuot_apply (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    diffQuot lam f x = (f (x + lam) - f x) / (lam : ℂ) :=
  rfl

/-- Relation between `diffQuot` and Mathlib's forward difference operator `fwdDiff`. -/
theorem diffQuot_eq_inv_mul_fwdDiff (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    diffQuot lam f x = (lam : ℂ)⁻¹ * fwdDiff lam f x := by
  rw [diffQuot_apply, fwdDiff, div_eq_inv_mul]

/-- The difference quotient operator commutes with function addition. -/
@[simp]
theorem diffQuot_add (lam : ℝ) (f g : ℝ → ℂ) :
    diffQuot lam (f + g) = diffQuot lam f + diffQuot lam g := by
  ext x
  simp only [diffQuot_apply, Pi.add_apply]
  ring

/-- The difference quotient operator commutes with function subtraction. -/
@[simp]
theorem diffQuot_sub (lam : ℝ) (f g : ℝ → ℂ) :
    diffQuot lam (f - g) = diffQuot lam f - diffQuot lam g := by
  ext x
  simp only [diffQuot_apply, Pi.sub_apply]
  ring

/-- The difference quotient operator commutes with function negation. -/
@[simp]
theorem diffQuot_neg (lam : ℝ) (f : ℝ → ℂ) :
    diffQuot lam (-f) = -diffQuot lam f := by
  ext x
  simp only [diffQuot_apply, Pi.neg_apply]
  ring

/-- The difference quotient of the zero function is zero. -/
@[simp]
theorem diffQuot_zero (lam : ℝ) :
    diffQuot lam 0 = 0 := by
  ext x
  simp [diffQuot_apply]

/-- The difference quotient of a constant function is zero. -/
@[simp]
theorem diffQuot_const (lam : ℝ) (c : ℂ) :
    diffQuot lam (fun _ ↦ c) = 0 := by
  ext x
  simp [diffQuot_apply]

/-- The difference quotient operator commutes with complex scalar multiplication. -/
@[simp]
theorem diffQuot_smul (lam : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    diffQuot lam (c • f) = c • diffQuot lam f := by
  ext x
  simp only [diffQuot_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The difference quotient operator commutes with real scalar multiplication. -/
@[simp]
theorem diffQuot_real_smul (lam : ℝ) (c : ℝ) (f : ℝ → ℂ) :
    diffQuot lam (c • f) = c • diffQuot lam f := by
  ext x
  simp only [diffQuot_apply, Pi.smul_apply, Complex.real_smul]
  ring

/-- The difference quotient operator $\delta_\lambda$ bundled as a $\mathbb{C}$-linear endomorphism
of $\mathbb{R} \to \mathbb{C}$. -/
noncomputable def diffQuotLinearMap (lam : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) where
  toFun := diffQuot lam
  map_add' := diffQuot_add lam
  map_smul' := diffQuot_smul lam

/-- Pointwise application of `diffQuotLinearMap`. -/
@[simp, grind =]
theorem diffQuotLinearMap_apply (lam : ℝ) (f : ℝ → ℂ) :
    diffQuotLinearMap lam f = diffQuot lam f :=
  rfl

/-- Powers of `diffQuotLinearMap` coincide with iterates of `diffQuot`. -/
@[simp, grind =]
theorem diffQuotLinearMap_pow_apply (lam : ℝ) (r : ℕ) (f : ℝ → ℂ) :
    (diffQuotLinearMap lam ^ r) f = (diffQuot lam)^[r] f :=
  pow_apply_eq_iterate (diffQuotLinearMap lam) r f

/-- Iterated difference quotients commute with function addition. -/
@[simp]
theorem iterate_diffQuot_add (lam : ℝ) (r : ℕ) (f g : ℝ → ℂ) :
    (diffQuot lam)^[r] (f + g) = (diffQuot lam)^[r] f + (diffQuot lam)^[r] g := by
  simpa only [diffQuotLinearMap_pow_apply] using map_add (diffQuotLinearMap lam ^ r) f g

/-- Iterated difference quotients commute with complex scalar multiplication. -/
@[simp]
theorem iterate_diffQuot_smul (lam : ℝ) (r : ℕ) (c : ℂ) (f : ℝ → ℂ) :
    (diffQuot lam)^[r] (c • f) = c • (diffQuot lam)^[r] f := by
  simpa only [diffQuotLinearMap_pow_apply] using map_smul (diffQuotLinearMap lam ^ r) c f

/-- Iterated difference quotients commute with finite sums of functions. -/
@[simp]
theorem iterate_diffQuot_finsetSum {ι : Type*} (s : Finset ι) (lam : ℝ) (r : ℕ)
    (F : ι → ℝ → ℂ) :
    (diffQuot lam)^[r] (∑ i ∈ s, F i) = ∑ i ∈ s, (diffQuot lam)^[r] (F i) := by
  simpa only [diffQuotLinearMap_pow_apply] using map_sum (diffQuotLinearMap lam ^ r) F s

/-- Iterated difference quotients of the zero function vanish. -/
@[simp]
theorem iterate_diffQuot_zero (lam : ℝ) (r : ℕ) :
    (diffQuot lam)^[r] 0 = 0 := by
  simpa only [diffQuotLinearMap_pow_apply] using map_zero (diffQuotLinearMap lam ^ r)

/-- Any positive iterate of `diffQuot` annihilates constant functions. -/
@[simp]
theorem iterate_diffQuot_const_succ (lam : ℝ) (r : ℕ) (c : ℂ) :
    (diffQuot lam)^[r + 1] (fun _ ↦ c) = 0 := by
  rw [Function.iterate_succ_apply, diffQuot_const, iterate_diffQuot_zero]

/-- Relation between the $r$-th iterate of `diffQuot` and the $r$-th iterate of `fwdDiff`. -/
theorem iterate_diffQuot_eq_inv_pow_mul_iterate_fwdDiff (lam : ℝ) (r : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    (diffQuot lam)^[r] f x = (lam : ℂ)⁻¹ ^ r * (fwdDiff lam)^[r] f x := by
  induction r generalizing f x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', diffQuot_eq_inv_mul_fwdDiff, fwdDiff,
      Function.iterate_succ_apply', fwdDiff]
    simp only [ih, mul_sub, pow_succ', mul_assoc]

end Definitions

section ProductRule

/-- Pointwise quotient formula $\delta_\lambda(fg)(x) = \lambda^{-1}(f(x+\lambda)g(x+\lambda) -
f(x)g(x))$ for the difference quotient of a product. -/
theorem diffQuot_mul_apply (lam : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    diffQuot lam (f * g) x = (lam : ℂ)⁻¹ * (f (x + lam) * g (x + lam) - f x * g x) := by
  rw [diffQuot_apply, Pi.mul_apply, Pi.mul_apply, div_eq_inv_mul]

/-- Pointwise product rule for the difference quotient when $\lambda \neq 0$:
$(\delta_\lambda(fg))(x) = \lambda (\delta_\lambda f)(x)(\delta_\lambda g)(x) +
(\delta_\lambda f)(x)g(x) + f(x)(\delta_\lambda g)(x)$. -/
theorem diffQuot_mul_apply_expand (lam : ℝ) (hlam : lam ≠ 0) (f g : ℝ → ℂ) (x : ℝ) :
    diffQuot lam (f * g) x =
      (lam : ℂ) * diffQuot lam f x * diffQuot lam g x +
        diffQuot lam f x * g x + f x * diffQuot lam g x := by
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  simp only [diffQuot_apply, Pi.mul_apply]
  field_simp [hlamC]
  ring

/-- Product rule for the difference quotient operator when $\lambda \neq 0$:
$\delta_\lambda(fg) = \lambda (\delta_\lambda f)(\delta_\lambda g) +
(\delta_\lambda f)g + f(\delta_\lambda g)$. -/
theorem diffQuot_mul (lam : ℝ) (hlam : lam ≠ 0) (f g : ℝ → ℂ) :
    diffQuot lam (f * g) =
      (lam : ℂ) • (diffQuot lam f * diffQuot lam g) +
        diffQuot lam f * g + f * diffQuot lam g := by
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [diffQuot_mul_apply_expand lam hlam f g x, mul_assoc]

end ProductRule

section LeibnizTwoFunctions

private lemma sum_choose_add_sum_choose_succ {M : Type*} [AddCommMonoid M] (r : ℕ) (U : ℕ → M) :
    (∑ l ∈ Finset.range (r + 1), r.choose l • U l) +
      (∑ l ∈ Finset.range (r + 1), r.choose l • U (l + 1)) =
    ∑ l ∈ Finset.range (r + 2), (r + 1).choose l • U l := by
  rw [Finset.sum_range_succ' (fun l ↦ (r + 1).choose l • U l) (r + 1)]
  simp only [Nat.choose_zero_right, one_smul]
  have hsplit : ∑ k ∈ Finset.range (r + 1), (r + 1).choose (k + 1) • U (k + 1) =
      (∑ k ∈ Finset.range (r + 1), r.choose k • U (k + 1)) +
        ∑ k ∈ Finset.range (r + 1), r.choose (k + 1) • U (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ' r k, add_smul]
  rw [hsplit, Finset.sum_range_succ (fun k ↦ r.choose (k + 1) • U (k + 1)) r,
    Nat.choose_succ_self, zero_smul, add_zero]
  have hfirst : (∑ k ∈ Finset.range r, r.choose (k + 1) • U (k + 1)) + U 0 =
      ∑ l ∈ Finset.range (r + 1), r.choose l • U l := by
    rw [Finset.sum_range_succ' (fun l ↦ r.choose l • U l) r, Nat.choose_zero_right, one_smul]
  calc
    (∑ l ∈ Finset.range (r + 1), r.choose l • U l) +
        ∑ l ∈ Finset.range (r + 1), r.choose l • U (l + 1)
      = ((∑ k ∈ Finset.range r, r.choose (k + 1) • U (k + 1)) + U 0) +
          ∑ k ∈ Finset.range (r + 1), r.choose k • U (k + 1) := by
        rw [hfirst]
    _ = ((∑ k ∈ Finset.range (r + 1), r.choose k • U (k + 1)) +
          ∑ k ∈ Finset.range r, r.choose (k + 1) • U (k + 1)) + U 0 := by
        abel

/-- Application of the product rule to an individual summand
$(\delta_\lambda^{r-k} f)(\delta_\lambda^{k+r-l} g)$ in the inductive proof of the Leibniz rule. -/
theorem diffQuot_mul_iterate_term (lam : ℝ) (hlam : lam ≠ 0) (r l k : ℕ) (f g : ℝ → ℂ) :
    diffQuot lam ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l] g) =
      (lam : ℂ) • ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l + 1] g) +
        (diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l] g +
        (diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l + 1] g := by
  rw [diffQuot_mul lam hlam, Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Pascal-type inner-sum recombination for products of iterated difference quotients when
$l \le r$. -/
theorem sum_choose_diffQuot_mul_step (lam : ℝ) (r l : ℕ) (hl : l ≤ r) (f g : ℝ → ℂ) :
    (∑ k ∈ Finset.range (l + 1),
        (l.choose k : ℂ) • ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l] g)) +
      (∑ k ∈ Finset.range (l + 1),
        (l.choose k : ℂ) • ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l + 1] g)) =
      ∑ k ∈ Finset.range (l + 2),
        ((l + 1).choose k : ℂ) • ((diffQuot lam)^[r + 1 - k] f * (diffQuot lam)^[k + r - l] g) := by
  let V : ℕ → ℝ → ℂ := fun k ↦ (diffQuot lam)^[r + 1 - k] f * (diffQuot lam)^[k + r - l] g
  have h1 : (∑ k ∈ Finset.range (l + 1),
        (l.choose k : ℂ) • ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l] g)) =
      ∑ k ∈ Finset.range (l + 1), l.choose k • V k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.cast_smul_eq_nsmul, show r - k + 1 = r + 1 - k by omega]
  have h2 : (∑ k ∈ Finset.range (l + 1),
        (l.choose k : ℂ) • ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l + 1] g)) =
      ∑ k ∈ Finset.range (l + 1), l.choose k • V (k + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.cast_smul_eq_nsmul]
    dsimp only [V]
    rw [show r + 1 - (k + 1) = r - k by omega, show k + 1 + r - l = k + r - l + 1 by omega]
  have h3 : (∑ k ∈ Finset.range (l + 2), ((l + 1).choose k : ℂ) • V k) =
      ∑ k ∈ Finset.range (l + 2), (l + 1).choose k • V k :=
    Finset.sum_congr rfl fun k _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _
  rw [h1, h2, h3]
  exact sum_choose_add_sum_choose_succ l V

/-- Higher-order Leibniz rule for the difference quotient of a product of two functions over all
$r \in \mathbb{N}$ when $\lambda \neq 0$:
$\delta_\lambda^r(fg) = \sum_{l=0}^r \lambda^{r-l} \binom{r}{l} \sum_{k=0}^l \binom{l}{k}
(\delta_\lambda^{r-k} f)(\delta_\lambda^{k+r-l} g)$. -/
theorem iterate_diffQuot_mul (lam : ℝ) (hlam : lam ≠ 0) (r : ℕ) (f g : ℝ → ℂ) :
    (diffQuot lam)^[r] (f * g) =
      ∑ l ∈ Finset.range (r + 1),
        ((lam : ℂ) ^ (r - l) * (r.choose l : ℂ)) •
          ∑ k ∈ Finset.range (l + 1),
            (l.choose k : ℂ) • ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l] g) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, diffQuot_linearMap_apply_aux]
    have hinner_lin : ∀ l ∈ Finset.range (r + 1),
        diffQuot lam (∑ k ∈ Finset.range (l + 1),
          (l.choose k : ℂ) • ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l] g)) =
          ∑ k ∈ Finset.range (l + 1),
            (l.choose k : ℂ) •
              diffQuot lam ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l] g) :=
      fun l _ ↦ diffQuot_linearMap_apply_aux lam (Finset.range (l + 1)) _ _
    have hlin_sum :
        (∑ l ∈ Finset.range (r + 1),
            ((lam : ℂ) ^ (r - l) * (r.choose l : ℂ)) •
              diffQuot lam (∑ k ∈ Finset.range (l + 1),
                (l.choose k : ℂ) •
                  ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l] g))) =
          ∑ l ∈ Finset.range (r + 1),
            ((lam : ℂ) ^ (r - l) * (r.choose l : ℂ)) •
              ∑ k ∈ Finset.range (l + 1),
                (l.choose k : ℂ) •
                  diffQuot lam ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l] g) :=
      Finset.sum_congr rfl fun l hl ↦ by rw [hinner_lin l hl]
    rw [hlin_sum]
    have hexp :
        (∑ l ∈ Finset.range (r + 1),
            ((lam : ℂ) ^ (r - l) * (r.choose l : ℂ)) •
              ∑ k ∈ Finset.range (l + 1),
                (l.choose k : ℂ) •
                  diffQuot lam ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l] g)) =
          (∑ l ∈ Finset.range (r + 1),
              ((lam : ℂ) ^ (r - l + 1) * (r.choose l : ℂ)) •
                ∑ k ∈ Finset.range (l + 1),
                  (l.choose k : ℂ) •
                    ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l + 1] g)) +
            (∑ l ∈ Finset.range (r + 1),
              ((lam : ℂ) ^ (r - l) * (r.choose l : ℂ)) •
                ((∑ k ∈ Finset.range (l + 1),
                    (l.choose k : ℂ) •
                      ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l] g)) +
                  (∑ k ∈ Finset.range (l + 1),
                    (l.choose k : ℂ) •
                      ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l + 1] g)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hterm :
          (∑ k ∈ Finset.range (l + 1),
              (l.choose k : ℂ) •
                diffQuot lam ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l] g)) =
            (lam : ℂ) • (∑ k ∈ Finset.range (l + 1),
                (l.choose k : ℂ) •
                  ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l + 1] g)) +
              ((∑ k ∈ Finset.range (l + 1),
                  (l.choose k : ℂ) •
                    ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l] g)) +
                (∑ k ∈ Finset.range (l + 1),
                  (l.choose k : ℂ) •
                    ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l + 1] g))) := by
        calc
          (∑ k ∈ Finset.range (l + 1),
              (l.choose k : ℂ) •
                diffQuot lam ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l] g))
            = ∑ k ∈ Finset.range (l + 1),
                ((l.choose k : ℂ) • ((lam : ℂ) •
                    ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l + 1] g)) +
                  ((l.choose k : ℂ) •
                    ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l] g) +
                  (l.choose k : ℂ) •
                    ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l + 1] g))) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [diffQuot_mul_iterate_term lam hlam r l k, smul_add, smul_add, add_assoc]
          _ = (∑ k ∈ Finset.range (l + 1),
                  (l.choose k : ℂ) • ((lam : ℂ) •
                    ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l + 1] g))) +
                ((∑ k ∈ Finset.range (l + 1),
                    (l.choose k : ℂ) •
                      ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l] g)) +
                  (∑ k ∈ Finset.range (l + 1),
                    (l.choose k : ℂ) •
                      ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l + 1] g))) := by
              simp only [Finset.sum_add_distrib]
          _ = (lam : ℂ) • (∑ k ∈ Finset.range (l + 1),
                  (l.choose k : ℂ) •
                    ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l + 1] g)) +
                ((∑ k ∈ Finset.range (l + 1),
                    (l.choose k : ℂ) •
                      ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l] g)) +
                  (∑ k ∈ Finset.range (l + 1),
                    (l.choose k : ℂ) •
                      ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l + 1] g))) := by
              congr 1
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [smul_smul, smul_smul, mul_comm (lam : ℂ)]
      rw [hterm, smul_add, smul_smul, pow_succ]
      congr 1
      have hmul :
          (lam : ℂ) ^ (r - l) * (r.choose l : ℂ) * (lam : ℂ) =
            (lam : ℂ) ^ (r - l) * (lam : ℂ) * (r.choose l : ℂ) := by ring
      rw [hmul]
    rw [hexp]
    let U : ℕ → ℝ → ℂ := fun l ↦
      ((lam : ℂ) ^ (r + 1 - l)) •
        ∑ k ∈ Finset.range (l + 1),
          (l.choose k : ℂ) • ((diffQuot lam)^[r + 1 - k] f * (diffQuot lam)^[k + (r + 1) - l] g)
    have hA :
        (∑ l ∈ Finset.range (r + 1),
            ((lam : ℂ) ^ (r - l + 1) * (r.choose l : ℂ)) •
              ∑ k ∈ Finset.range (l + 1),
                (l.choose k : ℂ) •
                  ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l + 1] g)) =
          ∑ l ∈ Finset.range (r + 1), r.choose l • U l := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      dsimp only [U]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm (r.choose l : ℂ),
        show r + 1 - l = r - l + 1 by omega]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show r + 1 - k = r - k + 1 by omega, show k + (r + 1) - l = k + r - l + 1 by omega]
    have hB :
        (∑ l ∈ Finset.range (r + 1),
            ((lam : ℂ) ^ (r - l) * (r.choose l : ℂ)) •
              ((∑ k ∈ Finset.range (l + 1),
                  (l.choose k : ℂ) •
                    ((diffQuot lam)^[r - k + 1] f * (diffQuot lam)^[k + r - l] g)) +
                (∑ k ∈ Finset.range (l + 1),
                  (l.choose k : ℂ) •
                    ((diffQuot lam)^[r - k] f * (diffQuot lam)^[k + r - l + 1] g)))) =
          ∑ l ∈ Finset.range (r + 1), r.choose l • U (l + 1) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [sum_choose_diffQuot_mul_step lam r l hlr f g]
      dsimp only [U]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm (r.choose l : ℂ),
        show r + 1 - (l + 1) = r - l by omega]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show k + (r + 1) - (l + 1) = k + r - l by omega]
    have hC :
        (∑ l ∈ Finset.range (r + 2),
            ((lam : ℂ) ^ (r + 1 - l) * ((r + 1).choose l : ℂ)) •
              ∑ k ∈ Finset.range (l + 1),
                (l.choose k : ℂ) •
                  ((diffQuot lam)^[r + 1 - k] f * (diffQuot lam)^[k + (r + 1) - l] g)) =
          ∑ l ∈ Finset.range (r + 2), (r + 1).choose l • U l := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [U]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm ((r + 1).choose l : ℂ)]
    rw [hA, hB, hC]
    exact sum_choose_add_sum_choose_succ r U
where
  diffQuot_linearMap_apply_aux (lam : ℝ) (s : Finset ℕ) (c : ℕ → ℂ) (F : ℕ → ℝ → ℂ) :
      diffQuot lam (∑ l ∈ s, c l • F l) = ∑ l ∈ s, c l • diffQuot lam (F l) := by
    rw [← diffQuotLinearMap_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, diffQuotLinearMap_apply]

/-- Pointwise evaluation of the Leibniz rule for the difference quotient of a product of two
functions for any $r \in \mathbb{N}$ and nonzero real step $\lambda \neq 0$. -/
theorem iterate_diffQuot_mul_apply (lam : ℝ) (hlam : lam ≠ 0) (r : ℕ)
    (f g : ℝ → ℂ) (x : ℝ) :
    (diffQuot lam)^[r] (f * g) x =
      ∑ l ∈ Finset.range (r + 1),
        (lam : ℂ) ^ (r - l) * (r.choose l : ℂ) *
          ∑ k ∈ Finset.range (l + 1),
            (l.choose k : ℂ) * (diffQuot lam)^[r - k] f x * (diffQuot lam)^[k + r - l] g x := by
  rw [iterate_diffQuot_mul lam hlam r f g, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Finset.sum_apply (a := x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- Consistency bridge connecting `diffQuot` iteration on products with TauCeti's unshifted discrete
Leibniz rule `TauCeti.fwdDiff_iter_smul_eq_sum_range_sum_range`. -/
theorem iterate_diffQuot_mul_eq_tauCeti_unshifted (lam : ℝ) (r : ℕ) (f g : ℝ → ℂ) (x : ℝ) :
    (diffQuot lam)^[r] (f * g) x =
      (lam : ℂ)⁻¹ ^ r *
        ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (i + 1),
          ((r.choose i * i.choose j : ℕ) : ℂ) *
            ((fwdDiff lam)^[i] f x * (fwdDiff lam)^[r - i + j] g x) := by
  rw [iterate_diffQuot_eq_inv_pow_mul_iterate_fwdDiff, show f * g = f • g from rfl,
    TauCeti.fwdDiff_iter_smul_eq_sum_range_sum_range (R := ℂ) (G := ℂ) lam f g r x]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [nsmul_eq_mul, smul_eq_mul]

end LeibnizTwoFunctions

section ClassicalLimit

private noncomputable def diffQuotReal (lam : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (g (x + lam) - g x) / lam

private lemma hasDerivAt_iterate_diffQuotReal (lam : ℝ) {g : ℝ → ℝ} (hg : Differentiable ℝ g) :
    ∀ (m : ℕ) (t : ℝ),
      HasDerivAt ((diffQuotReal lam)^[m] g) ((diffQuotReal lam)^[m] (deriv g) t) t := by
  intro m
  induction m with
  | zero =>
    intro t
    exact (hg t).hasDerivAt
  | succ m ih =>
    intro t
    have hshift : HasDerivAt (fun s ↦ (diffQuotReal lam)^[m] g (s + lam))
        ((diffQuotReal lam)^[m] (deriv g) (t + lam)) t := by
      convert (ih (t + lam)).scomp t ((hasDerivAt_id t).add_const lam) using 1
      · rfl
      · simp
    have hsub := (hshift.sub (ih t)).div_const lam
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hsub

private lemma exists_iterate_diffQuotReal_eq_iteratedDeriv (lam : ℝ) (hlam : lam ≠ 0) :
    ∀ (m : ℕ) {g : ℝ → ℝ}, (∀ j < m, Differentiable ℝ (iteratedDeriv j g)) →
      ∀ t : ℝ, ∃ ξ : ℝ, |ξ - t| ≤ (m : ℝ) * |lam| ∧
        (diffQuotReal lam)^[m] g t = iteratedDeriv m g ξ := by
  intro m
  induction m with
  | zero =>
    intro g _ t
    refine ⟨t, by simp, by simp⟩
  | succ m ih =>
    intro g hg t
    have hg0 : Differentiable ℝ g := by simpa using hg 0 (Nat.zero_lt_succ m)
    have hm_diff : Differentiable ℝ ((diffQuotReal lam)^[m] g) :=
      fun s ↦ (hasDerivAt_iterate_diffQuotReal lam hg0 m s).differentiableAt
    have hstep_deriv : ∃ η : ℝ, |η - t| ≤ |lam| ∧
        diffQuotReal lam ((diffQuotReal lam)^[m] g) t =
          (diffQuotReal lam)^[m] (deriv g) η := by
      rcases lt_trichotomy lam 0 with hneg | rfl | hpos
      · obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope ((diffQuotReal lam)^[m] g)
          (add_lt_of_neg_right t hneg) hm_diff.continuous.continuousOn hm_diff.differentiableOn
        refine ⟨η, ?_, ?_⟩
        · rw [abs_of_neg hneg, abs_le]
          constructor <;> linarith [hη.1, hη.2]
        · rw [(hasDerivAt_iterate_diffQuotReal lam hg0 m η).deriv] at hslope
          rw [diffQuotReal, hslope]
          have hden : t - (t + lam) = -lam := by ring
          rw [hden]
          ring
      · exact absurd rfl hlam
      · obtain ⟨η, hη, hslope⟩ := exists_deriv_eq_slope ((diffQuotReal lam)^[m] g)
          (lt_add_of_pos_right t hpos) hm_diff.continuous.continuousOn hm_diff.differentiableOn
        refine ⟨η, ?_, ?_⟩
        · rw [abs_of_pos hpos, abs_le]
          constructor <;> linarith [hη.1, hη.2]
        · rw [(hasDerivAt_iterate_diffQuotReal lam hg0 m η).deriv] at hslope
          rw [diffQuotReal, hslope, add_sub_cancel_left]
    obtain ⟨η, hη_dist, hη_eq⟩ := hstep_deriv
    have hg' : ∀ j < m, Differentiable ℝ (iteratedDeriv j (deriv g)) := fun j hj ↦ by
      rw [← iteratedDeriv_succ']
      exact hg (j + 1) (Nat.add_lt_add_right hj 1)
    obtain ⟨ξ, hξ_dist, hξ_eq⟩ := ih hg' η
    refine ⟨ξ, ?_, ?_⟩
    · calc
        |ξ - t| = |(ξ - η) + (η - t)| := by ring_nf
        _ ≤ |ξ - η| + |η - t| := abs_add_le _ _
        _ ≤ (m : ℝ) * |lam| + |lam| := add_le_add hξ_dist hη_dist
        _ = ((m + 1 : ℕ) : ℝ) * |lam| := by push_cast; ring
    · rw [Function.iterate_succ_apply', hη_eq, hξ_eq, ← iteratedDeriv_succ']

private lemma tendsto_iterate_diffQuotReal_nhdsWithin_zero {m : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ m g) (x : ℝ) :
    Tendsto (fun lam : ℝ ↦ (diffQuotReal lam)^[m] g x) (nhdsWithin 0 {0}ᶜ)
      (nhds (iteratedDeriv m g x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont : ContinuousAt (iteratedDeriv m g) x :=
    (hg.continuous_iteratedDeriv m le_rfl).continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont ε hε
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine ⟨δ / ((m : ℝ) + 1), div_pos hδ_pos hm_pos, fun {lam} hlam_ne hlam_dist ↦ ?_⟩
  have hlam0 : lam ≠ 0 := by simpa using hlam_ne
  have hg_diff : ∀ j < m, Differentiable ℝ (iteratedDeriv j g) := fun j hj ↦
    hg.differentiable_iteratedDeriv j (by exact_mod_cast hj)
  obtain ⟨ξ, hξ_dist, hξ_eq⟩ := exists_iterate_diffQuotReal_eq_iteratedDeriv lam hlam0 m hg_diff x
  rw [hξ_eq]
  apply hδ
  rw [Real.dist_eq] at hlam_dist ⊢
  rw [sub_zero] at hlam_dist
  have hm_lt : (m : ℝ) < (m : ℝ) + 1 := lt_add_one (m : ℝ)
  calc
    |ξ - x| ≤ (m : ℝ) * |lam| := hξ_dist
    _ ≤ (m : ℝ) * (δ / ((m : ℝ) + 1)) := by
      gcongr
    _ < ((m : ℝ) + 1) * (δ / ((m : ℝ) + 1)) := by
      exact mul_lt_mul_of_pos_right hm_lt (div_pos hδ_pos hm_pos)
    _ = δ := mul_div_cancel₀ δ (ne_of_gt hm_pos)

private lemma iterate_diffQuot_eq_re_add_im (lam : ℝ) (m : ℕ) (f : ℝ → ℂ) (x : ℝ) :
    (diffQuot lam)^[m] f x =
      ((diffQuotReal lam)^[m] (fun t ↦ (f t).re) x : ℂ) +
        ((diffQuotReal lam)^[m] (fun t ↦ (f t).im) x : ℂ) * Complex.I := by
  induction m generalizing f x with
  | zero =>
    simp [Complex.re_add_im]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', diffQuot_apply, ih, ih]
    simp only [diffQuotReal, Complex.ofReal_div, Complex.ofReal_sub]
    have hlamC : (lam : ℂ) ≠ 0 ∨ (lam : ℂ) = 0 := ne_or_eq (lam : ℂ) 0
    rcases hlamC with hne | heq
    · field_simp [hne]
      ring
    · simp [heq]

private lemma iteratedDeriv_clm_comp (L : ℂ →L[ℝ] ℝ) :
    ∀ (m : ℕ) {f : ℝ → ℂ}, (∀ j < m, Differentiable ℝ (iteratedDeriv j f)) →
      ∀ x : ℝ, iteratedDeriv m (L ∘ f) x = L (iteratedDeriv m f x) := by
  intro m
  induction m with
  | zero =>
    intro f _ x
    simp
  | succ m ih =>
    intro f hf x
    have hfm : Differentiable ℝ (iteratedDeriv m f) := hf m (Nat.lt_succ_self m)
    have hcongr : iteratedDeriv m (L ∘ f) = L ∘ iteratedDeriv m f :=
      funext (ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
    rw [iteratedDeriv_succ, hcongr, iteratedDeriv_succ]
    exact (L.hasFDerivAt.comp_hasDerivAt x (hfm x).hasDerivAt).deriv

private lemma iteratedDeriv_eq_re_add_im {m : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ m f) (x : ℝ) :
    iteratedDeriv m f x =
      ((iteratedDeriv m (fun t : ℝ ↦ (f t).re) x : ℝ) : ℂ) +
        ((iteratedDeriv m (fun t : ℝ ↦ (f t).im) x : ℝ) : ℂ) * Complex.I := by
  have hf_diff : ∀ j < m, Differentiable ℝ (iteratedDeriv j f) := fun j hj ↦
    hf.differentiable_iteratedDeriv j (by exact_mod_cast hj)
  have hre : iteratedDeriv m (fun t : ℝ ↦ (f t).re) x = (iteratedDeriv m f x).re :=
    iteratedDeriv_clm_comp Complex.reCLM m hf_diff x
  have him : iteratedDeriv m (fun t : ℝ ↦ (f t).im) x = (iteratedDeriv m f x).im :=
    iteratedDeriv_clm_comp Complex.imCLM m hf_diff x
  rw [hre, him, Complex.re_add_im]

private lemma tendsto_finset_sum_of_tendsto {ι β α : Type*} [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {l : Filter α} (s : Finset ι) (F : ι → α → β)
    (g : ι → β) (hF : ∀ i ∈ s, Tendsto (F i) l (nhds (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, F i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Convergence of the $m$-th iterated difference quotient $(\delta_\lambda^m f)(x)$ to the $m$-th
derivative $f^{(m)}(x)$ as $\lambda \to 0$ ($\lambda \neq 0$) for any $C^m$ function
$f : \mathbb{R} \to \mathbb{C}$. -/
theorem tendsto_iterate_diffQuot_nhdsWithin_zero {m : ℕ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ m f) (x : ℝ) :
    Tendsto (fun lam : ℝ ↦ (diffQuot lam)^[m] f x) (nhdsWithin 0 {0}ᶜ)
      (nhds (iteratedDeriv m f x)) := by
  have hre : Tendsto (fun lam : ℝ ↦ ((diffQuotReal lam)^[m] (fun t : ℝ ↦ (f t).re) x : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds ((iteratedDeriv m (fun t : ℝ ↦ (f t).re) x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_iterate_diffQuotReal_nhdsWithin_zero (Complex.reCLM.contDiff.comp hf) x)
  have him : Tendsto (fun lam : ℝ ↦ ((diffQuotReal lam)^[m] (fun t : ℝ ↦ (f t).im) x : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds ((iteratedDeriv m (fun t : ℝ ↦ (f t).im) x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_iterate_diffQuotReal_nhdsWithin_zero (Complex.imCLM.contDiff.comp hf) x)
  have hcomb := hre.add (him.mul (tendsto_const_nhds (x := Complex.I)))
  simpa only [← iterate_diffQuot_eq_re_add_im, ← iteratedDeriv_eq_re_add_im hf x] using hcomb

/-- As $\lambda \to 0$ ($\lambda \neq 0$), the double-sum right-hand side of the difference-quotient
Leibniz rule converges to the classical Leibniz sum
$\sum_{k=0}^r \binom{r}{k} f^{(r-k)}(x) g^{(k)}(x)$ for $C^r$ functions $f, g : \mathbb{R} \to
\mathbb{C}$. -/
theorem tendsto_leibniz_diffQuot_sum (r : ℕ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) (x : ℝ) :
    Tendsto
      (fun lam : ℝ ↦
        ∑ l ∈ Finset.range (r + 1),
          (lam : ℂ) ^ (r - l) * (r.choose l : ℂ) *
            ∑ k ∈ Finset.range (l + 1),
              (l.choose k : ℂ) * (diffQuot lam)^[r - k] f x * (diffQuot lam)^[k + r - l] g x)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (∑ k ∈ Finset.range (r + 1),
        (r.choose k : ℂ) * iteratedDeriv (r - k) f x * iteratedDeriv k g x)) := by
  have houter : Tendsto
      (fun lam : ℝ ↦
        ∑ l ∈ Finset.range (r + 1),
          (lam : ℂ) ^ (r - l) * (r.choose l : ℂ) *
            ∑ k ∈ Finset.range (l + 1),
              (l.choose k : ℂ) * (diffQuot lam)^[r - k] f x * (diffQuot lam)^[k + r - l] g x)
      (nhdsWithin 0 {0}ᶜ)
      (nhds (∑ l ∈ Finset.range (r + 1),
        (if l = r then (1 : ℂ) else 0) * (r.choose l : ℂ) *
          ∑ k ∈ Finset.range (l + 1),
            (l.choose k : ℂ) * iteratedDeriv (r - k) f x * iteratedDeriv (k + r - l) g x)) := by
    refine tendsto_finset_sum_of_tendsto (Finset.range (r + 1)) _ _ fun l hl ↦ ?_
    have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hpow : Tendsto (fun lam : ℝ ↦ (lam : ℂ) ^ (r - l)) (nhdsWithin 0 {0}ᶜ)
        (nhds (if l = r then (1 : ℂ) else 0)) := by
      rcases eq_or_lt_of_le hlr with rfl | hlt
      · simp
      · have hpos : r - l ≠ 0 := by omega
        rw [ite_eq_right (ne_of_lt hlt)]
        have h0 : Tendsto (fun lam : ℝ ↦ (lam : ℂ) ^ (r - l)) (nhds 0)
            (nhds ((0 : ℂ) ^ (r - l))) :=
          ((Complex.continuous_ofReal.pow (r - l)).tendsto 0)
        simpa [zero_pow hpos] using h0.mono_left nhdsWithin_le_nhds
    have hinner : Tendsto
        (fun lam : ℝ ↦
          ∑ k ∈ Finset.range (l + 1),
            (l.choose k : ℂ) * (diffQuot lam)^[r - k] f x * (diffQuot lam)^[k + r - l] g x)
        (nhdsWithin 0 {0}ᶜ)
        (nhds (∑ k ∈ Finset.range (l + 1),
          (l.choose k : ℂ) * iteratedDeriv (r - k) f x * iteratedDeriv (k + r - l) g x)) := by
      refine tendsto_finset_sum_of_tendsto (Finset.range (l + 1)) _ _ fun k hk ↦ ?_
      have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hf_lim := tendsto_iterate_diffQuot_nhdsWithin_zero
        (hf.of_le (by exact_mod_cast Nat.sub_le r k)) x
      have hg_lim := tendsto_iterate_diffQuot_nhdsWithin_zero
        (hg.of_le (by exact_mod_cast (by omega : k + r - l ≤ r))) x
      exact (tendsto_const_nhds.mul hf_lim).mul hg_lim
    exact (hpow.mul tendsto_const_nhds).mul hinner
  have hsum_eq :
      (∑ l ∈ Finset.range (r + 1),
        (if l = r then (1 : ℂ) else 0) * (r.choose l : ℂ) *
          ∑ k ∈ Finset.range (l + 1),
            (l.choose k : ℂ) * iteratedDeriv (r - k) f x * iteratedDeriv (k + r - l) g x) =
      ∑ k ∈ Finset.range (r + 1),
        (r.choose k : ℂ) * iteratedDeriv (r - k) f x * iteratedDeriv k g x := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro l _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hmem
  rwa [hsum_eq] at houter

/-- Recovery of the classical Leibniz rule for iterated derivatives of a product of $C^r$ functions
$f, g : \mathbb{R} \to \mathbb{C}$ by taking the limit $\lambda \to 0$ ($\lambda \neq 0$) in the
difference-quotient Leibniz rule:
$\left(\frac{d}{dx}\right)^r (f(x)g(x)) = \sum_{k=0}^r \binom{r}{k} f^{(r-k)}(x) g^{(k)}(x)$. -/
theorem classical_leibniz_of_diffQuot_limit (r : ℕ) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) (x : ℝ) :
    iteratedDeriv r (f * g) x =
      ∑ k ∈ Finset.range (r + 1),
        (r.choose k : ℂ) * iteratedDeriv (r - k) f x * iteratedDeriv k g x := by
  have hlhs := tendsto_iterate_diffQuot_nhdsWithin_zero (hf.mul hg) x
  have hrhs := tendsto_leibniz_diffQuot_sum r hf hg x
  have heq :
      (fun lam : ℝ ↦ (diffQuot lam)^[r] (f * g) x) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun lam : ℝ ↦
          ∑ l ∈ Finset.range (r + 1),
            (lam : ℂ) ^ (r - l) * (r.choose l : ℂ) *
              ∑ k ∈ Finset.range (l + 1),
                (l.choose k : ℂ) * (diffQuot lam)^[r - k] f x * (diffQuot lam)^[k + r - l] g x := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hlam0 : lam ≠ 0 := by simpa using hlam
    exact iterate_diffQuot_mul_apply lam hlam0 r f g x
  exact tendsto_nhds_unique hlhs (hrhs.congr' heq.symm)

end ClassicalLimit

end Papers.arxiv_2602_00472
