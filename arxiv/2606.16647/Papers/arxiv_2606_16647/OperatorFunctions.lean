module

/- Source paper attribution (adapted work):
Title: Generalized Bell polynomial operators arising from generalized normal ordering
Authors: Taekyun Kim, Dae San Kim
Source: arXiv:2606.16647 (v1), https://arxiv.org/abs/2606.16647
Copyright: Copyright (c) 2026 Taekyun Kim, Dae San Kim
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Combinatorics.Enumerative.Twelvefold
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Quantum Operator Functions, Generalized Stirling Normal Ordering, and Falling-Factorial Powers

This module develops the algebraic and combinatorial operator calculus of the generalized
Heisenberg algebra $\mathrm{GHA}_f$ from `arXiv:2606.16647v1` (Taekyun Kim and Dae San Kim,
*Generalized Bell polynomial operators arising from generalized normal ordering*):

- Iterated characteristic permutations $f^k$ ($k \in \mathbb{Z}$) and quantum operator functions of
  the first and second kind $[k]_f(x) = f^k(x) - x$ and $(k)_f(x) = x - f^{-k}(x) =
  [k]_f(f^{-k}(x))$, together with inversion symmetry $[-k]_f = [k]_{f^{-1}}$, cocycle additivity,
  and classical shift evaluations for $f(x) = x + c$ and $f(x) = x + 1$.
- Generalized Stirling functions of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_f(x)$,
  boundary and above-diagonal vanishing, low-order evaluations, classical Stirling specialization,
  generalized falling factorials $([m]_f(\alpha_0))_l$, the unconditional power expansion into
  generalized falling factorials, and generalized Bell polynomial and Bell number functions
  $\phi_{n, f}(x)(h)$ and $\phi_{n, f}(h)$ with Touchard and Bell specializations.
- The non-commutative generalized Heisenberg algebra predicate `IsGeneralizedHeisenberg` over any
  associative ring $A$, power intertwining, deformed commutator identities, commutation of the
  generalized number operator $N_f = a^\dagger a$ with all functions of the Hamiltonian, the
  generalized normal-ordering expansion of $(a^\dagger a)^n$, classical Weyl-pair reduction, and a
  faithful infinite-dimensional realization on `ℕ →₀ R` (`Module.End R (ℕ →₀ R)`) including a
  non-linear $q$-deformed benchmark witness.

## Main declarations

- `Papers.arxiv_2606_16647.iterPerm_zero`, `Papers.arxiv_2606_16647.iterPerm_natCast`,
  `Papers.arxiv_2606_16647.iterPerm_neg_natCast`: integer-power iteration laws for `f : Equiv.Perm
  α`.
- `Papers.arxiv_2606_16647.quantumOpFun`, `Papers.arxiv_2606_16647.quantumOpFunSecond`,
  `Papers.arxiv_2606_16647.charShift`, `Papers.arxiv_2606_16647.classicalCharFun`: quantum
  operator
  functions of the first and second kind and classical shift permutations.
- `Papers.arxiv_2606_16647.genStirlingSecond`, `Papers.arxiv_2606_16647.genDescFactorial`,
  `Papers.arxiv_2606_16647.quantumOpFun_pow_eq_sum_genStirlingSecond_mul_genDescFactorial`,
  `Papers.arxiv_2606_16647.quantumOpFun_nat_pow_eq_sum_genStirlingSecond_mul_genDescFactorial`:
  generalized Stirling functions of the second kind, generalized falling factorials, and the
  expansion of $([m]_f(\alpha_0))^n$.
- `Papers.arxiv_2606_16647.genBellPoly`, `Papers.arxiv_2606_16647.genBellNumber`: generalized
  Bell
  polynomial and Bell number functions and their Touchard and classical Bell specializations.
- `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.normal_ordering`,
  `Papers.arxiv_2606_16647.finsuppFuncCalc`, `Papers.arxiv_2606_16647.finsuppAnnihil`,
  `Papers.arxiv_2606_16647.finsuppCreate`,
  `Papers.arxiv_2606_16647.isGeneralizedHeisenberg_finsupp`:
  non-commutative generalized Heisenberg algebras, generalized normal ordering, and the formal
  number-state realization on `ℕ →₀ R`.

## Source correspondence

Source file: `TK_Kim_149_Mod.tex` (`arXiv:2606.16647v1`):

- `\label{1}`: `Papers.arxiv_2606_16647.quantumOpFun_addRight_one_pow_eq_sum_stirlingSecond`.
- `\label{2}`: `Papers.arxiv_2606_16647.genBellPoly_addRight_one`,
  `Papers.arxiv_2606_16647.genBellNumber_addRight_one`.
- `\label{6}`, `\label{7}`: `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.annihil_mul_hamil`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.hamil_mul_create`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.comm_annihil_create`.
- `\label{8}`: `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.annihil_mul_hamil_addRight_one`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.hamil_mul_create_addRight_one`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.comm_annihil_create_addRight_one`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.isWeylPair_addRight_one`.
- `\label{9}`: `Papers.arxiv_2606_16647.iterPerm_zero`,
  `Papers.arxiv_2606_16647.iterPerm_natCast`,
  `Papers.arxiv_2606_16647.iterPerm_neg_natCast`.
- `\label{10}` (and unnumbered lines 162, 164): `Papers.arxiv_2606_16647.quantumOpFun`,
  `Papers.arxiv_2606_16647.quantumOpFun_neg`, `Papers.arxiv_2606_16647.quantumOpFun_charShift`,
  `Papers.arxiv_2606_16647.quantumOpFun_addRight_one`.
- `\label{11}`: `Papers.arxiv_2606_16647.quantumOpFunSecond`,
  `Papers.arxiv_2606_16647.quantumOpFunSecond_eq_quantumOpFun`,
  `Papers.arxiv_2606_16647.quantumOpFunSecond_iter_eq_quantumOpFun`.
- `\label{12}`: `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.annihil_pow_mul_quantumOpFun`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.quantumOpFun_mul_create_pow`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.comm_annihil_create_pow_succ`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.comm_annihil_create_pow`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.comm_annihil_pow_succ_create`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.comm_annihil_pow_create`.
- `\label{23}`, `\label{25}` (algebraic sequence model):
  `Papers.arxiv_2606_16647.finsuppNumberOp_single`,
  `Papers.arxiv_2606_16647.finsuppFuncCalc_id_eq_numberOp_add_scalar`.
- `\label{26}` (and unnumbered line 237): `Papers.arxiv_2606_16647.genStirlingSecond`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.normal_ordering`,
  `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg.normal_ordering_addRight_one`,
  `Papers.arxiv_2606_16647.genStirlingSecond_addRight_one`.
- `\label{27}`: `Papers.arxiv_2606_16647.genStirlingSecond_zero_right`,
  `Papers.arxiv_2606_16647.genStirlingSecond_eq_zero_of_lt`.
- `\label{39}`: `Papers.arxiv_2606_16647.genDescFactorial`,
  `Papers.arxiv_2606_16647.genDescFactorial_zero`,
  `Papers.arxiv_2606_16647.genDescFactorial_succ`.
- Theorem 3.2 (lines 322–327):
  `Papers.arxiv_2606_16647.quantumOpFun_pow_eq_sum_genStirlingSecond_mul_genDescFactorial`,
  `Papers.arxiv_2606_16647.quantumOpFun_nat_pow_eq_sum_genStirlingSecond_mul_genDescFactorial`.
- `\label{42}` (and line 345): `Papers.arxiv_2606_16647.genBellPoly`,
  `Papers.arxiv_2606_16647.genBellNumber`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_16647

/-! ### Iterated characteristic permutations -/

section IterPerm

variable {α β : Type*}

/-- The zeroth integer power of a permutation `f : Equiv.Perm α` acts as the identity function. -/
theorem iterPerm_zero (f : Equiv.Perm α) : ⇑(f ^ (0 : ℤ)) = (id : α → α) := by
  ext x
  simp

/-- A non-negative integer power `f ^ (k : ℤ)` of a permutation `f : Equiv.Perm α` equals the
`k`-fold composition `(⇑f)^[k]`. -/
theorem iterPerm_natCast (f : Equiv.Perm α) (k : ℕ) : ⇑(f ^ (k : ℤ)) = (⇑f)^[k] := by
  rw [zpow_natCast, Equiv.Perm.coe_pow]

/-- A negated natural-number power `f ^ (-(k : ℤ))` of a permutation `f : Equiv.Perm α` equals the
`k`-fold composition `(⇑f⁻¹)^[k]` of the inverse permutation. -/
theorem iterPerm_neg_natCast (f : Equiv.Perm α) (k : ℕ) : ⇑(f ^ (-(k : ℤ))) = (⇑f⁻¹)^[k] := by
  rw [← inv_zpow', zpow_natCast, Equiv.Perm.coe_pow]

private lemma iterPerm_add_apply (f : Equiv.Perm α) (m n : ℤ) (x : α) :
    (f ^ (m + n)) x = (f ^ m) ((f ^ n) x) := by
  rw [zpow_add, Equiv.Perm.mul_apply]

/-- Semiconjugacy between permutations extends to all integer powers. -/
theorem semiconj_iterPerm {ψ : α → β} {f : Equiv.Perm α} {f' : Equiv.Perm β}
    (hψ : Function.Semiconj ψ f f') (k : ℤ) :
    Function.Semiconj ψ ⇑(f ^ k) ⇑(f' ^ k) := by
  have hinv : Function.Semiconj ψ ⇑f⁻¹ ⇑f'⁻¹ := fun x ↦ by
    apply f'.injective
    simpa using (hψ (f⁻¹ x)).symm
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, iterPerm_natCast, iterPerm_natCast]
    exact hψ.iterate_right n
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_add_one, iterPerm_neg_natCast, iterPerm_neg_natCast]
    exact hinv.iterate_right (n + 1)

end IterPerm

/-! ### Quantum operator functions of the first and second kind -/

section QuantumOpAddCommGroup

variable {R : Type*} [AddCommGroup R]

/-- The classical translation permutation `x ↦ x + c` associated with a shift `c : R`. -/
def charShift (c : R) : Equiv.Perm R :=
  Equiv.addRight c

/-- Definitional unfolding of `Papers.arxiv_2606_16647.charShift`. -/
theorem charShift_def (c : R) : charShift c = Equiv.addRight c :=
  rfl

/-- Evaluation of `Papers.arxiv_2606_16647.charShift` on an element `x : R`. -/
@[simp, grind =]
theorem charShift_apply (c x : R) : charShift c x = x + c :=
  rfl

/-- The quantum operator function of the first kind `[k]_f(x) = f^k(x) - x` associated with a
characteristic permutation `f : Equiv.Perm R` and integer index `k : ℤ`. -/
def quantumOpFun (f : Equiv.Perm R) (k : ℤ) (x : R) : R :=
  (f ^ k) x - x

/-- Definitional unfolding of `Papers.arxiv_2606_16647.quantumOpFun`. -/
theorem quantumOpFun_def (f : Equiv.Perm R) (k : ℤ) (x : R) :
    quantumOpFun f k x = (f ^ k) x - x :=
  rfl

/-- At `k = 0`, the quantum operator function of the first kind vanishes identically. -/
@[simp, grind =]
theorem quantumOpFun_zero (f : Equiv.Perm R) (x : R) : quantumOpFun f 0 x = 0 := by
  simp [quantumOpFun_def]

/-- At `k = 1`, `[1]_f(x) = f(x) - x`. -/
theorem quantumOpFun_one (f : Equiv.Perm R) (x : R) : quantumOpFun f 1 x = f x - x := by
  simp [quantumOpFun_def]

/-- At `k = -1`, `[-1]_f(x) = f⁻¹(x) - x`. -/
theorem quantumOpFun_neg_one (f : Equiv.Perm R) (x : R) : quantumOpFun f (-1) x = f⁻¹ x - x := by
  simp [quantumOpFun_def]

/-- Inversion symmetry `[-k]_f(x) = [k]_{f⁻¹}(x)` of the quantum operator function of the first
kind. -/
theorem quantumOpFun_neg (f : Equiv.Perm R) (k : ℤ) (x : R) :
    quantumOpFun f (-k) x = quantumOpFun f⁻¹ k x := by
  rw [quantumOpFun_def, quantumOpFun_def, inv_zpow']

/-- Cocycle additivity `[m]_f(f^n(x)) + [n]_f(x) = [m + n]_f(x)` for integer iterates. -/
theorem quantumOpFun_add_iter (f : Equiv.Perm R) (m n : ℤ) (x : R) :
    quantumOpFun f m ((f ^ n) x) + quantumOpFun f n x = quantumOpFun f (m + n) x := by
  rw [quantumOpFun_def, quantumOpFun_def, quantumOpFun_def, ← iterPerm_add_apply,
    sub_add_sub_cancel]

/-- For the translation `Equiv.addRight c`, `[k]_{x ↦ x + c}(x) = k • c` is constant in `x`. -/
@[simp, grind =]
theorem quantumOpFun_charShift (c : R) (k : ℤ) (x : R) :
    quantumOpFun (Equiv.addRight c) k x = k • c := by
  simp [quantumOpFun_def]

/-- Evaluation of `quantumOpFun` at `charShift c`. -/
@[simp, grind =]
theorem quantumOpFun_charShift_apply (c : R) (k : ℤ) (x : R) :
    quantumOpFun (charShift c) k x = k • c :=
  quantumOpFun_charShift c k x

/-- The quantum operator function of the second kind `(k)_f(x) = x - f^{-k}(x)` associated with a
characteristic permutation `f : Equiv.Perm R` and integer index `k : ℤ`. -/
def quantumOpFunSecond (f : Equiv.Perm R) (k : ℤ) (x : R) : R :=
  x - (f ^ (-k)) x

/-- Definitional unfolding of `Papers.arxiv_2606_16647.quantumOpFunSecond`. -/
theorem quantumOpFunSecond_def (f : Equiv.Perm R) (k : ℤ) (x : R) :
    quantumOpFunSecond f k x = x - (f ^ (-k)) x :=
  rfl

/-- At `k = 0`, the quantum operator function of the second kind vanishes identically. -/
@[simp, grind =]
theorem quantumOpFunSecond_zero (f : Equiv.Perm R) (x : R) : quantumOpFunSecond f 0 x = 0 := by
  simp [quantumOpFunSecond_def]

/-- At `k = 1`, `(1)_f(x) = x - f⁻¹(x)`. -/
theorem quantumOpFunSecond_one (f : Equiv.Perm R) (x : R) :
    quantumOpFunSecond f 1 x = x - f⁻¹ x := by
  simp [quantumOpFunSecond_def]

/-- Duality `(k)_f(x) = [k]_f(f^{-k}(x))` relating quantum operator functions of the second and
first kinds. -/
theorem quantumOpFunSecond_eq_quantumOpFun (f : Equiv.Perm R) (k : ℤ) (x : R) :
    quantumOpFunSecond f k x = quantumOpFun f k ((f ^ (-k)) x) := by
  rw [quantumOpFunSecond_def, quantumOpFun_def, ← iterPerm_add_apply, add_neg_cancel, zpow_zero,
    Equiv.Perm.one_apply]

/-- Evaluating `(k)_f` at `f^k(x)` recovers `[k]_f(x)`. -/
theorem quantumOpFunSecond_iter_eq_quantumOpFun (f : Equiv.Perm R) (k : ℤ) (x : R) :
    quantumOpFunSecond f k ((f ^ k) x) = quantumOpFun f k x := by
  rw [quantumOpFunSecond_eq_quantumOpFun, ← iterPerm_add_apply, neg_add_cancel, zpow_zero,
    Equiv.Perm.one_apply]

/-- Difference identity `[m]_f(α₀) - [m - k]_f(α₀) = (k)_f(f^m(α₀))` connecting shifted first-kind
quantum operator functions to the second-kind function at `f^m(α₀)`. -/
theorem quantumOpFun_sub_quantumOpFun_sub (f : Equiv.Perm R) (α₀ : R) (m k : ℤ) :
    quantumOpFun f m α₀ - quantumOpFun f (m - k) α₀ = quantumOpFunSecond f k ((f ^ m) α₀) := by
  rw [quantumOpFun_def, quantumOpFun_def, quantumOpFunSecond_def, sub_sub_sub_cancel_right,
    ← iterPerm_add_apply, neg_add_eq_sub]

/-- For the translation `Equiv.addRight c`, `(k)_{x ↦ x + c}(x) = k • c` is constant in `x`. -/
@[simp, grind =]
theorem quantumOpFunSecond_charShift (c : R) (k : ℤ) (x : R) :
    quantumOpFunSecond (Equiv.addRight c) k x = k • c := by
  simp [quantumOpFunSecond_def, sub_add_cancel_left]

/-- Evaluation of `quantumOpFunSecond` at `charShift c`. -/
@[simp, grind =]
theorem quantumOpFunSecond_charShift_apply (c : R) (k : ℤ) (x : R) :
    quantumOpFunSecond (charShift c) k x = k • c :=
  quantumOpFunSecond_charShift c k x

/-- Compatibility of `quantumOpFun` with an additive group homomorphism semiconjugating `f` to
`f'`. -/
theorem map_quantumOpFun {S F : Type*} [AddCommGroup S] [FunLike F R S] [AddMonoidHomClass F R S]
    (ψ : F) {f : Equiv.Perm R} {f' : Equiv.Perm S} (hψ : Function.Semiconj ψ f f') (k : ℤ)
    (x : R) :
    ψ (quantumOpFun f k x) = quantumOpFun f' k (ψ x) := by
  rw [quantumOpFun_def, quantumOpFun_def, map_sub, semiconj_iterPerm hψ k x]

/-- Compatibility of `quantumOpFunSecond` with an additive group homomorphism semiconjugating `f`
to `f'`. -/
theorem map_quantumOpFunSecond {S F : Type*} [AddCommGroup S] [FunLike F R S]
    [AddMonoidHomClass F R S] (ψ : F) {f : Equiv.Perm R} {f' : Equiv.Perm S}
    (hψ : Function.Semiconj ψ f f') (k : ℤ) (x : R) :
    ψ (quantumOpFunSecond f k x) = quantumOpFunSecond f' k (ψ x) := by
  rw [quantumOpFunSecond_def, quantumOpFunSecond_def, map_sub, semiconj_iterPerm hψ (-k) x]

end QuantumOpAddCommGroup

section QuantumOpRing

variable {R : Type*} [Ring R]

/-- The classical unit-shift characteristic permutation `x ↦ x + 1` of the standard
Heisenberg–Weyl algebra. -/
def classicalCharFun : Equiv.Perm R :=
  Equiv.addRight 1

/-- Definitional unfolding of `Papers.arxiv_2606_16647.classicalCharFun`. -/
theorem classicalCharFun_def : (classicalCharFun : Equiv.Perm R) = Equiv.addRight 1 :=
  rfl

/-- Evaluation of `Papers.arxiv_2606_16647.classicalCharFun` on an element `x : R`. -/
@[simp, grind =]
theorem classicalCharFun_apply (x : R) : classicalCharFun x = x + 1 :=
  rfl

/-- For `f = Equiv.addRight 1`, `[k]_f(x) = k` in any ring `R`. -/
@[grind =]
theorem quantumOpFun_addRight_one (k : ℤ) (x : R) :
    quantumOpFun (Equiv.addRight (1 : R)) k x = (k : R) := by
  rw [quantumOpFun_charShift, zsmul_one]

/-- Evaluation of `quantumOpFun` at `classicalCharFun`. -/
@[simp, grind =]
theorem quantumOpFun_classicalCharFun (k : ℤ) (x : R) :
    quantumOpFun classicalCharFun k x = (k : R) :=
  quantumOpFun_addRight_one k x

/-- For `f = Equiv.addRight 1`, `(k)_f(x) = k` in any ring `R`. -/
@[grind =]
theorem quantumOpFunSecond_addRight_one (k : ℤ) (x : R) :
    quantumOpFunSecond (Equiv.addRight (1 : R)) k x = (k : R) := by
  rw [quantumOpFunSecond_charShift, zsmul_one]

/-- Evaluation of `quantumOpFunSecond` at `classicalCharFun`. -/
@[simp, grind =]
theorem quantumOpFunSecond_classicalCharFun (k : ℤ) (x : R) :
    quantumOpFunSecond classicalCharFun k x = (k : R) :=
  quantumOpFunSecond_addRight_one k x

end QuantumOpRing

/-! ### Generalized Stirling functions, falling factorials, and Bell polynomial functions -/

section CombinatorialOperators

variable {R : Type*} [CommRing R]

/-- The generalized Stirling function of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_f : R \to R$
associated with a characteristic permutation `f : Equiv.Perm R`, defined by the normal-ordering
triangular recurrence with weights `(k + 1)_f(x)`. -/
def genStirlingSecond (f : Equiv.Perm R) : ℕ → ℕ → (R → R)
  | 0, 0 => fun _ ↦ 1
  | 0, _ + 1 => fun _ ↦ 0
  | _ + 1, 0 => fun _ ↦ 0
  | n + 1, k + 1 => fun x ↦
      genStirlingSecond f n k x +
        quantumOpFunSecond f ((k + 1 : ℕ) : ℤ) x * genStirlingSecond f n (k + 1) x

/-- Definitional pattern-matching unfolding of `Papers.arxiv_2606_16647.genStirlingSecond`. -/
theorem genStirlingSecond_def (f : Equiv.Perm R) (n k : ℕ) (x : R) :
    genStirlingSecond f n k x =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | m + 1, l + 1 =>
          genStirlingSecond f m l x +
            quantumOpFunSecond f ((l + 1 : ℕ) : ℤ) x * genStirlingSecond f m (l + 1) x := by
  cases n <;> cases k <;> rfl

/-- Base evaluation $\genfrac{\{}{\}}{0pt}{}{0}{0}_f(x) = 1$. -/
theorem genStirlingSecond_zero_zero (f : Equiv.Perm R) (x : R) :
    genStirlingSecond f 0 0 x = 1 :=
  rfl

/-- Boundary vanishing $\genfrac{\{}{\}}{0pt}{}{0}{k + 1}_f(x) = 0$. -/
@[simp, grind =]
theorem genStirlingSecond_zero_succ (f : Equiv.Perm R) (k : ℕ) (x : R) :
    genStirlingSecond f 0 (k + 1) x = 0 :=
  rfl

/-- Boundary vanishing $\genfrac{\{}{\}}{0pt}{}{n + 1}{0}_f(x) = 0$. -/
@[simp, grind =]
theorem genStirlingSecond_succ_zero (f : Equiv.Perm R) (n : ℕ) (x : R) :
    genStirlingSecond f (n + 1) 0 x = 0 :=
  rfl

/-- Triangular recurrence for $\genfrac{\{}{\}}{0pt}{}{n + 1}{k + 1}_f(x)$. -/
theorem genStirlingSecond_succ_succ (f : Equiv.Perm R) (n k : ℕ) (x : R) :
    genStirlingSecond f (n + 1) (k + 1) x =
      genStirlingSecond f n k x +
        quantumOpFunSecond f ((k + 1 : ℕ) : ℤ) x * genStirlingSecond f n (k + 1) x :=
  rfl

/-- Kronecker-delta evaluation $\genfrac{\{}{\}}{0pt}{}{n}{0}_f(x) = \delta_{n, 0}$. -/
theorem genStirlingSecond_zero_right (f : Equiv.Perm R) (n : ℕ) (x : R) :
    genStirlingSecond f n 0 x = if n = 0 then 1 else 0 := by
  cases n <;> rfl

/-- Above-diagonal vanishing: $\genfrac{\{}{\}}{0pt}{}{n}{k}_f(x) = 0$ whenever `n < k`. -/
theorem genStirlingSecond_eq_zero_of_lt (f : Equiv.Perm R) {n k : ℕ} (h : n < k) (x : R) :
    genStirlingSecond f n k x = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' h
    exact genStirlingSecond_zero_succ f k' x
  | succ n ih =>
    cases k with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ k =>
      rw [genStirlingSecond_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
        ih (Nat.lt_succ_of_lt (Nat.lt_of_succ_lt_succ h)), mul_zero, add_zero]

/-- Diagonal evaluation $\genfrac{\{}{\}}{0pt}{}{n}{n}_f(x) = 1$ for every `n : ℕ`. -/
@[simp, grind =]
theorem genStirlingSecond_self (f : Equiv.Perm R) (n : ℕ) (x : R) :
    genStirlingSecond f n n x = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [genStirlingSecond_succ_succ, ih, genStirlingSecond_eq_zero_of_lt f (Nat.lt_succ_self n),
      mul_zero, add_zero]

/-- Low-order evaluation $\genfrac{\{}{\}}{0pt}{}{1}{1}_f(x) = 1$. -/
theorem genStirlingSecond_one_one (f : Equiv.Perm R) (x : R) :
    genStirlingSecond f 1 1 x = 1 :=
  genStirlingSecond_self f 1 x

/-- Low-order evaluation $\genfrac{\{}{\}}{0pt}{}{2}{1}_f(x) = (1)_f(x)$. -/
theorem genStirlingSecond_two_one (f : Equiv.Perm R) (x : R) :
    genStirlingSecond f 2 1 x = quantumOpFunSecond f 1 x := by
  rw [genStirlingSecond_succ_succ, genStirlingSecond_succ_zero, genStirlingSecond_self]
  simp

/-- Low-order evaluation $\genfrac{\{}{\}}{0pt}{}{3}{1}_f(x) = ((1)_f(x))^2$. -/
theorem genStirlingSecond_three_one (f : Equiv.Perm R) (x : R) :
    genStirlingSecond f 3 1 x = quantumOpFunSecond f 1 x ^ 2 := by
  rw [genStirlingSecond_succ_succ, genStirlingSecond_succ_zero, genStirlingSecond_two_one]
  simp [sq]

/-- Low-order evaluation $\genfrac{\{}{\}}{0pt}{}{3}{2}_f(x) = (1)_f(x) + (2)_f(x)$. -/
theorem genStirlingSecond_three_two (f : Equiv.Perm R) (x : R) :
    genStirlingSecond f 3 2 x = quantumOpFunSecond f 1 x + quantumOpFunSecond f 2 x := by
  rw [genStirlingSecond_succ_succ, genStirlingSecond_two_one, genStirlingSecond_self]
  simp

/-- Compatibility of `genStirlingSecond` with a ring homomorphism semiconjugating `f` to `f'`. -/
theorem map_genStirlingSecond {S : Type*} [CommRing S] (ψ : R →+* S) {f : Equiv.Perm R}
    {f' : Equiv.Perm S} (hψ : Function.Semiconj ψ f f') (n k : ℕ) (x : R) :
    ψ (genStirlingSecond f n k x) = genStirlingSecond f' n k (ψ x) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [genStirlingSecond_succ_succ, genStirlingSecond_succ_succ, map_add, map_mul, ih k,
        ih (k + 1), map_quantumOpFunSecond ψ hψ]

/-- For `f = Equiv.addRight c`, $\genfrac{\{}{\}}{0pt}{}{n}{k}_f(x) = c^{n - k}
\genfrac{\{}{\}}{0pt}{}{n}{k}$ is independent of `x`. -/
theorem genStirlingSecond_addRight (c : R) (n k : ℕ) (x : R) :
    genStirlingSecond (Equiv.addRight c) n k x = c ^ (n - k) * (Nat.stirlingSecond n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_or_ge n k with hlt | hle
      · rw [genStirlingSecond_eq_zero_of_lt _ (Nat.succ_lt_succ hlt),
          Nat.stirlingSecond_eq_zero_of_lt (Nat.succ_lt_succ hlt), Nat.cast_zero, mul_zero]
      · rw [genStirlingSecond_succ_succ, ih k, ih (k + 1), quantumOpFunSecond_charShift,
          Nat.stirlingSecond_succ_succ, Nat.add_sub_add_right]
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self k)]
        · have hsub : n - k = n - (k + 1) + 1 := by omega
          rw [hsub, pow_succ, zsmul_eq_mul]
          push_cast
          ring

/-- For the classical shift `f = Equiv.addRight 1`, $\genfrac{\{}{\}}{0pt}{}{n}{k}_f(x)$ reduces to
the classical Stirling number of the second kind `(Nat.stirlingSecond n k : R)`. -/
@[simp, grind =]
theorem genStirlingSecond_addRight_one (n k : ℕ) (x : R) :
    genStirlingSecond (Equiv.addRight (1 : R)) n k x = (Nat.stirlingSecond n k : R) := by
  rw [genStirlingSecond_addRight, one_pow, one_mul]

/-- Evaluation of `genStirlingSecond` at `classicalCharFun`. -/
@[simp, grind =]
theorem genStirlingSecond_classicalCharFun (n k : ℕ) (x : R) :
    genStirlingSecond classicalCharFun n k x = (Nat.stirlingSecond n k : R) :=
  genStirlingSecond_addRight_one n k x

/-- The generalized falling factorial
$([m]_f(\alpha_0))_l = \prod_{j = 0}^{l - 1} [m - j]_f(\alpha_0)$ associated with a characteristic
permutation `f : Equiv.Perm R`, base point `α₀ : R`, integer argument `m : ℤ`, and length
`l : ℕ`. -/
def genDescFactorial (f : Equiv.Perm R) (α₀ : R) (m : ℤ) (l : ℕ) : R :=
  ∏ j ∈ Finset.range l, quantumOpFun f (m - j) α₀

/-- Definitional unfolding of `Papers.arxiv_2606_16647.genDescFactorial`. -/
theorem genDescFactorial_def (f : Equiv.Perm R) (α₀ : R) (m : ℤ) (l : ℕ) :
    genDescFactorial f α₀ m l = ∏ j ∈ Finset.range l, quantumOpFun f (m - j) α₀ :=
  rfl

/-- Empty-product base case $([m]_f(\alpha_0))_0 = 1$. -/
@[simp, grind =]
theorem genDescFactorial_zero (f : Equiv.Perm R) (α₀ : R) (m : ℤ) :
    genDescFactorial f α₀ m 0 = 1 := by
  simp [genDescFactorial_def]

/-- Right-factor step
$([m]_f(\alpha_0))_{l + 1} = ([m]_f(\alpha_0))_l \cdot [m - l]_f(\alpha_0)$. -/
theorem genDescFactorial_succ (f : Equiv.Perm R) (α₀ : R) (m : ℤ) (l : ℕ) :
    genDescFactorial f α₀ m (l + 1) = genDescFactorial f α₀ m l * quantumOpFun f (m - l) α₀ := by
  rw [genDescFactorial_def, genDescFactorial_def, Finset.prod_range_succ]

/-- Left-factor step $([m]_f(\alpha_0))_{l + 1} = [m]_f(\alpha_0) \cdot ([m - 1]_f(\alpha_0))_l$. -/
theorem genDescFactorial_succ_left (f : Equiv.Perm R) (α₀ : R) (m : ℤ) (l : ℕ) :
    genDescFactorial f α₀ m (l + 1) =
      quantumOpFun f m α₀ * genDescFactorial f α₀ (m - 1) l := by
  rw [genDescFactorial_def, genDescFactorial_def, Finset.prod_range_succ', Nat.cast_zero, sub_zero,
    mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  ring_nf

/-- Degree-one evaluation $([m]_f(\alpha_0))_1 = [m]_f(\alpha_0)$. -/
@[simp, grind =]
theorem genDescFactorial_one (f : Equiv.Perm R) (α₀ : R) (m : ℤ) :
    genDescFactorial f α₀ m 1 = quantumOpFun f m α₀ := by
  rw [genDescFactorial_succ, genDescFactorial_zero, Nat.cast_zero, sub_zero, one_mul]

/-- For natural numbers `m < l`, $([m]_f(\alpha_0))_l = 0$ because the `j = m` factor is
`[0]_f(α₀) = 0`. -/
theorem genDescFactorial_nat_eq_zero_of_lt (f : Equiv.Perm R) (α₀ : R) {m l : ℕ} (h : m < l) :
    genDescFactorial f α₀ (m : ℤ) l = 0 := by
  rw [genDescFactorial_def]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)

/-- Compatibility of `genDescFactorial` with a ring homomorphism semiconjugating `f` to `f'`. -/
theorem map_genDescFactorial {S : Type*} [CommRing S] (ψ : R →+* S) {f : Equiv.Perm R}
    {f' : Equiv.Perm S} (hψ : Function.Semiconj ψ f f') (α₀ : R) (m : ℤ) (l : ℕ) :
    ψ (genDescFactorial f α₀ m l) = genDescFactorial f' (ψ α₀) m l := by
  rw [genDescFactorial_def, genDescFactorial_def, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ map_quantumOpFun ψ hψ (m - j) α₀

/-- For `f = Equiv.addRight c`, `genDescFactorial` equals $c^l (m)_l$ evaluated via
`descPochhammer`. -/
theorem genDescFactorial_addRight (c α₀ : R) (m : ℤ) (l : ℕ) :
    genDescFactorial (Equiv.addRight c) α₀ m l = c ^ l * (descPochhammer R l).eval (m : R) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [genDescFactorial_succ, ih, quantumOpFun_charShift, descPochhammer_succ_eval, zsmul_eq_mul,
      Int.cast_sub, Int.cast_natCast, pow_succ]
    ring

/-- For `f = Equiv.addRight 1`, `genDescFactorial` at `m : ℤ` coincides with `(descPochhammer R l)`
evaluated at `(m : R)`. -/
theorem genDescFactorial_addRight_one_int (α₀ : R) (m : ℤ) (l : ℕ) :
    genDescFactorial (Equiv.addRight (1 : R)) α₀ m l = (descPochhammer R l).eval (m : R) := by
  rw [genDescFactorial_addRight, one_pow, one_mul]

/-- For `f = Equiv.addRight 1` and `m : ℕ`, `genDescFactorial` reduces to `(m.descFactorial l : R)`.
-/
theorem genDescFactorial_addRight_one_nat (α₀ : R) (m l : ℕ) :
    genDescFactorial (Equiv.addRight (1 : R)) α₀ (m : ℤ) l = (m.descFactorial l : R) := by
  rw [genDescFactorial_addRight_one_int, Int.cast_natCast, descPochhammer_eval_eq_descFactorial]

/-- Generalized Stirling expansion of powers of quantum operator functions into generalized falling
factorials: for every `f : Equiv.Perm R`, `α₀ : R`, `m : ℤ`, and `n : ℕ`,
$$([m]_f(\alpha_0))^n =
  \sum_{l = 0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{l}_f(f^m(\alpha_0)) \, ([m]_f(\alpha_0))_l.$$ -/
theorem quantumOpFun_pow_eq_sum_genStirlingSecond_mul_genDescFactorial
    (f : Equiv.Perm R) (α₀ : R) (m : ℤ) (n : ℕ) :
    quantumOpFun f m α₀ ^ n =
      ∑ l ∈ Finset.range (n + 1),
        genStirlingSecond f n l ((f ^ m) α₀) * genDescFactorial f α₀ m l := by
  induction n with
  | zero => simp
  | succ n ih =>
    set αm : R := (f ^ m) α₀
    have hstep (l : ℕ) :
        genDescFactorial f α₀ m l * quantumOpFun f m α₀ =
          genDescFactorial f α₀ m (l + 1) +
            quantumOpFunSecond f (l : ℤ) αm * genDescFactorial f α₀ m l := by
      have hq : quantumOpFun f m α₀ = quantumOpFun f (m - l) α₀ + quantumOpFunSecond f (l : ℤ) αm :=
        sub_eq_iff_eq_add'.mp (quantumOpFun_sub_quantumOpFun_sub f α₀ m l)
      rw [genDescFactorial_succ, hq]
      ring
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [mul_assoc, hstep, mul_add, Finset.sum_add_distrib]
    have hfirst :
        ∑ l ∈ Finset.range (n + 1),
            genStirlingSecond f n l αm * genDescFactorial f α₀ m (l + 1) =
          ∑ k ∈ Finset.range (n + 1),
            genStirlingSecond f n k αm * genDescFactorial f α₀ m (k + 1) := rfl
    have hsecond :
        ∑ l ∈ Finset.range (n + 1),
            genStirlingSecond f n l αm *
              (quantumOpFunSecond f (l : ℤ) αm * genDescFactorial f α₀ m l) =
          ∑ k ∈ Finset.range (n + 1),
            (quantumOpFunSecond f ((k + 1 : ℕ) : ℤ) αm * genStirlingSecond f n (k + 1) αm) *
              genDescFactorial f α₀ m (k + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, quantumOpFunSecond_zero, zero_mul, mul_zero, add_zero]
      rw [Finset.sum_range_succ]
      have htop :
          (quantumOpFunSecond f ((n + 1 : ℕ) : ℤ) αm * genStirlingSecond f n (n + 1) αm) *
            genDescFactorial f α₀ m (n + 1) = 0 := by
        rw [genStirlingSecond_eq_zero_of_lt f (Nat.lt_succ_self n), mul_zero, zero_mul]
      rw [htop, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfirst, hsecond, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1)]
    simp only [genStirlingSecond_succ_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [genStirlingSecond_succ_succ, add_mul]

/-- Natural-number index form of
`Papers.arxiv_2606_16647.quantumOpFun_pow_eq_sum_genStirlingSecond_mul_genDescFactorial`: for
every
`f : Equiv.Perm R`, `α₀ : R`, and `m n : ℕ`,
$$([m]_f(\alpha_0))^n =
  \sum_{l = 0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{l}_f(f^m(\alpha_0)) \, ([m]_f(\alpha_0))_l.$$ -/
theorem quantumOpFun_nat_pow_eq_sum_genStirlingSecond_mul_genDescFactorial
    (f : Equiv.Perm R) (α₀ : R) (m n : ℕ) :
    quantumOpFun f (m : ℤ) α₀ ^ n =
      ∑ l ∈ Finset.range (n + 1),
        genStirlingSecond f n l ((f ^ (m : ℤ)) α₀) * genDescFactorial f α₀ (m : ℤ) l :=
  quantumOpFun_pow_eq_sum_genStirlingSecond_mul_genDescFactorial f α₀ (m : ℤ) n

/-- Specializing `quantumOpFun_pow_eq_sum_genStirlingSecond_mul_genDescFactorial` to
`f = Equiv.addRight 1` recovers the classical Stirling falling-factorial expansion of `(m : R) ^ n`
(matching `TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval`). -/
theorem quantumOpFun_addRight_one_pow_eq_sum_stirlingSecond (α₀ : R) (m : ℤ) (n : ℕ) :
    quantumOpFun (Equiv.addRight (1 : R)) m α₀ ^ n =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n l : R) * (descPochhammer R l).eval (m : R) ∧
    (m : R) ^ n =
      ∑ l ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n l : R) * (descPochhammer R l).eval (m : R) := by
  refine ⟨?_, TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval n (m : R)⟩
  rw [quantumOpFun_pow_eq_sum_genStirlingSecond_mul_genDescFactorial]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [genStirlingSecond_addRight_one, genDescFactorial_addRight_one_int]

/-- The generalized Bell polynomial function
$\phi_{n, f}(x)(h) = \sum_{l = 0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{l}_f(h) \, x^l$ associated with a
characteristic permutation `f : Equiv.Perm R`. -/
def genBellPoly (f : Equiv.Perm R) (n : ℕ) (x h : R) : R :=
  ∑ l ∈ Finset.range (n + 1), genStirlingSecond f n l h * x ^ l

/-- Definitional unfolding of `Papers.arxiv_2606_16647.genBellPoly`. -/
theorem genBellPoly_def (f : Equiv.Perm R) (n : ℕ) (x h : R) :
    genBellPoly f n x h = ∑ l ∈ Finset.range (n + 1), genStirlingSecond f n l h * x ^ l :=
  rfl

/-- The generalized Bell number function $\phi_{n, f}(h) = \phi_{n, f}(1)(h)$ associated with a
characteristic permutation `f : Equiv.Perm R`. -/
def genBellNumber (f : Equiv.Perm R) (n : ℕ) (h : R) : R :=
  genBellPoly f n 1 h

/-- Definitional unfolding of `Papers.arxiv_2606_16647.genBellNumber`. -/
theorem genBellNumber_def (f : Equiv.Perm R) (n : ℕ) (h : R) :
    genBellNumber f n h = genBellPoly f n 1 h :=
  rfl

/-- Row-sum expression $\phi_{n, f}(h) = \sum_{l = 0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{l}_f(h)$ for
`genBellNumber`. -/
theorem genBellNumber_eq_sum (f : Equiv.Perm R) (n : ℕ) (h : R) :
    genBellNumber f n h = ∑ l ∈ Finset.range (n + 1), genStirlingSecond f n l h := by
  simp [genBellNumber_def, genBellPoly_def]

/-- Degree-zero evaluation $\phi_{0, f}(x)(h) = 1$. -/
@[simp, grind =]
theorem genBellPoly_zero (f : Equiv.Perm R) (x h : R) : genBellPoly f 0 x h = 1 := by
  simp [genBellPoly_def]

/-- Degree-zero evaluation $\phi_{0, f}(h) = 1$. -/
@[simp, grind =]
theorem genBellNumber_zero (f : Equiv.Perm R) (h : R) : genBellNumber f 0 h = 1 := by
  simp [genBellNumber_def]

/-- Degree-one evaluation $\phi_{1, f}(x)(h) = x$, independent of `h`. -/
@[simp, grind =]
theorem genBellPoly_one_deg (f : Equiv.Perm R) (x h : R) : genBellPoly f 1 x h = x := by
  rw [genBellPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Degree-one evaluation $\phi_{1, f}(h) = 1$, independent of `h`. -/
@[simp, grind =]
theorem genBellNumber_one (f : Equiv.Perm R) (h : R) : genBellNumber f 1 h = 1 := by
  simp [genBellNumber_def]

/-- Degree-two evaluation $\phi_{2, f}(x)(h) = (1)_f(h) \, x + x^2$. -/
theorem genBellPoly_two (f : Equiv.Perm R) (x h : R) :
    genBellPoly f 2 x h = quantumOpFunSecond f 1 h * x + x ^ 2 := by
  rw [genBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    genStirlingSecond_succ_zero, genStirlingSecond_two_one, genStirlingSecond_self]
  ring

/-- Degree-two evaluation $\phi_{2, f}(h) = (1)_f(h) + 1$. -/
theorem genBellNumber_two (f : Equiv.Perm R) (h : R) :
    genBellNumber f 2 h = quantumOpFunSecond f 1 h + 1 := by
  rw [genBellNumber_def, genBellPoly_two]
  ring

/-- Degree-three evaluation
$\phi_{3, f}(x)(h) = ((1)_f(h))^2 x + ((1)_f(h) + (2)_f(h)) x^2 + x^3$. -/
theorem genBellPoly_three (f : Equiv.Perm R) (x h : R) :
    genBellPoly f 3 x h =
      quantumOpFunSecond f 1 h ^ 2 * x +
        (quantumOpFunSecond f 1 h + quantumOpFunSecond f 2 h) * x ^ 2 + x ^ 3 := by
  rw [genBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, genStirlingSecond_succ_zero, genStirlingSecond_three_one,
    genStirlingSecond_three_two, genStirlingSecond_self]
  ring

/-- Compatibility of `genBellPoly` with a ring homomorphism semiconjugating `f` to `f'`. -/
theorem map_genBellPoly {S : Type*} [CommRing S] (ψ : R →+* S) {f : Equiv.Perm R}
    {f' : Equiv.Perm S} (hψ : Function.Semiconj ψ f f') (n : ℕ) (x h : R) :
    ψ (genBellPoly f n x h) = genBellPoly f' n (ψ x) (ψ h) := by
  rw [genBellPoly_def, genBellPoly_def, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, map_pow, map_genStirlingSecond ψ hψ]

/-- Compatibility of `genBellNumber` with a ring homomorphism semiconjugating `f` to `f'`. -/
theorem map_genBellNumber {S : Type*} [CommRing S] (ψ : R →+* S) {f : Equiv.Perm R}
    {f' : Equiv.Perm S} (hψ : Function.Semiconj ψ f f') (n : ℕ) (h : R) :
    ψ (genBellNumber f n h) = genBellNumber f' n (ψ h) := by
  simpa [genBellNumber_def] using map_genBellPoly ψ hψ n 1 h

/-- For `f = Equiv.addRight c`, $\phi_{n, f}(x)(h) = \sum_{l = 0}^{n} c^{n - l}
\genfrac{\{}{\}}{0pt}{}{n}{l} x^l$ is independent of `h`. -/
theorem genBellPoly_addRight (c : R) (n : ℕ) (x h : R) :
    genBellPoly (Equiv.addRight c) n x h =
      ∑ l ∈ Finset.range (n + 1), c ^ (n - l) * (Nat.stirlingSecond n l : R) * x ^ l := by
  rw [genBellPoly_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [genStirlingSecond_addRight]

/-- For `f = Equiv.addRight 1`, $\phi_{n, f}(x)(h)$ coincides with the classical Touchard Bell
polynomial `Combinatorics.touchardBellPoly n x`. -/
@[simp, grind =]
theorem genBellPoly_addRight_one (n : ℕ) (x h : R) :
    genBellPoly (Equiv.addRight (1 : R)) n x h = Combinatorics.touchardBellPoly n x := by
  rw [genBellPoly_def, Combinatorics.touchardBellPoly_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [genStirlingSecond_addRight_one]

/-- Evaluation of `genBellPoly` at `classicalCharFun`. -/
@[simp, grind =]
theorem genBellPoly_classicalCharFun (n : ℕ) (x h : R) :
    genBellPoly classicalCharFun n x h = Combinatorics.touchardBellPoly n x :=
  genBellPoly_addRight_one n x h

/-- For `f = Equiv.addRight 1`, $\phi_{n, f}(h)$ equals the classical Bell number
`(Nat.bell n : R)`. -/
@[simp, grind =]
theorem genBellNumber_addRight_one (n : ℕ) (h : R) :
    genBellNumber (Equiv.addRight (1 : R)) n h = (Nat.bell n : R) := by
  rw [genBellNumber_def, genBellPoly_addRight_one, Combinatorics.touchardBellPoly_def,
    Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [one_pow, mul_one]

/-- Evaluation of `genBellNumber` at `classicalCharFun`. -/
@[simp, grind =]
theorem genBellNumber_classicalCharFun (n : ℕ) (h : R) :
    genBellNumber classicalCharFun n h = (Nat.bell n : R) :=
  genBellNumber_addRight_one n h

end CombinatorialOperators

/-! ### Non-commutative generalized Heisenberg algebra and normal ordering -/

section GeneralizedHeisenbergAlgebra

variable {R A B : Type*} [CommRing R] [Ring A] [Ring B]

/-- Elements `a`, `aDag` together with a functional calculus ring homomorphism
`φ : (R → R) →+* A` form a generalized Heisenberg algebra in an associative ring `A` with
characteristic permutation `f : Equiv.Perm R` if `a * φ g = φ (g ∘ f) * a` and
`φ g * aDag = aDag * φ (g ∘ f)` for every `g : R → R`, and `a * aDag - aDag * a = φ f - φ id`. -/
def IsGeneralizedHeisenberg (f : Equiv.Perm R) (φ : (R → R) →+* A) (a aDag : A) : Prop :=
  (∀ g : R → R, a * φ g = φ (g ∘ f) * a) ∧
    (∀ g : R → R, φ g * aDag = aDag * φ (g ∘ f)) ∧
    a * aDag - aDag * a = φ f - φ id

/-- Definitional equality for `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg`. -/
theorem isGeneralizedHeisenberg_def (f : Equiv.Perm R) (φ : (R → R) →+* A) (a aDag : A) :
    IsGeneralizedHeisenberg f φ a aDag =
      ((∀ g : R → R, a * φ g = φ (g ∘ f) * a) ∧
        (∀ g : R → R, φ g * aDag = aDag * φ (g ∘ f)) ∧
        a * aDag - aDag * a = φ f - φ id) :=
  rfl

/-- Logical equivalence unfolding `Papers.arxiv_2606_16647.IsGeneralizedHeisenberg`. -/
@[grind =]
theorem isGeneralizedHeisenberg_iff {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A} :
    IsGeneralizedHeisenberg f φ a aDag ↔
      (∀ g : R → R, a * φ g = φ (g ∘ f) * a) ∧
        (∀ g : R → R, φ g * aDag = aDag * φ (g ∘ f)) ∧
        a * aDag - aDag * a = φ f - φ id :=
  Iff.rfl

namespace IsGeneralizedHeisenberg

/-- Annihilation intertwining law `a * φ g = φ (g ∘ f) * a` for any `g : R → R`. -/
theorem annihil_mul_func {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (g : R → R) :
    a * φ g = φ (g ∘ f) * a :=
  h.1 g

/-- Creation intertwining law `φ g * aDag = aDag * φ (g ∘ f)` for any `g : R → R`. -/
theorem func_mul_create {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (g : R → R) :
    φ g * aDag = aDag * φ (g ∘ f) :=
  h.2.1 g

/-- Deformed commutator `[a, aDag] = φ f - φ id` in a generalized Heisenberg algebra. -/
theorem comm_annihil_create {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) :
    a * aDag - aDag * a = φ f - φ id :=
  h.2.2

/-- Pushforward of `IsGeneralizedHeisenberg` along any unital ring homomorphism `ψ : A →+* B`. -/
theorem map {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (ψ : A →+* B) (h : IsGeneralizedHeisenberg f φ a aDag) :
    IsGeneralizedHeisenberg f (ψ.comp φ) (ψ a) (ψ aDag) := by
  refine ⟨fun g ↦ ?_, fun g ↦ ?_, ?_⟩
  · simpa only [RingHom.comp_apply, ← map_mul] using congrArg ψ (h.annihil_mul_func g)
  · simpa only [RingHom.comp_apply, ← map_mul] using congrArg ψ (h.func_mul_create g)
  · simpa only [RingHom.comp_apply, ← map_mul, ← map_sub] using congrArg ψ h.comm_annihil_create

/-- Equivalence of `IsGeneralizedHeisenberg` under an injective ring homomorphism `ψ : A →+* B`. -/
theorem map_iff {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A} {ψ : A →+* B}
    (hψ : Function.Injective ψ) :
    IsGeneralizedHeisenberg f (ψ.comp φ) (ψ a) (ψ aDag) ↔
      IsGeneralizedHeisenberg f φ a aDag := by
  refine ⟨fun h ↦ ⟨fun g ↦ hψ ?_, fun g ↦ hψ ?_, hψ ?_⟩, fun h ↦ h.map ψ⟩
  · simpa only [RingHom.comp_apply, map_mul] using h.annihil_mul_func g
  · simpa only [RingHom.comp_apply, map_mul] using h.func_mul_create g
  · simpa only [RingHom.comp_apply, map_mul, map_sub] using h.comm_annihil_create

/-- Hamiltonian annihilation relation `a * φ id = φ f * a` for `H = φ id`. -/
theorem annihil_mul_hamil {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) :
    a * φ id = φ f * a :=
  h.annihil_mul_func id

/-- Hamiltonian creation relation `φ id * aDag = aDag * φ f` for `H = φ id`. -/
theorem hamil_mul_create {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) :
    φ id * aDag = aDag * φ f :=
  h.func_mul_create id

/-- Reformulation of `[a, aDag]` in terms of `[1]_f`: `a * aDag - aDag * a = φ (quantumOpFun f 1)`.
-/
theorem comm_eq_quantumOpFun_one {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) :
    a * aDag - aDag * a = φ (quantumOpFun f 1) := by
  have hfun : quantumOpFun f 1 = (⇑f : R → R) - id := by
    ext x
    exact quantumOpFun_one f x
  rw [hfun, map_sub, h.comm_annihil_create]

/-- Normal-ordered product `a * aDag = aDag * a + φ (quantumOpFun f 1)`. -/
theorem annihil_mul_create_eq {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) :
    a * aDag = aDag * a + φ (quantumOpFun f 1) :=
  sub_eq_iff_eq_add'.mp h.comm_eq_quantumOpFun_one

/-- Classical `f = Equiv.addRight 1` specialization of `a * H`: `a * φ id = φ id * a + a`. -/
theorem annihil_mul_hamil_addRight_one {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg (Equiv.addRight (1 : R)) φ a aDag) :
    a * φ id = φ id * a + a := by
  have hf : (⇑(Equiv.addRight (1 : R)) : R → R) = id + 1 := by ext x; simp
  rw [h.annihil_mul_hamil, hf, map_add, map_one, add_mul, one_mul]

/-- Classical `f = Equiv.addRight 1` specialization of `H * aDag`:
`φ id * aDag = aDag * φ id + aDag`. -/
theorem hamil_mul_create_addRight_one {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg (Equiv.addRight (1 : R)) φ a aDag) :
    φ id * aDag = aDag * φ id + aDag := by
  have hf : (⇑(Equiv.addRight (1 : R)) : R → R) = id + 1 := by ext x; simp
  rw [h.hamil_mul_create, hf, map_add, map_one, mul_add, mul_one]

/-- Classical `f = Equiv.addRight 1` canonical commutation relation `a * aDag - aDag * a = 1`. -/
theorem comm_annihil_create_addRight_one {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg (Equiv.addRight (1 : R)) φ a aDag) :
    a * aDag - aDag * a = 1 := by
  have hf : (⇑(Equiv.addRight (1 : R)) : R → R) = id + 1 := by ext x; simp
  rw [h.comm_annihil_create, hf, map_add, map_one, add_sub_cancel_left]

/-- For `f = Equiv.addRight 1`, `(aDag, a)` forms a one-mode Weyl pair `IsWeylPair` in `A`. -/
theorem isWeylPair_addRight_one {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg (Equiv.addRight (1 : R)) φ a aDag) :
    IsWeylPair (fun _ : Unit ↦ aDag) (fun _ : Unit ↦ a) := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    fun _ ↦ ?_⟩
  exact sub_eq_iff_eq_add'.mp h.comm_annihil_create_addRight_one

/-- Power intertwining `a ^ k * φ g = φ (fun x ↦ g (f^k(x))) * a ^ k` for `k : ℕ`. -/
theorem annihil_pow_mul_func {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (k : ℕ) (g : R → R) :
    a ^ k * φ g = φ (fun x ↦ g ((f ^ (k : ℤ)) x)) * a ^ k := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, h.annihil_mul_func g, ← mul_assoc, ih (g ∘ f), mul_assoc, ← pow_succ]
    congr 2
    ext x
    change g (f ((f ^ (k : ℤ)) x)) = g ((f ^ ((k + 1 : ℕ) : ℤ)) x)
    rw [Nat.cast_succ, add_comm (k : ℤ) 1, iterPerm_add_apply, zpow_one]

/-- Power intertwining `φ g * aDag ^ k = aDag ^ k * φ (fun x ↦ g (f^k(x)))` for `k : ℕ`. -/
theorem func_mul_create_pow {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (k : ℕ) (g : R → R) :
    φ g * aDag ^ k = aDag ^ k * φ (fun x ↦ g ((f ^ (k : ℤ)) x)) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, h.func_mul_create g, mul_assoc, ih (g ∘ f), ← mul_assoc,
      ← pow_succ']
    congr 2
    ext x
    change g (f ((f ^ (k : ℤ)) x)) = g ((f ^ ((k + 1 : ℕ) : ℤ)) x)
    rw [Nat.cast_succ, add_comm (k : ℤ) 1, iterPerm_add_apply, zpow_one]

/-- Reverse power intertwining `φ g * a ^ k = a ^ k * φ (fun x ↦ g (f^{-k}(x)))` for `k : ℕ`. -/
theorem func_mul_annihil_pow {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (k : ℕ) (g : R → R) :
    φ g * a ^ k = a ^ k * φ (fun x ↦ g ((f ^ (-(k : ℤ))) x)) := by
  have key := h.annihil_pow_mul_func k (fun x ↦ g ((f ^ (-(k : ℤ))) x))
  have hcancel : (fun x ↦ g ((f ^ (-(k : ℤ))) ((f ^ (k : ℤ)) x))) = g := by
    ext x
    rw [← iterPerm_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  rw [hcancel] at key
  exact key.symm

/-- Reverse power intertwining `aDag ^ k * φ g = φ (fun x ↦ g (f^{-k}(x))) * aDag ^ k` for `k : ℕ`.
-/
theorem create_pow_mul_func {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (k : ℕ) (g : R → R) :
    aDag ^ k * φ g = φ (fun x ↦ g ((f ^ (-(k : ℤ))) x)) * aDag ^ k := by
  have key := h.func_mul_create_pow k (fun x ↦ g ((f ^ (-(k : ℤ))) x))
  have hcancel : (fun x ↦ g ((f ^ (-(k : ℤ))) ((f ^ (k : ℤ)) x))) = g := by
    ext x
    rw [← iterPerm_add_apply, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  rw [hcancel] at key
  exact key.symm

/-- Intertwining of `a ^ k` with `[n]_f(H)`:
`a ^ k * φ (quantumOpFun f n) = φ (fun x ↦ quantumOpFun f n (f^k(x))) * a ^ k`. -/
theorem annihil_pow_mul_quantumOpFun {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (k : ℕ) (n : ℤ) :
    a ^ k * φ (quantumOpFun f n) = φ (fun x ↦ quantumOpFun f n ((f ^ (k : ℤ)) x)) * a ^ k :=
  h.annihil_pow_mul_func k (quantumOpFun f n)

/-- Intertwining of `[n]_f(H)` with `aDag ^ k`:
`φ (quantumOpFun f n) * aDag ^ k = aDag ^ k * φ (fun x ↦ quantumOpFun f n (f^k(x)))`. -/
theorem quantumOpFun_mul_create_pow {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (k : ℕ) (n : ℤ) :
    φ (quantumOpFun f n) * aDag ^ k = aDag ^ k * φ (fun x ↦ quantumOpFun f n ((f ^ (k : ℤ)) x)) :=
  h.func_mul_create_pow k (quantumOpFun f n)

/-- Deformed commutator `[a, aDag^(k + 1)] = aDag^k * φ ([k + 1]_f)` for all `k : ℕ`. -/
theorem comm_annihil_create_pow_succ {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (k : ℕ) :
    a * aDag ^ (k + 1) - aDag ^ (k + 1) * a =
      aDag ^ k * φ (quantumOpFun f ((k + 1 : ℕ) : ℤ)) := by
  induction k with
  | zero =>
    simpa using h.comm_eq_quantumOpFun_one
  | succ k ih =>
    have hsplit :
        a * aDag ^ (k + 2) - aDag ^ (k + 2) * a =
          (a * aDag ^ (k + 1) - aDag ^ (k + 1) * a) * aDag +
            aDag ^ (k + 1) * (a * aDag - aDag * a) := by
      simp only [pow_succ, mul_assoc, sub_mul, mul_sub]
      abel
    have hsum :
        (quantumOpFun f ((k + 1 : ℕ) : ℤ) ∘ ⇑f) + quantumOpFun f 1 =
          quantumOpFun f ((k + 2 : ℕ) : ℤ) := by
      ext x
      calc
        quantumOpFun f ((k + 1 : ℕ) : ℤ) (f x) + quantumOpFun f 1 x
          = quantumOpFun f ((k + 1 : ℕ) : ℤ) ((f ^ (1 : ℤ)) x) + quantumOpFun f 1 x := by simp
        _ = quantumOpFun f (((k + 1 : ℕ) : ℤ) + 1) x := quantumOpFun_add_iter f _ 1 x
        _ = quantumOpFun f ((k + 2 : ℕ) : ℤ) x := by congr 2
    rw [hsplit, ih, h.comm_eq_quantumOpFun_one, mul_assoc,
      h.func_mul_create (quantumOpFun f ((k + 1 : ℕ) : ℤ)), ← mul_assoc, ← pow_succ, ← mul_add,
      ← map_add, hsum]

/-- Deformed commutator `[a, aDag^k] = aDag^(k - 1) * φ ([k]_f)` valid for every `k : ℕ`. -/
theorem comm_annihil_create_pow {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (k : ℕ) :
    a * aDag ^ k - aDag ^ k * a = aDag ^ (k - 1) * φ (quantumOpFun f (k : ℤ)) := by
  cases k with
  | zero =>
    have hz : quantumOpFun f 0 = 0 := by ext x; simp
    simp [hz]
  | succ k =>
    exact h.comm_annihil_create_pow_succ k

/-- Deformed commutator `[a^(k + 1), aDag] = φ ([k + 1]_f) * a^k` for all `k : ℕ`. -/
theorem comm_annihil_pow_succ_create {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (k : ℕ) :
    a ^ (k + 1) * aDag - aDag * a ^ (k + 1) =
      φ (quantumOpFun f ((k + 1 : ℕ) : ℤ)) * a ^ k := by
  induction k with
  | zero =>
    simpa using h.comm_eq_quantumOpFun_one
  | succ k ih =>
    have hsplit :
        a ^ (k + 2) * aDag - aDag * a ^ (k + 2) =
          a * (a ^ (k + 1) * aDag - aDag * a ^ (k + 1)) +
            (a * aDag - aDag * a) * a ^ (k + 1) := by
      simp only [pow_succ', mul_assoc, sub_mul, mul_sub]
      abel
    have hsum :
        (quantumOpFun f ((k + 1 : ℕ) : ℤ) ∘ ⇑f) + quantumOpFun f 1 =
          quantumOpFun f ((k + 2 : ℕ) : ℤ) := by
      ext x
      calc
        quantumOpFun f ((k + 1 : ℕ) : ℤ) (f x) + quantumOpFun f 1 x
          = quantumOpFun f ((k + 1 : ℕ) : ℤ) ((f ^ (1 : ℤ)) x) + quantumOpFun f 1 x := by simp
        _ = quantumOpFun f (((k + 1 : ℕ) : ℤ) + 1) x := quantumOpFun_add_iter f _ 1 x
        _ = quantumOpFun f ((k + 2 : ℕ) : ℤ) x := by congr 2
    rw [hsplit, ih, h.comm_eq_quantumOpFun_one, ← mul_assoc a,
      h.annihil_mul_func (quantumOpFun f ((k + 1 : ℕ) : ℤ)), mul_assoc, ← pow_succ', ← add_mul,
      ← map_add, hsum]

/-- Deformed commutator `[a^k, aDag] = φ ([k]_f) * a^(k - 1)` valid for every `k : ℕ`. -/
theorem comm_annihil_pow_create {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (k : ℕ) :
    a ^ k * aDag - aDag * a ^ k = φ (quantumOpFun f (k : ℤ)) * a ^ (k - 1) := by
  cases k with
  | zero =>
    have hz : quantumOpFun f 0 = 0 := by ext x; simp
    simp [hz]
  | succ k =>
    exact h.comm_annihil_pow_succ_create k

/-- The generalized number operator `aDag * a` commutes with `φ g` for every `g : R → R`. -/
theorem numberOp_mul_func {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (g : R → R) :
    (aDag * a) * φ g = φ g * (aDag * a) := by
  rw [mul_assoc, h.annihil_mul_func g, ← mul_assoc, ← h.func_mul_create g, mul_assoc]

/-- `Commute` form of `IsGeneralizedHeisenberg.numberOp_mul_func`. -/
theorem commute_numberOp_func {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (g : R → R) :
    Commute (aDag * a) (φ g) :=
  h.numberOp_mul_func g

private lemma numberOp_mul_normal_monomial {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (k : ℕ) :
    (aDag * a) * (aDag ^ k * a ^ k) =
      aDag ^ (k + 1) * a ^ (k + 1) + φ (quantumOpFunSecond f (k : ℤ)) * aDag ^ k * a ^ k := by
  cases k with
  | zero =>
    have hz : quantumOpFunSecond f 0 = 0 := by ext x; simp
    simp [hz]
  | succ j =>
    have ha_pow :
        a * aDag ^ (j + 1) =
          aDag ^ (j + 1) * a + aDag ^ j * φ (quantumOpFun f ((j + 1 : ℕ) : ℤ)) :=
      sub_eq_iff_eq_add'.mp (h.comm_annihil_create_pow_succ j)
    have hsec :
        (fun x ↦ quantumOpFun f ((j + 1 : ℕ) : ℤ) ((f ^ (-((j + 1 : ℕ) : ℤ))) x)) =
          quantumOpFunSecond f ((j + 1 : ℕ) : ℤ) := by
      ext x
      exact (quantumOpFunSecond_eq_quantumOpFun f ((j + 1 : ℕ) : ℤ) x).symm
    calc
      (aDag * a) * (aDag ^ (j + 1) * a ^ (j + 1))
        = (aDag * (a * aDag ^ (j + 1))) * a ^ (j + 1) := by simp only [mul_assoc]
      _ = (aDag * (aDag ^ (j + 1) * a + aDag ^ j * φ (quantumOpFun f ((j + 1 : ℕ) : ℤ)))) *
            a ^ (j + 1) := by rw [ha_pow]
      _ = aDag ^ (j + 2) * a ^ (j + 2) +
            (aDag ^ (j + 1) * φ (quantumOpFun f ((j + 1 : ℕ) : ℤ))) * a ^ (j + 1) := by
          simp only [mul_add, add_mul, pow_succ' _ (j + 1), pow_succ' _ j, mul_assoc]
      _ = aDag ^ (j + 2) * a ^ (j + 2) +
            φ (quantumOpFunSecond f ((j + 1 : ℕ) : ℤ)) * aDag ^ (j + 1) * a ^ (j + 1) := by
          rw [h.create_pow_mul_func (j + 1) (quantumOpFun f ((j + 1 : ℕ) : ℤ)), hsec]

/-- Generalized normal-ordering expansion of powers of the number operator `aDag * a`:
$$(a^\dagger a)^n = \sum_{k = 0}^{n} \varphi\!\left(\genfrac{\{}{\}}{0pt}{}{n}{k}_f\right)
  (a^\dagger)^k a^k.$$ -/
theorem normal_ordering {f : Equiv.Perm R} {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg f φ a aDag) (n : ℕ) :
    (aDag * a) ^ n =
      ∑ k ∈ Finset.range (n + 1), φ (genStirlingSecond f n k) * aDag ^ k * a ^ k := by
  induction n with
  | zero =>
    have h00 : genStirlingSecond f 0 0 = 1 := rfl
    simp [h00]
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have hterm (k : ℕ) :
        (aDag * a) * (φ (genStirlingSecond f n k) * aDag ^ k * a ^ k) =
          φ (genStirlingSecond f n k) * aDag ^ (k + 1) * a ^ (k + 1) +
            φ (quantumOpFunSecond f (k : ℤ) * genStirlingSecond f n k) * aDag ^ k * a ^ k := by
      calc
        (aDag * a) * (φ (genStirlingSecond f n k) * aDag ^ k * a ^ k)
          = ((aDag * a) * φ (genStirlingSecond f n k)) * (aDag ^ k * a ^ k) := by
              simp only [mul_assoc]
        _ = φ (genStirlingSecond f n k) * ((aDag * a) * (aDag ^ k * a ^ k)) := by
              rw [h.numberOp_mul_func, mul_assoc]
        _ = φ (genStirlingSecond f n k) *
              (aDag ^ (k + 1) * a ^ (k + 1) +
                φ (quantumOpFunSecond f (k : ℤ)) * aDag ^ k * a ^ k) := by
              rw [h.numberOp_mul_normal_monomial k]
        _ = φ (genStirlingSecond f n k) * aDag ^ (k + 1) * a ^ (k + 1) +
              (φ (genStirlingSecond f n k) * φ (quantumOpFunSecond f (k : ℤ))) *
                aDag ^ k * a ^ k := by
              simp only [mul_add, mul_assoc]
        _ = φ (genStirlingSecond f n k) * aDag ^ (k + 1) * a ^ (k + 1) +
              φ (quantumOpFunSecond f (k : ℤ) * genStirlingSecond f n k) * aDag ^ k * a ^ k := by
              rw [← map_mul, mul_comm (genStirlingSecond f n k)]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsecond :
        ∑ k ∈ Finset.range (n + 1),
            φ (quantumOpFunSecond f (k : ℤ) * genStirlingSecond f n k) * aDag ^ k * a ^ k =
          ∑ k ∈ Finset.range (n + 1),
            φ (quantumOpFunSecond f ((k + 1 : ℕ) : ℤ) * genStirlingSecond f n (k + 1)) *
              aDag ^ (k + 1) * a ^ (k + 1) := by
      rw [Finset.sum_range_succ', Nat.cast_zero]
      have hz0 : quantumOpFunSecond f 0 * genStirlingSecond f n 0 = 0 := by ext x; simp
      rw [hz0, map_zero, zero_mul, zero_mul, add_zero, Finset.sum_range_succ]
      have htop : genStirlingSecond f n (n + 1) = 0 := by
        ext x
        exact genStirlingSecond_eq_zero_of_lt f (Nat.lt_succ_self n) x
      rw [htop, mul_zero, map_zero, zero_mul, zero_mul, add_zero]
    rw [hsecond, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (n + 1)]
    have hs0 : genStirlingSecond f (n + 1) 0 = 0 := rfl
    rw [hs0, map_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrec :
        genStirlingSecond f (n + 1) (k + 1) =
          genStirlingSecond f n k +
            quantumOpFunSecond f ((k + 1 : ℕ) : ℤ) * genStirlingSecond f n (k + 1) := rfl
    rw [hrec, map_add, add_mul, add_mul]

/-- Classical Katriel normal ordering: for `f = Equiv.addRight 1`,
$$(a^\dagger a)^n = \sum_{k = 0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k} (a^\dagger)^k a^k.$$ -/
theorem normal_ordering_addRight_one {φ : (R → R) →+* A} {a aDag : A}
    (h : IsGeneralizedHeisenberg (Equiv.addRight (1 : R)) φ a aDag) (n : ℕ) :
    (aDag * a) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : A) * aDag ^ k * a ^ k := by
  rw [h.normal_ordering n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hst : genStirlingSecond (Equiv.addRight (1 : R)) n k = (Nat.stirlingSecond n k : R → R) := by
    ext x
    exact genStirlingSecond_addRight_one n k x
  rw [hst, map_natCast]

end IsGeneralizedHeisenberg

/-- Composing with a ring isomorphism `e : A ≃+* B` preserves and reflects
`IsGeneralizedHeisenberg`. -/
@[simp, grind =]
theorem isGeneralizedHeisenberg_comp_ringEquiv_iff (e : A ≃+* B) {f : Equiv.Perm R}
    {φ : (R → R) →+* A} {a aDag : A} :
    IsGeneralizedHeisenberg f ((e : A →+* B).comp φ) (e a) (e aDag) ↔
      IsGeneralizedHeisenberg f φ a aDag :=
  IsGeneralizedHeisenberg.map_iff e.injective

end GeneralizedHeisenbergAlgebra

/-! ### Faithful non-commutative realization on formal number-state sequences `ℕ →₀ R` -/

section FinsuppRealization

variable {R : Type*} [CommRing R]

/-- Diagonal functional-calculus ring homomorphism `(R → R) →+* Module.End R (ℕ →₀ R)` acting on
the `m`-th basis vector `Finsupp.single m 1` with eigenvalue `g ((f ^ (m : ℤ)) α₀)`. -/
noncomputable def finsuppFuncCalc (f : Equiv.Perm R) (α₀ : R) :
    (R → R) →+* Module.End R (ℕ →₀ R) where
  toFun g := Finsupp.linearCombination R (fun m : ℕ ↦ Finsupp.single m (g ((f ^ (m : ℤ)) α₀)))
  map_one' := by
    ext m
    simp
  map_mul' g₁ g₂ := by
    ext m
    simp [mul_comm (g₁ _)]
  map_zero' := by
    ext m
    simp
  map_add' g₁ g₂ := by
    ext m
    simp [Finsupp.single_add]

/-- Action of `finsuppFuncCalc f α₀ g` on a scaled basis state `Finsupp.single m r`. -/
@[simp, grind =]
theorem finsuppFuncCalc_single (f : Equiv.Perm R) (α₀ : R) (g : R → R) (m : ℕ) (r : R) :
    finsuppFuncCalc f α₀ g (Finsupp.single m r) =
      Finsupp.single m (r * g ((f ^ (m : ℤ)) α₀)) := by
  simp [finsuppFuncCalc, Finsupp.smul_single, smul_eq_mul]

/-- Algebraic annihilation operator on `ℕ →₀ R` sending `Finsupp.single 0 1` to `0` and
`Finsupp.single (m + 1) 1` to `Finsupp.single m (quantumOpFun f (m + 1) α₀)`. -/
noncomputable def finsuppAnnihil (f : Equiv.Perm R) (α₀ : R) : Module.End R (ℕ →₀ R) :=
  Finsupp.linearCombination R fun m : ℕ ↦
    match m with
    | 0 => 0
    | k + 1 => Finsupp.single k (quantumOpFun f ((k + 1 : ℕ) : ℤ) α₀)

/-- Vacuum annihilation `finsuppAnnihil f α₀ (Finsupp.single 0 r) = 0`. -/
@[simp, grind =]
theorem finsuppAnnihil_single_zero (f : Equiv.Perm R) (α₀ r : R) :
    finsuppAnnihil f α₀ (Finsupp.single 0 r) = 0 := by
  simp [finsuppAnnihil]

/-- Ladder lowering action of `finsuppAnnihil` on `Finsupp.single (m + 1) r`. -/
@[simp, grind =]
theorem finsuppAnnihil_single_succ (f : Equiv.Perm R) (α₀ : R) (m : ℕ) (r : R) :
    finsuppAnnihil f α₀ (Finsupp.single (m + 1) r) =
      Finsupp.single m (r * quantumOpFun f ((m + 1 : ℕ) : ℤ) α₀) := by
  simp [finsuppAnnihil, Finsupp.smul_single, smul_eq_mul]

private lemma end_finsupp_ext {T₁ T₂ : Module.End R (ℕ →₀ R)}
    (h : ∀ m : ℕ, T₁ (Finsupp.single m (1 : R)) = T₂ (Finsupp.single m (1 : R))) :
    T₁ = T₂ :=
  Finsupp.lhom_ext' fun m ↦ LinearMap.ext_ring (h m)

variable (R) in
/-- Algebraic creation operator on `ℕ →₀ R` shifting `Finsupp.single m r` to
`Finsupp.single (m + 1) r`. -/
noncomputable def finsuppCreate : Module.End R (ℕ →₀ R) :=
  Finsupp.linearCombination R fun m : ℕ ↦ Finsupp.single (m + 1) (1 : R)

/-- Ladder raising action of `finsuppCreate` on `Finsupp.single m r`. -/
@[simp, grind =]
theorem finsuppCreate_single (m : ℕ) (r : R) :
    finsuppCreate R (Finsupp.single m r) = Finsupp.single (m + 1) r := by
  simp [finsuppCreate]

/-- Evaluating `finsuppCreate R` after `finsuppAnnihil f α₀` on `Finsupp.single m r` scales by
`[m]_f(α₀)`. -/
@[simp, grind =]
theorem finsuppCreate_finsuppAnnihil_single (f : Equiv.Perm R) (α₀ : R) (m : ℕ) (r : R) :
    finsuppCreate R (finsuppAnnihil f α₀ (Finsupp.single m r)) =
      Finsupp.single m (r * quantumOpFun f (m : ℤ) α₀) := by
  cases m with
  | zero => simp
  | succ k => simp

/-- On `ℕ →₀ R`, the generalized number operator `finsuppCreate R * finsuppAnnihil f α₀` acts on
`Finsupp.single m r` with eigenvalue `[m]_f(α₀)`. -/
@[grind =]
theorem finsuppNumberOp_single (f : Equiv.Perm R) (α₀ : R) (m : ℕ) (r : R) :
    (finsuppCreate R * finsuppAnnihil f α₀) (Finsupp.single m r) =
      Finsupp.single m (r * quantumOpFun f (m : ℤ) α₀) :=
  finsuppCreate_finsuppAnnihil_single f α₀ m r

/-- Operator decomposition `H = N_f + α₀` on `ℕ →₀ R`: the Hamiltonian `finsuppFuncCalc f α₀ id`
equals `finsuppCreate R * finsuppAnnihil f α₀ + algebraMap R _ α₀`. -/
theorem finsuppFuncCalc_id_eq_numberOp_add_scalar (f : Equiv.Perm R) (α₀ : R) :
    finsuppFuncCalc f α₀ id =
      finsuppCreate R * finsuppAnnihil f α₀ + algebraMap R (Module.End R (ℕ →₀ R)) α₀ := by
  refine end_finsupp_ext fun m ↦ ?_
  rw [LinearMap.add_apply, finsuppFuncCalc_single, finsuppNumberOp_single,
    Module.algebraMap_end_apply, Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_add]
  congr 1
  simp [quantumOpFun_def]

/-- Normal-monomial action `(aDag^l * a^l) |m⟩ = ([m]_f(α₀))_l |m⟩` on `ℕ →₀ R` for all `m l : ℕ`.
-/
theorem finsuppCreate_pow_mul_annihil_pow_single (f : Equiv.Perm R) (α₀ : R) (m l : ℕ) :
    (finsuppCreate R ^ l * finsuppAnnihil f α₀ ^ l) (Finsupp.single m (1 : R)) =
      Finsupp.single m (genDescFactorial f α₀ (m : ℤ) l) := by
  induction l generalizing m with
  | zero => simp
  | succ l ih =>
    cases m with
    | zero =>
      rw [genDescFactorial_nat_eq_zero_of_lt f α₀ (Nat.succ_pos l), Finsupp.single_zero,
        pow_succ (finsuppAnnihil f α₀) l, ← mul_assoc, mul_apply_eq_comp,
        finsuppAnnihil_single_zero, map_zero]
    | succ k =>
      have hsplit :
          finsuppCreate R ^ (l + 1) * finsuppAnnihil f α₀ ^ (l + 1) =
            finsuppCreate R * (finsuppCreate R ^ l * finsuppAnnihil f α₀ ^ l) *
              finsuppAnnihil f α₀ := by
        rw [pow_succ' (finsuppCreate R) l, pow_succ (finsuppAnnihil f α₀) l]
        simp only [mul_assoc]
      have hsingle :
          Finsupp.single k (1 * quantumOpFun f ((k + 1 : ℕ) : ℤ) α₀) =
            quantumOpFun f ((k + 1 : ℕ) : ℤ) α₀ • Finsupp.single k (1 : R) := by
        simp [Finsupp.smul_single]
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hsplit, mul_apply_eq_comp, finsuppAnnihil_single_succ, hsingle, map_smul,
        mul_apply_eq_comp, ih k, finsuppCreate_single, Finsupp.smul_single, smul_eq_mul,
        genDescFactorial_succ_left, hsub]

/-- For every commutative ring `R`, characteristic permutation `f : Equiv.Perm R`, and vacuum
eigenvalue `α₀ : R`, `(finsuppFuncCalc f α₀, finsuppAnnihil f α₀, finsuppCreate R)` forms a
generalized Heisenberg algebra in `Module.End R (ℕ →₀ R)`. -/
theorem isGeneralizedHeisenberg_finsupp (f : Equiv.Perm R) (α₀ : R) :
    IsGeneralizedHeisenberg f (finsuppFuncCalc f α₀) (finsuppAnnihil f α₀) (finsuppCreate R) := by
  refine ⟨fun g ↦ end_finsupp_ext fun m ↦ ?_, fun g ↦ end_finsupp_ext fun m ↦ ?_,
    end_finsupp_ext fun m ↦ ?_⟩
  · cases m with
    | zero => simp
    | succ k =>
      have hstep : f ((f ^ k) α₀) = (f ^ ((k : ℤ) + 1)) α₀ := by
        rw [← Nat.cast_add_one, zpow_natCast, pow_succ', Equiv.Perm.mul_apply]
      simp [Function.comp_apply, hstep, mul_comm]
  · have hstep : f ((f ^ m) α₀) = (f ^ ((m : ℤ) + 1)) α₀ := by
      rw [← Nat.cast_add_one, zpow_natCast, pow_succ', Equiv.Perm.mul_apply]
    simp [Function.comp_apply, hstep]
  · have hstep : (f ^ ((m : ℤ) + 1)) α₀ = f ((f ^ m) α₀) := by
      rw [← Nat.cast_add_one, zpow_natCast, pow_succ', Equiv.Perm.mul_apply]
    rw [LinearMap.sub_apply, LinearMap.sub_apply, mul_apply_eq_comp, finsuppCreate_single,
      finsuppAnnihil_single_succ, finsuppNumberOp_single, finsuppFuncCalc_single,
      finsuppFuncCalc_single, ← Finsupp.single_sub, ← Finsupp.single_sub]
    congr 1
    simp [quantumOpFun_def, hstep]

/-- The affine $q$-deformed characteristic permutation $x \mapsto q x + c$ associated with a unit
`q : Rˣ` and translation `c : R`, modelling non-linear spectra when `q ≠ 1`. -/
def affineCharPerm (q : Rˣ) (c : R) : Equiv.Perm R where
  toFun x := (q : R) * x + c
  invFun y := (↑q⁻¹ : R) * (y - c)
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

/-- Evaluation of `Papers.arxiv_2606_16647.affineCharPerm` on `x : R`. -/
@[simp, grind =]
theorem affineCharPerm_apply (q : Rˣ) (c x : R) :
    affineCharPerm q c x = (q : R) * x + c :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2606_16647.affineCharPerm` on `y : R`. -/
@[simp, grind =]
theorem affineCharPerm_symm_apply (q : Rˣ) (c y : R) :
    (affineCharPerm q c).symm y = (↑q⁻¹ : R) * (y - c) :=
  rfl

/-- Concrete non-vacuity and non-linearity benchmark on `Module.End ℚ (ℕ →₀ ℚ)` for the $q = 2$
characteristic bijection $f(x) = 2x + 1$ at $\alpha_0 = 0$: verifies `IsGeneralizedHeisenberg`,
non-commutativity of `a` and `aDag`, non-Weyl non-constant commutator `[a, aDag]` on `|0⟩` vs
`|1⟩`, and distinct non-classical generalized Stirling and Bell evaluations. -/
theorem exists_nonlinear_generalizedHeisenberg_witness :
    let q2 : ℚˣ := Units.mk0 2 two_ne_zero
    let f : Equiv.Perm ℚ := affineCharPerm q2 1
    let φ := finsuppFuncCalc f 0
    let a := finsuppAnnihil f 0
    let aDag := finsuppCreate ℚ
    IsGeneralizedHeisenberg f φ a aDag ∧
      a * aDag ≠ aDag * a ∧
      ¬ IsWeylPair (fun _ : Unit ↦ aDag) (fun _ : Unit ↦ a) ∧
      quantumOpFun f 3 0 = 7 ∧
      genStirlingSecond f 2 1 ((f ^ (2 : ℤ)) 0) = 2 ∧
      genBellPoly f 2 1 ((f ^ (2 : ℤ)) 0) = 3 := by
  intro q2 f φ a aDag
  have hf1 : (f ^ (1 : ℤ)) 0 = 1 := by simp [f, q2]
  have hf2 : (f ^ (2 : ℤ)) 0 = 3 := by
    rw [show (2 : ℤ) = 1 + 1 by decide, iterPerm_add_apply, hf1, zpow_one]
    simp [f, q2]
    norm_num
  have hf3 : (f ^ (3 : ℤ)) 0 = 7 := by
    rw [show (3 : ℤ) = 1 + 2 by decide, iterPerm_add_apply, hf2, zpow_one]
    simp [f, q2]
    norm_num
  refine ⟨isGeneralizedHeisenberg_finsupp f 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun T : Module.End ℚ (ℕ →₀ ℚ) ↦ T (Finsupp.single 0 1) 0) heq
    simp [a, aDag, quantumOpFun_def, f, q2] at h0
  · intro hw
    have h1 := congrArg (fun T : Module.End ℚ (ℕ →₀ ℚ) ↦ T (Finsupp.single 1 1) 1)
      (hw.d_mul_x_self ())
    simp [a, aDag, quantumOpFun_def, sq, f, q2] at h1
  · rw [quantumOpFun_def, hf3, sub_zero]
  · rw [genStirlingSecond_two_one, hf2, quantumOpFunSecond_one]
    change (3 : ℚ) - (affineCharPerm q2 1).symm 3 = 2
    simp [q2]
    norm_num
  · rw [genBellPoly_two, hf2, quantumOpFunSecond_one]
    change ((3 : ℚ) - (affineCharPerm q2 1).symm 3) * 1 + 1 ^ 2 = 3
    simp [q2]
    norm_num

end FinsuppRealization

end Papers.arxiv_2606_16647
