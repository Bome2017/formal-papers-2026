module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bhat, Enrico Carlini,
   Shreedevi K. Masuti, Ronnie Sebastian, "Waring rank of certain complete intersection forms",
   arXiv:2610.18346 (v1), https://arxiv.org/abs/2610.18346. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedAlgebra.CompleteIntersectionHilbert
public import PaperLib.RingTheory.MvPolynomial.Apolarity
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Non-Reduced Prefix Complete Intersection Example

In the three-variable polynomial ring $\mathbb{C}[X_0, X_1, X_2]$, consider the sequence of
homogeneous polynomials $(X_1^2 - X_2^2,\, X_0 X_1,\, X_0^5 - X_2^5)$ of degrees $(2, 2, 5)$ and
the generated ideal $I = (X_1^2 - X_2^2,\, X_0 X_1,\, X_0^5 - X_2^5)$.

This module establishes all properties of this complete intersection example:
1. The three generators are homogeneous of degrees $(2, 2, 5)$ and form a regular sequence in
   $\mathbb{C}[X_0, X_1, X_2]$, so $I$ is an Artinian complete intersection whose Hilbert function
   vanishes in degrees $m \ge 7$ and sums to $2 \cdot 2 \cdot 5 = 20$.
2. Every individual generator in the sequence is reduced (`Squarefree`).
3. The codimension-$2$ prefix homogeneous ideal $J = (X_1^2 - X_2^2,\, X_0 X_1)$ is saturated with
   Hilbert function equal to $4$ in degrees $b \ge 2$, yet defines a non-reduced projective
   subscheme $\mathrm{Proj}(\mathbb{C}[X_0, X_1, X_2] / J) \subseteq \mathbb{P}^2_{\mathbb{C}}$
   (witnessed by $(X_0 X_2)^2 \in J$ while $X_0 X_2 \notin J$).
4. The homogeneous degree-$6$ Macaulay dual form
   $F = 6 X_0^5 X_2 + X_1^6 + 15 X_1^4 X_2^2 + 15 X_1^2 X_2^4 + X_2^6$ satisfies $F^\perp = I$ and
   has Waring rank strictly above the prefix Bézout product $2 \cdot 2 = 4$ and bounded above by
   $8$: $4 < \mathrm{waringRank}(F, 6) \le 8$.

## Main declarations

- `Papers.«arxiv-2610.18346».nonReducedPrefixGens`,
  `Papers.«arxiv-2610.18346».nonReducedPrefixGens_def`,
  `Papers.«arxiv-2610.18346».nonReducedPrefixIdeal`,
  `Papers.«arxiv-2610.18346».nonReducedPrefixIdeal_def`,
  `Papers.«arxiv-2610.18346».nonReducedPrefixIdeal_eq_span`,
  `Papers.«arxiv-2610.18346».nonReducedPrefixHomogIdeal`,
  `Papers.«arxiv-2610.18346».nonReducedPrefixHomogIdeal_def`,
  `Papers.«arxiv-2610.18346».nonReducedPrefixDualForm`,
  `Papers.«arxiv-2610.18346».nonReducedPrefixDualForm_def`,
  `Papers.«arxiv-2610.18346».isHomogeneous_nonReducedPrefixGens`,
  `Papers.«arxiv-2610.18346».isHomogeneous_nonReducedPrefixIdeal`,
  `Papers.«arxiv-2610.18346».isRegular_nonReducedPrefixGens`,
  `Papers.«arxiv-2610.18346».hilbertFun_nonReducedPrefixIdeal_eq_zero`,
  `Papers.«arxiv-2610.18346».sum_hilbertFun_nonReducedPrefixIdeal`,
  `Papers.«arxiv-2610.18346».hilbertFun_nonReducedPrefixHomogIdeal_eq_four`,
  `Papers.«arxiv-2610.18346».squarefree_nonReducedPrefixGens`,
  `Papers.«arxiv-2610.18346».isSaturated_nonReducedPrefixHomogIdeal`,
  `Papers.«arxiv-2610.18346».not_isRadical_nonReducedPrefixHomogIdeal`,
  `Papers.«arxiv-2610.18346».not_isReduced_proj_nonReducedPrefix`,
  `Papers.«arxiv-2610.18346».isHomogeneous_nonReducedPrefixDualForm`,
  `Papers.«arxiv-2610.18346».apolarAnnihilator_nonReducedPrefixDualForm`,
  `Papers.«arxiv-2610.18346».hasWaringDecomp_nonReducedPrefixDualForm_eight`,
  `Papers.«arxiv-2610.18346».waringRank_nonReducedPrefixDualForm_bounds`,
  `Papers.«arxiv-2610.18346».exists_completeIntersectionForm_nonReducedPrefix_rank_bounds`.

## Source correspondence

- `main.tex`, Section 6 ("Final remarks"), Example 6.1
  (`\label{counterexample}`, lines 663–707): `nonReducedPrefixGens`, `nonReducedPrefixIdeal`,
  `nonReducedPrefixHomogIdeal`, `nonReducedPrefixDualForm`, `isRegular_nonReducedPrefixGens`,
  `squarefree_nonReducedPrefixGens`, `not_isReduced_proj_nonReducedPrefix`,
  `apolarAnnihilator_nonReducedPrefixDualForm`, `waringRank_nonReducedPrefixDualForm_bounds`,
  `exists_completeIntersectionForm_nonReducedPrefix_rank_bounds`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_18346

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev T3 := MvPolynomial (Fin 3) ℂ

private lemma coeff_zero_T3 (α : Fin 3 →₀ ℕ) : (0 : T3).coeff α = 0 := rfl
private lemma coeff_add_T3 (p q : T3) (α : Fin 3 →₀ ℕ) : (p + q).coeff α = p.coeff α + q.coeff α :=
  rfl

/-! ### 1. Generators, Ideals, and Macaulay Dual Form -/

/-- The sequence of three homogeneous generators `![X₁² - X₂², X₀ X₁, X₀⁵ - X₂⁵]` in
`ℂ[X₀, X₁, X₂]`. -/
noncomputable def nonReducedPrefixGens : Fin 3 → MvPolynomial (Fin 3) ℂ :=
  ![X 1 ^ 2 - X 2 ^ 2, X 0 * X 1, X 0 ^ 5 - X 2 ^ 5]

/-- Definitional expansion of `nonReducedPrefixGens`. -/
theorem nonReducedPrefixGens_def :
    nonReducedPrefixGens = ![X 1 ^ 2 - X 2 ^ 2, X 0 * X 1, X 0 ^ 5 - X 2 ^ 5] := rfl

@[simp, grind =] theorem nonReducedPrefixGens_zero :
    nonReducedPrefixGens 0 = X 1 ^ 2 - X 2 ^ 2 := rfl
@[simp, grind =] theorem nonReducedPrefixGens_one : nonReducedPrefixGens 1 = X 0 * X 1 := rfl
@[simp, grind =] theorem nonReducedPrefixGens_two :
    nonReducedPrefixGens 2 = X 0 ^ 5 - X 2 ^ 5 := rfl

/-- The Artinian complete intersection ideal `I = (X₁² - X₂², X₀ X₁, X₀⁵ - X₂⁵)` in
`ℂ[X₀, X₁, X₂]`, defined via `Ideal.ofList (List.ofFn nonReducedPrefixGens)`. -/
noncomputable def nonReducedPrefixIdeal : Ideal (MvPolynomial (Fin 3) ℂ) :=
  Ideal.ofList (List.ofFn nonReducedPrefixGens)

/-- Definitional expansion of `nonReducedPrefixIdeal`. -/
theorem nonReducedPrefixIdeal_def :
    nonReducedPrefixIdeal = Ideal.ofList (List.ofFn nonReducedPrefixGens) := rfl

/-- Explicit span presentation of `nonReducedPrefixIdeal`. -/
theorem nonReducedPrefixIdeal_eq_span :
    nonReducedPrefixIdeal = Ideal.span {X 1 ^ 2 - X 2 ^ 2, X 0 * X 1, X 0 ^ 5 - X 2 ^ 5} := by
  have hlist : List.ofFn nonReducedPrefixGens =
      ([X 1 ^ 2 - X 2 ^ 2, X 0 * X 1, X 0 ^ 5 - X 2 ^ 5] : List T3) := by
    simp [nonReducedPrefixGens_def]
  rw [nonReducedPrefixIdeal_def, hlist, Ideal.ofList_cons, Ideal.ofList_cons,
    Ideal.ofList_singleton, ← Ideal.span_union, ← Ideal.span_union, Set.singleton_union,
    Set.singleton_union]

private lemma isHomogeneous_gen0 : (X 1 ^ 2 - X 2 ^ 2 : T3).IsHomogeneous 2 :=
  (isHomogeneous_X_pow (R := ℂ) (1 : Fin 3) 2).sub (isHomogeneous_X_pow (R := ℂ) (2 : Fin 3) 2)

private lemma isHomogeneous_gen1 : (X 0 * X 1 : T3).IsHomogeneous 2 :=
  (isHomogeneous_X ℂ (0 : Fin 3)).mul (isHomogeneous_X ℂ (1 : Fin 3))

private lemma isHomogeneous_gen2 : (X 0 ^ 5 - X 2 ^ 5 : T3).IsHomogeneous 5 :=
  (isHomogeneous_X_pow (R := ℂ) (0 : Fin 3) 5).sub (isHomogeneous_X_pow (R := ℂ) (2 : Fin 3) 5)

/-- The homogeneous prefix ideal `J = (X₁² - X₂², X₀ X₁)` in `ℂ[X₀, X₁, X₂]`. -/
noncomputable def nonReducedPrefixHomogIdeal :
    HomogeneousIdeal (homogeneousSubmodule (Fin 3) ℂ) :=
  ⟨Ideal.span {X 1 ^ 2 - X 2 ^ 2, X 0 * X 1}, Ideal.homogeneous_span _ _ fun p hp ↦ by
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact ⟨2, isHomogeneous_gen0⟩
    · rcases Set.mem_singleton_iff.mp hp with rfl; exact ⟨2, isHomogeneous_gen1⟩⟩

/-- Definitional carrier expansion of `nonReducedPrefixHomogIdeal`. -/
theorem nonReducedPrefixHomogIdeal_def :
    (nonReducedPrefixHomogIdeal : Set (MvPolynomial (Fin 3) ℂ)) =
      (Ideal.span {X 1 ^ 2 - X 2 ^ 2, X 0 * X 1} : Ideal (MvPolynomial (Fin 3) ℂ)) := rfl

@[simp, grind =] theorem toIdeal_nonReducedPrefixHomogIdeal :
    nonReducedPrefixHomogIdeal.toIdeal = Ideal.span {X 1 ^ 2 - X 2 ^ 2, X 0 * X 1} := rfl

/-- The homogeneous degree-`6` Macaulay dual form
`F = 6 X₀⁵ X₂ + X₁⁶ + 15 X₁⁴ X₂² + 15 X₁² X₂⁴ + X₂⁶` in `ℂ[X₀, X₁, X₂]` whose apolar annihilator
is `nonReducedPrefixIdeal`. -/
noncomputable def nonReducedPrefixDualForm : MvPolynomial (Fin 3) ℂ :=
  6 * X 0 ^ 5 * X 2 + X 1 ^ 6 + 15 * X 1 ^ 4 * X 2 ^ 2 + 15 * X 1 ^ 2 * X 2 ^ 4 + X 2 ^ 6

/-- Definitional expansion of `nonReducedPrefixDualForm`. -/
theorem nonReducedPrefixDualForm_def :
    nonReducedPrefixDualForm =
      6 * X 0 ^ 5 * X 2 + X 1 ^ 6 + 15 * X 1 ^ 4 * X 2 ^ 2 + 15 * X 1 ^ 2 * X 2 ^ 4 + X 2 ^ 6 :=
  rfl

/-! ### 2. Homogeneity, Regular Sequence, and Hilbert Functions -/

/-- The generators `nonReducedPrefixGens` are homogeneous of degrees `![2, 2, 5]`. -/
theorem isHomogeneous_nonReducedPrefixGens (i : Fin 3) :
    (nonReducedPrefixGens i).IsHomogeneous (![2, 2, 5] i) := by
  fin_cases i; exacts [isHomogeneous_gen0, isHomogeneous_gen1, isHomogeneous_gen2]

/-- `nonReducedPrefixIdeal` is homogeneous with respect to standard total degree. -/
theorem isHomogeneous_nonReducedPrefixIdeal :
    nonReducedPrefixIdeal.IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ) := by
  rw [nonReducedPrefixIdeal_def]; refine Ideal.homogeneous_span _ _ fun p hp ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp; exact ⟨![2, 2, 5] i, isHomogeneous_nonReducedPrefixGens i⟩

private lemma eq_C_of_totalDegree_zero {p : T3} (hp : p.totalDegree = 0) : ∃ c : ℂ, p = C c :=
  ⟨p.coeff 0, totalDegree_eq_zero_iff_eq_C.mp hp⟩

private lemma isUnit_of_totalDegree_zero {p : T3} (hp0 : p ≠ 0) (hd : p.totalDegree = 0) :
    IsUnit p := by
  obtain ⟨c, rfl⟩ := eq_C_of_totalDegree_zero hd
  exact (IsUnit.mk0 c fun hc ↦ hp0 (by rw [hc, map_zero])).map C

private lemma prime_X_T3 (i : Fin 3) : Prime (X i : T3) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hu.exists_right_inv
    have h0 := congrArg (eval (0 : Fin 3 → ℂ)) hq
    simp at h0
  · have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ X_ne_zero i)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ X_ne_zero i)
    have hdeg : a.totalDegree + b.totalDegree = 1 := by
      have h := congrArg totalDegree hab
      rwa [totalDegree_X, totalDegree_mul_of_isDomain ha0 hb0, eq_comm] at h
    rcases (show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega) with ha | hb
    · exact Or.inl (isUnit_of_totalDegree_zero ha0 ha)
    · exact Or.inr (isUnit_of_totalDegree_zero hb0 hb)

private lemma not_X_dvd_gen0 (i : Fin 3) : ¬ (X i : T3) ∣ (X 1 ^ 2 - X 2 ^ 2) := by
  rintro ⟨q, hq⟩
  fin_cases i
  · have h := congrArg (eval (![0, 1, 0] : Fin 3 → ℂ)) hq; simp at h
  · have h := congrArg (eval (![0, 0, 1] : Fin 3 → ℂ)) hq; simp at h
  · have h := congrArg (eval (![0, 1, 0] : Fin 3 → ℂ)) hq; simp at h

private lemma gen0_dvd_of_dvd_X_pow_mul (i : Fin 3) :
    ∀ (k : ℕ) {a : T3}, (X 1 ^ 2 - X 2 ^ 2 : T3) ∣ X i ^ k * a → (X 1 ^ 2 - X 2 ^ 2 : T3) ∣ a
  | 0, _, h => by simpa using h
  | k + 1, a, ⟨q, hq⟩ => by
      have hXi : (X i : T3) ∣ (X 1 ^ 2 - X 2 ^ 2) * q :=
        ⟨X i ^ k * a, by rw [← hq, pow_succ']; ring⟩
      obtain ⟨q', rfl⟩ := ((prime_X_T3 i).dvd_or_dvd hXi).resolve_left (not_X_dvd_gen0 i)
      refine gen0_dvd_of_dvd_X_pow_mul i k ⟨q', mul_left_cancel₀ (X_ne_zero i) ?_⟩
      linear_combination (norm := ring) hq

private lemma exp_eq_sum_single (α : Fin 3 →₀ ℕ) :
    α = Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) + Finsupp.single 2 (α 2) := by
  ext i; fin_cases i <;> simp

private lemma monomial_eq_C_mul_X_pow (α : Fin 3 →₀ ℕ) (c : ℂ) :
    (monomial α c : T3) = C c * (X 0 ^ α 0 * X 1 ^ α 1 * X 2 ^ α 2) := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul_monomial, monomial_mul_monomial, C_mul_monomial, mul_one, mul_one, mul_one,
    ← exp_eq_sum_single α]

private lemma X0_mul_X2_sq_mem_prefixIdeal :
    (X 0 * X 2 ^ 2 : T3) ∈ nonReducedPrefixHomogIdeal.toIdeal := by
  rw [toIdeal_nonReducedPrefixHomogIdeal,
    show (X 0 * X 2 ^ 2 : T3) = (-X 0) * (X 1 ^ 2 - X 2 ^ 2) + X 1 * (X 0 * X 1) by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

private lemma X0_dvd_sub_aeval_zero (p : T3) :
    (X 0 : T3) ∣ p - aeval (![0, X 1, X 2] : Fin 3 → T3) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, show p + q - (aeval ![0, X 1, X 2] p + aeval ![0, X 1, X 2] q) =
      (p - aeval ![0, X 1, X 2] p) + (q - aeval ![0, X 1, X 2] q) by ring]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]; fin_cases i
    · change (X 0 : T3) ∣ p * X 0 - aeval ![0, X 1, X 2] p * 0
      rw [mul_zero, sub_zero]; exact ⟨p, mul_comm _ _⟩
    · change (X 0 : T3) ∣ p * X 1 - aeval ![0, X 1, X 2] p * X 1
      rw [← sub_mul]; exact hp.mul_right _
    · change (X 0 : T3) ∣ p * X 2 - aeval ![0, X 1, X 2] p * X 2
      rw [← sub_mul]; exact hp.mul_right _

private lemma aeval_X0_idem (q : T3) :
    aeval (![X 0, 0, 0] : Fin 3 → T3) (aeval (![X 0, 0, 0] : Fin 3 → T3) q) =
      aeval (![X 0, 0, 0] : Fin 3 → T3) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add r s hr hs => simp [hr, hs]
  | mul_X r i hr => rw [map_mul, map_mul, aeval_X, hr]; fin_cases i <;> simp

private lemma pderiv2_aeval_X0 (q : T3) : pderiv 2 (aeval (![X 0, 0, 0] : Fin 3 → T3) q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add r s hr hs => simp [hr, hs]
  | mul_X r i hr =>
    rw [map_mul, aeval_X]; fin_cases i <;> simp [hr, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2)]

private lemma X0_mul_sub_taylor_mem_prefixIdeal (b : T3) :
    X 0 * b - (X 0 * aeval (![X 0, 0, 0] : Fin 3 → T3) b +
      X 0 * X 2 * aeval (![X 0, 0, 0] : Fin 3 → T3) (pderiv 2 b)) ∈
        nonReducedPrefixHomogIdeal.toIdeal := by
  let ψ : T3 →ₐ[ℂ] T3 := aeval (![X 0, 0, 0] : Fin 3 → T3)
  change X 0 * b - (X 0 * ψ b + X 0 * X 2 * ψ (pderiv 2 b)) ∈ nonReducedPrefixHomogIdeal.toIdeal
  induction b using MvPolynomial.induction_on with
  | C a => simp [ψ]
  | add p q hp hq =>
    rw [show X 0 * (p + q) - (X 0 * ψ (p + q) + X 0 * X 2 * ψ (pderiv 2 (p + q))) =
        (X 0 * p - (X 0 * ψ p + X 0 * X 2 * ψ (pderiv 2 p))) +
        (X 0 * q - (X 0 * ψ q + X 0 * X 2 * ψ (pderiv 2 q))) by simp only [map_add]; ring]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    fin_cases i
    · change X 0 * (p * X 0) - (X 0 * ψ (p * X 0) + X 0 * X 2 * ψ (pderiv 2 (p * X 0))) ∈ _
      have h0 : X 0 * (p * X 0) - (X 0 * ψ (p * X 0) + X 0 * X 2 * ψ (pderiv 2 (p * X 0))) =
          X 0 * (X 0 * p - (X 0 * ψ p + X 0 * X 2 * ψ (pderiv 2 p))) := by
        simp only [ψ, pderiv_mul, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), mul_zero,
          add_zero, map_mul, aeval_X, Matrix.cons_val_zero]; ring
      exact h0 ▸ Ideal.mul_mem_left _ _ hp
    · change X 0 * (p * X 1) - (X 0 * ψ (p * X 1) + X 0 * X 2 * ψ (pderiv 2 (p * X 1))) ∈ _
      have h1 : X 0 * (p * X 1) - (X 0 * ψ (p * X 1) + X 0 * X 2 * ψ (pderiv 2 (p * X 1))) =
          p * (X 0 * X 1) := by
        simp only [ψ, pderiv_mul, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), mul_zero,
          add_zero, map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
      rw [h1, toIdeal_nonReducedPrefixHomogIdeal]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · change X 0 * (p * X 2) - (X 0 * ψ (p * X 2) + X 0 * X 2 * ψ (pderiv 2 (p * X 2))) ∈ _
      have h2 : X 0 * (p * X 2) - (X 0 * ψ (p * X 2) + X 0 * X 2 * ψ (pderiv 2 (p * X 2))) =
          X 2 * (X 0 * p - (X 0 * ψ p + X 0 * X 2 * ψ (pderiv 2 p))) +
            ψ (pderiv 2 p) * (X 0 * X 2 ^ 2) := by
        simp only [ψ, pderiv_mul, pderiv_X_self, mul_one, map_add, map_mul, aeval_X,
          Matrix.cons_val, mul_zero]; ring
      rw [h2]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hp)
        (Ideal.mul_mem_left _ _ X0_mul_X2_sq_mem_prefixIdeal)

private lemma prefixIdeal_vanish (p : T3) (hp : p ∈ nonReducedPrefixHomogIdeal.toIdeal) :
    aeval (![X 0, 0, 0] : Fin 3 → T3) p = 0 ∧
    aeval (![X 0, 0, 0] : Fin 3 → T3) (pderiv 2 p) = 0 := by
  rw [toIdeal_nonReducedPrefixHomogIdeal, Ideal.mem_span_insert] at hp
  obtain ⟨a, q, hq, rfl⟩ := hp
  rw [Ideal.mem_span_singleton] at hq; obtain ⟨b, rfl⟩ := hq
  constructor <;> simp [map_add, map_mul, map_sub, map_pow]

private lemma gen2_mul_mem_prefixIdeal {a : T3}
    (ha : (X 0 ^ 5 - X 2 ^ 5 : T3) * a ∈ nonReducedPrefixHomogIdeal.toIdeal) :
    a ∈ nonReducedPrefixHomogIdeal.toIdeal := by
  set a₀ : T3 := aeval (![0, X 1, X 2] : Fin 3 → T3) a
  have ha₀_dvd : (X 1 ^ 2 - X 2 ^ 2 : T3) ∣ a₀ := by
    have hmem := ha
    rw [toIdeal_nonReducedPrefixHomogIdeal, Ideal.mem_span_insert] at hmem
    obtain ⟨u, r, hr, hEq⟩ := hmem
    rw [Ideal.mem_span_singleton] at hr; obtain ⟨v, rfl⟩ := hr
    have hev := congrArg (aeval (![0, X 1, X 2] : Fin 3 → T3)) hEq
    simp only [map_mul, map_sub, map_add, map_pow, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, zero_pow (by decide : 5 ≠ 0), zero_sub, zero_mul,
      add_zero] at hev
    change -X 2 ^ 5 * a₀ = aeval ![0, X 1, X 2] u * (X 1 ^ 2 - X 2 ^ 2) at hev
    exact gen0_dvd_of_dvd_X_pow_mul 2 5 ⟨-aeval ![0, X 1, X 2] u, by linear_combination -hev⟩
  have ha₀_mem : a₀ ∈ nonReducedPrefixHomogIdeal.toIdeal := by
    obtain ⟨w, hw⟩ := ha₀_dvd
    rw [toIdeal_nonReducedPrefixHomogIdeal, hw]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  obtain ⟨b, hb⟩ := X0_dvd_sub_aeval_zero a
  have hX0b : (X 0 ^ 5 - X 2 ^ 5 : T3) * (X 0 * b) ∈ nonReducedPrefixHomogIdeal.toIdeal := by
    rw [← hb, mul_sub]
    exact Ideal.sub_mem _ ha (Ideal.mul_mem_left _ _ ha₀_mem)
  set b₀ : T3 := aeval (![X 0, 0, 0] : Fin 3 → T3) b
  set b₁ : T3 := aeval (![X 0, 0, 0] : Fin 3 → T3) (pderiv 2 b)
  have htaylor := X0_mul_sub_taylor_mem_prefixIdeal b
  have hq : (X 0 ^ 5 - X 2 ^ 5 : T3) * (X 0 * b₀ + X 0 * X 2 * b₁) ∈
      nonReducedPrefixHomogIdeal.toIdeal := by
    have hsub := Ideal.mul_mem_left _ (X 0 ^ 5 - X 2 ^ 5 : T3) htaylor
    have heq : (X 0 ^ 5 - X 2 ^ 5 : T3) * (X 0 * b₀ + X 0 * X 2 * b₁) =
        (X 0 ^ 5 - X 2 ^ 5) * (X 0 * b) -
          (X 0 ^ 5 - X 2 ^ 5) * (X 0 * b - (X 0 * b₀ + X 0 * X 2 * b₁)) := by ring
    exact heq ▸ Ideal.sub_mem _ hX0b hsub
  obtain ⟨hq0, hq1⟩ := prefixIdeal_vanish _ hq
  have hb₀_id : aeval (![X 0, 0, 0] : Fin 3 → T3) b₀ = b₀ := aeval_X0_idem b
  have hb₁_id : aeval (![X 0, 0, 0] : Fin 3 → T3) b₁ = b₁ := aeval_X0_idem (pderiv 2 b)
  have hb₁_pd : pderiv 2 b₁ = 0 := pderiv2_aeval_X0 (pderiv 2 b)
  simp only [map_mul, map_sub, map_add, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val,
    zero_pow (by decide : 5 ≠ 0), sub_zero, hb₀_id, hb₁_id, mul_zero, zero_mul, add_zero] at hq0
  have hb₀0 : b₀ = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hq0).resolve_left
      (pow_ne_zero 5 (X_ne_zero 0)))).resolve_left (X_ne_zero 0)
  rw [hb₀0, mul_zero, zero_add] at hq1
  simp only [pderiv_mul, map_sub, pderiv_pow, pderiv_X_self,
    pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), hb₁_pd, mul_zero, zero_mul, zero_sub, mul_one,
    add_zero, zero_add, map_add, map_mul, map_neg, map_natCast, map_pow, aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val, zero_pow (by decide : 4 ≠ 0),
    zero_pow (by decide : 5 ≠ 0), sub_zero, neg_zero, hb₁_id] at hq1
  have hb₁0 : b₁ = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hq1).resolve_left
      (pow_ne_zero 5 (X_ne_zero 0)))).resolve_left (X_ne_zero 0)
  have hX0b_mem : X 0 * b ∈ nonReducedPrefixHomogIdeal.toIdeal := by
    simpa [b₀, b₁, hb₀0, hb₁0] using htaylor
  have ha_eq : a = a₀ + X 0 * b := by linear_combination hb
  exact ha_eq ▸ Ideal.add_mem _ ha₀_mem hX0b_mem

private lemma isSMulRegular_smul_top_of_mul_mem {I : Ideal T3} {r : T3}
    (h : ∀ a, r * a ∈ I → a ∈ I) :
    IsSMulRegular (T3 ⧸ (I • ⊤ : Submodule T3 T3)) r := by
  intro x y hxy
  induction x using Submodule.Quotient.induction_on with | _ a =>
  induction y using Submodule.Quotient.induction_on with | _ b =>
  change r • Submodule.Quotient.mk a = r • Submodule.Quotient.mk b at hxy
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    Ideal.smul_eq_mul, Ideal.mul_top] at hxy
  rw [Submodule.Quotient.eq, Ideal.smul_eq_mul, Ideal.mul_top]
  exact h (a - b) (by simpa [mul_sub] using hxy)

private lemma ofList_prefix_eq :
    Ideal.ofList ([X 1 ^ 2 - X 2 ^ 2, X 0 * X 1] : List T3) =
      nonReducedPrefixHomogIdeal.toIdeal := by
  rw [toIdeal_nonReducedPrefixHomogIdeal, Ideal.ofList_cons, Ideal.ofList_singleton,
    ← Ideal.span_union, Set.singleton_union]

/-- The sequence `[X₁² - X₂², X₀ X₁, X₀⁵ - X₂⁵]` is a regular sequence in `ℂ[X₀, X₁, X₂]`,
confirming that `nonReducedPrefixIdeal` is an Artinian complete intersection. -/
theorem isRegular_nonReducedPrefixGens :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℂ)
      (List.ofFn nonReducedPrefixGens) := by
  have hlist : List.ofFn nonReducedPrefixGens =
      ([X 1 ^ 2 - X 2 ^ 2, X 0 * X 1, X 0 ^ 5 - X 2 ^ 5] : List T3) := by
    simp [nonReducedPrefixGens_def]
  rw [hlist, RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_iff_Fin]
  refine ⟨fun i ↦ ?_, fun htop ↦ ?_⟩
  · fin_cases i
    · refine isSMulRegular_smul_top_of_mul_mem fun a ha ↦ ?_
      simp only [List.take_zero, Ideal.ofList_nil, Ideal.mem_bot] at ha ⊢
      exact (mul_eq_zero.mp ha).resolve_left fun h0 ↦ by
        have := congrArg (eval (![0, 1, 0] : Fin 3 → ℂ)) h0; simp at this
    · refine isSMulRegular_smul_top_of_mul_mem fun a ha ↦ ?_
      change (X 0 * X 1 : T3) * a ∈ Ideal.ofList [X 1 ^ 2 - X 2 ^ 2] at ha
      change a ∈ Ideal.ofList [X 1 ^ 2 - X 2 ^ 2]
      rw [Ideal.ofList_singleton, Ideal.mem_span_singleton] at ha ⊢
      exact gen0_dvd_of_dvd_X_pow_mul 1 1 (gen0_dvd_of_dvd_X_pow_mul 0 1
        (by simpa [pow_one, mul_assoc] using ha))
    · refine isSMulRegular_smul_top_of_mul_mem fun a ha ↦ ?_
      change (X 0 ^ 5 - X 2 ^ 5 : T3) * a ∈ Ideal.ofList [X 1 ^ 2 - X 2 ^ 2, X 0 * X 1] at ha
      change a ∈ Ideal.ofList [X 1 ^ 2 - X 2 ^ 2, X 0 * X 1]
      rw [ofList_prefix_eq] at ha ⊢
      exact gen2_mul_mem_prefixIdeal ha
  · have htop' : (1 : T3) ∈
        (Ideal.ofList ([X 1 ^ 2 - X 2 ^ 2, X 0 * X 1, X 0 ^ 5 - X 2 ^ 5] : List T3) • ⊤ :
          Submodule T3 T3) := htop ▸ Submodule.mem_top
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← hlist, ← nonReducedPrefixIdeal_def,
      nonReducedPrefixIdeal_eq_span, Ideal.mem_span_insert] at htop'
    obtain ⟨a, q, hq, h1⟩ := htop'
    rw [Ideal.mem_span_insert] at hq; obtain ⟨b, r, hr, rfl⟩ := hq
    rw [Ideal.mem_span_singleton] at hr; obtain ⟨c, rfl⟩ := hr
    have := congrArg (eval (0 : Fin 3 → ℂ)) h1
    simp at this

/-- Artinian vanishing of `nonReducedPrefixIdeal`: its Hilbert function vanishes in every degree
`m ≥ 7`. -/
theorem hilbertFun_nonReducedPrefixIdeal_eq_zero {m : ℕ} (hm : 7 ≤ m) :
    hilbertFun ℂ 2 nonReducedPrefixIdeal m = 0 := by
  rw [nonReducedPrefixIdeal_def]
  exact hilbertFun_completeIntersection_artinian_eq_zero
    isRegular_nonReducedPrefixGens.toIsWeaklyRegular isHomogeneous_nonReducedPrefixGens
    (fun i ↦ by fin_cases i <;> decide) (by simp [Fin.sum_univ_three]; omega)

/-- The Artinian quotient `ℂ[X₀, X₁, X₂] ⧸ nonReducedPrefixIdeal` has total dimension
`2 * 2 * 5 = 20` summed over degrees `0, ..., 6`. -/
theorem sum_hilbertFun_nonReducedPrefixIdeal :
    ∑ m ∈ Finset.range 7, hilbertFun ℂ 2 nonReducedPrefixIdeal m = 20 := by
  rw [nonReducedPrefixIdeal_def]
  simpa [Fin.prod_univ_three] using sum_hilbertFun_completeIntersection_artinian
    isRegular_nonReducedPrefixGens.toIsWeaklyRegular isHomogeneous_nonReducedPrefixGens
    (fun i ↦ by fin_cases i <;> decide) (M := 7) (by simp [Fin.sum_univ_three])

/-- The prefix ideal `nonReducedPrefixHomogIdeal` has Hilbert function constantly equal to `4` in
every degree `b ≥ 2`. -/
theorem hilbertFun_nonReducedPrefixHomogIdeal_eq_four {b : ℕ} (hb : 2 ≤ b) :
    hilbertFun ℂ 2 nonReducedPrefixHomogIdeal.toIdeal b = 4 := by
  let g : Fin 2 → T3 := ![X 1 ^ 2 - X 2 ^ 2, X 0 * X 1]
  have hlist : List.ofFn nonReducedPrefixGens = List.ofFn g ++ [X 0 ^ 5 - X 2 ^ 5] := by
    simp [nonReducedPrefixGens_def, g]
  have hw := isRegular_nonReducedPrefixGens.toIsWeaklyRegular
  rw [hlist, RingTheory.Sequence.isWeaklyRegular_append_iff] at hw
  have hof : Ideal.ofList (List.ofFn g) = nonReducedPrefixHomogIdeal.toIdeal := by
    simpa [g] using ofList_prefix_eq
  rw [← hof]
  simpa [Fin.prod_univ_two] using hilbertFun_completeIntersection_codim_n_eq_prod (a := ![2, 2])
    hw.1 (fun i ↦ by fin_cases i; exacts [isHomogeneous_gen0, isHomogeneous_gen1])
    (fun i ↦ by fin_cases i <;> decide) (b := b) (by simp [Fin.sum_univ_two]; omega)

/-! ### 3. Squarefreeness of Each Generator -/

private lemma dvd_pderiv_of_mul_self_dvd (m : Fin 3) {x f : T3} (h : x * x ∣ f) :
    x ∣ pderiv m f := by
  obtain ⟨q, rfl⟩ := h
  rw [mul_assoc, pderiv_mul]
  exact ⟨pderiv m x * q + pderiv m (x * q), by ring⟩

private lemma isUnit_of_dvd_X_pow_of_ne {i j : Fin 3} (hij : i ≠ j) {k : ℕ} {x : T3}
    (hi : x ∣ X i ^ k) (hj : x ∣ X j ^ k) : IsUnit x := by
  by_contra hnu
  obtain ⟨p, hp_irr, hpx⟩ :=
    WfDvdMonoid.exists_irreducible_factor hnu
      (ne_zero_of_dvd_ne_zero (pow_ne_zero k (X_ne_zero i)) hi)
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  obtain ⟨a, ha⟩ := hp_prime.dvd_of_dvd_pow (hpx.trans hi)
  obtain ⟨u, rfl⟩ :=
    ((prime_X_T3 i).irreducible.isUnit_or_isUnit ha).resolve_left hp_irr.not_isUnit
  have hXi_p : (X i : T3) ∣ p := ⟨↑u⁻¹, by rw [ha, mul_assoc, Units.mul_inv, mul_one]⟩
  obtain ⟨q, hq⟩ := (prime_X_T3 i).dvd_of_dvd_pow ((hXi_p.trans hpx).trans hj)
  have hev := congrArg (eval (Pi.single j (1 : ℂ))) hq
  simp [Pi.single_eq_of_ne hij] at hev

/-- Every generator in `nonReducedPrefixGens` (`X₁² - X₂²`, `X₀ X₁`, and `X₀⁵ - X₂⁵`) is reduced
(`Squarefree`). -/
theorem squarefree_nonReducedPrefixGens (i : Fin 3) :
    Squarefree (nonReducedPrefixGens i) := by
  intro x hx
  fin_cases i
  · change x * x ∣ X 1 ^ 2 - X 2 ^ 2 at hx
    obtain ⟨u, hu⟩ := dvd_pderiv_of_mul_self_dvd 1 hx
    obtain ⟨v, hv⟩ := dvd_pderiv_of_mul_self_dvd 2 hx
    simp only [map_sub, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2), Nat.reduceSub, pow_one, mul_one, mul_zero,
      sub_zero, zero_sub] at hu hv
    have h2 : (C (1 / 2 : ℂ) : T3) * (2 : ℕ) = 1 := by rw [← C_eq_natCast, ← map_mul]; norm_num
    refine isUnit_of_dvd_X_pow_of_ne (i := 1) (j := 2) (by decide) (k := 1)
      ⟨C (1 / 2 : ℂ) * u, ?_⟩ ⟨-C (1 / 2 : ℂ) * v, ?_⟩
    · rw [pow_one]; linear_combination -X 1 * h2 + C (1 / 2 : ℂ) * hu
    · rw [pow_one]; linear_combination -X 2 * h2 - C (1 / 2 : ℂ) * hv
  · change x * x ∣ X 0 * X 1 at hx
    have h0 := dvd_pderiv_of_mul_self_dvd 0 hx
    have h1 := dvd_pderiv_of_mul_self_dvd 1 hx
    simp only [pderiv_mul, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), mul_one, mul_zero, add_zero] at h0 h1
    exact isUnit_of_dvd_X_pow_of_ne (i := 1) (j := 0) (by decide) (k := 1)
      (by simpa using h0) (by simpa using h1)
  · change x * x ∣ X 0 ^ 5 - X 2 ^ 5 at hx
    obtain ⟨u, hu⟩ := dvd_pderiv_of_mul_self_dvd 0 hx
    obtain ⟨v, hv⟩ := dvd_pderiv_of_mul_self_dvd 2 hx
    simp only [map_sub, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), Nat.reduceSub, mul_one, mul_zero,
      sub_zero, zero_sub] at hu hv
    have h5 : (C (1 / 5 : ℂ) : T3) * (5 : ℕ) = 1 := by rw [← C_eq_natCast, ← map_mul]; norm_num
    refine isUnit_of_dvd_X_pow_of_ne (i := 0) (j := 2) (by decide) (k := 4)
      ⟨C (1 / 5 : ℂ) * u, ?_⟩ ⟨-C (1 / 5 : ℂ) * v, ?_⟩
    · linear_combination -X 0 ^ 4 * h5 + C (1 / 5 : ℂ) * hu
    · linear_combination -X 2 ^ 4 * h5 - C (1 / 5 : ℂ) * hv

/-! ### 4. Saturation and Non-Reducedness of the Prefix Projective Subscheme -/

/-- The homogeneous prefix ideal `nonReducedPrefixHomogIdeal = (X₁² - X₂², X₀ X₁)` is saturated
with respect to the irrelevant ideal. -/
theorem isSaturated_nonReducedPrefixHomogIdeal : nonReducedPrefixHomogIdeal.IsSaturated := by
  refine isSaturated_of_exists_irrelevant_isSMulRegular
    ⟨X 0 ^ 5 - X 2 ^ 5,
      HomogeneousIdeal.mem_irrelevant_of_mem _ (by decide : 0 < 5)
        ((mem_homogeneousSubmodule 5 _).mpr isHomogeneous_gen2), ?_⟩
  intro q₁ q₂ hq
  induction q₁ using Submodule.Quotient.induction_on with | _ a =>
  induction q₂ using Submodule.Quotient.induction_on with | _ b =>
  change Submodule.Quotient.mk ((X 0 ^ 5 - X 2 ^ 5) * a) =
    Submodule.Quotient.mk ((X 0 ^ 5 - X 2 ^ 5) * b) at hq
  rw [Submodule.Quotient.eq] at hq ⊢
  exact gen2_mul_mem_prefixIdeal (by simpa [mul_sub] using hq)

/-- The prefix ideal `(X₁² - X₂², X₀ X₁)` is not radical: `(X₀ X₂)² ∈ (X₁² - X₂², X₀ X₁)` while
`X₀ X₂ ∉ (X₁² - X₂², X₀ X₁)`. -/
theorem not_isRadical_nonReducedPrefixHomogIdeal :
    ¬ nonReducedPrefixHomogIdeal.toIdeal.IsRadical := by
  intro hrad
  have hsq : (X 0 * X 2 : T3) ^ 2 ∈ nonReducedPrefixHomogIdeal.toIdeal := by
    rw [show (X 0 * X 2 : T3) ^ 2 = X 0 * (X 0 * X 2 ^ 2) by ring]
    exact Ideal.mul_mem_left _ _ X0_mul_X2_sq_mem_prefixIdeal
  have hvan := (prefixIdeal_vanish (X 0 * X 2) (hrad ⟨2, hsq⟩)).2
  simp only [pderiv_mul, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
    mul_one, zero_mul, zero_add, aeval_X, Matrix.cons_val_zero] at hvan
  exact X_ne_zero 0 hvan

/-- The projective subscheme `V(X₁² - X₂², X₀ X₁) = Proj(ℂ[X₀, X₁, X₂] ⧸ (X₁² - X₂², X₀ X₁))` in
`ℙ²_ℂ` is not reduced. -/
theorem not_isReduced_proj_nonReducedPrefix :
    ¬ AlgebraicGeometry.IsReduced
        (AlgebraicGeometry.Proj nonReducedPrefixHomogIdeal.quotientGrading) := by
  rw [isReduced_proj_iff_isRadical_of_isSaturated isSaturated_nonReducedPrefixHomogIdeal]
  exact not_isRadical_nonReducedPrefixHomogIdeal

/-! ### 5. Exact Apolar Annihilator and Waring Rank Bounds -/

private lemma exp3_eq_iff (a b c : ℕ) (γ : Fin 3 →₀ ℕ) :
    (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c = γ) ↔
      (γ 0 = a ∧ γ 1 = b ∧ γ 2 = c) :=
  ⟨by rintro rfl; simp, fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1, h2]⟩

private lemma nonReducedPrefixDualForm_eq_monomials :
    nonReducedPrefixDualForm =
      monomial (Finsupp.single 0 5 + Finsupp.single 2 1) 6 + monomial (Finsupp.single 1 6) 1 +
      monomial (Finsupp.single 1 4 + Finsupp.single 2 2) 15 +
      monomial (Finsupp.single 1 2 + Finsupp.single 2 4) 15 + monomial (Finsupp.single 2 6) 1 := by
  rw [nonReducedPrefixDualForm_def]
  simp only [monomial_eq_C_mul_X_pow, map_ofNat, map_one]; simp; ring

/-- `nonReducedPrefixDualForm` is homogeneous of degree `6`. -/
theorem isHomogeneous_nonReducedPrefixDualForm : nonReducedPrefixDualForm.IsHomogeneous 6 := by
  rw [nonReducedPrefixDualForm_eq_monomials]
  exact ((((isHomogeneous_monomial 6 (by simp)).add (isHomogeneous_monomial 1 (by simp))).add
    (isHomogeneous_monomial 15 (by simp))).add (isHomogeneous_monomial 15 (by simp))).add
    (isHomogeneous_monomial 1 (by simp))

private lemma coeff_nonReducedPrefixDualForm (γ : Fin 3 →₀ ℕ) :
    nonReducedPrefixDualForm.coeff γ =
      (if γ 0 = 5 ∧ γ 1 = 0 ∧ γ 2 = 1 then 6 else 0) +
      (if γ 0 = 0 ∧ γ 1 = 6 ∧ γ 2 = 0 then 1 else 0) +
      (if γ 0 = 0 ∧ γ 1 = 4 ∧ γ 2 = 2 then 15 else 0) +
      (if γ 0 = 0 ∧ γ 1 = 2 ∧ γ 2 = 4 then 15 else 0) +
      (if γ 0 = 0 ∧ γ 1 = 0 ∧ γ 2 = 6 then 1 else 0) := by
  rw [nonReducedPrefixDualForm_eq_monomials, coeff_add_T3, coeff_add_T3, coeff_add_T3, coeff_add_T3]
  simp only [coeff_monomial,
    show (Finsupp.single (0 : Fin 3) 5 + Finsupp.single 2 1 = γ) ↔ _ by
      simpa using exp3_eq_iff 5 0 1 γ,
    show (Finsupp.single (1 : Fin 3) 6 = γ) ↔ _ by simpa using exp3_eq_iff 0 6 0 γ,
    show (Finsupp.single (1 : Fin 3) 4 + Finsupp.single 2 2 = γ) ↔ _ by
      simpa using exp3_eq_iff 0 4 2 γ,
    show (Finsupp.single (1 : Fin 3) 2 + Finsupp.single 2 4 = γ) ↔ _ by
      simpa using exp3_eq_iff 0 2 4 γ,
    show (Finsupp.single (2 : Fin 3) 6 = γ) ↔ _ by simpa using exp3_eq_iff 0 0 6 γ]

/-- `nonReducedPrefixDualForm` is nonzero. -/
theorem nonReducedPrefixDualForm_ne_zero : nonReducedPrefixDualForm ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun p : T3 ↦ p.coeff (Finsupp.single 1 6)) h0
  rw [coeff_nonReducedPrefixDualForm, coeff_zero_T3] at hc; norm_num at hc

private lemma diffOp_X_pow_monomial (j : Fin 3) (k : ℕ) (m : Fin 3 →₀ ℕ) (a : ℂ) :
    diffOp ((X j : T3) ^ k) (monomial m a) =
      monomial (m - Finsupp.single j k) (((k.factorial * (m j).choose k : ℕ) : ℂ) * a) := by
  rw [X_pow_eq_monomial, diffOp_monomial, one_smul, LinearMap.smul_apply, hasseDeriv_monomial,
    multiFactorial_single, smul_monomial, nsmul_eq_mul,
    Finsupp.prod_single_index (by simp), Nat.cast_mul, mul_assoc]

private lemma nonReducedPrefixIdeal_le_apolarAnnihilator :
    nonReducedPrefixIdeal ≤ apolarAnnihilator nonReducedPrefixDualForm := by
  rw [nonReducedPrefixIdeal_eq_span, Ideal.span_le]; intro p hp
  simp only [SetLike.mem_coe, mem_apolarAnnihilator_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · rw [map_sub, LinearMap.sub_apply, nonReducedPrefixDualForm_eq_monomials]
    simp only [map_add, diffOp_X_pow_monomial]
    simp only [monomial_eq_C_mul_X_pow, Finsupp.tsub_apply, Finsupp.add_apply,
      Finsupp.single_apply, Fin.isValue]
    norm_num [Nat.choose]
  · rw [diffOp_mul, mul_apply_eq_comp, ← pow_one (X 0 : T3), ← pow_one (X 1 : T3),
      nonReducedPrefixDualForm_eq_monomials]
    simp only [map_add, diffOp_X_pow_monomial, Nat.factorial_one, one_mul, Nat.choose_one_right,
      Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply, Fin.isValue]
    norm_num
  · rw [map_sub, LinearMap.sub_apply, nonReducedPrefixDualForm_eq_monomials]
    simp only [map_add, diffOp_X_pow_monomial]
    simp only [monomial_eq_C_mul_X_pow, Finsupp.tsub_apply, Finsupp.add_apply,
      Finsupp.single_apply, Fin.isValue]
    norm_num [Nat.choose, Nat.factorial]

private def isStdExp (α : Fin 3 →₀ ℕ) : Prop :=
  (α 0 = 0 ∧ α 1 = 0 ∧ α 2 ≤ 6) ∨ (α 0 = 0 ∧ α 1 = 1 ∧ α 2 ≤ 4) ∨
    (1 ≤ α 0 ∧ α 0 ≤ 4 ∧ α 1 = 0 ∧ α 2 ≤ 1)

private lemma X1_pow_sub_mem_ideal (b : ℕ) :
    X 1 ^ b - X 1 ^ (b % 2) * X 2 ^ (2 * (b / 2)) ∈ nonReducedPrefixIdeal := by
  obtain ⟨q, hq⟩ : (X 1 ^ 2 - X 2 ^ 2 : T3) ∣ ((X 1 ^ 2) ^ (b / 2) - (X 2 ^ 2) ^ (b / 2)) :=
    sub_dvd_pow_sub_pow _ _ _
  rw [nonReducedPrefixIdeal_eq_span,
    show (X 1 : T3) ^ b = X 1 ^ (b % 2) * (X 1 ^ 2) ^ (b / 2) by
      rw [← pow_mul, ← pow_add, add_comm, Nat.div_add_mod],
    show (X 2 : T3) ^ (2 * (b / 2)) = (X 2 ^ 2) ^ (b / 2) by rw [pow_mul],
    ← mul_sub, hq, show (X 1 : T3) ^ (b % 2) * ((X 1 ^ 2 - X 2 ^ 2) * q) =
      X 1 ^ (b % 2) * q * (X 1 ^ 2 - X 2 ^ 2) by ring]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

private lemma exists_std_sub_mem (g : T3) :
    ∃ r : T3, (∀ α ∈ r.support, isStdExp α) ∧ g - r ∈ nonReducedPrefixIdeal := by
  have hpref_le : nonReducedPrefixHomogIdeal.toIdeal ≤ nonReducedPrefixIdeal := by
    rw [toIdeal_nonReducedPrefixHomogIdeal, nonReducedPrefixIdeal_eq_span]
    exact Ideal.span_mono fun x hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      exact hx.elim Or.inl (Or.inr ∘ Or.inl)
  have hX0Z2 : (X 0 * X 2 ^ 2 : T3) ∈ nonReducedPrefixIdeal := hpref_le X0_mul_X2_sq_mem_prefixIdeal
  have hgen1 : (X 0 * X 1 : T3) ∈ nonReducedPrefixIdeal :=
    nonReducedPrefixIdeal_eq_span ▸ Ideal.subset_span (by simp)
  have hgen2 : (X 0 ^ 5 - X 2 ^ 5 : T3) ∈ nonReducedPrefixIdeal :=
    nonReducedPrefixIdeal_eq_span ▸ Ideal.subset_span (by simp)
  have hX06 : (X 0 ^ 6 : T3) ∈ nonReducedPrefixIdeal :=
    (show (X 0 ^ 6 : T3) = X 0 * (X 0 ^ 5 - X 2 ^ 5) + X 2 ^ 3 * (X 0 * X 2 ^ 2) by ring) ▸
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hgen2) (Ideal.mul_mem_left _ _ hX0Z2)
  have hZ7 : (X 2 ^ 7 : T3) ∈ nonReducedPrefixIdeal :=
    (show (X 2 ^ 7 : T3) = (-X 2 ^ 2) * (X 0 ^ 5 - X 2 ^ 5) + X 0 ^ 4 * (X 0 * X 2 ^ 2) by ring) ▸
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hgen2) (Ideal.mul_mem_left _ _ hX0Z2)
  have hYZ5 : (X 1 * X 2 ^ 5 : T3) ∈ nonReducedPrefixIdeal :=
    (show (X 1 * X 2 ^ 5 : T3) = (-X 1) * (X 0 ^ 5 - X 2 ^ 5) + X 0 ^ 4 * (X 0 * X 1) by ring) ▸
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hgen2) (Ideal.mul_mem_left _ _ hgen1)
  induction g using MvPolynomial.induction_on' with
  | monomial α c =>
    by_cases ha0 : α 0 = 0
    · set k := 2 * (α 1 / 2) + α 2
      have hred0 : monomial α c - C c * X 1 ^ (α 1 % 2) * X 2 ^ k ∈ nonReducedPrefixIdeal := by
        rw [show (monomial α c : T3) - C c * X 1 ^ (α 1 % 2) * X 2 ^ k =
            C c * X 2 ^ α 2 * (X 1 ^ α 1 - X 1 ^ (α 1 % 2) * X 2 ^ (2 * (α 1 / 2))) by
          rw [monomial_eq_C_mul_X_pow, ha0, pow_zero, one_mul, pow_add]; ring]
        exact Ideal.mul_mem_left _ _ (X1_pow_sub_mem_ideal (α 1))
      rcases Nat.mod_two_eq_zero_or_one (α 1) with hb0 | hb1
      · by_cases hk : k ≤ 6
        · refine ⟨monomial (Finsupp.single 2 k) c, fun β hβ ↦ Or.inl ?_, ?_⟩
          · rw [Finset.mem_singleton.mp (support_monomial_subset hβ)]; simp [hk]
          · have hm : (monomial (Finsupp.single 2 k) c : T3) = C c * X 2 ^ k := by
              rw [monomial_eq_C_mul_X_pow]; simp
            rw [hm]; simpa [hb0] using hred0
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 7 ≤ k by omega)
          refine ⟨0, by simp, ?_⟩
          rw [sub_zero, ← sub_add_cancel (monomial α c) (C c * X 1 ^ (α 1 % 2) * X 2 ^ k)]
          refine Ideal.add_mem _ hred0 ((show C c * (X 1 : T3) ^ (α 1 % 2) * X 2 ^ k =
            C c * X 2 ^ m * X 2 ^ 7 by rw [hb0, hm, pow_zero, pow_add]; ring) ▸
              Ideal.mul_mem_left _ _ hZ7)
      · by_cases hk : k ≤ 4
        · refine ⟨monomial (Finsupp.single 1 1 + Finsupp.single 2 k) c,
            fun β hβ ↦ Or.inr (Or.inl ?_), ?_⟩
          · rw [Finset.mem_singleton.mp (support_monomial_subset hβ)]; simp [hk]
          · have hm : (monomial (Finsupp.single 1 1 + Finsupp.single 2 k) c : T3) =
                C c * X 1 * X 2 ^ k := by rw [monomial_eq_C_mul_X_pow]; simp; ring
            rw [hm]; simpa [hb1, pow_one, mul_assoc] using hred0
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 5 ≤ k by omega)
          refine ⟨0, by simp, ?_⟩
          rw [sub_zero, ← sub_add_cancel (monomial α c) (C c * X 1 ^ (α 1 % 2) * X 2 ^ k)]
          refine Ideal.add_mem _ hred0 ((show C c * (X 1 : T3) ^ (α 1 % 2) * X 2 ^ k =
            C c * X 2 ^ m * (X 1 * X 2 ^ 5) by rw [hb1, hm, pow_one, pow_add]; ring) ▸
              Ideal.mul_mem_left _ _ hYZ5)
    · obtain ⟨k₀, hk₀⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero ha0)
      by_cases hb0 : α 1 = 0
      · by_cases hc2 : 2 ≤ α 2
        · obtain ⟨k₂, hk₂⟩ := Nat.exists_eq_add_of_le hc2
          refine ⟨0, by simp, ?_⟩
          rw [sub_zero, show (monomial α c : T3) = C c * X 0 ^ k₀ * X 2 ^ k₂ * (X 0 * X 2 ^ 2) by
            rw [monomial_eq_C_mul_X_pow, hb0, hk₀, hk₂, pow_zero, mul_one, pow_add, pow_add,
              pow_one]; ring]
          exact Ideal.mul_mem_left _ _ hX0Z2
        · by_cases ha4 : α 0 ≤ 4
          · refine ⟨monomial α c, fun β hβ ↦ Or.inr (Or.inr ?_),
              by rw [sub_self]; exact Ideal.zero_mem _⟩
            rw [Finset.mem_singleton.mp (support_monomial_subset hβ)]
            exact ⟨by omega, ha4, hb0, by omega⟩
          · by_cases ha5 : α 0 = 5
            · refine ⟨monomial (Finsupp.single 2 (5 + α 2)) c, fun β hβ ↦ Or.inl ?_, ?_⟩
              · rw [Finset.mem_singleton.mp (support_monomial_subset hβ)]; simp; omega
              · rw [show (monomial α c : T3) - monomial (Finsupp.single 2 (5 + α 2)) c =
                    C c * X 2 ^ α 2 * (X 0 ^ 5 - X 2 ^ 5) by
                  rw [monomial_eq_C_mul_X_pow, monomial_eq_C_mul_X_pow, ha5, hb0]
                  simp [pow_add]; ring]
                exact Ideal.mul_mem_left _ _ hgen2
            · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show 6 ≤ α 0 by omega)
              refine ⟨0, by simp, ?_⟩
              rw [sub_zero, show (monomial α c : T3) = C c * X 0 ^ m * X 2 ^ α 2 * X 0 ^ 6 by
                rw [monomial_eq_C_mul_X_pow, hb0, hm, pow_zero, pow_add]; ring]
              exact Ideal.mul_mem_left _ _ hX06
      · obtain ⟨k₁, hk₁⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero hb0)
        refine ⟨0, by simp, ?_⟩
        rw [sub_zero, show (monomial α c : T3) =
            C c * X 0 ^ k₀ * X 1 ^ k₁ * X 2 ^ α 2 * (X 0 * X 1) by
          rw [monomial_eq_C_mul_X_pow, hk₀, hk₁, pow_add, pow_add, pow_one]; ring]
        exact Ideal.mul_mem_left _ _ hgen1
  | add p q hp hq =>
    obtain ⟨r₁, hr₁, hm₁⟩ := hp; obtain ⟨r₂, hr₂, hm₂⟩ := hq
    refine ⟨r₁ + r₂, fun α hα ↦ (Finset.mem_union.mp (support_add hα)).elim (hr₁ α) (hr₂ α), ?_⟩
    rw [show p + q - (r₁ + r₂) = (p - r₁) + (q - r₂) by ring]; exact Ideal.add_mem _ hm₁ hm₂

private lemma supp_nonReducedPrefixDualForm {γ : Fin 3 →₀ ℕ}
    (hγ : nonReducedPrefixDualForm.coeff γ ≠ 0) :
    (γ 0 = 5 ∧ γ 1 = 0 ∧ γ 2 = 1) ∨ (γ 0 = 0 ∧ γ 1 = 6 ∧ γ 2 = 0) ∨
    (γ 0 = 0 ∧ γ 1 = 4 ∧ γ 2 = 2) ∨ (γ 0 = 0 ∧ γ 1 = 2 ∧ γ 2 = 4) ∨
    (γ 0 = 0 ∧ γ 1 = 0 ∧ γ 2 = 6) := by
  rw [coeff_nonReducedPrefixDualForm] at hγ; by_contra h
  rcases not_or.mp h with ⟨h1, h⟩; rcases not_or.mp h with ⟨h2, h⟩
  rcases not_or.mp h with ⟨h3, h⟩; rcases not_or.mp h with ⟨h4, h5⟩
  simp [h1, h2, h3, h4, h5] at hγ

private lemma coeff_diffOp_eq (r F : T3) (β : Fin 3 →₀ ℕ) :
    (diffOp r F).coeff β = ∑ α ∈ r.support, r.coeff α * (multiFactorial α : ℂ) *
      (α.prod fun i k ↦ ((β i + k).choose k : ℂ)) * F.coeff (β + α) := by
  conv_lhs => rw [r.as_sum]
  rw [map_sum, LinearMap.sum_apply, coeff_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [diffOp_monomial, LinearMap.smul_apply, LinearMap.smul_apply, coeff_smul, coeff_smul,
    smul_eq_mul, nsmul_eq_mul, hasseDeriv_coeff]; simp only [Nat.cast_finsuppProd]; ring

private lemma eq_zero_of_isStdExp_diffOp {r : T3} (hstd : ∀ α ∈ r.support, isStdExp α)
    (hdiff : diffOp r nonReducedPrefixDualForm = 0) : r = 0 := by
  by_contra hr0
  obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hr0)
  have huniq_step : ∀ {b0 b1 b2 : ℕ} {α' : Fin 3 →₀ ℕ}, isStdExp α' →
      nonReducedPrefixDualForm.coeff
          (Finsupp.single 0 b0 + Finsupp.single 1 b1 + Finsupp.single 2 b2 + α') ≠ 0 →
      (b0 = 0 ∧ b1 = 0 ∧ b2 + α 2 = 6 ∧ α 0 = 0 ∧ α 1 = 0 ∨
       b0 = 0 ∧ (b1 + 1 = 6 ∧ b2 + α 2 = 0 ∨ b1 + 1 = 4 ∧ b2 + α 2 = 2 ∨
         b1 + 1 = 2 ∧ b2 + α 2 = 4) ∧ α 0 = 0 ∧ α 1 = 1 ∨
       b0 + α 0 = 5 ∧ b1 = 0 ∧ b2 + α 2 = 1 ∧ 1 ≤ α 0 ∧ α 0 ≤ 4 ∧ α 1 = 0) → α' = α := by
    intro b0 b1 b2 α' hα' hnz hcase; have hs := supp_nonReducedPrefixDualForm hnz
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      ↓reduceIte, zero_add, add_zero] at hs
    have hext : α' 0 = α 0 → α' 1 = α 1 → α' 2 = α 2 → α' = α :=
      fun e0 e1 e2 ↦ by ext i; fin_cases i <;> assumption
    rcases hα' with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ <;>
      rcases hs with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      rcases hcase with ⟨_, _, _, _, _⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩, _, _⟩ |
        ⟨_, _, _, _, _, _⟩ <;> exact hext (by omega) (by omega) (by omega)
  have hβ_ex : ∃ β : Fin 3 →₀ ℕ, nonReducedPrefixDualForm.coeff (β + α) ≠ 0 ∧
      ∀ α' : Fin 3 →₀ ℕ, isStdExp α' → nonReducedPrefixDualForm.coeff (β + α') ≠ 0 → α' = α := by
    rcases hstd α hα with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0l, h0u, h1, h2⟩
    · refine ⟨Finsupp.single 0 0 + Finsupp.single 1 0 + Finsupp.single 2 (6 - α 2), ?_,
        fun α' hα' hnz ↦ huniq_step hα' hnz (Or.inl ⟨rfl, rfl, by omega, h0, h1⟩)⟩
      rw [coeff_nonReducedPrefixDualForm]; simp [h0, h1, Nat.sub_add_cancel h2]
    · refine ⟨Finsupp.single 0 0 + Finsupp.single 1 (5 - 2 * ((α 2 + 1) / 2)) +
          Finsupp.single 2 (α 2 % 2), ?_,
        fun α' hα' hnz ↦ huniq_step hα' hnz (Or.inr (Or.inl ⟨rfl, by omega, h0, h1⟩))⟩
      rw [coeff_nonReducedPrefixDualForm]
      rcases (show α 2 = 0 ∨ α 2 = 1 ∨ α 2 = 2 ∨ α 2 = 3 ∨ α 2 = 4 by omega) with
        h2' | h2' | h2' | h2' | h2' <;> simp [h0, h1, h2']
    · refine ⟨Finsupp.single 0 (5 - α 0) + Finsupp.single 1 0 + Finsupp.single 2 (1 - α 2), ?_,
        fun α' hα' hnz ↦ huniq_step hα' hnz
          (Or.inr (Or.inr ⟨by omega, rfl, by omega, h0l, h0u, h1⟩))⟩
      rw [coeff_nonReducedPrefixDualForm]
      simp [show 5 - α 0 + α 0 = 5 by omega, h1, show 1 - α 2 + α 2 = 1 by omega]
  obtain ⟨β, hFne, huniq⟩ := hβ_ex
  have hcoeff := congrArg (fun p : T3 ↦ p.coeff β) hdiff
  rw [coeff_zero_T3, coeff_diffOp_eq, Finset.sum_eq_single α] at hcoeff
  · have hrc : r.coeff α ≠ 0 := mem_support_iff.mp hα
    have hmf : (multiFactorial α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (multiFactorial_ne_zero α)
    have hprod : (α.prod fun i k ↦ ((β i + k).choose k : ℂ)) ≠ 0 := by
      rw [Finsupp.prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hrc hmf) hprod) hFne hcoeff
  · intro α' hα' hne
    have : nonReducedPrefixDualForm.coeff (β + α') = 0 :=
      by_contra fun hnz ↦ hne (huniq α' (hstd α' hα') hnz)
    rw [this, mul_zero]
  · intro hnot; exact absurd hα hnot

/-- The apolar annihilator of `nonReducedPrefixDualForm` equals `nonReducedPrefixIdeal`. -/
theorem apolarAnnihilator_nonReducedPrefixDualForm :
    apolarAnnihilator nonReducedPrefixDualForm = nonReducedPrefixIdeal := by
  refine le_antisymm (fun g hg ↦ ?_) nonReducedPrefixIdeal_le_apolarAnnihilator
  rw [mem_apolarAnnihilator_iff] at hg; obtain ⟨r, hstd, hsub⟩ := exists_std_sub_mem g
  have hdiff_sub : diffOp (g - r) nonReducedPrefixDualForm = 0 :=
    mem_apolarAnnihilator_iff.mp (nonReducedPrefixIdeal_le_apolarAnnihilator hsub)
  rw [map_sub, LinearMap.sub_apply, hg, zero_sub, neg_eq_zero] at hdiff_sub
  simpa [eq_zero_of_isStdExp_diffOp hstd hdiff_sub] using hsub

private noncomputable def zeta6 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

private lemma zeta6_sq : zeta6 ^ 2 = zeta6 - 1 := by
  apply Complex.ext
  · simp only [zeta6, sq, Complex.mul_re, Complex.sub_re, Complex.one_re]
    linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp only [zeta6, sq, Complex.mul_im, Complex.sub_im, Complex.one_im]; ring

private noncomputable def eightAlphas : Fin 8 → ℂ :=
  ![1 / 6, -zeta6 ^ 2 / 6, -zeta6 / 6, -1 / 6, zeta6 ^ 2 / 6, zeta6 / 6, 1 / 2, 1 / 2]

private noncomputable def eightPoints : Fin 8 → Fin 3 → ℂ :=
  ![![1, 0, 1], ![1, 0, zeta6], ![1, 0, zeta6 ^ 2], ![1, 0, -1],
    ![1, 0, -zeta6], ![1, 0, -zeta6 ^ 2], ![0, 1, 1], ![0, 1, -1]]

/-- `nonReducedPrefixDualForm` admits an explicit length-`8` Waring decomposition in degree `6`
over `ℂ`. -/
theorem hasWaringDecomp_nonReducedPrefixDualForm_eight :
    HasWaringDecomp nonReducedPrefixDualForm 6 8 := by
  rw [hasWaringDecomp_def]; refine ⟨eightAlphas, eightPoints, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> intro h0 <;>
      (have := congrFun h0 0; have := congrFun h0 1; simp [eightPoints] at *)
  · have hz : (C zeta6 : T3) ^ 2 - C zeta6 + 1 = 0 := by
      rw [← map_pow, zeta6_sq, map_sub, map_one]; ring
    have h16 : (C (1 / 6 : ℂ) : T3) * 6 = 1 := by
      rw [show (6 : T3) = C (6 : ℂ) by rw [map_ofNat], ← map_mul]; norm_num
    have h12 : (C (1 / 2 : ℂ) : T3) * 2 = 1 := by
      rw [show (2 : T3) = C (2 : ℂ) by rw [map_ofNat], ← map_mul]; norm_num
    rw [nonReducedPrefixDualForm_def, Fin.sum_univ_eight]
    simp only [linearForm_def, Fin.sum_univ_three, eightAlphas, eightPoints, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_zero, map_one, map_neg, map_pow,
      one_mul, zero_mul, add_zero, zero_add, neg_mul]
    rw [show (C (-1 / 6 : ℂ) : T3) = -C (1 / 6 : ℂ) by rw [← map_neg]; congr 1; ring,
      show (C (-zeta6 ^ 2 / 6 : ℂ) : T3) = -C (1 / 6 : ℂ) * C zeta6 ^ 2 by
        rw [← map_pow, ← map_neg, ← map_mul]; congr 1; ring,
      show (C (-zeta6 / 6 : ℂ) : T3) = -C (1 / 6 : ℂ) * C zeta6 by
        rw [← map_neg, ← map_mul]; congr 1; ring,
      show (C (zeta6 ^ 2 / 6 : ℂ) : T3) = C (1 / 6 : ℂ) * C zeta6 ^ 2 by
        rw [← map_pow, ← map_mul]; congr 1; ring,
      show (C (zeta6 / 6 : ℂ) : T3) = C (1 / 6 : ℂ) * C zeta6 by rw [← map_mul]; congr 1; ring]
    linear_combination -6 * X 0 ^ 5 * X 2 * h16 -
      (X 1 ^ 6 + 15 * X 1 ^ 4 * X 2 ^ 2 + 15 * X 1 ^ 2 * X 2 ^ 4 + X 2 ^ 6) * h12 -
      C (1 / 6 : ℂ) * (X 0 ^ 5 * X 2 * (-24 * C zeta6 - 24) +
        X 0 ^ 3 * X 2 ^ 3 * (-40 * C zeta6 ^ 5 - 40 * C zeta6 ^ 4 - 40 * C zeta6 ^ 3 +
          40 * C zeta6 + 40) +
        X 0 * X 2 ^ 5 * (-12 * C zeta6 ^ 9 - 12 * C zeta6 ^ 8 + 12 * C zeta6 ^ 6 -
          12 * C zeta6 ^ 4 - 12 * C zeta6 ^ 3 + 12 * C zeta6 + 12)) * hz

private lemma mem_nonReducedPrefixIdeal_deg2 {q : T3} (hq : q.IsHomogeneous 2)
    (hmem : q ∈ nonReducedPrefixIdeal) :
    ∃ a b : ℂ, q = C a * (X 1 ^ 2 - X 2 ^ 2) + C b * (X 0 * X 1) := by
  rw [nonReducedPrefixIdeal_eq_span, Ideal.mem_span_insert] at hmem; obtain ⟨u, s, hs, rfl⟩ := hmem
  rw [Ideal.mem_span_insert] at hs; obtain ⟨v, t, ht, rfl⟩ := hs
  rw [Ideal.mem_span_singleton] at ht; obtain ⟨w, rfl⟩ := ht
  have h := (homogeneousComponent_eq_self hq).symm
  rw [mul_comm (X 0 ^ 5 - X 2 ^ 5) w] at h ⊢
  rw [map_add, map_add, isHomogeneous_gen0.homogeneousComponent_mul_right,
    isHomogeneous_gen1.homogeneousComponent_mul_right,
    isHomogeneous_gen2.homogeneousComponent_mul_right] at h
  simp only [le_rfl, show ¬ 5 ≤ 2 by decide, ↓reduceIte, Nat.sub_self, add_zero] at h
  obtain ⟨a, ha⟩ := eq_C_of_totalDegree_zero
    ((totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr (homogeneousComponent_isHomogeneous 0 u))
  obtain ⟨b, hb⟩ := eq_C_of_totalDegree_zero
    ((totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr (homogeneousComponent_isHomogeneous 0 v))
  exact ⟨a, b, by rw [h, ha, hb]⟩

private lemma not_hasWaringDecomp_nonReducedPrefixDualForm_le_four {r : ℕ} (hr : r ≤ 4) :
    ¬ HasWaringDecomp nonReducedPrefixDualForm 6 r := by
  rw [hasWaringDecomp_def]; rintro ⟨α, v, -, hF⟩
  let exp6 : Fin 6 → Fin 3 →₀ ℕ :=
    ![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1,
      Finsupp.single 0 1 + Finsupp.single 2 1, Finsupp.single 1 2,
      Finsupp.single 1 1 + Finsupp.single 2 1, Finsupp.single 2 2]
  have hexp6_inj : Function.Injective exp6 := fun j k hjk ↦ by
    have h0 := congrArg (fun γ : Fin 3 →₀ ℕ ↦ γ 0) hjk
    have h1 := congrArg (fun γ : Fin 3 →₀ ℕ ↦ γ 1) hjk
    have h2 := congrArg (fun γ : Fin 3 →₀ ℕ ↦ γ 2) hjk
    fin_cases j <;> fin_cases k <;> first | rfl | (simp [exp6] at h0 h1 h2)
  let Φ : (Fin 6 → ℂ) →ₗ[ℂ] T3 :=
    { toFun := fun c ↦ ∑ k : Fin 6, monomial (exp6 k) (c k)
      map_add' := fun a b ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun s a ↦ by simp [Finset.smul_sum, smul_monomial] }
  have hΦ_inj : Function.Injective Φ := fun a b hab ↦ funext fun k ↦ by
    have hc := congrArg (fun p : T3 ↦ p.coeff (exp6 k)) hab
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial] at hc
    rwa [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right fun h ↦ hjk (hexp6_inj h))
        (fun h ↦ absurd (Finset.mem_univ k) h),
      Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right fun h ↦ hjk (hexp6_inj h))
        (fun h ↦ absurd (Finset.mem_univ k) h), ite_eq_left rfl, ite_eq_left rfl] at hc
  have hΦ_hom : ∀ c, (Φ c).IsHomogeneous 2 := fun c ↦
    IsHomogeneous.sum _ _ _ fun k _ ↦ isHomogeneous_monomial (c k) (by fin_cases k <;> simp [exp6])
  let E : (Fin 6 → ℂ) →ₗ[ℂ] (Fin r → ℂ) :=
    { toFun := fun c i ↦ eval (v i) (Φ c), map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  let u₁ : Fin 6 → ℂ := ![0, 0, 0, 1, 0, -1]
  let u₂ : Fin 6 → ℂ := ![0, 1, 0, 0, 0, 0]
  have hker_le : LinearMap.ker E ≤ Submodule.span ℂ (Set.range ![u₁, u₂]) := fun c hc ↦ by
    have hdiff : diffOp (Φ c) nonReducedPrefixDualForm = 0 := by
      rw [hF, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← smul_eq_C_mul, map_smul, diffOp_linearForm_pow (v i) (hΦ_hom c) (by decide : 2 ≤ 6),
        show eval (v i) (Φ c) = 0 from congrFun hc i, map_zero, mul_zero, zero_mul, smul_zero]
    have hmemI : Φ c ∈ nonReducedPrefixIdeal := by
      rwa [← apolarAnnihilator_nonReducedPrefixDualForm, mem_apolarAnnihilator_iff]
    obtain ⟨a, b, hab⟩ := mem_nonReducedPrefixIdeal_deg2 (hΦ_hom c) hmemI
    have hc_eq : c = a • u₁ + b • u₂ := hΦ_inj <| by
      rw [hab]
      simp only [Φ, exp6, u₁, u₂, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_six,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, mul_one, mul_neg, add_zero, zero_add, monomial_eq_C_mul_X_pow]
      simp; ring
    rw [hc_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hfin_ker : 2 ≤ Module.finrank ℂ (LinearMap.ker E) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker E
    have h6 : Module.finrank ℂ (Fin 6 → ℂ) = 6 := Module.finrank_fin_fun ℂ
    have hrng : Module.finrank ℂ (LinearMap.range E) ≤ r :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun ℂ])
    omega
  have hfin_W : Module.finrank ℂ (Submodule.span ℂ (Set.range ![u₁, u₂])) ≤ 2 := by
    classical
    refine (finrank_span_le_card (Set.range ![u₁, u₂])).trans ?_
    rw [Set.toFinset_card]; exact (Fintype.card_range_le ![u₁, u₂]).trans (by simp)
  have hker_eq : LinearMap.ker E = Submodule.span ℂ (Set.range ![u₁, u₂]) :=
    Submodule.eq_of_le_of_finrank_le hker_le (hfin_W.trans hfin_ker)
  have hu₁ : u₁ ∈ LinearMap.ker E := hker_eq.symm ▸ Submodule.subset_span ⟨0, rfl⟩
  have hu₂ : u₂ ∈ LinearMap.ker E := hker_eq.symm ▸ Submodule.subset_span ⟨1, rfl⟩
  have hv02 : ∀ i : Fin r, v i 0 = 0 ∨ v i 2 = 0 := fun i ↦ by
    have h1 : v i 1 ^ 2 + -v i 2 ^ 2 = 0 := by
      have := congrFun hu₁ i
      simpa [E, Φ, exp6, u₁, Fin.sum_univ_six, monomial_eq_C_mul_X_pow] using this
    have h2 : v i 0 * v i 1 = 0 := by
      have := congrFun hu₂ i
      simpa [E, Φ, exp6, u₂, Fin.sum_univ_six, monomial_eq_C_mul_X_pow] using this
    by_cases h0 : v i 0 = 0
    · exact Or.inl h0
    · rw [mul_eq_zero] at h2
      rw [h2.resolve_left h0, zero_pow (by decide : 2 ≠ 0), zero_add,
        neg_eq_zero, sq_eq_zero_iff] at h1
      exact Or.inr h1
  let g₆ : T3 := X 0 ^ 5 * X 2
  have hg₆_hom : g₆.IsHomogeneous 6 :=
    (isHomogeneous_X_pow (R := ℂ) (0 : Fin 3) 5).mul (isHomogeneous_X ℂ (2 : Fin 3))
  have hlhs : diffOp g₆ nonReducedPrefixDualForm = C 720 := by
    rw [show g₆ = X 0 ^ 5 * X 2 ^ 1 by simp [g₆], diffOp_mul, mul_apply_eq_comp,
      nonReducedPrefixDualForm_eq_monomials]
    simp only [map_add, diffOp_X_pow_monomial]
    simp only [monomial_eq_C_mul_X_pow, Finsupp.tsub_apply, Finsupp.add_apply,
      Finsupp.single_apply, Fin.isValue]
    norm_num [Nat.choose, Nat.factorial]
  have hrhs : diffOp g₆ (∑ i : Fin r, C (α i) * linearForm (v i) ^ 6) = 0 := by
    rw [map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← smul_eq_C_mul, map_smul, diffOp_linearForm_pow_eq_C (v i) hg₆_hom]
    have hev : eval (v i) g₆ = 0 := by
      rcases hv02 i with h0 | h2 <;> [simp [g₆, h0]; simp [g₆, h2]]
    simp [hev]
  have h0 : (C 720 : T3) = 0 := hlhs.symm.trans ((congrArg (diffOp g₆) hF).trans hrhs)
  exact (by norm_num : (720 : ℂ) ≠ 0) (C_eq_zero.mp h0)

/-- Canonical Waring rank bounds for `nonReducedPrefixDualForm`:
`4 < waringRank nonReducedPrefixDualForm 6 ≤ 8`. -/
theorem waringRank_nonReducedPrefixDualForm_bounds :
    4 < waringRank nonReducedPrefixDualForm 6 ∧ waringRank nonReducedPrefixDualForm 6 ≤ 8 := by
  refine ⟨?_, waringRank_le_of_hasWaringDecomp hasWaringDecomp_nonReducedPrefixDualForm_eight⟩
  have h5 : 5 ≤ waringRank nonReducedPrefixDualForm 6 :=
    (le_waringRank_iff isHomogeneous_nonReducedPrefixDualForm).mpr fun r hr ↦ by
      by_contra! hlt; exact not_hasWaringDecomp_nonReducedPrefixDualForm_le_four (by omega) hr
  omega

/-- Bundled existence theorem for the non-reduced-prefix complete intersection example in
`ℂ[X₀, X₁, X₂]`: there exists a nonzero homogeneous degree-`6` form `F` whose apolar annihilator
is `nonReducedPrefixIdeal = (X₁² - X₂², X₀ X₁, X₀⁵ - X₂⁵)`, where the three generators form a
homogeneous regular sequence of `Squarefree` polynomials, the prefix projective subscheme
`Proj(ℂ[X₀, X₁, X₂] ⧸ (X₁² - X₂², X₀ X₁))` is not reduced, and `4 < waringRank F 6 ≤ 8`. -/
theorem exists_completeIntersectionForm_nonReducedPrefix_rank_bounds :
    ∃ F : MvPolynomial (Fin 3) ℂ, F.IsHomogeneous 6 ∧ F ≠ 0 ∧
      apolarAnnihilator F = nonReducedPrefixIdeal ∧
      (∀ i : Fin 3, (nonReducedPrefixGens i).IsHomogeneous (![2, 2, 5] i)) ∧
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin 3) ℂ) (List.ofFn nonReducedPrefixGens) ∧
      (∀ i : Fin 3, Squarefree (nonReducedPrefixGens i)) ∧
      ¬ AlgebraicGeometry.IsReduced
          (AlgebraicGeometry.Proj nonReducedPrefixHomogIdeal.quotientGrading) ∧
      4 < waringRank F 6 ∧ waringRank F 6 ≤ 8 :=
  ⟨nonReducedPrefixDualForm, isHomogeneous_nonReducedPrefixDualForm,
    nonReducedPrefixDualForm_ne_zero, apolarAnnihilator_nonReducedPrefixDualForm,
    isHomogeneous_nonReducedPrefixGens, isRegular_nonReducedPrefixGens,
    squarefree_nonReducedPrefixGens, not_isReduced_proj_nonReducedPrefix,
    waringRank_nonReducedPrefixDualForm_bounds⟩

end Papers.arxiv_2610_18346
