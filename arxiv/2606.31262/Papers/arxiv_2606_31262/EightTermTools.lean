module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, "Several classes of
   permutation pentanomials", arXiv:2606.31262, https://arxiv.org/abs/2606.31262. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31262.Background

import Mathlib.Algebra.CharP.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Eight-Term Rational and Permutation Tools over Quadratic Finite Field Extensions

This module formalizes Propositions `\label{tool}` and `\label{tool'}` and Theorems `\label{pp-8}`
and `\label{pp-8'}` from Section 3 of Zhiguo Ding's *"Several classes of permutation pentanomials"*
(`arXiv:2606.31262`), proved under standard Lean axioms:

- `frobeniusPolyMap`: the coefficientwise $q$-power Frobenius map $D(X) \mapsto D^{(q)}(X)$ on
  $F_{q^2}[X]$, with `_def` and `@[simp, grind =]` coefficient, evaluation, and degree APIs.
- `eightTermDPlus`, `eightTermDPlus_eq`: the eight-term polynomial
  $D(X) = (v X + 1)^{Q+R+S} - v (X + v)^{Q+R+S}$ when $q = p^k$ ($p$ prime, $k > 0$) and
  $Q, R, S$ are powers of $p$.
- `eightTermToolPlus`, `isPermutation_eightTermPlus_iff`: non-vanishing on $\mu_{q+1}$,
  $\mu_{q+1}$-invariance and bijection characterization of $X^{Q+R+S} D^{(q)}(1/X) / D(X)$, and
  permutation characterization of $X^r a D(X^{q-1})$ over $F_{q^2}$.
- `eightTermDMinus`, `eightTermDMinus_eq`: the eight-term polynomial
  $D(X) = (v X + 1)^{Q+R} (X + v)^S - v (X + v)^{Q+R} (v X + 1)^S$ when $q = p^k$ ($p$ prime,
  $k > 0$) and $Q, R, S$ are powers of $p$.
- `eightTermToolMinus`, `isPermutation_eightTermMinus_iff`: $\mu_{q+1}$-invariance, joint
  non-vanishing and bijection characterization of $X^{Q+R+S} D(1/X) / D(X)$ across all sign cases
  for $Q + R - S$, and permutation characterization of $X^r a D(X^{q-1})$ over $F_{q^2}$.

## Source correspondence

- `powermapcoeffs1_followup.tex` (`\label{proof}`):
  `\label{tool}` (`eightTermDPlus`, `eightTermDPlus_eq`, `eightTermToolPlus`),
  `\label{pp-8}` (`isPermutation_eightTermPlus_iff`),
  `\label{tool'}` (`eightTermDMinus`, `eightTermDMinus_eq`, `eightTermToolMinus`),
  `\label{pp-8'}` (`isPermutation_eightTermMinus_iff`).
-/

public section

namespace Papers.arxiv_2606_31262

open Polynomial

/-! ### 1. Coefficientwise Frobenius Map and Eight-Term Polynomials -/

section FrobeniusAndEightTermDefs

/-- The coefficientwise $q$-power Frobenius map $D(X) \mapsto D^{(q)}(X)$ on $F_{q^2}[X]$, raising
every coefficient of a polynomial over an $F_q$-algebra $F_{q^2}$ to its $q$-th power
($q = |F_q|$). -/
noncomputable def frobeniusPolyMap (Fq Fq2 : Type*) [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] (f : Fq2[X]) : Fq2[X] :=
  let _ : Fintype Fq := Fintype.ofFinite Fq
  f.map (FiniteField.frobeniusAlgHom Fq Fq2).toRingHom

/-- Definitional unfolding of `frobeniusPolyMap`. -/
theorem frobeniusPolyMap_def (Fq Fq2 : Type*) [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] (f : Fq2[X]) :
    frobeniusPolyMap Fq Fq2 f =
      let _ : Fintype Fq := Fintype.ofFinite Fq
      f.map (FiniteField.frobeniusAlgHom Fq Fq2).toRingHom := by rfl

/-- The $n$-th coefficient of `frobeniusPolyMap Fq Fq2 f` is `f.coeff n ^ Nat.card Fq`. -/
@[simp, grind =]
theorem coeff_frobeniusPolyMap {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] (f : Fq2[X]) (n : ℕ) :
    (frobeniusPolyMap Fq Fq2 f).coeff n = f.coeff n ^ Nat.card Fq := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simp [frobeniusPolyMap, Nat.card_eq_fintype_card]

/-- Evaluation of `frobeniusPolyMap Fq Fq2 f` at $x \in F_{q^2}$. -/
@[simp, grind =]
theorem eval_frobeniusPolyMap {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] (f : Fq2[X]) (x : Fq2) :
    (frobeniusPolyMap Fq Fq2 f).eval x = ∑ n ∈ f.support, f.coeff n ^ Nat.card Fq * x ^ n := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  rw [frobeniusPolyMap_def, eval_map, eval₂_eq_sum, sum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [Nat.card_eq_fintype_card]

/-- Evaluating `frobeniusPolyMap Fq Fq2 f` at $x^{|F_q|}$ equals `(f.eval x) ^ Nat.card Fq`. -/
theorem eval_frobeniusPolyMap_pow_natCard {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] (f : Fq2[X]) (x : Fq2) :
    (frobeniusPolyMap Fq Fq2 f).eval (x ^ Nat.card Fq) = f.eval x ^ Nat.card Fq := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let φ := (FiniteField.frobeniusAlgHom Fq Fq2).toRingHom
  have hφ : ∀ u : Fq2, φ u = u ^ Nat.card Fq := fun u ↦ by
    simp [φ, Nat.card_eq_fintype_card]
  rw [← hφ (f.eval x), ← hφ x, frobeniusPolyMap_def, eval_map, eval₂_at_apply]

/-- Over a field $F_{q^2}$, `frobeniusPolyMap` preserves `natDegree`. -/
@[simp, grind =]
theorem natDegree_frobeniusPolyMap {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2]
    [Algebra Fq Fq2] (f : Fq2[X]) :
    (frobeniusPolyMap Fq Fq2 f).natDegree = f.natDegree := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  exact natDegree_map_eq_of_injective (RingHom.injective _) _

/-- `frobeniusPolyMap Fq Fq2` sends `0` to `0`. -/
@[simp, grind =]
theorem frobeniusPolyMap_zero (Fq Fq2 : Type*) [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] :
    frobeniusPolyMap Fq Fq2 (0 : Fq2[X]) = 0 := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simp [frobeniusPolyMap]

/-- `frobeniusPolyMap Fq Fq2` sends `1` to `1`. -/
@[simp, grind =]
theorem frobeniusPolyMap_one (Fq Fq2 : Type*) [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] :
    frobeniusPolyMap Fq Fq2 (1 : Fq2[X]) = 1 := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simp [frobeniusPolyMap]

/-- `frobeniusPolyMap Fq Fq2` sends `C c` to `C (c ^ Nat.card Fq)`. -/
@[simp, grind =]
theorem frobeniusPolyMap_C {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] (c : Fq2) :
    frobeniusPolyMap Fq Fq2 (C c) = C (c ^ Nat.card Fq) := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simp [frobeniusPolyMap, Nat.card_eq_fintype_card]

/-- `frobeniusPolyMap Fq Fq2` fixes `X`. -/
@[simp, grind =]
theorem frobeniusPolyMap_X (Fq Fq2 : Type*) [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] :
    frobeniusPolyMap Fq Fq2 (X : Fq2[X]) = X := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simp [frobeniusPolyMap]

/-- `frobeniusPolyMap Fq Fq2` distributes over addition. -/
@[simp, grind =]
theorem frobeniusPolyMap_add {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] (f g : Fq2[X]) :
    frobeniusPolyMap Fq Fq2 (f + g) = frobeniusPolyMap Fq Fq2 f + frobeniusPolyMap Fq Fq2 g := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simp [frobeniusPolyMap]

/-- `frobeniusPolyMap Fq Fq2` distributes over subtraction. -/
@[simp, grind =]
theorem frobeniusPolyMap_sub {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] (f g : Fq2[X]) :
    frobeniusPolyMap Fq Fq2 (f - g) = frobeniusPolyMap Fq Fq2 f - frobeniusPolyMap Fq Fq2 g := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simp [frobeniusPolyMap]

/-- `frobeniusPolyMap Fq Fq2` distributes over multiplication. -/
@[simp, grind =]
theorem frobeniusPolyMap_mul {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] (f g : Fq2[X]) :
    frobeniusPolyMap Fq Fq2 (f * g) = frobeniusPolyMap Fq Fq2 f * frobeniusPolyMap Fq Fq2 g := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simp [frobeniusPolyMap]

/-- `frobeniusPolyMap Fq Fq2` commutes with natural powers. -/
@[simp, grind =]
theorem frobeniusPolyMap_pow {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] (f : Fq2[X]) (n : ℕ) :
    frobeniusPolyMap Fq Fq2 (f ^ n) = frobeniusPolyMap Fq Fq2 f ^ n := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  simp [frobeniusPolyMap]

/-- The eight-term polynomial associated with $Q + R + S$:
$(v^{Q+R+S}-v) X^{Q+R+S} + (v^{Q+R}-v^{S+1}) X^{Q+R} + (v^{Q+S}-v^{R+1}) X^{Q+S} +
(v^{R+S}-v^{Q+1}) X^{R+S} + (v^Q-v^{R+S+1}) X^Q + (v^R-v^{Q+S+1}) X^R +
(v^S-v^{Q+R+1}) X^S + (1-v^{Q+R+S+1})$. -/
noncomputable def eightTermDPlus {K : Type*} [Ring K] (Q R S : ℕ) (v : K) : K[X] :=
  C (v ^ (Q + R + S) - v) * X ^ (Q + R + S) +
    C (v ^ (Q + R) - v ^ (S + 1)) * X ^ (Q + R) +
    C (v ^ (Q + S) - v ^ (R + 1)) * X ^ (Q + S) +
    C (v ^ (R + S) - v ^ (Q + 1)) * X ^ (R + S) +
    C (v ^ Q - v ^ (R + S + 1)) * X ^ Q +
    C (v ^ R - v ^ (Q + S + 1)) * X ^ R +
    C (v ^ S - v ^ (Q + R + 1)) * X ^ S +
    C (1 - v ^ (Q + R + S + 1))

/-- Definitional unfolding of `eightTermDPlus`. -/
theorem eightTermDPlus_def {K : Type*} [Ring K] (Q R S : ℕ) (v : K) :
    eightTermDPlus Q R S v =
      C (v ^ (Q + R + S) - v) * X ^ (Q + R + S) +
        C (v ^ (Q + R) - v ^ (S + 1)) * X ^ (Q + R) +
        C (v ^ (Q + S) - v ^ (R + 1)) * X ^ (Q + S) +
        C (v ^ (R + S) - v ^ (Q + 1)) * X ^ (R + S) +
        C (v ^ Q - v ^ (R + S + 1)) * X ^ Q +
        C (v ^ R - v ^ (Q + S + 1)) * X ^ R +
        C (v ^ S - v ^ (Q + R + 1)) * X ^ S +
        C (1 - v ^ (Q + R + S + 1)) := by rfl

/-- Evaluation of `eightTermDPlus` at a point $x \in K$. -/
@[simp, grind =]
theorem eval_eightTermDPlus {K : Type*} [Ring K] (Q R S : ℕ) (v x : K) :
    (eightTermDPlus Q R S v).eval x =
      (v ^ (Q + R + S) - v) * x ^ (Q + R + S) +
        (v ^ (Q + R) - v ^ (S + 1)) * x ^ (Q + R) +
        (v ^ (Q + S) - v ^ (R + 1)) * x ^ (Q + S) +
        (v ^ (R + S) - v ^ (Q + 1)) * x ^ (R + S) +
        (v ^ Q - v ^ (R + S + 1)) * x ^ Q +
        (v ^ R - v ^ (Q + S + 1)) * x ^ R +
        (v ^ S - v ^ (Q + R + 1)) * x ^ S +
        (1 - v ^ (Q + R + S + 1)) := by
  simp only [eightTermDPlus, eval_add, eval_C_mul, eval_X_pow, eval_C]

/-- Coefficient-ring map of `eightTermDPlus`. -/
@[simp, grind =]
theorem map_eightTermDPlus {F K : Type*} [Ring F] [Ring K] (φ : F →+* K)
    (Q R S : ℕ) (v : F) :
    (eightTermDPlus Q R S v).map φ = eightTermDPlus Q R S (φ v) := by
  simp [eightTermDPlus]

private lemma natDegree_C_mul_X_pow_le_of_le {K : Type*} [Ring K] (c : K) {m N : ℕ}
    (hm : m ≤ N) : (C c * X ^ m).natDegree ≤ N :=
  (natDegree_C_mul_le c _).trans ((natDegree_X_pow_le m).trans hm)

private lemma natDegree_eight_sum_le {K : Type*} [Ring K]
    {c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ : K} {e₁ e₂ e₃ e₄ e₅ e₆ e₇ N : ℕ}
    (h₁ : e₁ ≤ N) (h₂ : e₂ ≤ N) (h₃ : e₃ ≤ N) (h₄ : e₄ ≤ N)
    (h₅ : e₅ ≤ N) (h₆ : e₆ ≤ N) (h₇ : e₇ ≤ N) :
    (C c₁ * X ^ e₁ + C c₂ * X ^ e₂ + C c₃ * X ^ e₃ + C c₄ * X ^ e₄ +
      C c₅ * X ^ e₅ + C c₆ * X ^ e₆ + C c₇ * X ^ e₇ + C c₈).natDegree ≤ N := by
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
        ((natDegree_add_le _ _).trans (max_le (natDegree_C_mul_X_pow_le_of_le _ h₁)
          (natDegree_C_mul_X_pow_le_of_le _ h₂)))
        (natDegree_C_mul_X_pow_le_of_le _ h₃)))
      (natDegree_C_mul_X_pow_le_of_le _ h₄)))
    (natDegree_C_mul_X_pow_le_of_le _ h₅)))
    (natDegree_C_mul_X_pow_le_of_le _ h₆)))
    (natDegree_C_mul_X_pow_le_of_le _ h₇))) (by simp))

/-- Degree bound `(eightTermDPlus Q R S v).natDegree ≤ Q + R + S`. -/
theorem natDegree_eightTermDPlus_le {K : Type*} [Ring K] (Q R S : ℕ) (v : K) :
    (eightTermDPlus Q R S v).natDegree ≤ Q + R + S := by
  rw [eightTermDPlus_def]
  exact natDegree_eight_sum_le le_rfl (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- Applying `frobeniusPolyMap` to `eightTermDPlus Q R S v` raises $v$ to $v^{|F_q|}$. -/
@[simp, grind =]
theorem frobeniusPolyMap_eightTermDPlus {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] (Q R S : ℕ) (v : Fq2) :
    frobeniusPolyMap Fq Fq2 (eightTermDPlus Q R S v) =
      eightTermDPlus Q R S (v ^ Nat.card Fq) := by
  have hpow (e : ℕ) : (v ^ e) ^ Nat.card Fq = (v ^ Nat.card Fq) ^ e := pow_right_comm v e _
  simp only [eightTermDPlus, frobeniusPolyMap_add, frobeniusPolyMap_mul, frobeniusPolyMap_C,
    frobeniusPolyMap_pow, frobeniusPolyMap_X, TauCeti.FiniteField.sub_pow_natCard, one_pow, hpow]

/-- The eight-term polynomial associated with $Q + R - S$:
$(v^{Q+R}-v^{S+1}) X^{Q+R+S} + (v^{Q+R+S}-v) X^{Q+R} + (v^Q-v^{R+S+1}) X^{Q+S} +
(v^R-v^{Q+S+1}) X^{R+S} + (v^{Q+S}-v^{R+1}) X^Q + (v^{R+S}-v^{Q+1}) X^R +
(1-v^{Q+R+S+1}) X^S + (v^S-v^{Q+R+1})$. -/
noncomputable def eightTermDMinus {K : Type*} [Ring K] (Q R S : ℕ) (v : K) : K[X] :=
  C (v ^ (Q + R) - v ^ (S + 1)) * X ^ (Q + R + S) +
    C (v ^ (Q + R + S) - v) * X ^ (Q + R) +
    C (v ^ Q - v ^ (R + S + 1)) * X ^ (Q + S) +
    C (v ^ R - v ^ (Q + S + 1)) * X ^ (R + S) +
    C (v ^ (Q + S) - v ^ (R + 1)) * X ^ Q +
    C (v ^ (R + S) - v ^ (Q + 1)) * X ^ R +
    C (1 - v ^ (Q + R + S + 1)) * X ^ S +
    C (v ^ S - v ^ (Q + R + 1))

/-- Definitional unfolding of `eightTermDMinus`. -/
theorem eightTermDMinus_def {K : Type*} [Ring K] (Q R S : ℕ) (v : K) :
    eightTermDMinus Q R S v =
      C (v ^ (Q + R) - v ^ (S + 1)) * X ^ (Q + R + S) +
        C (v ^ (Q + R + S) - v) * X ^ (Q + R) +
        C (v ^ Q - v ^ (R + S + 1)) * X ^ (Q + S) +
        C (v ^ R - v ^ (Q + S + 1)) * X ^ (R + S) +
        C (v ^ (Q + S) - v ^ (R + 1)) * X ^ Q +
        C (v ^ (R + S) - v ^ (Q + 1)) * X ^ R +
        C (1 - v ^ (Q + R + S + 1)) * X ^ S +
        C (v ^ S - v ^ (Q + R + 1)) := by rfl

/-- Evaluation of `eightTermDMinus` at a point $x \in K$. -/
@[simp, grind =]
theorem eval_eightTermDMinus {K : Type*} [Ring K] (Q R S : ℕ) (v x : K) :
    (eightTermDMinus Q R S v).eval x =
      (v ^ (Q + R) - v ^ (S + 1)) * x ^ (Q + R + S) +
        (v ^ (Q + R + S) - v) * x ^ (Q + R) +
        (v ^ Q - v ^ (R + S + 1)) * x ^ (Q + S) +
        (v ^ R - v ^ (Q + S + 1)) * x ^ (R + S) +
        (v ^ (Q + S) - v ^ (R + 1)) * x ^ Q +
        (v ^ (R + S) - v ^ (Q + 1)) * x ^ R +
        (1 - v ^ (Q + R + S + 1)) * x ^ S +
        (v ^ S - v ^ (Q + R + 1)) := by
  simp only [eightTermDMinus, eval_add, eval_C_mul, eval_X_pow, eval_C]

/-- Coefficient-ring map of `eightTermDMinus`. -/
@[simp, grind =]
theorem map_eightTermDMinus {F K : Type*} [Ring F] [Ring K] (φ : F →+* K)
    (Q R S : ℕ) (v : F) :
    (eightTermDMinus Q R S v).map φ = eightTermDMinus Q R S (φ v) := by
  simp [eightTermDMinus]

/-- Degree bound `(eightTermDMinus Q R S v).natDegree ≤ Q + R + S`. -/
theorem natDegree_eightTermDMinus_le {K : Type*} [Ring K] (Q R S : ℕ) (v : K) :
    (eightTermDMinus Q R S v).natDegree ≤ Q + R + S := by
  rw [eightTermDMinus_def]
  exact natDegree_eight_sum_le le_rfl (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- Applying `frobeniusPolyMap` to `eightTermDMinus Q R S v` raises $v$ to $v^{|F_q|}$. -/
@[simp, grind =]
theorem frobeniusPolyMap_eightTermDMinus {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [CommRing Fq2]
    [Algebra Fq Fq2] (Q R S : ℕ) (v : Fq2) :
    frobeniusPolyMap Fq Fq2 (eightTermDMinus Q R S v) =
      eightTermDMinus Q R S (v ^ Nat.card Fq) := by
  have hpow (e : ℕ) : (v ^ e) ^ Nat.card Fq = (v ^ Nat.card Fq) ^ e := pow_right_comm v e _
  simp only [eightTermDMinus, frobeniusPolyMap_add, frobeniusPolyMap_mul, frobeniusPolyMap_C,
    frobeniusPolyMap_pow, frobeniusPolyMap_X, TauCeti.FiniteField.sub_pow_natCard, one_pow, hpow]

end FrobeniusAndEightTermDefs

/-! ### 2. Characteristic-$p$ Eight-Term Expansions -/

section EightTermExpansions

private lemma charP_of_natCard_eq_prime_pow {Fq Fq2 : Type*} [Field Fq] [Finite Fq]
    [Field Fq2] [Algebra Fq Fq2] {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hq : Nat.card Fq = p ^ k) : CharP Fq2 p := by
  let _ : Fintype Fq := Fintype.ofFinite Fq
  obtain ⟨n, hqchar_prime, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  have hpow : p ^ k = (ringChar Fq) ^ (n : ℕ) := by
    rw [← hq, Nat.card_eq_fintype_card, hcard]
  have hdvd : p ∣ (ringChar Fq) ^ (n : ℕ) :=
    ⟨p ^ (k - 1), by rw [← pow_succ', Nat.sub_add_cancel hk, hpow]⟩
  have hp_eq : p = ringChar Fq :=
    ((hqchar_prime.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hdvd)).symm
  have hcharFq : CharP Fq p := hp_eq ▸ ringChar.charP Fq
  exact (RingHom.charP_iff (algebraMap Fq Fq2) (algebraMap Fq Fq2).injective p).mp hcharFq

private lemma C_mul_X_add_one_pow_prime_pow {K : Type*} [CommRing K] {p : ℕ}
    (hp : p.Prime) [CharP K p] (v : K) (i : ℕ) :
    (C v * X + 1 : K[X]) ^ p ^ i = C (v ^ p ^ i) * X ^ p ^ i + 1 := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [add_pow_char_pow, mul_pow, ← C_pow, one_pow]

private lemma X_add_C_pow_prime_pow {K : Type*} [CommRing K] {p : ℕ}
    (hp : p.Prime) [CharP K p] (v : K) (i : ℕ) :
    (X + C v : K[X]) ^ p ^ i = X ^ p ^ i + C (v ^ p ^ i) := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [add_pow_char_pow, ← C_pow]

/-- Over a commutative ring of prime characteristic $p$, when $Q, R, S$ are powers of $p$,
`eightTermDPlus Q R S v` expands to $(v X + 1)^{Q+R+S} - v (X + v)^{Q+R+S}$. -/
theorem eightTermDPlus_eq_of_charP {K : Type*} [CommRing K] {p Q R S : ℕ}
    (hp : p.Prime) [CharP K p]
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l) (v : K) :
    eightTermDPlus Q R S v =
      (C v * X + 1) ^ (Q + R + S) - C v * (X + C v) ^ (Q + R + S) := by
  rcases hQ with ⟨i, rfl⟩
  rcases hR with ⟨j, rfl⟩
  rcases hS with ⟨l, rfl⟩
  conv_rhs =>
    rw [pow_add, pow_add, pow_add, pow_add,
      C_mul_X_add_one_pow_prime_pow hp v i, C_mul_X_add_one_pow_prime_pow hp v j,
      C_mul_X_add_one_pow_prime_pow hp v l, X_add_C_pow_prime_pow hp v i,
      X_add_C_pow_prime_pow hp v j, X_add_C_pow_prime_pow hp v l]
  rw [eightTermDPlus_def]
  simp only [pow_add, pow_one, C_sub, C_mul, C_1]
  ring

/-- Over an extension $F_{q^2} / F_q$ with $q = p^k$ ($p$ prime, $k > 0$) and $Q, R, S$ powers of
$p$, `eightTermDPlus Q R S v` equals $(v X + 1)^{Q+R+S} - v (X + v)^{Q+R+S}$. -/
theorem eightTermDPlus_eq
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    {p k Q R S : ℕ} (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (v : Fq2) :
    eightTermDPlus Q R S v =
      (C v * X + 1) ^ (Q + R + S) - C v * (X + C v) ^ (Q + R + S) := by
  have _ : CharP Fq2 p := charP_of_natCard_eq_prime_pow hp hk hq
  exact eightTermDPlus_eq_of_charP hp hQ hR hS v

/-- Over a commutative ring of prime characteristic $p$, when $Q, R, S$ are powers of $p$,
`eightTermDMinus Q R S v` expands to $(v X + 1)^{Q+R} (X + v)^S - v (X + v)^{Q+R} (v X + 1)^S$.
-/
theorem eightTermDMinus_eq_of_charP {K : Type*} [CommRing K] {p Q R S : ℕ}
    (hp : p.Prime) [CharP K p]
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l) (v : K) :
    eightTermDMinus Q R S v =
      (C v * X + 1) ^ (Q + R) * (X + C v) ^ S -
        C v * (X + C v) ^ (Q + R) * (C v * X + 1) ^ S := by
  rcases hQ with ⟨i, rfl⟩
  rcases hR with ⟨j, rfl⟩
  rcases hS with ⟨l, rfl⟩
  conv_rhs =>
    rw [pow_add, pow_add,
      C_mul_X_add_one_pow_prime_pow hp v i, C_mul_X_add_one_pow_prime_pow hp v j,
      C_mul_X_add_one_pow_prime_pow hp v l, X_add_C_pow_prime_pow hp v i,
      X_add_C_pow_prime_pow hp v j, X_add_C_pow_prime_pow hp v l]
  rw [eightTermDMinus_def]
  simp only [pow_add, pow_one, C_sub, C_mul, C_1]
  ring

/-- Over an extension $F_{q^2} / F_q$ with $q = p^k$ ($p$ prime, $k > 0$) and $Q, R, S$ powers of
$p$, `eightTermDMinus Q R S v` equals
$(v X + 1)^{Q+R} (X + v)^S - v (X + v)^{Q+R} (v X + 1)^S$. -/
theorem eightTermDMinus_eq
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    {p k Q R S : ℕ} (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (v : Fq2) :
    eightTermDMinus Q R S v =
      (C v * X + 1) ^ (Q + R) * (X + C v) ^ S -
        C v * (X + C v) ^ (Q + R) * (C v * X + 1) ^ S := by
  have _ : CharP Fq2 p := charP_of_natCard_eq_prime_pow hp hk hq
  exact eightTermDMinus_eq_of_charP hp hQ hR hS v

end EightTermExpansions

/-! ### 3. Projective Rational Evaluation Helpers and Zieve's Criterion Bridge -/

section RatFuncAndZieveHelpers

private lemma evalP1_C_mul {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (f : RatFunc K) (z : Option K) :
    evalP1 (RatFunc.C c * f) z = (evalP1 f z).map (c * ·) := by
  classical
  set p := f.num
  set q := f.denom
  have hpq : IsCoprime p q := RatFunc.isCoprime_num_denom f
  have hq : q ≠ 0 := RatFunc.denom_ne_zero f
  have hpq' : IsCoprime (C c * p) q := by
    obtain ⟨a, b, hab⟩ := hpq
    exact ⟨C c⁻¹ * a, b, by
      rw [show C c⁻¹ * a * (C c * p) + b * q = C (c⁻¹ * c) * (a * p) + b * q by
          rw [map_mul]; ring,
        inv_mul_cancel₀ hc, C_1, one_mul, hab]⟩
  have hcf : RatFunc.C c * f =
      algebraMap K[X] (RatFunc K) (C c * p) / algebraMap K[X] (RatFunc K) q := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    simp only [map_mul, RatFunc.algebraMap_C]
    ring
  rw [hcf, evalP1_div_of_isCoprime hpq' hq z,
    show f = algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q from
      (RatFunc.num_div_denom f).symm,
    evalP1_div_of_isCoprime hpq hq z]
  cases z <;> dsimp only
  · rw [natDegree_C_mul hc]
    set d := max p.natDegree q.natDegree
    split_ifs with hd
    · rfl
    · simp [mul_div_assoc]
  · split_ifs with hx
    · rfl
    · simp [mul_div_assoc]

private lemma evalP1_div_some_of_eval_ne_zero {K : Type*} [Field K] {p q : K[X]} {x : K}
    (hqx : q.eval x ≠ 0) :
    evalP1 (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) (some x) =
      some (p.eval x / q.eval x) := by
  classical
  have hq : q ≠ 0 := fun h ↦ hqx (by rw [h, eval_zero])
  set f : RatFunc K := algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q
  have hdvd : f.denom ∣ q := (RatFunc.denom_dvd hq).mpr ⟨p, rfl⟩
  have hfden_x : f.denom.eval x ≠ 0 := fun h ↦ hqx (by
    obtain ⟨k, hkq⟩ := hdvd; rw [hkq, eval_mul, h, zero_mul])
  have hcross : f.num * q = p * f.denom := by
    have h1 : algebraMap K[X] (RatFunc K) f.num / algebraMap K[X] (RatFunc K) f.denom =
        algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q :=
      RatFunc.num_div_denom f
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f))
      (RatFunc.algebraMap_ne_zero hq), ← map_mul, ← map_mul] at h1
    exact RatFunc.algebraMap_injective K h1
  have heval : f.num.eval x * q.eval x = p.eval x * f.denom.eval x := by
    simpa only [eval_mul] using congrArg (eval x) hcross
  have hd := evalP1_def f (some x)
  dsimp only at hd
  rw [hd]
  simp only [hfden_x, ↓reduceIte, Option.some.injEq]
  rw [div_eq_div_iff hfden_x hqx]
  exact heval

private lemma mul_mem_muSet {Fq L : Type*} [CommMonoid L]
    {x y : L} (hx : x ∈ muSet Fq L) (hy : y ∈ muSet Fq L) : x * y ∈ muSet Fq L := by
  rw [mem_muSet] at hx hy ⊢
  rw [mul_pow, hx, hy, one_mul]

private lemma bijOn_option_map_mul_muP1Set {Fq Fq2 : Type*} [Field Fq2]
    {c : Fq2} (hc : c ∈ muSet Fq Fq2) :
    Set.BijOn (Option.map (c * ·)) (muP1Set Fq Fq2) (muP1Set Fq Fq2) := by
  have hc0 : c ≠ 0 := ne_zero_of_mem_muSet hc
  have hc_inv : c⁻¹ ∈ muSet Fq Fq2 := inv_mem_muSet_iff.mpr hc
  refine ⟨?_, ?_, ?_⟩
  · rintro (none | x) hx
    · simp at hx
    · rw [some_mem_muP1Set_iff] at hx
      simpa [some_mem_muP1Set_iff] using mul_mem_muSet hc hx
  · rintro (none | x₁) hx₁ (none | x₂) hx₂ h
    · exact absurd hx₁ (by simp)
    · exact absurd hx₁ (by simp)
    · exact absurd hx₂ (by simp)
    · simp only [Option.map_some, Option.some.injEq] at h
      rw [mul_left_cancel₀ hc0 h]
  · rintro (none | y) hy
    · simp at hy
    · rw [some_mem_muP1Set_iff] at hy
      refine ⟨some (c⁻¹ * y), some_mem_muP1Set (mul_mem_muSet hc_inv hy), ?_⟩
      simp [mul_inv_cancel_left₀ hc0]

private lemma bijOn_option_map_inv_muP1Set {Fq Fq2 : Type*} [Field Fq2] :
    Set.BijOn (Option.map (·⁻¹ : Fq2 → Fq2)) (muP1Set Fq Fq2) (muP1Set Fq Fq2) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (none | x) hx
    · simp at hx
    · rw [some_mem_muP1Set_iff] at hx
      simpa [some_mem_muP1Set_iff] using inv_mem_muSet_iff.mpr hx
  · rintro (none | x₁) hx₁ (none | x₂) hx₂ h
    · exact absurd hx₁ (by simp)
    · exact absurd hx₁ (by simp)
    · exact absurd hx₂ (by simp)
    · simp only [Option.map_some, Option.some.injEq] at h
      rw [inv_injective h]
  · rintro (none | y) hy
    · simp at hy
    · rw [some_mem_muP1Set_iff] at hy
      exact ⟨some y⁻¹, some_mem_muP1Set (inv_mem_muSet_iff.mpr hy), by simp⟩

private lemma bijOn_X_pow_mul_B_pow_muSet_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {n r : ℕ}
    (hmod : r ≡ n [MOD Nat.card Fq + 1]) {D : Fq2[X]} (hD_deg : D.natDegree ≤ n)
    (hD_ne : ∀ x ∈ muSet Fq Fq2, D.eval x ≠ 0)
    (hmap : Set.MapsTo
      (evalP1 (algebraMap Fq2[X] (RatFunc Fq2) ((frobeniusPolyMap Fq Fq2 D).reflect n) /
        algebraMap Fq2[X] (RatFunc Fq2) D))
      (muP1Set Fq Fq2) (muP1Set Fq Fq2))
    {a : Fq2} (ha : a ≠ 0) :
    Set.BijOn (fun x : Fq2 ↦ (X ^ r * (C a * D) ^ (Nat.card Fq - 1)).eval x)
      (muSet Fq Fq2) (muSet Fq Fq2) ↔
      Set.BijOn
        (evalP1 (algebraMap Fq2[X] (RatFunc Fq2) ((frobeniusPolyMap Fq Fq2 D).reflect n) /
          algebraMap Fq2[X] (RatFunc Fq2) D))
        (muP1Set Fq Fq2) (muP1Set Fq Fq2) := by
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  let _ : Fintype Fq2ˣ := Fintype.ofFinite Fq2ˣ
  set q := Nat.card Fq
  have hq_gt : 1 < q := Finite.one_lt_card
  set Dq := frobeniusPolyMap Fq Fq2 D
  set N := Dq.reflect n
  set g : RatFunc Fq2 := algebraMap Fq2[X] (RatFunc Fq2) N / algebraMap Fq2[X] (RatFunc Fq2) D
  set c : Fq2 := a ^ (q - 1)
  have hc_mem : c ∈ muSet Fq Fq2 := by
    rw [mem_muSet, ← pow_mul, show (q - 1) * (q + 1) = Fintype.card Fq2ˣ by
      rw [← Nat.card_eq_fintype_card, Nat.card_units,
        Module.natCard_eq_pow_finrank (K := Fq) (V := Fq2), hdeg, show Nat.card Fq = q from rfl]
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring]
    simpa only [c, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
      (pow_card_eq_one : Units.mk0 a ha ^ Fintype.card Fq2ˣ = 1)
  have hc0 : c ≠ 0 := ne_zero_of_mem_muSet hc_mem
  have hDq_deg : Dq.natDegree ≤ n := (natDegree_frobeniusPolyMap D).le.trans hD_deg
  have heval_eq : ∀ x ∈ muSet Fq Fq2,
      (X ^ r * (C a * D) ^ (q - 1)).eval x = c * (N.eval x / D.eval x) := fun x hx ↦ by
    have hx0 : x ≠ 0 := ne_zero_of_mem_muSet hx
    have hxq : x ^ q = x⁻¹ := pow_natCard_eq_inv_of_mem_muSet hx
    have hxr : x ^ r = x ^ n := pow_eq_pow_of_pow_eq_one_of_modEq (mem_muSet.mp hx) hmod
    have hDx : D.eval x ≠ 0 := hD_ne x hx
    have hBx : (C a * D).eval x ≠ 0 := by simp [ha, hDx]
    have hB_pow : ((C a * D).eval x) ^ (q - 1) = c * (D.eval x ^ q / D.eval x) := by
      apply mul_right_cancel₀ hBx
      calc ((C a * D).eval x) ^ (q - 1) * (C a * D).eval x
          = ((C a * D).eval x) ^ q := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ = a ^ q * D.eval x ^ q := by simp [mul_pow]
        _ = (a ^ (q - 1) * a) * (D.eval x ^ q / D.eval x * D.eval x) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega), div_mul_cancel₀ _ hDx]
        _ = c * (D.eval x ^ q / D.eval x) * (C a * D).eval x := by
          simp only [c, eval_mul, eval_C]; ring
    have hN_eval : x ^ n * D.eval x ^ q = N.eval x := by
      have hrefl := Polynomial.eval₂_inv_reflect_mul_pow Dq (RingHom.id Fq2)
        (inv_ne_zero hx0) hDq_deg
      simp only [eval₂_id, inv_inv] at hrefl
      rw [← eval_frobeniusPolyMap_pow_natCard D x, hxq]
      change x ^ n * Dq.eval x⁻¹ = N.eval x
      rw [← hrefl, show N = Dq.reflect n from rfl, inv_pow]
      field_simp [hx0]
    rw [eval_mul, eval_pow, eval_X, eval_pow, hxr, hB_pow]
    calc x ^ n * (c * (D.eval x ^ q / D.eval x))
        = c * ((x ^ n * D.eval x ^ q) / D.eval x) := by ring
      _ = c * (N.eval x / D.eval x) := by rw [hN_eval]
  have hphi_bij :
      Set.BijOn (fun x : Fq2 ↦ N.eval x / D.eval x) (muSet Fq Fq2) (muSet Fq Fq2) ↔
        Set.BijOn (evalP1 g) (muP1Set Fq Fq2) (muP1Set Fq Fq2) := by
    constructor
    · intro hφ
      refine ⟨hmap, fun z₁ hz₁ z₂ hz₂ h ↦ ?_, fun w hw ↦ ?_⟩
      · rcases z₁ with none | x₁; · simp at hz₁
        rcases z₂ with none | x₂; · simp at hz₂
        rw [some_mem_muP1Set_iff] at hz₁ hz₂
        rw [evalP1_div_some_of_eval_ne_zero (hD_ne x₁ hz₁),
          evalP1_div_some_of_eval_ne_zero (hD_ne x₂ hz₂), Option.some.injEq] at h
        rw [hφ.injOn hz₁ hz₂ h]
      · rcases w with none | y; · simp at hw
        rw [some_mem_muP1Set_iff] at hw
        obtain ⟨x, hx, rfl⟩ := hφ.surjOn hw
        exact ⟨some x, some_mem_muP1Set hx, evalP1_div_some_of_eval_ne_zero (hD_ne x hx)⟩
    · intro hg
      refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ h ↦ ?_, fun y hy ↦ ?_⟩
      · have hmem := hmap (some_mem_muP1Set hx)
        rwa [evalP1_div_some_of_eval_ne_zero (hD_ne x hx), some_mem_muP1Set_iff] at hmem
      · dsimp only at h
        exact Option.some.inj (hg.injOn (some_mem_muP1Set hx₁) (some_mem_muP1Set hx₂) (by
          rw [evalP1_div_some_of_eval_ne_zero (hD_ne x₁ hx₁),
            evalP1_div_some_of_eval_ne_zero (hD_ne x₂ hx₂), h]))
      · obtain ⟨z, hz, hgz⟩ := hg.surjOn (some_mem_muP1Set hy)
        rcases z with none | x; · simp at hz
        rw [some_mem_muP1Set_iff] at hz
        rw [evalP1_div_some_of_eval_ne_zero (hD_ne x hz), Option.some.injEq] at hgz
        exact ⟨x, hz, hgz⟩
  have hmul_bij :
      Set.BijOn (fun x : Fq2 ↦ c * (N.eval x / D.eval x)) (muSet Fq Fq2) (muSet Fq Fq2) ↔
        Set.BijOn (fun x : Fq2 ↦ N.eval x / D.eval x) (muSet Fq Fq2) (muSet Fq Fq2) := by
    have hc_bij : Set.BijOn (fun y : Fq2 ↦ c * y) (muSet Fq Fq2) (muSet Fq Fq2) :=
      ⟨fun _ hy ↦ mul_mem_muSet hc_mem hy, fun _ _ _ _ h ↦ mul_left_cancel₀ hc0 h,
        fun y hy ↦ ⟨c⁻¹ * y, mul_mem_muSet (inv_mem_muSet_iff.mpr hc_mem) hy,
          mul_inv_cancel_left₀ hc0 y⟩⟩
    have hc_inv_bij : Set.BijOn (fun y : Fq2 ↦ c⁻¹ * y) (muSet Fq Fq2) (muSet Fq Fq2) :=
      ⟨fun _ hy ↦ mul_mem_muSet (inv_mem_muSet_iff.mpr hc_mem) hy,
        fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hc0) h,
        fun y hy ↦ ⟨c * y, mul_mem_muSet hc_mem hy, inv_mul_cancel_left₀ hc0 y⟩⟩
    exact ⟨fun h ↦ (hc_inv_bij.comp h).congr fun x _ ↦ inv_mul_cancel_left₀ hc0 _,
      fun h ↦ hc_bij.comp h⟩
  rw [← hphi_bij, ← hmul_bij]
  exact ⟨fun h ↦ h.congr heval_eq, fun h ↦ h.congr fun x hx ↦ (heval_eq x hx).symm⟩

end RatFuncAndZieveHelpers

/-! ### 4. Conjugated Power Rational Function and `eightTermToolPlus` (`\label{tool}`) -/

section EightTermPlusSection

private noncomputable def conjRatFn {K : Type*} [Field K] (v : K) (k : ℕ) : RatFunc K :=
  let ρ : RatFunc K := RatFunc.mobiusOf v 1 1 v
  (-RatFunc.C v * ρ ^ k + 1) / (ρ ^ k - RatFunc.C v)

private lemma isCoprime_conj_num_denom {K : Type*} [Field K] {v : K} (hv2 : v ^ 2 ≠ 1) (k : ℕ) :
    IsCoprime (-C v * (C v * X + 1) ^ k + (X + C v) ^ k)
      ((C v * X + 1) ^ k - C v * (X + C v) ^ k) := by
  have hv2_sub : (v ^ 2 - 1 : K) ≠ 0 := sub_ne_zero.mpr hv2
  have h1_sub_v2 : (1 - v ^ 2 : K) ≠ 0 := sub_ne_zero.mpr hv2.symm
  have hAB : IsCoprime ((C v * X + 1) ^ k) ((X + C v) ^ k) :=
    IsCoprime.pow ⟨C (1 - v ^ 2)⁻¹, C (-v * (1 - v ^ 2)⁻¹), by
      rw [show C (1 - v ^ 2)⁻¹ * (C v * X + 1) + C (-v * (1 - v ^ 2)⁻¹) * (X + C v) =
          C (1 - v ^ 2)⁻¹ * (1 - C v ^ 2) by simp only [C_neg, C_mul]; ring,
        ← C_pow, ← C_1, ← C_sub, ← C_mul, inv_mul_cancel₀ h1_sub_v2, C_1]⟩
  obtain ⟨u₁, u₂, hu⟩ := hAB
  exact ⟨C (v ^ 2 - 1)⁻¹ * (-C v * u₁ - u₂), C (v ^ 2 - 1)⁻¹ * (-u₁ - C v * u₂), by
    rw [show C (v ^ 2 - 1)⁻¹ * (-C v * u₁ - u₂) * (-C v * (C v * X + 1) ^ k + (X + C v) ^ k) +
        C (v ^ 2 - 1)⁻¹ * (-u₁ - C v * u₂) * ((C v * X + 1) ^ k - C v * (X + C v) ^ k) =
        C (v ^ 2 - 1)⁻¹ * (C v ^ 2 - 1) * (u₁ * (C v * X + 1) ^ k + u₂ * (X + C v) ^ k) by ring,
      ← C_pow, ← C_1, ← C_sub, ← C_mul, inv_mul_cancel₀ hv2_sub, C_1, one_mul, hu]⟩

private lemma conj_denom_ne_zero {K : Type*} [Field K] {v : K} (hv2 : v ^ 2 ≠ 1) (k : ℕ) :
    (C v * X + 1) ^ k - C v * (X + C v) ^ k ≠ 0 := by
  intro h0
  rcases eq_or_ne k 0 with rfl | hk
  · rw [pow_zero, pow_zero, mul_one] at h0
    have h1v := congrArg (eval 0) h0
    simp only [eval_sub, eval_one, eval_C, eval_zero] at h1v
    exact hv2 (by rw [show v = 1 by linear_combination -h1v, one_pow])
  · have h1_sub_v2 : (1 - v ^ 2 : K) ≠ 0 := sub_ne_zero.mpr hv2.symm
    obtain ⟨u₁, u₂, hu⟩ := IsCoprime.pow (n := k) ⟨C (1 - v ^ 2)⁻¹, C (-v * (1 - v ^ 2)⁻¹), by
      rw [show C (1 - v ^ 2)⁻¹ * (C v * X + 1) + C (-v * (1 - v ^ 2)⁻¹) * (X + C v) =
          C (1 - v ^ 2)⁻¹ * (1 - C v ^ 2) by simp only [C_neg, C_mul]; ring,
        ← C_pow, ← C_1, ← C_sub, ← C_mul, inv_mul_cancel₀ h1_sub_v2, C_1]⟩
    have hdvd : (X + C v) ^ k ∣ 1 := ⟨u₁ * C v + u₂, by
      calc 1 = u₁ * (C v * X + 1) ^ k + u₂ * (X + C v) ^ k := hu.symm
        _ = (X + C v) ^ k * (u₁ * C v + u₂) := by rw [sub_eq_zero.mp h0]; ring⟩
    have hdeg_le := natDegree_le_of_dvd hdvd one_ne_zero
    rw [(monic_X_add_C v).natDegree_pow, natDegree_X_add_C, mul_one, natDegree_one] at hdeg_le
    omega

private lemma conjRatFn_eq_div {K : Type*} [Field K] (v : K) (k : ℕ) :
    conjRatFn v k =
      algebraMap K[X] (RatFunc K) (-C v * (C v * X + 1) ^ k + (X + C v) ^ k) /
        algebraMap K[X] (RatFunc K) ((C v * X + 1) ^ k - C v * (X + C v) ^ k) := by
  let aR := algebraMap K[X] (RatFunc K) (C v * X + 1)
  let bR := algebraMap K[X] (RatFunc K) (X + C v)
  have hbRn_ne : bR ^ k ≠ 0 := pow_ne_zero k (RatFunc.algebraMap_ne_zero (monic_X_add_C v).ne_zero)
  simp only [conjRatFn]
  rw [show RatFunc.mobiusOf v 1 1 v = aR / bR by simp [RatFunc.mobiusOf_def, aR, bR],
    show algebraMap K[X] (RatFunc K) (-C v * (C v * X + 1) ^ k + (X + C v) ^ k) =
      -RatFunc.C v * aR ^ k + bR ^ k by simp [aR, bR],
    show algebraMap K[X] (RatFunc K) ((C v * X + 1) ^ k - C v * (X + C v) ^ k) =
      aR ^ k - RatFunc.C v * bR ^ k by simp [aR, bR],
    div_pow]
  field_simp [hbRn_ne]

private lemma conjRatFn_ne_zero {K : Type*} [Field K] {v : K} (hv2 : v ^ 2 ≠ 1)
    {k : ℕ} (hk : 0 < k) : conjRatFn v k ≠ 0 := by
  rw [conjRatFn_eq_div]
  refine div_ne_zero (RatFunc.algebraMap_ne_zero ?_)
    (RatFunc.algebraMap_ne_zero (conj_denom_ne_zero hv2 k))
  intro h0
  rcases eq_or_ne v 0 with rfl | hv0
  · simp at h0
  · have heval := congrArg (eval (-v)) h0
    simp only [eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_X, eval_one, neg_add_cancel,
      zero_pow hk.ne', add_zero, eval_zero, mul_eq_zero, neg_eq_zero, pow_eq_zero_iff hk.ne']
      at heval
    rcases heval with rfl | h1v
    · exact hv0 rfl
    · exact hv2 (by linear_combination -h1v)

private lemma conj_denom_eval_ne_zero_of_mem_muSet
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {v : Fq2}
    (hv_mem : v ∈ Set.range (algebraMap Fq Fq2) ∨ v ∈ muSet Fq Fq2)
    (hv2 : v ^ 2 ≠ 1) {k : ℕ} (hk : 0 < k) :
    ∀ x ∈ muSet Fq Fq2, ((C v * X + 1) ^ k - C v * (X + C v) ^ k).eval x ≠ 0 := by
  intro x hx hdx
  obtain ⟨_, _, hmap, _⟩ := conj_X_pow_maps_and_perm_iff hdeg hv_mem hv2 hk
  change Set.MapsTo (evalP1 (conjRatFn v k)) (muP1Set Fq Fq2) (muP1Set Fq Fq2) at hmap
  have hmem := hmap (some_mem_muP1Set hx)
  rw [conjRatFn_eq_div, evalP1_div_of_isCoprime (isCoprime_conj_num_denom hv2 k)
    (conj_denom_ne_zero hv2 k) (some x)] at hmem
  simp only [hdx, ↓reduceIte] at hmem
  simp at hmem

private lemma evalP1_conjRatFn_inv
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {v : Fq2}
    (hv_mem : v ∈ Set.range (algebraMap Fq Fq2) ∨ v ∈ muSet Fq Fq2)
    (hv2 : v ^ 2 ≠ 1) {k : ℕ} (hk : 0 < k) :
    Set.MapsTo (evalP1 (conjRatFn v k)⁻¹) (muP1Set Fq Fq2) (muP1Set Fq Fq2) ∧
      (Set.BijOn (evalP1 (conjRatFn v k)⁻¹) (muP1Set Fq Fq2) (muP1Set Fq Fq2) ↔
        Set.BijOn (evalP1 (conjRatFn v k)) (muP1Set Fq Fq2) (muP1Set Fq Fq2)) := by
  classical
  obtain ⟨_, _, hmap, _⟩ := conj_X_pow_maps_and_perm_iff hdeg hv_mem hv2 hk
  change Set.MapsTo (evalP1 (conjRatFn v k)) (muP1Set Fq Fq2) (muP1Set Fq Fq2) at hmap
  have hne : conjRatFn v k ≠ 0 := conjRatFn_ne_zero hv2 hk
  have heval_inv : ∀ z ∈ muP1Set Fq Fq2,
      evalP1 (conjRatFn v k)⁻¹ z = Option.map (·⁻¹) (evalP1 (conjRatFn v k) z) := by
    intro z hz
    obtain ⟨y, hy, hy_eq⟩ := (mem_muP1Set _).mp (hmap hz)
    have hy0 : y ≠ 0 := ne_zero_of_mem_muSet (mem_muSet.mpr hy)
    rw [evalP1_inv hne z, hy_eq]
    simp [hy0]
  have hmap_inv : Set.MapsTo (evalP1 (conjRatFn v k)⁻¹) (muP1Set Fq Fq2) (muP1Set Fq Fq2) :=
    fun z hz ↦ by rw [heval_inv z hz]; exact bijOn_option_map_inv_muP1Set.mapsTo (hmap hz)
  refine ⟨hmap_inv, ?_⟩
  have hcongr : Set.BijOn (evalP1 (conjRatFn v k)⁻¹) (muP1Set Fq Fq2) (muP1Set Fq Fq2) ↔
      Set.BijOn (Option.map (·⁻¹ : Fq2 → Fq2) ∘ evalP1 (conjRatFn v k))
        (muP1Set Fq Fq2) (muP1Set Fq Fq2) :=
    ⟨fun h ↦ h.congr heval_inv, fun h ↦ h.congr fun z hz ↦ (heval_inv z hz).symm⟩
  rw [hcongr]
  exact ⟨fun h ↦ (bijOn_option_map_inv_muP1Set.comp h).congr fun z _ ↦ by
      dsimp only [Function.comp_apply]
      cases evalP1 (conjRatFn v k) z <;> simp,
    fun h ↦ bijOn_option_map_inv_muP1Set.comp h⟩

private lemma natDegree_C_mul_X_add_one_le {K : Type*} [CommRing K] (v : K) :
    (C v * X + 1 : K[X]).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le v _).trans natDegree_X_le) (by simp))

private lemma natDegree_X_add_C_le {K : Type*} [CommRing K] (v : K) :
    (X + C v : K[X]).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))

private lemma reflect_one_C_mul_X_add_one {K : Type*} [CommRing K] (v : K) :
    (C v * X + 1 : K[X]).reflect 1 = X + C v := by
  rw [reflect_add, reflect_C_mul, reflect_one_X, reflect_one, pow_one, mul_one, add_comm]

private lemma reflect_one_X_add_C {K : Type*} [CommRing K] (v : K) :
    (X + C v : K[X]).reflect 1 = C v * X + 1 := by
  rw [reflect_add, reflect_one_X, reflect_C, pow_one, add_comm]

private lemma reflect_C_mul_X_add_one_pow {K : Type*} [CommRing K] (v : K) (m : ℕ) :
    ((C v * X + 1 : K[X]) ^ m).reflect m = (X + C v) ^ m := by
  simpa only [Nat.mul_one, reflect_one_C_mul_X_add_one] using
    reflect_pow _ (natDegree_C_mul_X_add_one_le v) m

private lemma reflect_X_add_C_pow {K : Type*} [CommRing K] (v : K) (m : ℕ) :
    ((X + C v : K[X]) ^ m).reflect m = (C v * X + 1) ^ m := by
  simpa only [Nat.mul_one, reflect_one_X_add_C] using
    reflect_pow _ (natDegree_X_add_C_le v) m

private lemma reflect_sub_poly {R : Type*} [Ring R] (f g : R[X]) (N : ℕ) :
    (f - g).reflect N = f.reflect N - g.reflect N := by
  ext; simp

/-- **Eight-term rational tool (sum case)**: when $q = p^k$ ($p$ prime, $k > 0$), $Q, R, S$ are
powers of $p$, $n = Q + R + S$, $v \in F_q \cup \mu_{q+1}$ with $v^2 \neq 1$, and
$D(X) = \mathrm{eightTermDPlus}\, Q\, R\, S\, v$, $D(X)$ has no roots in $\mu_{q+1}$,
$g(X) = X^n D^{(q)}(1/X) / D(X)$ maps $\mu_{q+1}$ into itself, and $g$ permutes $\mu_{q+1}$ if and
only if either $v \in F_q$ and $\gcd(n, q + 1) = 1$, or $v \in \mu_{q+1}$ and
$\gcd(n, q - 1) = 1$. -/
theorem eightTermToolPlus
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    {v : Fq2} (hv_mem : v ∈ Set.range (algebraMap Fq Fq2) ∨ v ∈ muSet Fq Fq2)
    (hv2 : v ^ 2 ≠ 1) :
    let n : ℕ := Q + R + S
    let D : Fq2[X] := eightTermDPlus Q R S v
    let N : Fq2[X] := (frobeniusPolyMap Fq Fq2 D).reflect n
    let g : RatFunc Fq2 :=
      algebraMap Fq2[X] (RatFunc Fq2) N / algebraMap Fq2[X] (RatFunc Fq2) D
    (∀ x ∈ muSet Fq Fq2, D.eval x ≠ 0) ∧
      Set.MapsTo (evalP1 g) (muP1Set Fq Fq2) (muP1Set Fq Fq2) ∧
      (Set.BijOn (evalP1 g) (muP1Set Fq Fq2) (muP1Set Fq Fq2) ↔
        (v ∈ Set.range (algebraMap Fq Fq2) ∧ Nat.Coprime n (Nat.card Fq + 1)) ∨
        (v ∈ muSet Fq Fq2 ∧ Nat.Coprime n (Nat.card Fq - 1))) := by
  intro n D N g
  have hn_pos : 0 < n := by
    rcases hQ with ⟨i, rfl⟩
    exact Nat.add_pos_left (Nat.add_pos_left (pow_pos hp.pos i) R) S
  have hD_eq : D = (C v * X + 1) ^ n - C v * (X + C v) ^ n :=
    eightTermDPlus_eq hp hk hq hQ hR hS v
  have hD_ne : ∀ x ∈ muSet Fq Fq2, D.eval x ≠ 0 := by
    rw [hD_eq]
    exact conj_denom_eval_ne_zero_of_mem_muSet hdeg hv_mem hv2 hn_pos
  have hDq_eq : frobeniusPolyMap Fq Fq2 D =
      (C (v ^ Nat.card Fq) * X + 1) ^ n - C (v ^ Nat.card Fq) * (X + C (v ^ Nat.card Fq)) ^ n := by
    rw [show D = eightTermDPlus Q R S v from rfl, frobeniusPolyMap_eightTermDPlus,
      eightTermDPlus_eq hp hk hq hQ hR hS (v ^ Nat.card Fq)]
  have hN_eq : N =
      (X + C (v ^ Nat.card Fq)) ^ n - C (v ^ Nat.card Fq) * (C (v ^ Nat.card Fq) * X + 1) ^ n := by
    dsimp only [N]
    rw [hDq_eq, reflect_sub_poly, reflect_C_mul, reflect_C_mul_X_add_one_pow, reflect_X_add_C_pow]
  obtain ⟨_, _, hconj_map, _, hconj_bij⟩ := conj_X_pow_maps_and_perm_iff hdeg hv_mem hv2 hn_pos
  change Set.MapsTo (evalP1 (conjRatFn v n)) (muP1Set Fq Fq2) (muP1Set Fq Fq2) at hconj_map
  change Set.BijOn (evalP1 (conjRatFn v n)) (muP1Set Fq Fq2) (muP1Set Fq Fq2) ↔ _ at hconj_bij
  refine ⟨hD_ne, ?_⟩
  rcases hv_mem with hv_r | hv_m
  · have hvq : v ^ Nat.card Fq = v :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap v).mpr hv_r
    have hg_eq : g = conjRatFn v n := by
      dsimp only [g]
      rw [hN_eq, hD_eq, hvq, conjRatFn_eq_div,
        show (X + C v) ^ n - C v * (C v * X + 1) ^ n = -C v * (C v * X + 1) ^ n + (X + C v) ^ n by
          ring]
    rw [hg_eq]
    exact ⟨hconj_map, hconj_bij⟩
  · have hv0 : v ≠ 0 := ne_zero_of_mem_muSet hv_m
    have hvq : v ^ Nat.card Fq = v⁻¹ := pow_natCard_eq_inv_of_mem_muSet hv_m
    set c : Fq2 := (-v ^ (n + 1))⁻¹
    have hc_mem : c ∈ muSet Fq Fq2 :=
      inv_mem_muSet_iff.mpr (neg_mem_muSet_iff.mpr (pow_mem_muSet hv_m (n + 1)))
    have hc0 : c ≠ 0 := ne_zero_of_mem_muSet hc_mem
    have hN_factor : N = C c * (-C v * (C v * X + 1) ^ n + (X + C v) ^ n) := by
      rw [hN_eq, hvq]
      have hA_inv : X + C v⁻¹ = C v⁻¹ * (C v * X + 1) := by
        rw [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hv0, C_1, one_mul, mul_one, add_comm]
      have hB_inv : C v⁻¹ * X + 1 = C v⁻¹ * (X + C v) := by
        rw [mul_add, ← C_mul, inv_mul_cancel₀ hv0, C_1]
      have hvC : (C v : Fq2[X]) * C v⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hv0, C_1]
      have hc_eq : c = -(v⁻¹) ^ (n + 1) := by simp [c, inv_pow]
      rw [hA_inv, hB_inv, mul_pow, mul_pow, hc_eq, C_neg, pow_succ, C_mul, C_pow]
      linear_combination -hvC * (C v⁻¹) ^ n * (C v * X + 1) ^ n
    have hg_eq : g = RatFunc.C c * conjRatFn v n := by
      dsimp only [g]
      rw [hN_factor, hD_eq, conjRatFn_eq_div, map_mul, RatFunc.algebraMap_C]
      ring
    have heval_c : ∀ z, evalP1 g z = Option.map (c * ·) (evalP1 (conjRatFn v n) z) := by
      intro z
      rw [hg_eq, evalP1_C_mul hc0]
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · rw [heval_c z]
      exact (bijOn_option_map_mul_muP1Set hc_mem).mapsTo (hconj_map hz)
    · have hcongr : Set.BijOn (evalP1 g) (muP1Set Fq Fq2) (muP1Set Fq Fq2) ↔
          Set.BijOn (Option.map (c * ·) ∘ evalP1 (conjRatFn v n))
            (muP1Set Fq Fq2) (muP1Set Fq Fq2) :=
        ⟨fun h ↦ h.congr fun z _ ↦ heval_c z, fun h ↦ h.congr fun z _ ↦ (heval_c z).symm⟩
      rw [hcongr, ← hconj_bij]
      have hc_inv_mem : c⁻¹ ∈ muSet Fq Fq2 := inv_mem_muSet_iff.mpr hc_mem
      exact ⟨fun h ↦ ((bijOn_option_map_mul_muP1Set hc_inv_mem).comp h).congr fun z _ ↦ by
          dsimp only [Function.comp_apply]
          cases evalP1 (conjRatFn v n) z <;> simp [inv_mul_cancel_left₀ hc0],
        fun h ↦ (bijOn_option_map_mul_muP1Set hc_mem).comp h⟩

/-- **Permutation classification for eight-term sum polynomials**: for $q = p^k$ ($p$ prime,
$k > 0$), $Q, R, S$ powers of $p$, $r > 0$ with $r \equiv Q + R + S \pmod{q + 1}$,
$v \in F_q \cup \mu_{q+1}$ with $v^2 \neq 1$, $a \in F_{q^2}^*$, and
$B(X) = a \cdot \mathrm{eightTermDPlus}\, Q\, R\, S\, v$, the polynomial $X^r B(X^{q-1})$ permutes
$F_{q^2}$ if and only if $\gcd(r, q - 1) = 1$, and either $v \in F_q$ and
$\gcd(Q + R + S, q + 1) = 1$, or $v \in \mu_{q+1}$ and $\gcd(Q + R + S, q - 1) = 1$. -/
theorem isPermutation_eightTermPlus_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    {v : Fq2} (hv_mem : v ∈ Set.range (algebraMap Fq Fq2) ∨ v ∈ muSet Fq Fq2)
    (hv2 : v ^ 2 ≠ 1) {a : Fq2} (ha : a ≠ 0) :
    let B : Fq2[X] := C a * eightTermDPlus Q R S v
    (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      Nat.Coprime r (Nat.card Fq - 1) ∧
        ((v ∈ Set.range (algebraMap Fq Fq2) ∧ Nat.Coprime (Q + R + S) (Nat.card Fq + 1)) ∨
         (v ∈ muSet Fq Fq2 ∧ Nat.Coprime (Q + R + S) (Nat.card Fq - 1))) := by
  intro B
  obtain ⟨hD_ne, hmap, hbij⟩ := eightTermToolPlus hdeg hp hk hq hQ hR hS hv_mem hv2
  rw [perm_X_pow_mul_comp_X_pow_sub_one_iff hdeg hr B,
    bijOn_X_pow_mul_B_pow_muSet_iff hdeg hmod (natDegree_eightTermDPlus_le Q R S v)
      hD_ne hmap ha,
    hbij]

end EightTermPlusSection

/-! ### 5. Eight-Term Difference Tool (`\label{tool'}`) and Permutation Theorem (`\label{pp-8'}`) -/

section EightTermMinusSection

private lemma eightTermDMinus_eval_neg_eq_zero
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    {p k Q R S : ℕ} (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    {v : Fq2} (hv_m : v ∈ muSet Fq Fq2) :
    -v ∈ muSet Fq Fq2 ∧ (eightTermDMinus Q R S v).eval (-v) = 0 := by
  refine ⟨neg_mem_muSet_iff.mpr hv_m, ?_⟩
  rcases hQ with ⟨i, rfl⟩
  rcases hR with ⟨j, rfl⟩
  rcases hS with ⟨l, rfl⟩
  have hQR_pos : 0 < p ^ i + p ^ j := Nat.add_pos_left (pow_pos hp.pos i) _
  have hS_pos : 0 < p ^ l := pow_pos hp.pos l
  rw [eightTermDMinus_eq hp hk hq ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨l, rfl⟩ v]
  simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one, neg_add_cancel,
    zero_pow hQR_pos.ne', zero_pow hS_pos.ne', mul_zero, zero_mul, sub_self]

private lemma linear_factors_eval_ne_zero_of_mem_range
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    {v : Fq2} (hv_r : v ∈ Set.range (algebraMap Fq Fq2)) (hv2 : v ^ 2 ≠ 1)
    {x : Fq2} (hx : x ∈ muSet Fq Fq2) :
    (C v * X + 1).eval x ≠ 0 ∧ (X + C v).eval x ≠ 0 := by
  have hvq : v ^ Nat.card Fq = v :=
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap v).mpr hv_r
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
  refine ⟨fun h0 ↦ hv2 ?_, fun h0 ↦ hv2 ?_⟩
  · calc v ^ 2 = v ^ Nat.card Fq * v := by rw [hvq, sq]
      _ = (v * x) ^ (Nat.card Fq + 1) := by
        rw [← pow_succ, mul_pow, mem_muSet.mp hx, mul_one]
      _ = 1 := by rw [show v * x = -1 by linear_combination h0,
        neg_one_pow_natCard_add_one Fq Fq2]
  · have h1 : (-v) ^ (Nat.card Fq + 1) = 1 :=
      (show x = -v by linear_combination h0) ▸ mem_muSet.mp hx
    calc v ^ 2 = v ^ Nat.card Fq * v := by rw [hvq, sq]
      _ = v ^ (Nat.card Fq + 1) := (pow_succ v _).symm
      _ = (-1 : Fq2) ^ (Nat.card Fq + 1) * v ^ (Nat.card Fq + 1) := by
        rw [neg_one_pow_natCard_add_one Fq Fq2, one_mul]
      _ = 1 := by rw [← mul_pow, neg_one_mul]; exact h1

private lemma not_bijOn_evalP1_one_muP1Set
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) :
    ¬ Set.BijOn (evalP1 (1 : RatFunc Fq2)) (muP1Set Fq Fq2) (muP1Set Fq Fq2) := by
  intro hbij
  have _ : Module.Finite Fq Fq2 := Module.finite_of_finrank_pos (by omega)
  have _ : Finite Fq2 := Module.finite_of_finite Fq
  have hq_gt : 1 < Nat.card Fq := Finite.one_lt_card
  have hcard_roots : 1 < Nat.card (rootsOfUnity (Nat.card Fq + 1) Fq2) := by
    rw [natCard_rootsOfUnity_add_one hdeg]; omega
  have hnt : Nontrivial (rootsOfUnity (Nat.card Fq + 1) Fq2) :=
    Finite.one_lt_card_iff_nontrivial.mp hcard_roots
  obtain ⟨u, w, huw⟩ := exists_pair_ne (rootsOfUnity (Nat.card Fq + 1) Fq2)
  have hu_mem : ((u : Fq2ˣ) : Fq2) ∈ muSet Fq Fq2 := by
    rw [mem_muSet, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp u.2, Units.val_one]
  have hw_mem : ((w : Fq2ˣ) : Fq2) ∈ muSet Fq Fq2 := by
    rw [mem_muSet, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp w.2, Units.val_one]
  have huw_val : ((u : Fq2ˣ) : Fq2) ≠ ((w : Fq2ˣ) : Fq2) :=
    fun h ↦ huw (Subtype.ext (Units.ext h))
  exact huw_val (Option.some.inj (hbij.injOn (some_mem_muP1Set hu_mem) (some_mem_muP1Set hw_mem)
    (by simp)))

private lemma poly_diff_factor_of_lt {K : Type*} [CommRing K] (v : K) {a b : ℕ} (hab : a < b) :
    (C v * X + 1) ^ a * (X + C v) ^ b - C v * (X + C v) ^ a * (C v * X + 1) ^ b =
      (C v * X + 1) ^ a * (X + C v) ^ a *
        (-C v * (C v * X + 1) ^ (b - a) + (X + C v) ^ (b - a)) := by
  have hb : b = a + (b - a) := (Nat.add_sub_cancel' hab.le).symm
  have h1 : (X + C v : K[X]) ^ b = (X + C v) ^ a * (X + C v) ^ (b - a) := by
    conv_lhs => rw [hb, pow_add]
  have h2 : (C v * X + 1 : K[X]) ^ b = (C v * X + 1) ^ a * (C v * X + 1) ^ (b - a) := by
    conv_lhs => rw [hb, pow_add]
  rw [h1, h2]
  ring

private lemma poly_diff_factor_of_gt {K : Type*} [CommRing K] (v : K) {a b : ℕ} (hab : b < a) :
    (C v * X + 1) ^ a * (X + C v) ^ b - C v * (X + C v) ^ a * (C v * X + 1) ^ b =
      (C v * X + 1) ^ b * (X + C v) ^ b *
        ((C v * X + 1) ^ (a - b) - C v * (X + C v) ^ (a - b)) := by
  have ha : a = b + (a - b) := (Nat.add_sub_cancel' hab.le).symm
  have h1 : (C v * X + 1 : K[X]) ^ a = (C v * X + 1) ^ b * (C v * X + 1) ^ (a - b) := by
    conv_lhs => rw [ha, pow_add]
  have h2 : (X + C v : K[X]) ^ a = (X + C v) ^ b * (X + C v) ^ (a - b) := by
    conv_lhs => rw [ha, pow_add]
  rw [h1, h2]
  ring

private lemma eightTermDMinus_eval_ne_zero_of_mem_range
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    {v : Fq2} (hv_r : v ∈ Set.range (algebraMap Fq Fq2)) (hv2 : v ^ 2 ≠ 1) :
    ∀ x ∈ muSet Fq Fq2, (eightTermDMinus Q R S v).eval x ≠ 0 := by
  intro x hx
  have ⟨hAx, hBx⟩ := linear_factors_eval_ne_zero_of_mem_range hv_r hv2 hx
  rw [eightTermDMinus_eq hp hk hq hQ hR hS v]
  rcases lt_trichotomy (Q + R) S with hlt | heq | hgt
  · have hm : 0 < S - (Q + R) := Nat.sub_pos_of_lt hlt
    rw [poly_diff_factor_of_lt v hlt, eval_mul, eval_mul, eval_pow, eval_pow]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hAx) (pow_ne_zero _ hBx)) ?_
    obtain ⟨hmap_inv, _⟩ := evalP1_conjRatFn_inv hdeg (Or.inl hv_r) hv2 hm
    have hmem := hmap_inv (some_mem_muP1Set hx)
    have hinv_eq : (conjRatFn v (S - (Q + R)))⁻¹ =
        algebraMap Fq2[X] (RatFunc Fq2) ((C v * X + 1) ^ (S - (Q + R)) -
          C v * (X + C v) ^ (S - (Q + R))) /
        algebraMap Fq2[X] (RatFunc Fq2) (-C v * (C v * X + 1) ^ (S - (Q + R)) +
          (X + C v) ^ (S - (Q + R))) := by
      rw [conjRatFn_eq_div, inv_div]
    have hnum_ne : (-C v * (C v * X + 1) ^ (S - (Q + R)) + (X + C v) ^ (S - (Q + R)) :
        Fq2[X]) ≠ 0 := by
      intro h0
      have h0' : conjRatFn v (S - (Q + R)) = 0 := by
        rw [conjRatFn_eq_div, h0, map_zero, zero_div]
      exact conjRatFn_ne_zero hv2 hm h0'
    rw [hinv_eq, evalP1_div_of_isCoprime (isCoprime_conj_num_denom hv2 _).symm hnum_ne
      (some x)] at hmem
    intro h0
    simp only [h0, ↓reduceIte] at hmem
    simp at hmem
  · have hfac : (C v * X + 1) ^ (Q + R) * (X + C v) ^ S -
        C v * (X + C v) ^ (Q + R) * (C v * X + 1) ^ S =
        C (1 - v) * (C v * X + 1) ^ (Q + R) * (X + C v) ^ (Q + R) := by
      rw [heq, C_sub, C_1]; ring
    rw [hfac, eval_mul, eval_mul, eval_C, eval_pow, eval_pow]
    have h1v : (1 - v : Fq2) ≠ 0 := sub_ne_zero.mpr fun h ↦ hv2 (by rw [← h, one_pow])
    exact mul_ne_zero (mul_ne_zero h1v (pow_ne_zero _ hAx)) (pow_ne_zero _ hBx)
  · have hm : 0 < (Q + R) - S := Nat.sub_pos_of_lt hgt
    rw [poly_diff_factor_of_gt v hgt, eval_mul, eval_mul, eval_pow, eval_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hAx) (pow_ne_zero _ hBx))
      (conj_denom_eval_ne_zero_of_mem_muSet hdeg (Or.inl hv_r) hv2 hm x hx)

private lemma conj_bijOn_iff_intGcd
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {v : Fq2}
    (hv_mem : v ∈ Set.range (algebraMap Fq Fq2) ∨ v ∈ muSet Fq Fq2)
    (hv2 : v ^ 2 ≠ 1) {m : ℕ} (hm : 0 < m) {d : ℤ} (hd : d = m ∨ d = -m) :
    (v ∈ Set.range (algebraMap Fq Fq2) ∧
        Set.BijOn (evalP1 (conjRatFn v m)) (muP1Set Fq Fq2) (muP1Set Fq Fq2)) ↔
      (v ∈ Set.range (algebraMap Fq Fq2) ∧ Int.gcd d (Nat.card Fq + 1) = 1) := by
  obtain ⟨_, _, _, _, hconj_bij⟩ := conj_X_pow_maps_and_perm_iff hdeg hv_mem hv2 hm
  change Set.BijOn (evalP1 (conjRatFn v m)) (muP1Set Fq Fq2) (muP1Set Fq Fq2) ↔ _ at hconj_bij
  have hgcd_iff : Int.gcd d (Nat.card Fq + 1) = 1 ↔ Nat.Coprime m (Nat.card Fq + 1) := by
    have hcast : ((Nat.card Fq : ℤ) + 1).natAbs = Nat.card Fq + 1 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Int.natAbs_natCast]
    rcases hd with rfl | rfl
    · rw [Int.gcd, Int.natAbs_natCast, hcast, Nat.coprime_iff_gcd_eq_one]
    · rw [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast, hcast, Nat.coprime_iff_gcd_eq_one]
  rw [hconj_bij, hgcd_iff]
  by_cases hv_r : v ∈ Set.range (algebraMap Fq Fq2)
  · have hv_nm : v ∉ muSet Fq Fq2 := not_mem_muSet_of_mem_range hv_r hv2
    simp [hv_r, hv_nm]
  · simp [hv_r]

/-- **Eight-term rational tool (difference case)**: when $q = p^k$ ($p$ prime, $k > 0$), $Q, R, S$
are powers of $p$, $v \in F_q \cup \mu_{q+1}$ with $v^2 \neq 1$, and
$D(X) = \mathrm{eightTermDMinus}\, Q\, R\, S\, v$, the rational function
$g(X) = X^{Q+R+S} D(1/X) / D(X)$ maps $\mu_{q+1}$ into itself; moreover, $D(X)$ has no roots in
$\mu_{q+1}$ and $g(X)$ permutes $\mu_{q+1}$ if and only if $v \in F_q$ and
$\gcd(Q + R - S, q + 1) = 1$. -/
theorem eightTermToolMinus
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    {v : Fq2} (hv_mem : v ∈ Set.range (algebraMap Fq Fq2) ∨ v ∈ muSet Fq Fq2)
    (hv2 : v ^ 2 ≠ 1) :
    let D : Fq2[X] := eightTermDMinus Q R S v
    let N : Fq2[X] := D.reflect (Q + R + S)
    let g : RatFunc Fq2 :=
      algebraMap Fq2[X] (RatFunc Fq2) N / algebraMap Fq2[X] (RatFunc Fq2) D
    Set.MapsTo (evalP1 g) (muP1Set Fq Fq2) (muP1Set Fq Fq2) ∧
      (((∀ x ∈ muSet Fq Fq2, D.eval x ≠ 0) ∧
          Set.BijOn (evalP1 g) (muP1Set Fq Fq2) (muP1Set Fq Fq2)) ↔
        (v ∈ Set.range (algebraMap Fq Fq2) ∧
          Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1)) := by
  intro D N g
  have hD_eq : D = (C v * X + 1) ^ (Q + R) * (X + C v) ^ S -
      C v * (X + C v) ^ (Q + R) * (C v * X + 1) ^ S :=
    eightTermDMinus_eq hp hk hq hQ hR hS v
  have hN_eq : N = (X + C v) ^ (Q + R) * (C v * X + 1) ^ S -
      C v * (C v * X + 1) ^ (Q + R) * (X + C v) ^ S := by
    dsimp only [N]
    have hA_deg : ((C v * X + 1 : Fq2[X]) ^ (Q + R)).natDegree ≤ Q + R := by
      simpa only [Nat.mul_one] using natDegree_pow_le_of_le (Q + R) (natDegree_C_mul_X_add_one_le v)
    have hB_deg : ((X + C v : Fq2[X]) ^ (Q + R)).natDegree ≤ Q + R := by
      simpa only [Nat.mul_one] using natDegree_pow_le_of_le (Q + R) (natDegree_X_add_C_le v)
    have hAS_deg : ((C v * X + 1 : Fq2[X]) ^ S).natDegree ≤ S := by
      simpa only [Nat.mul_one] using natDegree_pow_le_of_le S (natDegree_C_mul_X_add_one_le v)
    have hBS_deg : ((X + C v : Fq2[X]) ^ S).natDegree ≤ S := by
      simpa only [Nat.mul_one] using natDegree_pow_le_of_le S (natDegree_X_add_C_le v)
    rw [hD_eq, reflect_sub_poly, mul_assoc (C v), reflect_C_mul,
      reflect_mul _ _ hA_deg hBS_deg, reflect_mul _ _ hB_deg hAS_deg,
      reflect_C_mul_X_add_one_pow, reflect_X_add_C_pow,
      reflect_C_mul_X_add_one_pow, reflect_X_add_C_pow, ← mul_assoc (C v)]
  have hA_ne : (C v * X + 1 : Fq2[X]) ≠ 0 := fun h ↦ by
    have := congrArg (eval 0) h; simp at this
  have hB_ne : (X + C v : Fq2[X]) ≠ 0 := (monic_X_add_C v).ne_zero
  have hD_iff : (∀ x ∈ muSet Fq Fq2, D.eval x ≠ 0) ↔ v ∈ Set.range (algebraMap Fq Fq2) := by
    rcases hv_mem with hv_r | hv_m
    · exact iff_of_true
        (eightTermDMinus_eval_ne_zero_of_mem_range hdeg hp hk hq hQ hR hS hv_r hv2) hv_r
    · obtain ⟨hnv_mem, hnv_eval⟩ := eightTermDMinus_eval_neg_eq_zero hp hk hq hQ hR hS hv_m
      exact iff_of_false (fun h ↦ h (-v) hnv_mem hnv_eval) (notMem_range_of_mem_muSet hv_m hv2)
  rcases lt_trichotomy (Q + R) S with hlt | heq | hgt
  · set m := S - (Q + R)
    have hm : 0 < m := Nat.sub_pos_of_lt hlt
    have hM_ne : algebraMap Fq2[X] (RatFunc Fq2)
        ((C v * X + 1) ^ (Q + R) * (X + C v) ^ (Q + R)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (mul_ne_zero (pow_ne_zero _ hA_ne) (pow_ne_zero _ hB_ne))
    have hg_eq : g = (conjRatFn v m)⁻¹ := by
      have hD_fac : D = ((C v * X + 1) ^ (Q + R) * (X + C v) ^ (Q + R)) *
          (-C v * (C v * X + 1) ^ m + (X + C v) ^ m) := by
        rw [hD_eq]; exact poly_diff_factor_of_lt v hlt
      have hS_split : S = (Q + R) + m := (Nat.add_sub_cancel' hlt.le).symm
      have hN_fac : N = ((C v * X + 1) ^ (Q + R) * (X + C v) ^ (Q + R)) *
          ((C v * X + 1) ^ m - C v * (X + C v) ^ m) := by
        rw [hN_eq]
        conv_lhs => rw [hS_split, pow_add, pow_add]
        ring
      dsimp only [g]
      rw [hN_fac, hD_fac,
        map_mul (algebraMap Fq2[X] (RatFunc Fq2)) ((C v * X + 1) ^ (Q + R) * (X + C v) ^ (Q + R)),
        map_mul (algebraMap Fq2[X] (RatFunc Fq2)) ((C v * X + 1) ^ (Q + R) * (X + C v) ^ (Q + R)),
        mul_div_mul_left _ _ hM_ne, conjRatFn_eq_div, inv_div]
    obtain ⟨hmap_inv, hbij_inv⟩ := evalP1_conjRatFn_inv hdeg hv_mem hv2 hm
    rw [hg_eq]
    refine ⟨hmap_inv, ?_⟩
    rw [hD_iff, hbij_inv]
    exact conj_bijOn_iff_intGcd hdeg hv_mem hv2 hm (Or.inr (by omega))
  · have hD_fac : D = C (1 - v) * ((C v * X + 1) ^ (Q + R) * (X + C v) ^ (Q + R)) := by
      rw [hD_eq, heq, C_sub, C_1]; ring
    have hN_eq_D : N = D := by
      rw [hN_eq, hD_fac, heq, C_sub, C_1]; ring
    have h1v : (1 - v : Fq2) ≠ 0 := sub_ne_zero.mpr fun h ↦ hv2 (by rw [← h, one_pow])
    have hD_ne0 : algebraMap Fq2[X] (RatFunc Fq2) D ≠ 0 :=
      RatFunc.algebraMap_ne_zero (hD_fac ▸ mul_ne_zero (C_ne_zero.mpr h1v)
        (mul_ne_zero (pow_ne_zero _ hA_ne) (pow_ne_zero _ hB_ne)))
    have hg_eq : g = 1 := by dsimp only [g]; rw [hN_eq_D, div_self hD_ne0]
    rw [hg_eq]
    refine ⟨fun z _ ↦ by simp [some_mem_muP1Set (one_mem_muSet Fq Fq2)], ?_⟩
    have hq_gt : 1 < Nat.card Fq := Finite.one_lt_card
    have hgcd_ne : Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) ≠ 1 := by
      have h0 : (Q : ℤ) + R - S = 0 := by omega
      rw [h0, ← Nat.cast_one, ← Nat.cast_add, Int.gcd_zero_left, Int.natAbs_natCast]
      omega
    exact iff_of_false (fun h ↦ not_bijOn_evalP1_one_muP1Set hdeg h.2)
      (fun h ↦ hgcd_ne h.2)
  · set m := (Q + R) - S
    have hm : 0 < m := Nat.sub_pos_of_lt hgt
    have hM_ne : algebraMap Fq2[X] (RatFunc Fq2) ((C v * X + 1) ^ S * (X + C v) ^ S) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (mul_ne_zero (pow_ne_zero _ hA_ne) (pow_ne_zero _ hB_ne))
    have hg_eq : g = conjRatFn v m := by
      have hD_fac : D = ((C v * X + 1) ^ S * (X + C v) ^ S) *
          ((C v * X + 1) ^ m - C v * (X + C v) ^ m) := by
        rw [hD_eq]; exact poly_diff_factor_of_gt v hgt
      have hQR_split : Q + R = S + m := (Nat.add_sub_cancel' hgt.le).symm
      have hN_fac : N = ((C v * X + 1) ^ S * (X + C v) ^ S) *
          (-C v * (C v * X + 1) ^ m + (X + C v) ^ m) := by
        rw [hN_eq]
        conv_lhs => rw [hQR_split, pow_add, pow_add]
        ring
      dsimp only [g]
      rw [hN_fac, hD_fac,
        map_mul (algebraMap Fq2[X] (RatFunc Fq2)) ((C v * X + 1) ^ S * (X + C v) ^ S),
        map_mul (algebraMap Fq2[X] (RatFunc Fq2)) ((C v * X + 1) ^ S * (X + C v) ^ S),
        mul_div_mul_left _ _ hM_ne, conjRatFn_eq_div]
    obtain ⟨_, _, hconj_map, _, _⟩ := conj_X_pow_maps_and_perm_iff hdeg hv_mem hv2 hm
    change Set.MapsTo (evalP1 (conjRatFn v m)) (muP1Set Fq Fq2) (muP1Set Fq Fq2) at hconj_map
    rw [hg_eq]
    refine ⟨hconj_map, ?_⟩
    rw [hD_iff]
    exact conj_bijOn_iff_intGcd hdeg hv_mem hv2 hm (Or.inl (by omega))

/-- **Permutation classification for eight-term difference polynomials**: for $q = p^k$ ($p$ prime,
$k > 0$), $Q, R, S$ powers of $p$, $r > 0$ with $r \equiv Q + R + S \pmod{q + 1}$,
$v \in F_q \cup \mu_{q+1}$ with $v^2 \neq 1$, $a \in F_{q^2}^*$, and
$B(X) = a \cdot \mathrm{eightTermDMinus}\, Q\, R\, S\, v$, the polynomial $X^r B(X^{q-1})$
permutes $F_{q^2}$ if and only if $v \in F_q$, $\gcd(r, q - 1) = 1$, and
$\gcd(Q + R - S, q + 1) = 1$. -/
theorem isPermutation_eightTermMinus_iff
    {Fq Fq2 : Type*} [Field Fq] [Finite Fq] [Field Fq2] [Algebra Fq Fq2]
    (hdeg : Module.finrank Fq Fq2 = 2) {p k Q R S r : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq : Nat.card Fq = p ^ k)
    (hQ : ∃ i : ℕ, Q = p ^ i) (hR : ∃ j : ℕ, R = p ^ j) (hS : ∃ l : ℕ, S = p ^ l)
    (hr : 0 < r) (hmod : r ≡ Q + R + S [MOD Nat.card Fq + 1])
    {v : Fq2} (hv_mem : v ∈ Set.range (algebraMap Fq Fq2) ∨ v ∈ muSet Fq Fq2)
    (hv2 : v ^ 2 ≠ 1) {a : Fq2} (ha : a ≠ 0) :
    let B : Fq2[X] := C a * eightTermDMinus Q R S v
    (X ^ r * B.comp (X ^ (Nat.card Fq - 1))).IsPermutation ↔
      v ∈ Set.range (algebraMap Fq Fq2) ∧
        Nat.Coprime r (Nat.card Fq - 1) ∧
        Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1 := by
  intro B
  rw [perm_X_pow_mul_comp_X_pow_sub_one_iff hdeg hr B]
  rcases hv_mem with hv_r | hv_m
  · set D : Fq2[X] := eightTermDMinus Q R S v
    have hvq : v ^ Nat.card Fq = v :=
      (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap v).mpr hv_r
    have hDq : frobeniusPolyMap Fq Fq2 D = D := by
      dsimp only [D]
      rw [frobeniusPolyMap_eightTermDMinus, hvq]
    obtain ⟨hmap, hiff⟩ := eightTermToolMinus hdeg hp hk hq hQ hR hS (Or.inl hv_r) hv2
    have hD_ne : ∀ x ∈ muSet Fq Fq2, D.eval x ≠ 0 :=
      eightTermDMinus_eval_ne_zero_of_mem_range hdeg hp hk hq hQ hR hS hv_r hv2
    have hmap' : Set.MapsTo
        (evalP1 (algebraMap Fq2[X] (RatFunc Fq2)
          ((frobeniusPolyMap Fq Fq2 D).reflect (Q + R + S)) /
          algebraMap Fq2[X] (RatFunc Fq2) D))
        (muP1Set Fq Fq2) (muP1Set Fq Fq2) := by
      simpa only [hDq] using hmap
    rw [bijOn_X_pow_mul_B_pow_muSet_iff hdeg hmod (natDegree_eightTermDMinus_le Q R S v)
      hD_ne hmap' ha, hDq]
    have hbij_iff :
        Set.BijOn (evalP1 (algebraMap Fq2[X] (RatFunc Fq2) (D.reflect (Q + R + S)) /
            algebraMap Fq2[X] (RatFunc Fq2) D))
          (muP1Set Fq Fq2) (muP1Set Fq Fq2) ↔
          Int.gcd ((Q : ℤ) + R - S) (Nat.card Fq + 1) = 1 :=
      ⟨fun h ↦ (hiff.mp ⟨hD_ne, h⟩).2, fun h ↦ (hiff.mpr ⟨hv_r, h⟩).2⟩
    rw [hbij_iff]
    simp [hv_r, and_comm]
  · have hv_nm : v ∉ Set.range (algebraMap Fq Fq2) := notMem_range_of_mem_muSet hv_m hv2
    refine iff_of_false ?_ (fun h ↦ hv_nm h.1)
    rintro ⟨_, hbij⟩
    obtain ⟨hnv_mem, hnv_eval⟩ := eightTermDMinus_eval_neg_eq_zero hp hk hq hQ hR hS hv_m
    have hmem := hbij.mapsTo hnv_mem
    have hq_gt : 1 < Nat.card Fq := Finite.one_lt_card
    have hB_eval : B.eval (-v) = 0 := by simp [B, hnv_eval]
    have hzero : (X ^ r * B ^ (Nat.card Fq - 1)).eval (-v) = 0 := by
      simp [hB_eval, Nat.sub_ne_zero_of_lt hq_gt]
    rw [hzero] at hmem
    exact zero_notMem_muSet Fq Fq2 hmem

end EightTermMinusSection

end Papers.arxiv_2606_31262
