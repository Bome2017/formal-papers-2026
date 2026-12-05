module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Wright, "$(a,a)$-Carmichael numbers
   and greatest common divisors of $p-a$", arXiv:2607.02738 (v2),
   https://arxiv.org/abs/2607.02738. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02738.Defs
public import Papers.arxiv_2607_02738.ShiftedPools
public import Papers.arxiv_2607_02738.SmoothModuli

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted-Prime Pools $\mathcal{P}_{k_1}$ and $\mathcal{P}_{k_2}$

This module formalizes Sections 5 and 6 of Thomas Wright, *"$(a,a)$-Carmichael numbers and greatest
common divisors of $p-a$"* (`arXiv:2607.02738v2`), building on
`Papers.arxiv_2607_02738.ShiftedPools` and `Papers.arxiv_2607_02738.SmoothModuli` under
standard Lean axioms.

It instantiates the canonical prime pools `primePool₁`, `primePool₂`, the maximizing multipliers
`chosenK₁`, `chosenK₂`, and their coprime-to-`a` variants `constructedK₁`, `constructedK₂`, proves
unconditional coprimality, disjointness, and the exact shifted-GCD identity
`gcd_sub_eq_of_mem_primeSetP`, and establishes conditional size lower bounds (Lemmas 4 and 5) and
asymptotic element bounds on `primeSetP₁`/`primeSetP₂` and
`constructedPrimeSetP₁`/`constructedPrimeSetP₂`.

## Main declarations

- `Papers.arxiv_2607_02738.primePool₁` (`primePool₁_def`),
  `Papers.arxiv_2607_02738.primePool₂` (`primePool₂_def`),
  `Papers.arxiv_2607_02738.candidatesK₁` (`candidatesK₁_def`),
  `Papers.arxiv_2607_02738.chosenK₁` (`chosenK₁_def`),
  `Papers.arxiv_2607_02738.candidatesK₂` (`candidatesK₂_def`),
  `Papers.arxiv_2607_02738.chosenK₂` (`chosenK₂_def`),
  `Papers.arxiv_2607_02738.primeSetP₁` (`primeSetP₁_def`),
  `Papers.arxiv_2607_02738.primeSetP₂` (`primeSetP₂_def`):
  Section 5/6 prime pools, candidate multiplier intervals, maximizing multipliers, and prime sets.
- `Papers.arxiv_2607_02738.constructedCandidatesK₁` (`constructedCandidatesK₁_def`),
  `Papers.arxiv_2607_02738.constructedK₁` (`constructedK₁_def`),
  `Papers.arxiv_2607_02738.constructedCandidatesK₂` (`constructedCandidatesK₂_def`),
  `Papers.arxiv_2607_02738.constructedK₂` (`constructedK₂_def`),
  `Papers.arxiv_2607_02738.constructedPrimeSetP₁` (`constructedPrimeSetP₁_def`),
  `Papers.arxiv_2607_02738.constructedPrimeSetP₂` (`constructedPrimeSetP₂_def`):
  coprime-to-`a` multiplier intervals and prime pools for Sections 7 and 8.
- `Papers.arxiv_2607_02738.gcd_sub_eq_of_mem_primeSetP`,
  `Papers.arxiv_2607_02738.gcd_sub_eq_of_mem_constructedPrimeSetP`: exact identity
  $(p_1 - a, p_2 - a) = \nu$ (Section 6 Lemma 6).
- `Papers.arxiv_2607_02738.eventually_card_primeSetP₁_ge`,
  `Papers.arxiv_2607_02738.eventually_card_primeSetP₂_ge`,
  `Papers.arxiv_2607_02738.eventually_card_constructedPrimeSetP₁_ge`,
  `Papers.arxiv_2607_02738.eventually_card_constructedPrimeSetP₂_ge`,
  `Papers.arxiv_2607_02738.eventually_constructedPrimeSetP₁_element_bounds`,
  `Papers.arxiv_2607_02738.eventually_constructedPrimeSetP₂_element_bounds`:
  Section 5 Lemma 4, Section 6 Lemma 5, and asymptotic
  prime bounds.

## Source correspondence

`aa_carm_with_fixed_GCD_7_final_copy.tex` (`arXiv:2607.02738v2`):
- Section 5 (*"The Set $\mathcal{P}_{k_1}$"*, lines 337--395): `primePool₁`, `candidatesK₁`,
  `chosenK₁`, `primeSetP₁`, `eventually_card_primeSetP₁_ge`.
- Section 6 (*"The Set $\mathcal{P}_{k_2}$"*, lines 398--452): `primePool₂`, `candidatesK₂`,
  `chosenK₂`, `primeSetP₂`, `eventually_card_primeSetP₂_ge`, `gcd_sub_eq_of_mem_primeSetP`.

## Formalization notes

- Section 5 Lemma 4 (`\label{P1bound}`, lines 366--369) and Section 6 Lemma 5 (`\label{P2bound}`,
  lines 405--409) require `a ≠ 0` (`primeSetP₁_zero_eq_empty`, `primeSetP₂_zero_eq_empty`).
- Section 6 Lemma 5 (`\label{P2bound}`, lines 414--420) assumes `p ≡ a + d₂ * ν (mod d₂ * ν² * k₁)`
  produces coprime moduli, which fails when an odd prime divisor `r ∣ k₁` divides `a + d₂ * ν`
  (`not_isCoprime_shifted_modulus_witness` in `ShiftedPools.lean`).
- Section 7 requires `gcd(k₁ * k₂, a) = 1`; `constructedK₁` and `constructedK₂` enforce this
  coprimality prior to choosing `P` in `AuxiliaryPrime.lean`.
-/

public section

namespace Papers.arxiv_2607_02738

/-! ### 1. The Prime Pools $\mathcal{P}_{k_1}$ and $\mathcal{P}_{k_2}$ -/

/-- First shifted-prime pool $\mathcal{P}_k^1$ attached to `modulusL₁ A z`. -/
noncomputable def primePool₁ (A : ℝ) (z k ν : ℕ) (a : ℤ) : Finset ℕ :=
  shiftedPrimePool (modulusL₁ A z) z k ν a

/-- Definitional equality for `primePool₁`. -/
theorem primePool₁_def (A : ℝ) (z k ν : ℕ) (a : ℤ) :
    primePool₁ A z k ν a = shiftedPrimePool (modulusL₁ A z) z k ν a := by rfl

/-- Membership characterization for `primePool₁`. -/
@[simp, grind =]
theorem mem_primePool₁_iff {A : ℝ} {z k ν : ℕ} {a : ℤ} {p : ℕ} :
    p ∈ primePool₁ A z k ν a ↔
      p.Prime ∧ ∃ d ∈ fixedOmegaDivisors (modulusL₁ A z) z,
        (p : ℤ) = (d : ℤ) * (k : ℤ) * (ν : ℤ) + a := mem_shiftedPrimePool_iff

/-- Second shifted-prime pool $\mathcal{P}_k^2$ attached to `modulusL₂ A z`. -/
noncomputable def primePool₂ (A : ℝ) (z k ν : ℕ) (a : ℤ) : Finset ℕ :=
  shiftedPrimePool (modulusL₂ A z) z k ν a

/-- Definitional equality for `primePool₂`. -/
theorem primePool₂_def (A : ℝ) (z k ν : ℕ) (a : ℤ) :
    primePool₂ A z k ν a = shiftedPrimePool (modulusL₂ A z) z k ν a := by rfl

/-- Membership characterization for `primePool₂`. -/
@[simp, grind =]
theorem mem_primePool₂_iff {A : ℝ} {z k ν : ℕ} {a : ℤ} {p : ℕ} :
    p ∈ primePool₂ A z k ν a ↔
      p.Prime ∧ ∃ d ∈ fixedOmegaDivisors (modulusL₂ A z) z,
        (p : ℤ) = (d : ℤ) * (k : ℤ) * (ν : ℤ) + a := mem_shiftedPrimePool_iff

/-- Candidate multipliers $k \le 3 \nu z^A (\log z)^{2A}$ coprime to $\nu L_1 L_2$ and odd. -/
noncomputable def candidatesK₁ (A : ℝ) (z ν : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)⌋₊).filter
    fun k ↦ Odd k ∧ Nat.Coprime k (ν * modulusL₁ A z * modulusL₂ A z)

/-- Definitional equality for `candidatesK₁`. -/
theorem candidatesK₁_def (A : ℝ) (z ν : ℕ) :
    candidatesK₁ A z ν =
      (Finset.Icc 1 ⌊3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)⌋₊).filter
        (fun k ↦ Odd k ∧ Nat.Coprime k (ν * modulusL₁ A z * modulusL₂ A z)) := by rfl

/-- Canonical multiplier `k₁` maximizing `(primePool₁ A z k ν a).card` over `candidatesK₁ A z ν`,
defaulting to `1` when the candidate set is empty. -/
noncomputable def chosenK₁ (A : ℝ) (z ν : ℕ) (a : ℤ) : ℕ :=
  if h : (candidatesK₁ A z ν).Nonempty then
    ((candidatesK₁ A z ν).exists_max_image (fun k ↦ (primePool₁ A z k ν a).card) h).choose
  else 1

/-- Definitional equality for `chosenK₁`. -/
theorem chosenK₁_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    chosenK₁ A z ν a =
      if h : (candidatesK₁ A z ν).Nonempty then
        ((candidatesK₁ A z ν).exists_max_image (fun k ↦ (primePool₁ A z k ν a).card) h).choose
      else 1 := by rfl

/-- Candidate multipliers $k \le 7 \nu^2 z^{2A} (\log z)^{4A}$ coprime to $k_1 \nu L_1 L_2$ and
odd. -/
noncomputable def candidatesK₂ (A : ℝ) (z ν k₁ : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊7 * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)⌋₊).filter
    fun k ↦ Odd k ∧ Nat.Coprime k (k₁ * (ν * modulusL₁ A z * modulusL₂ A z))

/-- Definitional equality for `candidatesK₂`. -/
theorem candidatesK₂_def (A : ℝ) (z ν k₁ : ℕ) :
    candidatesK₂ A z ν k₁ =
      (Finset.Icc 1 ⌊7 * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A)⌋₊).filter
        (fun k ↦ Odd k ∧ Nat.Coprime k (k₁ * (ν * modulusL₁ A z * modulusL₂ A z))) := by rfl

/-- Canonical multiplier `k₂` maximizing `(primePool₂ A z k ν a).card` over
`candidatesK₂ A z ν (chosenK₁ A z ν a)`, defaulting to `1` when empty. -/
noncomputable def chosenK₂ (A : ℝ) (z ν : ℕ) (a : ℤ) : ℕ :=
  if h : (candidatesK₂ A z ν (chosenK₁ A z ν a)).Nonempty then
    ((candidatesK₂ A z ν (chosenK₁ A z ν a)).exists_max_image
      (fun k ↦ (primePool₂ A z k ν a).card) h).choose
  else 1

/-- Definitional equality for `chosenK₂`. -/
theorem chosenK₂_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    chosenK₂ A z ν a =
      if h : (candidatesK₂ A z ν (chosenK₁ A z ν a)).Nonempty then
        ((candidatesK₂ A z ν (chosenK₁ A z ν a)).exists_max_image
          (fun k ↦ (primePool₂ A z k ν a).card) h).choose
      else 1 := by rfl

/-- The canonical first prime set $\mathcal{P}_{k_1} = \mathcal{P}_{k_1}^1$. -/
noncomputable def primeSetP₁ (A : ℝ) (z ν : ℕ) (a : ℤ) : Finset ℕ :=
  primePool₁ A z (chosenK₁ A z ν a) ν a

/-- Definitional equality for `primeSetP₁`. -/
theorem primeSetP₁_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    primeSetP₁ A z ν a = primePool₁ A z (chosenK₁ A z ν a) ν a := by rfl

/-- The canonical second prime set $\mathcal{P}_{k_2} = \mathcal{P}_{k_2}^2$. -/
noncomputable def primeSetP₂ (A : ℝ) (z ν : ℕ) (a : ℤ) : Finset ℕ :=
  primePool₂ A z (chosenK₂ A z ν a) ν a

/-- Definitional equality for `primeSetP₂`. -/
theorem primeSetP₂_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    primeSetP₂ A z ν a = primePool₂ A z (chosenK₂ A z ν a) ν a := by rfl

/-- When `a = 0` and `2 ≤ z`, `primeSetP₁ A z ν 0` is empty. -/
theorem primeSetP₁_zero_eq_empty {A : ℝ} {z ν : ℕ} (hz : 2 ≤ z) : primeSetP₁ A z ν 0 = ∅ :=
  (primeSetP₁_def A z ν 0) ▸ (primePool₁_def A z _ ν 0) ▸ shiftedPrimePool_zero_eq_empty hz

/-- When `a = 0` and `2 ≤ z`, `primeSetP₂ A z ν 0` is empty. -/
theorem primeSetP₂_zero_eq_empty {A : ℝ} {z ν : ℕ} (hz : 2 ≤ z) : primeSetP₂ A z ν 0 = ∅ :=
  (primeSetP₂_def A z ν 0) ▸ (primePool₂_def A z _ ν 0) ▸ shiftedPrimePool_zero_eq_empty hz

/-! ### 2. Coprime-to-$a$ Variants for Sections 7 and 8 -/

/-- Coprime-to-`a` candidate multipliers for $L_1$, bounded by $3 |a| \nu z^A (\log z)^{2A}$. -/
noncomputable def constructedCandidatesK₁ (A : ℝ) (z ν : ℕ) (a : ℤ) : Finset ℕ :=
  (Finset.Icc 1
      ⌊3 * (a.natAbs : ℝ) * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)⌋₊).filter
    fun k ↦ Odd k ∧ Nat.Coprime k (a.natAbs * (ν * modulusL₁ A z * modulusL₂ A z))

/-- Definitional equality for `constructedCandidatesK₁`. -/
theorem constructedCandidatesK₁_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    constructedCandidatesK₁ A z ν a =
      (Finset.Icc 1
          ⌊3 * (a.natAbs : ℝ) * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A)⌋₊).filter
        (fun k ↦ Odd k ∧ Nat.Coprime k (a.natAbs * (ν * modulusL₁ A z * modulusL₂ A z))) := by
  rfl

/-- Canonical coprime-to-`a` multiplier `k₁` maximizing `(primePool₁ A z k ν a).card` over
`constructedCandidatesK₁ A z ν a`, defaulting to `1` when empty. -/
noncomputable def constructedK₁ (A : ℝ) (z ν : ℕ) (a : ℤ) : ℕ :=
  if h : (constructedCandidatesK₁ A z ν a).Nonempty then
    ((constructedCandidatesK₁ A z ν a).exists_max_image
      (fun k ↦ (primePool₁ A z k ν a).card) h).choose
  else 1

/-- Definitional equality for `constructedK₁`. -/
theorem constructedK₁_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    constructedK₁ A z ν a =
      if h : (constructedCandidatesK₁ A z ν a).Nonempty then
        ((constructedCandidatesK₁ A z ν a).exists_max_image
          (fun k ↦ (primePool₁ A z k ν a).card) h).choose
      else 1 := by rfl

/-- Coprime-to-`a` candidate multipliers for $L_2$, bounded by
$7 |a|^2 \nu^2 z^{2A} (\log z)^{4A}$. -/
noncomputable def constructedCandidatesK₂ (A : ℝ) (z ν k₁ : ℕ) (a : ℤ) : Finset ℕ :=
  (Finset.Icc 1
      ⌊7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) *
        (Real.log (z : ℝ)) ^ (4 * A)⌋₊).filter
    fun k ↦ Odd k ∧ Nat.Coprime k (a.natAbs * k₁ * (ν * modulusL₁ A z * modulusL₂ A z))

/-- Definitional equality for `constructedCandidatesK₂`. -/
theorem constructedCandidatesK₂_def (A : ℝ) (z ν k₁ : ℕ) (a : ℤ) :
    constructedCandidatesK₂ A z ν k₁ a =
      (Finset.Icc 1
          ⌊7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) *
            (Real.log (z : ℝ)) ^ (4 * A)⌋₊).filter
        (fun k ↦ Odd k ∧ Nat.Coprime k (a.natAbs * k₁ * (ν * modulusL₁ A z * modulusL₂ A z))) := by
  rfl

/-- Canonical coprime-to-`a` multiplier `k₂` maximizing `(primePool₂ A z k ν a).card` over
`constructedCandidatesK₂ A z ν (constructedK₁ A z ν a) a`, defaulting to `1` when empty. -/
noncomputable def constructedK₂ (A : ℝ) (z ν : ℕ) (a : ℤ) : ℕ :=
  if h : (constructedCandidatesK₂ A z ν (constructedK₁ A z ν a) a).Nonempty then
    ((constructedCandidatesK₂ A z ν (constructedK₁ A z ν a) a).exists_max_image
      (fun k ↦ (primePool₂ A z k ν a).card) h).choose
  else 1

/-- Definitional equality for `constructedK₂`. -/
theorem constructedK₂_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    constructedK₂ A z ν a =
      if h : (constructedCandidatesK₂ A z ν (constructedK₁ A z ν a) a).Nonempty then
        ((constructedCandidatesK₂ A z ν (constructedK₁ A z ν a) a).exists_max_image
          (fun k ↦ (primePool₂ A z k ν a).card) h).choose
      else 1 := by rfl

/-- Coprime-to-`a` first shifted-prime pool $\mathcal{P}_{k_1}^1$ using `constructedK₁`. -/
noncomputable def constructedPrimeSetP₁ (A : ℝ) (z ν : ℕ) (a : ℤ) : Finset ℕ :=
  primePool₁ A z (constructedK₁ A z ν a) ν a

/-- Definitional equality for `constructedPrimeSetP₁`. -/
theorem constructedPrimeSetP₁_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    constructedPrimeSetP₁ A z ν a = primePool₁ A z (constructedK₁ A z ν a) ν a := by rfl

/-- Coprime-to-`a` second shifted-prime pool $\mathcal{P}_{k_2}^2$ using `constructedK₂`. -/
noncomputable def constructedPrimeSetP₂ (A : ℝ) (z ν : ℕ) (a : ℤ) : Finset ℕ :=
  primePool₂ A z (constructedK₂ A z ν a) ν a

/-- Definitional equality for `constructedPrimeSetP₂`. -/
theorem constructedPrimeSetP₂_def (A : ℝ) (z ν : ℕ) (a : ℤ) :
    constructedPrimeSetP₂ A z ν a = primePool₂ A z (constructedK₂ A z ν a) ν a := by rfl

/-! ### 3. Unconditional Coprimality, Boundedness, and Exact GCD Identities -/

private lemma one_lt_log_of_three_le {z : ℕ} (hz : 3 ≤ z) : 1 < Real.log (z : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  have h3 : (2.7182818286 : ℝ) < (3 : ℝ) := by norm_num
  exact (Real.exp_one_lt_d9.trans h3).trans_le (by exact_mod_cast hz)

private lemma coprime_of_selector {B : ℝ} {M : ℕ}
    (S : Finset ℕ) (hS_def : S = (Finset.Icc 1 ⌊B⌋₊).filter fun k ↦ Odd k ∧ Nat.Coprime k M)
    (f : ℕ → ℕ) :
    let k := if h : S.Nonempty then (S.exists_max_image f h).choose else 1
    1 ≤ k ∧ Odd k ∧ Nat.Coprime k M ∧ ((1 : ℝ) ≤ B → (k : ℝ) ≤ B) := by
  dsimp only
  split_ifs with h
  · have hmem := (S.exists_max_image f h).choose_spec.1
    subst hS_def; rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    exact ⟨hmem.1.1, hmem.2.1, hmem.2.2,
      fun hB ↦ (Nat.cast_le.mpr hmem.1.2).trans (Nat.floor_le (by linarith))⟩
  · exact ⟨le_rfl, odd_one, Nat.coprime_one_left M, fun hB ↦ by simpa using hB⟩

private lemma one_le_mul_rpow_of_ge {C e : ℝ} {z : ℕ} (hC : 1 ≤ C) (hz : 3 ≤ z) (he : 0 ≤ e) :
    (1 : ℝ) ≤ C * (z : ℝ) ^ e * (Real.log (z : ℝ)) ^ (2 * e) := by
  have h1z : (1 : ℝ) ≤ (z : ℝ) ^ e :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ z)) he
  have h1l : (1 : ℝ) ≤ (Real.log (z : ℝ)) ^ (2 * e) :=
    Real.one_le_rpow (one_lt_log_of_three_le hz).le (by linarith)
  have h12 : (1 : ℝ) ≤ C * (z : ℝ) ^ e := by nlinarith
  nlinarith

/-- `1 ≤ chosenK₁ A z ν a` unconditionally. -/
theorem one_le_chosenK₁ (A : ℝ) (z ν : ℕ) (a : ℤ) : 1 ≤ chosenK₁ A z ν a :=
  (chosenK₁_def A z ν a) ▸ (coprime_of_selector _ (candidatesK₁_def A z ν) _).1

/-- `chosenK₁ A z ν a` is unconditionally odd. -/
theorem odd_chosenK₁ (A : ℝ) (z ν : ℕ) (a : ℤ) : Odd (chosenK₁ A z ν a) :=
  (chosenK₁_def A z ν a) ▸ (coprime_of_selector _ (candidatesK₁_def A z ν) _).2.1

/-- `chosenK₁ A z ν a` is unconditionally coprime to `ν * modulusL₁ A z * modulusL₂ A z`. -/
theorem coprime_chosenK₁ (A : ℝ) (z ν : ℕ) (a : ℤ) :
    Nat.Coprime (chosenK₁ A z ν a) (ν * modulusL₁ A z * modulusL₂ A z) :=
  (chosenK₁_def A z ν a) ▸ (coprime_of_selector _ (candidatesK₁_def A z ν) _).2.2.1

/-- For `3 ≤ z`, `0 ≤ A`, and `1 ≤ ν`,
`(chosenK₁ A z ν a : ℝ) ≤ 3 * ν * z ^ A * (log z) ^ (2 * A)`. -/
theorem chosenK₁_le {A : ℝ} {z ν : ℕ} (hz : 3 ≤ z) (hA : 0 ≤ A) (hν : 1 ≤ ν) (a : ℤ) :
    (chosenK₁ A z ν a : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) := by
  rw [chosenK₁_def]; refine (coprime_of_selector _ (candidatesK₁_def A z ν) _).2.2.2 ?_
  have h1ν : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  exact one_le_mul_rpow_of_ge (by linarith) hz hA

/-- `1 ≤ chosenK₂ A z ν a` unconditionally. -/
theorem one_le_chosenK₂ (A : ℝ) (z ν : ℕ) (a : ℤ) : 1 ≤ chosenK₂ A z ν a :=
  (chosenK₂_def A z ν a) ▸ (coprime_of_selector _ (candidatesK₂_def A z ν (chosenK₁ A z ν a)) _).1

/-- `chosenK₂ A z ν a` is unconditionally odd. -/
theorem odd_chosenK₂ (A : ℝ) (z ν : ℕ) (a : ℤ) : Odd (chosenK₂ A z ν a) :=
  (chosenK₂_def A z ν a) ▸ (coprime_of_selector _ (candidatesK₂_def A z ν (chosenK₁ A z ν a)) _).2.1

/-- `chosenK₂ A z ν a` is unconditionally coprime to `ν * modulusL₁ A z * modulusL₂ A z`. -/
theorem coprime_chosenK₂ (A : ℝ) (z ν : ℕ) (a : ℤ) :
    Nat.Coprime (chosenK₂ A z ν a) (ν * modulusL₁ A z * modulusL₂ A z) :=
  (chosenK₂_def A z ν a) ▸ ((coprime_of_selector _ (candidatesK₂_def A z ν (chosenK₁ A z ν a))
    (fun k ↦ (primePool₂ A z k ν a).card)).2.2.1).coprime_dvd_right (dvd_mul_left _ _)

/-- `chosenK₁ A z ν a` and `chosenK₂ A z ν a` are unconditionally coprime. -/
theorem coprime_chosenK₁_chosenK₂ (A : ℝ) (z ν : ℕ) (a : ℤ) :
    Nat.Coprime (chosenK₁ A z ν a) (chosenK₂ A z ν a) :=
  (chosenK₂_def A z ν a) ▸ (((coprime_of_selector _ (candidatesK₂_def A z ν (chosenK₁ A z ν a))
    (fun k ↦ (primePool₂ A z k ν a).card)).2.2.1).coprime_dvd_right (dvd_mul_right _ _)).symm

/-- For `3 ≤ z`, `0 ≤ A`, and `1 ≤ ν`,
`(chosenK₂ A z ν a : ℝ) ≤ 7 * ν ^ 2 * z ^ (2 * A) * (log z) ^ (4 * A)`. -/
theorem chosenK₂_le {A : ℝ} {z ν : ℕ} (hz : 3 ≤ z) (hA : 0 ≤ A) (hν : 1 ≤ ν) (a : ℤ) :
    (chosenK₂ A z ν a : ℝ) ≤
      7 * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
  rw [chosenK₂_def]
  refine (coprime_of_selector _ (candidatesK₂_def A z ν (chosenK₁ A z ν a)) _).2.2.2 ?_
  have h1ν : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  simpa [mul_assoc, show (2 : ℝ) * (2 * A) = 4 * A by ring] using
    one_le_mul_rpow_of_ge (e := 2 * A) (by nlinarith : (1 : ℝ) ≤ 7 * ((ν : ℝ) ^ 2)) hz (by linarith)

/-- `1 ≤ constructedK₁ A z ν a` unconditionally. -/
theorem one_le_constructedK₁ (A : ℝ) (z ν : ℕ) (a : ℤ) : 1 ≤ constructedK₁ A z ν a :=
  (constructedK₁_def A z ν a) ▸ (coprime_of_selector _ (constructedCandidatesK₁_def A z ν a) _).1

/-- `constructedK₁ A z ν a` is unconditionally odd. -/
theorem odd_constructedK₁ (A : ℝ) (z ν : ℕ) (a : ℤ) : Odd (constructedK₁ A z ν a) :=
  (constructedK₁_def A z ν a) ▸ (coprime_of_selector _ (constructedCandidatesK₁_def A z ν a) _).2.1

/-- `constructedK₁ A z ν a` is unconditionally coprime to `ν * modulusL₁ A z * modulusL₂ A z`. -/
theorem coprime_constructedK₁ (A : ℝ) (z ν : ℕ) (a : ℤ) :
    Nat.Coprime (constructedK₁ A z ν a) (ν * modulusL₁ A z * modulusL₂ A z) :=
  (constructedK₁_def A z ν a) ▸ ((coprime_of_selector _ (constructedCandidatesK₁_def A z ν a)
    (fun k ↦ (primePool₁ A z k ν a).card)).2.2.1).coprime_dvd_right (dvd_mul_left _ _)

/-- `constructedK₁ A z ν a` is unconditionally coprime to `a.natAbs`. -/
theorem coprime_constructedK₁_shift (A : ℝ) (z ν : ℕ) (a : ℤ) :
    Nat.Coprime (constructedK₁ A z ν a) a.natAbs :=
  (constructedK₁_def A z ν a) ▸ ((coprime_of_selector _ (constructedCandidatesK₁_def A z ν a)
    (fun k ↦ (primePool₁ A z k ν a).card)).2.2.1).coprime_dvd_right (dvd_mul_right _ _)

/-- For `3 ≤ z`, `0 ≤ A`, `1 ≤ ν`, and `a ≠ 0`,
`(constructedK₁ A z ν a : ℝ) ≤ 3 * a.natAbs * ν * z ^ A * (log z) ^ (2 * A)`. -/
theorem constructedK₁_le {A : ℝ} {z ν : ℕ} {a : ℤ}
    (hz : 3 ≤ z) (hA : 0 ≤ A) (hν : 1 ≤ ν) (ha : a ≠ 0) :
    (constructedK₁ A z ν a : ℝ) ≤
      3 * (a.natAbs : ℝ) * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) := by
  rw [constructedK₁_def]
  refine (coprime_of_selector _ (constructedCandidatesK₁_def A z ν a) _).2.2.2 ?_
  have h1a : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have h1ν : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  exact one_le_mul_rpow_of_ge (by nlinarith) hz hA

/-- `1 ≤ constructedK₂ A z ν a` unconditionally. -/
theorem one_le_constructedK₂ (A : ℝ) (z ν : ℕ) (a : ℤ) : 1 ≤ constructedK₂ A z ν a :=
  (constructedK₂_def A z ν a) ▸ (coprime_of_selector _
    (constructedCandidatesK₂_def A z ν (constructedK₁ A z ν a) a) _).1

/-- `constructedK₂ A z ν a` is unconditionally odd. -/
theorem odd_constructedK₂ (A : ℝ) (z ν : ℕ) (a : ℤ) : Odd (constructedK₂ A z ν a) :=
  (constructedK₂_def A z ν a) ▸ (coprime_of_selector _
    (constructedCandidatesK₂_def A z ν (constructedK₁ A z ν a) a) _).2.1

/-- `constructedK₂ A z ν a` is unconditionally coprime to `ν * modulusL₁ A z * modulusL₂ A z`. -/
theorem coprime_constructedK₂ (A : ℝ) (z ν : ℕ) (a : ℤ) :
    Nat.Coprime (constructedK₂ A z ν a) (ν * modulusL₁ A z * modulusL₂ A z) :=
  (constructedK₂_def A z ν a) ▸ ((coprime_of_selector _
    (constructedCandidatesK₂_def A z ν (constructedK₁ A z ν a) a)
    (fun k ↦ (primePool₂ A z k ν a).card)).2.2.1).coprime_dvd_right (dvd_mul_left _ _)

/-- `constructedK₁ A z ν a` and `constructedK₂ A z ν a` are unconditionally coprime. -/
theorem coprime_constructedK₁_constructedK₂ (A : ℝ) (z ν : ℕ) (a : ℤ) :
    Nat.Coprime (constructedK₁ A z ν a) (constructedK₂ A z ν a) :=
  (constructedK₂_def A z ν a) ▸ (((coprime_of_selector _
    (constructedCandidatesK₂_def A z ν (constructedK₁ A z ν a) a)
    (fun k ↦ (primePool₂ A z k ν a).card)).2.2.1).coprime_dvd_right
    (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _))).symm

/-- `constructedK₂ A z ν a` is unconditionally coprime to `a.natAbs`. -/
theorem coprime_constructedK₂_shift (A : ℝ) (z ν : ℕ) (a : ℤ) :
    Nat.Coprime (constructedK₂ A z ν a) a.natAbs :=
  (constructedK₂_def A z ν a) ▸ ((coprime_of_selector _
    (constructedCandidatesK₂_def A z ν (constructedK₁ A z ν a) a)
    (fun k ↦ (primePool₂ A z k ν a).card)).2.2.1).coprime_dvd_right
    (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))

/-- For `3 ≤ z`, `0 ≤ A`, `1 ≤ ν`, and `a ≠ 0`,
`(constructedK₂ A z ν a : ℝ) ≤ 7 * a.natAbs ^ 2 * ν ^ 2 * z ^ (2 * A) * (log z) ^ (4 * A)`. -/
theorem constructedK₂_le {A : ℝ} {z ν : ℕ} {a : ℤ}
    (hz : 3 ≤ z) (hA : 0 ≤ A) (hν : 1 ≤ ν) (ha : a ≠ 0) :
    (constructedK₂ A z ν a : ℝ) ≤
      7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) *
        (Real.log (z : ℝ)) ^ (4 * A) := by
  rw [constructedK₂_def]
  refine (coprime_of_selector _ (constructedCandidatesK₂_def A z ν (constructedK₁ A z ν a) a)
    _).2.2.2 ?_
  have h1a : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have h1ν : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have h1a2 : (1 : ℝ) ≤ (a.natAbs : ℝ) ^ 2 := by nlinarith
  have h1ν2 : (1 : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
  simpa [mul_assoc, show (2 : ℝ) * (2 * A) = 4 * A by ring] using
    one_le_mul_rpow_of_ge (e := 2 * A)
      (by nlinarith : (1 : ℝ) ≤ 7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2)) hz (by linarith)

private lemma gcd_sub_eq_of_coprime_pools {A : ℝ} {z k₁ k₂ ν : ℕ} {a : ℤ} {p₁ p₂ : ℕ}
    (hk₁ : Nat.Coprime k₁ (modulusL₂ A z)) (hk₂ : Nat.Coprime k₂ (modulusL₁ A z))
    (hk₁₂ : Nat.Coprime k₁ k₂)
    (hp₁ : p₁ ∈ primePool₁ A z k₁ ν a) (hp₂ : p₂ ∈ primePool₂ A z k₂ ν a) :
    Int.gcd ((p₁ : ℤ) - a) ((p₂ : ℤ) - a) = ν := by
  rw [primePool₁_def] at hp₁; rw [primePool₂_def] at hp₂
  obtain ⟨d₁, hd₁, hsub₁⟩ := sub_eq_of_mem_shiftedPrimePool hp₁
  obtain ⟨d₂, hd₂, hsub₂⟩ := sub_eq_of_mem_shiftedPrimePool hp₂
  have hd₁L : d₁ ∣ modulusL₁ A z := (mem_fixedOmegaDivisors_iff.mp hd₁).1
  have hd₂L : d₂ ∣ modulusL₂ A z := (mem_fixedOmegaDivisors_iff.mp hd₂).1
  have hcop : Nat.Coprime (d₁ * k₁) (d₂ * k₂) :=
    (((coprime_modulusL₁_modulusL₂ A z).coprime_dvd_left hd₁L).coprime_dvd_right hd₂L |>.mul_right
      (hk₂.symm.coprime_dvd_left hd₁L)).mul_left ((hk₁.coprime_dvd_right hd₂L).mul_right hk₁₂)
  rw [hsub₁, hsub₂]; have hgcd := Int.gcd_natCast_natCast (d₁ * k₁ * ν) (d₂ * k₂ * ν)
  push_cast at hgcd ⊢; rw [hgcd, Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]

/-- Exact shifted-GCD identity for the canonical prime pools $\mathcal{P}_{k_1}$ and
$\mathcal{P}_{k_2}$: $(p_1 - a, p_2 - a) = \nu$ unconditionally for all $A, z, \nu, a$. -/
theorem gcd_sub_eq_of_mem_primeSetP {A : ℝ} {z ν : ℕ} {a : ℤ} {p₁ p₂ : ℕ}
    (hp₁ : p₁ ∈ primeSetP₁ A z ν a) (hp₂ : p₂ ∈ primeSetP₂ A z ν a) :
    Int.gcd ((p₁ : ℤ) - a) ((p₂ : ℤ) - a) = ν := by
  rw [primeSetP₁_def] at hp₁; rw [primeSetP₂_def] at hp₂
  exact gcd_sub_eq_of_coprime_pools
    ((coprime_chosenK₁ A z ν a).coprime_dvd_right (dvd_mul_left _ _))
    ((coprime_chosenK₂ A z ν a).coprime_dvd_right
      (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)))
    (coprime_chosenK₁_chosenK₂ A z ν a) hp₁ hp₂

/-- Exact shifted-GCD identity for `constructedPrimeSetP₁` and `constructedPrimeSetP₂`:
$(p_1 - a, p_2 - a) = \nu$ unconditionally for all $A, z, \nu, a$. -/
theorem gcd_sub_eq_of_mem_constructedPrimeSetP {A : ℝ} {z ν : ℕ} {a : ℤ} {p₁ p₂ : ℕ}
    (hp₁ : p₁ ∈ constructedPrimeSetP₁ A z ν a) (hp₂ : p₂ ∈ constructedPrimeSetP₂ A z ν a) :
    Int.gcd ((p₁ : ℤ) - a) ((p₂ : ℤ) - a) = ν := by
  rw [constructedPrimeSetP₁_def] at hp₁; rw [constructedPrimeSetP₂_def] at hp₂
  exact gcd_sub_eq_of_coprime_pools
    ((coprime_constructedK₁ A z ν a).coprime_dvd_right (dvd_mul_left _ _))
    ((coprime_constructedK₂ A z ν a).coprime_dvd_right
      (dvd_trans (dvd_mul_left _ _) (dvd_mul_right _ _)))
    (coprime_constructedK₁_constructedK₂ A z ν a) hp₁ hp₂

/-- For `1 ≤ z` and `1 ≤ ν`, `constructedPrimeSetP₁ A z ν a` and `constructedPrimeSetP₂ A z ν a`
are disjoint. -/
theorem disjoint_constructedPrimeSetP₁_P₂ {A : ℝ} {z ν : ℕ} {a : ℤ} (hz : 1 ≤ z) (hν : 1 ≤ ν) :
    Disjoint (constructedPrimeSetP₁ A z ν a) (constructedPrimeSetP₂ A z ν a) := by
  rw [Finset.disjoint_left]; intro p hp₁ hp₂
  have hgcd := gcd_sub_eq_of_mem_constructedPrimeSetP hp₁ hp₂; rw [Int.gcd_self] at hgcd
  rw [constructedPrimeSetP₁_def, primePool₁_def] at hp₁
  obtain ⟨d, hd, hsub⟩ := sub_eq_of_mem_shiftedPrimePool hp₁
  have hnat : ((p : ℤ) - a).natAbs = d * constructedK₁ A z ν a * ν := by
    rw [hsub]; exact Int.natAbs_natCast _
  have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_right (by nlinarith : d * constructedK₁ A z ν a = 1)
  have hcard := (mem_fixedOmegaDivisors_iff.mp hd).2.2
  rw [hd1] at hcard; simp at hcard; omega

/-! ### 4. Conditional Lower Bounds on $\mathcal{P}_{k_1}$ and $\mathcal{P}_{k_2}$ -/

private lemma card_candidatesK₁_eq {A : ℝ} {z ν : ℕ} {a : ℤ} {k : ℕ} {ε : ℝ}
    (hk1 : 1 ≤ k) (hk_odd : Odd k) (hk_cop : Nat.Coprime k (ν * modulusL₁ A z * modulusL₂ A z))
    (hk_le : (k : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A))
    (hcard : (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
        (2 + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
      ((primePool₁ A z k ν a).card : ℝ)) :
    (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
        (2 + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
      ((primeSetP₁ A z ν a).card : ℝ) := by
  have hk_mem : k ∈ candidatesK₁ A z ν := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor hk_le⟩, hk_odd, hk_cop⟩
  have hmax : (primePool₁ A z k ν a).card ≤ (primeSetP₁ A z ν a).card := by
    rw [primeSetP₁_def, chosenK₁_def]; split_ifs with h
    · exact ((candidatesK₁ A z ν).exists_max_image (fun j ↦ (primePool₁ A z j ν a).card)
        h).choose_spec.2 k hk_mem
    · exact absurd ⟨k, hk_mem⟩ h
  exact hcard.trans (Nat.cast_le.mpr hmax)

/-- Lower bound on `|(primeSetP₁ A z ν a)|` and upper bound on `chosenK₁ A z ν a`: under
`2 ≤ A`, `HeathBrownWeakBoundAt A l₀`, `1 ≤ ν`, `a ≠ 0`, `Nat.Coprime a.natAbs ν`,
`a % 2 ≠ (ν : ℤ) % 2`, and `0 < ε`, eventually
`chosenK₁ A z ν a ≤ 3 * ν * z ^ A * (log z) ^ (2 * A)` and
`z ^ (z * log z - (2 + ε) * z * log (log z)) ≤ |(primeSetP₁ A z ν a)|`. -/
theorem eventually_card_primeSetP₁_ge {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) (ha_par : a % 2 ≠ (ν : ℤ) % 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (chosenK₁ A z ν a : ℝ) ≤ 3 * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) ∧
        (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
          (2 + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
          ((primeSetP₁ A z ν a).card : ℝ) := by
  have hpool := eventually_exists_k_card_shiftedPrimePool_ge (m₀ := 1) (Kprev := fun _ ↦ 1)
    (C_prev := 1) (e_prev := 0) (C_cand := 3 * (ν : ℝ)) (e_cand := A)
    hA hHB hν le_rfl ha haν ha_par (one_dvd _)
    (fun _ ↦ primeSetQ₁ A _) (fun z ↦ modulusL₁ A z)
    (fun z ↦ squarefree_modulusL₁ A z) (fun z ↦ primeFactors_modulusL₁ A z)
    (fun z ↦ primeSetQ₁_subset A z)
    (by filter_upwards [eventually_card_primeSetQ_eq hA hHB] with z hz; exact hz.1)
    one_pos le_rfl (fun _ ↦ le_rfl) (fun _ ↦ odd_one) (fun _ ↦ Nat.coprime_one_left _)
    (by filter_upwards [Filter.eventually_ge_atTop 3] with z _
        simp only [Nat.cast_one, mul_zero, Real.rpow_zero, mul_one, le_refl])
    (by positivity) (by have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
                        norm_num; linarith) (by linarith) hε
  filter_upwards [hpool, Filter.eventually_ge_atTop 3] with z hk hz3
  obtain ⟨k, hk1, hk_odd, hk_cop, hk_le, hcard⟩ := hk
  simp only [one_mul, mul_one] at hk_cop hk_le
  exact ⟨chosenK₁_le hz3 (by linarith) hν a,
    card_candidatesK₁_eq hk1 hk_odd hk_cop hk_le hcard⟩

/-- Lower bound on `|(primeSetP₂ A z ν a)|` and upper bound on `chosenK₂ A z ν a`: under
`2 ≤ A`, `HeathBrownWeakBoundAt A l₀`, `1 ≤ ν`, `a ≠ 0`, `Nat.Coprime a.natAbs ν`,
`a % 2 ≠ (ν : ℤ) % 2`, and `0 < ε`, eventually
`chosenK₂ A z ν a ≤ 7 * ν ^ 2 * z ^ (2 * A) * (log z) ^ (4 * A)` and
`z ^ (z * log z - (2 + ε) * z * log (log z)) ≤ |(primeSetP₂ A z ν a)|`. -/
theorem eventually_card_primeSetP₂_ge {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) (ha_par : a % 2 ≠ (ν : ℤ) % 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (chosenK₂ A z ν a : ℝ) ≤
          7 * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) ∧
        (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
          (2 + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
          ((primeSetP₂ A z ν a).card : ℝ) := by
  have hpool := eventually_exists_k_card_shiftedPrimePool_ge (m₀ := 1)
    (Kprev := fun z ↦ chosenK₁ A z ν a) (C_prev := 3 * (ν : ℝ)) (e_prev := A)
    (C_cand := 7 * ((ν : ℝ) ^ 2)) (e_cand := 2 * A)
    hA hHB hν le_rfl ha haν ha_par (one_dvd _)
    (fun _ ↦ primeSetQ₂ A _) (fun z ↦ modulusL₂ A z)
    (fun z ↦ squarefree_modulusL₂ A z) (fun z ↦ primeFactors_modulusL₂ A z)
    (fun z ↦ primeSetQ₂_subset A z)
    (by filter_upwards [eventually_card_primeSetQ_eq hA hHB] with z hz; exact hz.2)
    (by positivity) (by linarith) (fun z ↦ one_le_chosenK₁ A z ν a)
    (fun z ↦ odd_chosenK₁ A z ν a)
    (fun z ↦ by
      rw [mul_one]
      exact (coprime_chosenK₁ A z ν a).coprime_dvd_right (dvd_trans (dvd_mul_right _ _)
        (dvd_mul_right _ _)))
    (by filter_upwards [Filter.eventually_ge_atTop 3] with z hz
        exact chosenK₁_le hz (by linarith) hν a)
    (by positivity) (by have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
                        norm_num; nlinarith) (by linarith) hε
  filter_upwards [hpool, Filter.eventually_ge_atTop 3] with z hk hz3
  obtain ⟨k, hk1, hk_odd, hk_cop, hk_le, hcard⟩ := hk
  simp only [one_mul] at hk_cop
  have hk_le' : (k : ℝ) ≤
      7 * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) * (Real.log (z : ℝ)) ^ (4 * A) := by
    simpa [show (2 : ℝ) * (2 * A) = 4 * A by ring] using hk_le
  have hk_mem : k ∈ candidatesK₂ A z ν (chosenK₁ A z ν a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor hk_le'⟩, hk_odd, hk_cop⟩
  have hmax : (primePool₂ A z k ν a).card ≤ (primeSetP₂ A z ν a).card := by
    rw [primeSetP₂_def, chosenK₂_def]; split_ifs with h
    · exact ((candidatesK₂ A z ν (chosenK₁ A z ν a)).exists_max_image
        (fun j ↦ (primePool₂ A z j ν a).card) h).choose_spec.2 k hk_mem
    · exact absurd ⟨k, hk_mem⟩ h
  exact ⟨chosenK₂_le hz3 (by linarith) hν a, hcard.trans (Nat.cast_le.mpr hmax)⟩

/-- Conditional lower bound on `|(constructedPrimeSetP₁ A z ν a)|` and upper bound on
`constructedK₁ A z ν a`: assuming `2 ≤ A`, `HeathBrownWeakBoundAt A l₀`, `1 ≤ ν`, `a ≠ 0`,
`Nat.Coprime a.natAbs ν`, `a % 2 ≠ (ν : ℤ) % 2`, and `0 < ε`, eventually
`constructedK₁ A z ν a ≤ 3 * a.natAbs * ν * z ^ A * (log z) ^ (2 * A)` and
`z ^ (z * log z - (2 + ε) * z * log (log z)) ≤ |(constructedPrimeSetP₁ A z ν a)|`. -/
theorem eventually_card_constructedPrimeSetP₁_ge {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) (ha_par : a % 2 ≠ (ν : ℤ) % 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (constructedK₁ A z ν a : ℝ) ≤
          3 * (a.natAbs : ℝ) * (ν : ℝ) * (z : ℝ) ^ A * (Real.log (z : ℝ)) ^ (2 * A) ∧
        (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
          (2 + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
          ((constructedPrimeSetP₁ A z ν a).card : ℝ) := by
  have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  have hpool := eventually_exists_k_card_shiftedPrimePool_ge (m₀ := a.natAbs)
    (Kprev := fun _ ↦ 1) (C_prev := 1) (e_prev := 0)
    (C_cand := 3 * (a.natAbs : ℝ) * (ν : ℝ)) (e_cand := A)
    hA hHB hν ha1 ha haν ha_par (dvd_refl _)
    (fun _ ↦ primeSetQ₁ A _) (fun z ↦ modulusL₁ A z)
    (fun z ↦ squarefree_modulusL₁ A z) (fun z ↦ primeFactors_modulusL₁ A z)
    (fun z ↦ primeSetQ₁_subset A z)
    (by filter_upwards [eventually_card_primeSetQ_eq hA hHB] with z hz; exact hz.1)
    one_pos le_rfl (fun _ ↦ le_rfl) (fun _ ↦ odd_one) (fun _ ↦ Nat.coprime_one_left _)
    (by filter_upwards [Filter.eventually_ge_atTop 3] with z _
        simp only [Nat.cast_one, mul_zero, Real.rpow_zero, mul_one, le_refl])
    (by positivity)
    (by have h1 : (1 : ℝ) ≤ (a.natAbs : ℝ) * (ν : ℝ) := by exact_mod_cast Nat.mul_pos ha1 hν
        nlinarith)
    (by linarith) hε
  filter_upwards [hpool, Filter.eventually_ge_atTop 3] with z hk hz3
  obtain ⟨k, hk1, hk_odd, hk_cop, hk_le, hcard⟩ := hk
  simp only [mul_one] at hk_cop
  have hk_mem : k ∈ constructedCandidatesK₁ A z ν a :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor hk_le⟩, hk_odd, hk_cop⟩
  have hmax : (primePool₁ A z k ν a).card ≤ (constructedPrimeSetP₁ A z ν a).card := by
    rw [constructedPrimeSetP₁_def, constructedK₁_def]; split_ifs with h
    · exact ((constructedCandidatesK₁ A z ν a).exists_max_image
        (fun j ↦ (primePool₁ A z j ν a).card) h).choose_spec.2 k hk_mem
    · exact absurd ⟨k, hk_mem⟩ h
  exact ⟨constructedK₁_le hz3 (by linarith) hν ha, hcard.trans (Nat.cast_le.mpr hmax)⟩

/-- Conditional lower bound on `|(constructedPrimeSetP₂ A z ν a)|` and upper bound on
`constructedK₂ A z ν a`: assuming `2 ≤ A`, `HeathBrownWeakBoundAt A l₀`, `1 ≤ ν`, `a ≠ 0`,
`Nat.Coprime a.natAbs ν`, `a % 2 ≠ (ν : ℤ) % 2`, and `0 < ε`, eventually
`constructedK₂ A z ν a ≤ 7 * a.natAbs ^ 2 * ν ^ 2 * z ^ (2 * A) * (log z) ^ (4 * A)` and
`z ^ (z * log z - (2 + ε) * z * log (log z)) ≤ |(constructedPrimeSetP₂ A z ν a)|`. -/
theorem eventually_card_constructedPrimeSetP₂_ge {A : ℝ} {l₀ ν : ℕ} {a : ℤ}
    (hA : 2 ≤ A) (hHB : HeathBrownWeakBoundAt A l₀) (hν : 1 ≤ ν)
    (ha : a ≠ 0) (haν : Nat.Coprime a.natAbs ν) (ha_par : a % 2 ≠ (ν : ℤ) % 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop,
      (constructedK₂ A z ν a : ℝ) ≤
          7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) *
            (Real.log (z : ℝ)) ^ (4 * A) ∧
        (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) -
          (2 + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ))) ≤
          ((constructedPrimeSetP₂ A z ν a).card : ℝ) := by
  have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
  have hpool := eventually_exists_k_card_shiftedPrimePool_ge (m₀ := a.natAbs)
    (Kprev := fun z ↦ constructedK₁ A z ν a)
    (C_prev := 3 * (a.natAbs : ℝ) * (ν : ℝ)) (e_prev := A)
    (C_cand := 7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2)) (e_cand := 2 * A)
    hA hHB hν ha1 ha haν ha_par (dvd_refl _)
    (fun _ ↦ primeSetQ₂ A _) (fun z ↦ modulusL₂ A z)
    (fun z ↦ squarefree_modulusL₂ A z) (fun z ↦ primeFactors_modulusL₂ A z)
    (fun z ↦ primeSetQ₂_subset A z)
    (by filter_upwards [eventually_card_primeSetQ_eq hA hHB] with z hz; exact hz.2)
    (by positivity) (by linarith) (fun z ↦ one_le_constructedK₁ A z ν a)
    (fun z ↦ odd_constructedK₁ A z ν a)
    (fun z ↦ by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨(coprime_constructedK₁ A z ν a).coprime_dvd_right (dvd_trans (dvd_mul_right _ _)
          (dvd_mul_right _ _)),
        coprime_constructedK₁_shift A z ν a⟩)
    (by filter_upwards [Filter.eventually_ge_atTop 3] with z hz
        exact constructedK₁_le hz (by linarith) hν ha)
    (by positivity)
    (by have h1a : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha1
        have h1ν : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
        have h1a2 : (1 : ℝ) ≤ (a.natAbs : ℝ) ^ 2 := by nlinarith
        have h1ν2 : (1 : ℝ) ≤ (ν : ℝ) ^ 2 := by nlinarith
        nlinarith)
    (by linarith) hε
  filter_upwards [hpool, Filter.eventually_ge_atTop 3] with z hk hz3
  obtain ⟨k, hk1, hk_odd, hk_cop, hk_le, hcard⟩ := hk
  have hk_le' : (k : ℝ) ≤
      7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2) * (z : ℝ) ^ (2 * A) *
        (Real.log (z : ℝ)) ^ (4 * A) := by
    simpa [show (2 : ℝ) * (2 * A) = 4 * A by ring] using hk_le
  have hk_mem : k ∈ constructedCandidatesK₂ A z ν (constructedK₁ A z ν a) a :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor hk_le'⟩, hk_odd, hk_cop⟩
  have hmax : (primePool₂ A z k ν a).card ≤ (constructedPrimeSetP₂ A z ν a).card := by
    rw [constructedPrimeSetP₂_def, constructedK₂_def]; split_ifs with h
    · exact ((constructedCandidatesK₂ A z ν (constructedK₁ A z ν a) a).exists_max_image
        (fun j ↦ (primePool₂ A z j ν a).card) h).choose_spec.2 k hk_mem
    · exact absurd ⟨k, hk_mem⟩ h
  exact ⟨constructedK₂_le hz3 (by linarith) hν ha, hcard.trans (Nat.cast_le.mpr hmax)⟩

/-- Two-sided asymptotic element bounds for primes in `constructedPrimeSetP₁ A z ν a`. -/
theorem eventually_constructedPrimeSetP₁_element_bounds {A : ℝ} {ν : ℕ} {a : ℤ}
    (hA : 0 ≤ A) (hν : 1 ≤ ν) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop, ∀ p ∈ constructedPrimeSetP₁ A z ν a,
      ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) +
          (2 * A + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) := by
  have h := shiftedPrimePool_element_bounds (a := a) hA hν (fun _ ↦ primeSetQ₁ A _)
    (fun z ↦ modulusL₁ A z) (fun z ↦ squarefree_modulusL₁ A z) (fun z ↦ primeFactors_modulusL₁ A z)
    (fun z ↦ primeSetQ₁_subset A z) (fun z ↦ constructedK₁ A z ν a)
    (3 * (a.natAbs : ℝ) * (ν : ℝ)) A (by have := Int.natAbs_pos.mpr ha; positivity)
    (fun z ↦ one_le_constructedK₁ A z ν a)
    (by filter_upwards [Filter.eventually_ge_atTop 3] with z hz
        exact constructedK₁_le hz hA hν ha) hε
  filter_upwards [h] with z hz p hp
  rw [constructedPrimeSetP₁_def, primePool₁_def] at hp
  exact hz p hp

/-- Two-sided asymptotic element bounds for primes in `constructedPrimeSetP₂ A z ν a`. -/
theorem eventually_constructedPrimeSetP₂_element_bounds {A : ℝ} {ν : ℕ} {a : ℤ}
    (hA : 0 ≤ A) (hν : 1 ≤ ν) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℕ in Filter.atTop, ∀ p ∈ constructedPrimeSetP₂ A z ν a,
      ((z : ℝ) / 6) ^ ((z : ℝ) * Real.log (z : ℝ)) / 2 ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (z : ℝ) ^ ((z : ℝ) * Real.log (z : ℝ) +
          (2 * A + ε) * (z : ℝ) * Real.log (Real.log (z : ℝ)) / Real.log (z : ℝ)) := by
  have h := shiftedPrimePool_element_bounds (a := a) hA hν (fun _ ↦ primeSetQ₂ A _)
    (fun z ↦ modulusL₂ A z) (fun z ↦ squarefree_modulusL₂ A z) (fun z ↦ primeFactors_modulusL₂ A z)
    (fun z ↦ primeSetQ₂_subset A z) (fun z ↦ constructedK₂ A z ν a)
    (7 * ((a.natAbs : ℝ) ^ 2) * ((ν : ℝ) ^ 2)) (2 * A)
    (by have := Int.natAbs_pos.mpr ha; positivity)
    (fun z ↦ one_le_constructedK₂ A z ν a)
    (by filter_upwards [Filter.eventually_ge_atTop 3] with z hz
        simpa [show (2 : ℝ) * (2 * A) = 4 * A by ring] using
          constructedK₂_le hz hA hν ha) hε
  filter_upwards [h] with z hz p hp
  rw [constructedPrimeSetP₂_def, primePool₂_def] at hp
  exact hz p hp

end Papers.arxiv_2607_02738
