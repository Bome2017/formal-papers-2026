module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayaki Kudo, Yuto Nogata, "Cyclotomic
   Numbers of Order $q-1$ over $\mathbb{F}_{q^r}$", arXiv:2604.25461,
   https://arxiv.org/abs/2604.25461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2604_25461.CayleyDigraph
public import Papers.arxiv_2604_25461.CharacterEstimates
public import Papers.arxiv_2604_25461.CubicExtension
public import Papers.arxiv_2604_25461.OddPrimeBounds
public import Papers.arxiv_2604_25461.QuadraticExtension

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Main Theorem for Cyclotomic Numbers of Order $q - 1$ over $\mathbb{F}_{q^r}$

This module assembles the three-part Main Theorem of Kudo–Nogata (`arXiv:2604.25461`) for the
cyclotomic numbers $(a, b)_{q - 1}$ over a finite-field extension $L / K$ of degree $r \ge 2$
with $|K| = q$ and $k = (q^r - 1) / (q - 1)$, together with concrete intended-domain witnesses, all
under standard Lean axioms.

## Main declarations

* `main_theorem`: the combined three-part Main Theorem:
  1. Half-$k$ bound: $(a, b)_{q - 1} \le \lceil k / 2 \rceil$ whenever $q \neq 2$; when $q = 2$,
     $(0, 0)_1 = 2^r - 2$, giving equality at $r = 2$ and strict failure for $r \ge 3$.
  2. Exact Cayley walk-count formula
     $(a, b)_{q - 1} = \frac{q^r + (-1)^r (q - 2)^r - 2}{(q - 1)^2}
     + (-1)^{r - 1} W_{(-1)^r \mathrm{N}_{L/K}(\omega)^a,\, \mathrm{N}_{L/K}(\omega)^b}(q, r)$.
  3. Sharper prime-degree bounds: for an odd prime $r = \ell$,
     $(a, b)_{q - 1} \le \ell q^{\ell - 2} + 1$ when $\mathrm{char}(K) = \ell$ and
     $(a, b)_{q - 1} \le \ell q^{\ell - 2} + \ell - 1$ otherwise; for $r = 2$,
     $(a, b)_{q - 1} \in \{0, 1, 2\}$; and for $r = 3$, $6 \le (a, b)_{q - 1} \le 2q + 4$.
* `main_theorem_part1`, `main_theorem_part2`, `main_theorem_part3`: individual projections of the
  three parts of `main_theorem`.

## Source correspondence

* `arXiv:2604.25461` (`main.tex`, Section 1):
  * Theorem 1.4: `main_theorem`, `main_theorem_part1`,
    `main_theorem_part2`, `main_theorem_part3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_25461

section MainTheorem

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- Part (1) of the Main Theorem: for $[L : K] \ge 2$ and $\langle \omega \rangle = L^\times$,
$(a, b)_{|K| - 1} \le \lceil k / 2 \rceil$ whenever $|K| \neq 2$; when $|K| = 2$,
$(0, 0)_1 = 2^{[L : K]} - 2$, with equality at $[L : K] = 2$ and strict failure for
$[L : K] \ge 3$. -/
theorem main_theorem_part1 (hr : 2 ≤ Module.finrank K L) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤)
    (a b : ℕ) :
    (Fintype.card K ≠ 2 →
      cyclotomicNumber ω (Fintype.card K - 1) a b ≤ ⌈(relNormIndex K L : ℚ) / 2⌉₊) ∧
    (Fintype.card K = 2 →
      cyclotomicNumber ω 1 0 0 = 2 ^ Module.finrank K L - 2 ∧
      (Module.finrank K L = 2 → cyclotomicNumber ω 1 0 0 = ⌈(relNormIndex K L : ℚ) / 2⌉₊) ∧
      (3 ≤ Module.finrank K L → ⌈(relNormIndex K L : ℚ) / 2⌉₊ < cyclotomicNumber ω 1 0 0)) := by
  refine ⟨fun hq ↦ cyclotomicNumber_le_ceil_half_of_card_ne_two hq hr hω a b, fun hq2 ↦ ?_⟩
  refine ⟨cyclotomicNumber_one_of_card_eq_two hq2 hω,
    fun hr2 ↦ ?_, fun hr3 ↦ ?_⟩
  · simpa [hq2] using cyclotomicNumber_eq_ceil_half_of_card_eq_two hq2 hr2 hω
  · simpa [hq2] using ceil_half_lt_cyclotomicNumber_of_card_eq_two hq2 hr3 hω

/-- Part (2) of the Main Theorem: exact rational formula expressing $(a, b)_{|K| - 1}$ in terms of
length-$[L : K]$ directed walks in the Cayley digraph $\Gamma_{|K|}$ on $K^\times \times K^\times$.
-/
theorem main_theorem_part2 {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    (cyclotomicNumber ω (Fintype.card K - 1) a b : ℚ) =
      ((Fintype.card K : ℚ) ^ Module.finrank K L +
        (-1 : ℚ) ^ Module.finrank K L *
          ((Fintype.card K : ℚ) - 2) ^ Module.finrank K L - 2) /
        ((Fintype.card K : ℚ) - 1) ^ 2 +
      (-1 : ℚ) ^ (Module.finrank K L - 1) *
        (walkCount K ((-1 : Kˣ) ^ Module.finrank K L * normGen K ω ^ a) (normGen K ω ^ b)
          (Module.finrank K L) : ℚ) :=
  cyclotomicNumber_eq_walkCount_formula_add_sign hω a b

/-- Part (3) of the Main Theorem: sharper bounds when $[L : K]$ is an odd prime $\ell$, $2$, or
$3$. -/
theorem main_theorem_part3 {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    (∀ ℓ : ℕ, Nat.Prime ℓ → Odd ℓ → Module.finrank K L = ℓ →
      cyclotomicNumber ω (Fintype.card K - 1) a b ≤
        if ringChar K = ℓ then ℓ * Fintype.card K ^ (ℓ - 2) + 1
        else ℓ * Fintype.card K ^ (ℓ - 2) + ℓ - 1) ∧
    (Module.finrank K L = 2 →
      cyclotomicNumber ω (Fintype.card K - 1) a b ∈ ({0, 1, 2} : Set ℕ)) ∧
    (Module.finrank K L = 3 →
      6 ≤ cyclotomicNumber ω (Fintype.card K - 1) a b ∧
        cyclotomicNumber ω (Fintype.card K - 1) a b ≤ 2 * Fintype.card K + 4) := by
  refine ⟨fun ℓ hℓp hℓo hr ↦ cyclotomicNumber_le_of_odd_prime hℓp hℓo hr hω a b,
    fun hr2 ↦ cyclotomicNumber_mem_zero_one_two_of_finrank_two hr2 hω a b,
    fun hr3 ↦ cyclotomicNumber_six_le_and_le_two_mul_add_four_of_finrank_three hr3 hω a b⟩

/-- Main Theorem for cyclotomic numbers of order $|K| - 1$ over a finite-field extension $L / K$
of degree $[L : K] \ge 2$ with multiplicative generator $\omega \in L^\times$, combining the
$\lceil k / 2 \rceil$ threshold classification, the Cayley walk-count formula, and the sharper
prime-degree ($r = \ell$, $r = 2$, $r = 3$) bounds. -/
theorem main_theorem (hr : 2 ≤ Module.finrank K L) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤)
    (a b : ℕ) :
    ((Fintype.card K ≠ 2 →
      cyclotomicNumber ω (Fintype.card K - 1) a b ≤ ⌈(relNormIndex K L : ℚ) / 2⌉₊) ∧
    (Fintype.card K = 2 →
      cyclotomicNumber ω 1 0 0 = 2 ^ Module.finrank K L - 2 ∧
      (Module.finrank K L = 2 → cyclotomicNumber ω 1 0 0 = ⌈(relNormIndex K L : ℚ) / 2⌉₊) ∧
      (3 ≤ Module.finrank K L → ⌈(relNormIndex K L : ℚ) / 2⌉₊ < cyclotomicNumber ω 1 0 0))) ∧
    ((cyclotomicNumber ω (Fintype.card K - 1) a b : ℚ) =
      ((Fintype.card K : ℚ) ^ Module.finrank K L +
        (-1 : ℚ) ^ Module.finrank K L *
          ((Fintype.card K : ℚ) - 2) ^ Module.finrank K L - 2) /
        ((Fintype.card K : ℚ) - 1) ^ 2 +
      (-1 : ℚ) ^ (Module.finrank K L - 1) *
        (walkCount K ((-1 : Kˣ) ^ Module.finrank K L * normGen K ω ^ a) (normGen K ω ^ b)
          (Module.finrank K L) : ℚ)) ∧
    ((∀ ℓ : ℕ, Nat.Prime ℓ → Odd ℓ → Module.finrank K L = ℓ →
      cyclotomicNumber ω (Fintype.card K - 1) a b ≤
        if ringChar K = ℓ then ℓ * Fintype.card K ^ (ℓ - 2) + 1
        else ℓ * Fintype.card K ^ (ℓ - 2) + ℓ - 1) ∧
    (Module.finrank K L = 2 →
      cyclotomicNumber ω (Fintype.card K - 1) a b ∈ ({0, 1, 2} : Set ℕ)) ∧
    (Module.finrank K L = 3 →
      6 ≤ cyclotomicNumber ω (Fintype.card K - 1) a b ∧
        cyclotomicNumber ω (Fintype.card K - 1) a b ≤ 2 * Fintype.card K + 4)) :=
  ⟨main_theorem_part1 hr hω a b, main_theorem_part2 hω a b, main_theorem_part3 hω a b⟩

end MainTheorem

/-! ### Non-Vacuity Witnesses -/

section Examples

private lemma exists_units_gen (F : Type*) [Field F] [Finite F] :
    ∃ ω : Fˣ, Subgroup.zpowers ω = ⊤ := by
  obtain ⟨ω, hω⟩ := IsCyclic.exists_zpow_surjective (G := Fˣ)
  exact ⟨ω, top_unique fun u _ ↦ Subgroup.mem_zpowers_iff.mpr (hω u)⟩

-- Intended-domain joint instantiation of `main_theorem` on `GaloisField 5 3 / ZMod 5`
-- (`q = 5 ≠ 2`, `r = 3` odd prime, `k = 31`, `⌈k / 2⌉ = 16`, `6 ≤ (a, b)_4 ≤ 14`).
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fintype (GaloisField 5 3) := Fintype.ofFinite _
    ∃ ω : (GaloisField 5 3)ˣ, Subgroup.zpowers ω = ⊤ ∧
      2 ≤ Module.finrank (ZMod 5) (GaloisField 5 3) ∧
      ∀ a b : ℕ,
        cyclotomicNumber ω 4 a b ≤ 16 ∧
        6 ≤ cyclotomicNumber ω 4 a b ∧
        cyclotomicNumber ω 4 a b ≤ 14 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fintype (GaloisField 5 3) := Fintype.ofFinite _
  obtain ⟨ω, hω⟩ := exists_units_gen (GaloisField 5 3)
  have hq : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hr : Module.finrank (ZMod 5) (GaloisField 5 3) = 3 := GaloisField.finrank 5 (by decide)
  have hceil : ⌈(relNormIndex (ZMod 5) (GaloisField 5 3) : ℚ) / 2⌉₊ = 16 := by
    rw [ceil_half_nat_eq, relNormIndex_def,
      Module.card_eq_pow_finrank (K := ZMod 5) (V := GaloisField 5 3), hq, hr]
    norm_num
  refine ⟨ω, hω, by omega, fun a b ↦ ?_⟩
  obtain ⟨⟨h1, _⟩, _, ⟨_, _, h3⟩⟩ :=
    main_theorem (K := ZMod 5) (L := GaloisField 5 3) (by omega) hω a b
  have hle16 := h1 (by omega)
  obtain ⟨hlo, hhi⟩ := h3 hr
  rw [hq] at hle16 hlo hhi
  rw [hceil] at hle16
  exact ⟨hle16, hlo, hhi⟩

-- Boundary instantiation of `main_theorem` at `q = 2, r = 3` (`GaloisField 2 3 / ZMod 2`),
-- where `(0, 0)_1 = 6 > 4 = ⌈7 / 2⌉`.
example :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite _
    ∃ ω : (GaloisField 2 3)ˣ, Subgroup.zpowers ω = ⊤ ∧
      cyclotomicNumber ω 1 0 0 = 6 ∧
      ⌈(relNormIndex (ZMod 2) (GaloisField 2 3) : ℚ) / 2⌉₊ = 4 ∧
      ⌈(relNormIndex (ZMod 2) (GaloisField 2 3) : ℚ) / 2⌉₊ < cyclotomicNumber ω 1 0 0 := by
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  obtain ⟨ω, hω⟩ := exists_units_gen (GaloisField 2 3)
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hr : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  have hceil : ⌈(relNormIndex (ZMod 2) (GaloisField 2 3) : ℚ) / 2⌉₊ = 4 := by
    rw [ceil_half_nat_eq, relNormIndex_def,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 3), hq, hr]
    norm_num
  obtain ⟨⟨_, h2⟩, _, _⟩ :=
    main_theorem (K := ZMod 2) (L := GaloisField 2 3) (by omega) hω 0 0
  obtain ⟨heq, _, hgt⟩ := h2 hq
  rw [hr] at heq
  exact ⟨ω, hω, heq, hceil, hgt (by omega)⟩

end Examples

end Papers.arxiv_2604_25461
