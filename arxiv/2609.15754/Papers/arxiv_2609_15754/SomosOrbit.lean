module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Scheuerle, "Direct Generation of a
   Somos-4 Sequence from an Algebraic Generating Function", arXiv:2609.15754,
   https://arxiv.org/abs/2609.15754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.PairedHankel

import Mathlib.Tactic.FieldSimp

/-!
# Hankel Determinants, Somos-4 Parameters, and Stieltjes Paired Reconstruction

This module formalizes Sections 2, 3, and Subsection 3.1 of Thomas Scheuerle's preprint
*"Direct Generation of a Somos-4 Sequence from an Algebraic Generating Function"*
(`arXiv:2609.15754`), proved under standard Lean axioms.

We define the Somos-4 recurrence `IsSomos4` (`A(1, τ)`), the recursive sequence `somos4Seq`, the
two-step shifted companion sequence `companionHankel`, the `λ`-normalized Somos sequence
`normalizedSomosSeq`, the recursively generated Stieltjes continued-fraction coefficients
`somosStieltjesCoeff`, and the formal generating series `selectedStieltjesGF`. Using the
Heilermann--Wall--Flajolet--Krattenthaler product formulas and paired Hankel reconstruction from
`PaperLib.RingTheory.PowerSeries.StieltjesHankel` and
`PaperLib.RingTheory.PowerSeries.PairedHankel`, we prove both directions of the correspondence
between nonvanishing Somos-4 Hankel orbits paired with their two-step shifts and nonvanishing
`somosStieltjesCoeff` sequences.

## Main declarations

* `Papers.arxiv_2609_15754.IsSomos4`, `Papers.arxiv_2609_15754.somos4Seq`,
  `Papers.arxiv_2609_15754.companionHankel`: Somos-4 recurrence, recursive sequence constructor,
  and two-step companion sequence.
* `Papers.arxiv_2609_15754.normalizedSomosSeq`,
  `Papers.arxiv_2609_15754.isSomos4_normalizedSomosSeq_iff`: exponential `λ^n` gauge
  normalization preserving the `A(1, τ)` recurrence.
* `Papers.arxiv_2609_15754.somosStieltjesCoeff`,
  `Papers.arxiv_2609_15754.selectedStieltjesGF`: explicit initial Stieltjes coefficients,
  alternating recurrence, and formal Stieltjes generating series.
* `Papers.arxiv_2609_15754.pairedStieltjesCoeff_companionHankel_two_mul_sub_one`,
  `Papers.arxiv_2609_15754.pairedStieltjesCoeff_companionHankel_two_mul`,
  `Papers.arxiv_2609_15754.pairedStieltjesCoeff_eq_somosStieltjesCoeff`: specialized paired
  Hankel reconstruction recovering `somosStieltjesCoeff` from any nonvanishing Somos-4 orbit.
* `Papers.arxiv_2609_15754.selectedStieltjesGF_hankel_somos4`: realization of initial Hankel
  determinants `(λ, m, r, η)`, the all-order Somos-4 recurrence, and the literal once-shifted
  Hankel identity `det(g_{i+j+1}) = H_{n+2}` (`n ≥ 1`) in the nondegenerate S-fraction chart.

## Source correspondence

* `direct_somos4_algebraic_gf.tex`:
  * Section 2 (`\eqref{eq:Hankel}`--`\eqref{eq:companion-Hankel-choice}`): `IsSomos4`,
    `somos4Seq`, `companionHankel`, `isSomos4_companionHankel`.
  * Section 3 (`\eqref{eq:S-fraction}`--`\eqref{eq:shifted-S-fraction-Hankel}`):
    `shiftedHankelDet_stieltjesFraction_one_two_three`, `normalizedSomosSeq`,
    `isSomos4_normalizedSomosSeq_iff`, `somosStieltjesCoeff`, `somosStieltjesCoeff_normalized`,
    `somosStieltjesCoeff_six_seven_eight_nine`, `fifth_hankel_normalized_step`,
    `selectedStieltjesGF`.
  * Subsection 3.1 (`\eqref{eq:paired-reconstruction}`--`\eqref{eq:literal-shifted-Hankel}`):
    `pairedStieltjesCoeff_companionHankel_one`, `pairedStieltjesCoeff_companionHankel_two`,
    `pairedStieltjesCoeff_companionHankel_two_mul_sub_one`,
    `pairedStieltjesCoeff_companionHankel_two_mul`,
    `pairedStieltjesCoeff_eq_somosStieltjesCoeff`, `selectedStieltjesGF_hankel_somos4`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_15754

open scoped Polynomial PowerSeries

section Somos4Orbit

/-- Positive-order Somos-4 recurrence `A(1, τ)`:
`H (n + 4) * H n = H (n + 3) * H (n + 1) + τ * H (n + 2) ^ 2` for all `n ≥ 1`. -/
def IsSomos4 {R : Type*} [CommRing R] (τ : R) (H : ℕ → R) : Prop :=
  ∀ n ≥ 1, H (n + 4) * H n = H (n + 3) * H (n + 1) + τ * H (n + 2) ^ 2

/-- Characterization of `IsSomos4`. -/
@[simp, grind =]
theorem isSomos4_iff {R : Type*} [CommRing R] {τ : R} {H : ℕ → R} :
    IsSomos4 τ H ↔ ∀ n ≥ 1, H (n + 4) * H n = H (n + 3) * H (n + 1) + τ * H (n + 2) ^ 2 := by
  rfl

/-- Companion Hankel sequence obtained by advancing `H` by two indices for `n ≥ 1`, keeping the
empty-determinant normalization `K 0 = 1`. -/
def companionHankel {R : Type*} [One R] (H : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => H (n + 3)

/-- Base value `companionHankel H 0 = 1`. -/
@[simp, grind =]
theorem companionHankel_zero {R : Type*} [One R] (H : ℕ → R) : companionHankel H 0 = 1 := by
  rfl

/-- Positive-index value `companionHankel H (n + 1) = H (n + 3)`. -/
@[simp, grind =]
theorem companionHankel_succ {R : Type*} [One R] (H : ℕ → R) (n : ℕ) :
    companionHankel H (n + 1) = H (n + 3) := by
  rfl

/-- For `1 ≤ n`, `companionHankel H n = H (n + 2)`. -/
theorem companionHankel_eq_of_one_le {R : Type*} [One R] (H : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    companionHankel H n = H (n + 2) := by
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  simp [Nat.add_comm 1 k]

/-- Advancing a Somos-4 sequence by two steps at positive orders preserves `IsSomos4 τ`. -/
theorem isSomos4_companionHankel {R : Type*} [CommRing R] {τ : R} {H : ℕ → R}
    (hH : IsSomos4 τ H) : IsSomos4 τ (companionHankel H) := by
  intro n hn
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  simpa only [show 1 + k = k + 1 by omega, show k + 1 + 4 = (k + 4) + 1 by omega,
    show k + 1 + 3 = (k + 3) + 1 by omega, show k + 1 + 2 = (k + 2) + 1 by omega,
    show k + 1 + 1 = (k + 1) + 1 by omega, companionHankel_succ] using hH (k + 3) (by omega)

section FieldSomos

variable {F : Type*} [Field F]

/-- Recursive sequence `H_n` over a field `F` with `H_0 = 1`, `(H_1, H_2, H_3, H_4) = (l, m, r, η)`,
and `H_{n+4} = (H_{n+3} H_{n+1} + τ H_{n+2}^2) / H_n` for `n ≥ 1`. -/
def somos4Seq (l m r η τ : F) : ℕ → F
  | 0 => 1
  | 1 => l
  | 2 => m
  | 3 => r
  | 4 => η
  | n + 5 =>
    (somos4Seq l m r η τ (n + 4) * somos4Seq l m r η τ (n + 2) +
      τ * somos4Seq l m r η τ (n + 3) ^ 2) / somos4Seq l m r η τ (n + 1)
termination_by n => n

@[simp, grind =]
theorem somos4Seq_zero (l m r η τ : F) : somos4Seq l m r η τ 0 = 1 := by rw [somos4Seq]

@[simp, grind =]
theorem somos4Seq_one (l m r η τ : F) : somos4Seq l m r η τ 1 = l := by rw [somos4Seq]

@[simp, grind =]
theorem somos4Seq_two (l m r η τ : F) : somos4Seq l m r η τ 2 = m := by rw [somos4Seq]

@[simp, grind =]
theorem somos4Seq_three (l m r η τ : F) : somos4Seq l m r η τ 3 = r := by rw [somos4Seq]

@[simp, grind =]
theorem somos4Seq_four (l m r η τ : F) : somos4Seq l m r η τ 4 = η := by rw [somos4Seq]

/-- Recursive step `somos4Seq l m r η τ (n + 4)` for `n ≥ 1`. -/
theorem somos4Seq_add_four (l m r η τ : F) {n : ℕ} (hn : 1 ≤ n) :
    somos4Seq l m r η τ (n + 4) =
      (somos4Seq l m r η τ (n + 3) * somos4Seq l m r η τ (n + 1) +
        τ * somos4Seq l m r η τ (n + 2) ^ 2) / somos4Seq l m r η τ n := by
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  rw [show 1 + k + 4 = k + 5 by omega, show 1 + k + 3 = k + 4 by omega,
    show 1 + k + 2 = k + 3 by omega, show 1 + k + 1 = k + 2 by omega,
    show 1 + k = k + 1 by omega, somos4Seq]

/-- Explicit fifth Somos-4 determinant `H_5 = (m η + τ r^2) / l`. -/
theorem somos4Seq_five (l m r η τ : F) :
    somos4Seq l m r η τ 5 = (m * η + τ * r ^ 2) / l := by
  rw [show (5 : ℕ) = 1 + 4 by rfl, somos4Seq_add_four l m r η τ le_rfl]
  simp [mul_comm η m]

/-- Explicit sixth Somos-4 determinant `H_6 = (r (m η + τ r^2) + τ l η^2) / (l m)` (`l ≠ 0`). -/
theorem somos4Seq_six {l : F} (hl : l ≠ 0) (m r η τ : F) :
    somos4Seq l m r η τ 6 = (r * (m * η + τ * r ^ 2) + τ * l * η ^ 2) / (l * m) := by
  rw [show (6 : ℕ) = 2 + 4 by rfl, somos4Seq_add_four l m r η τ (by omega),
    show 2 + 3 = 5 by rfl, somos4Seq_five, somos4Seq_three, somos4Seq_four, somos4Seq_two]
  by_cases hm : m = 0
  · subst hm; simp
  · field_simp

/-- Whenever `somos4Seq l m r η τ n ≠ 0` for `n ≥ 1`, `somos4Seq` satisfies `IsSomos4 τ`. -/
theorem isSomos4_somos4Seq {l m r η τ : F} (hne : ∀ n ≥ 1, somos4Seq l m r η τ n ≠ 0) :
    IsSomos4 τ (somos4Seq l m r η τ) := by
  intro n hn
  rw [somos4Seq_add_four l m r η τ hn]
  exact div_mul_cancel₀ _ (hne n hn)

/-- Any sequence `H` with `H 0 = 1`, initial values `(l, m, r, η)`, `IsSomos4 τ H`, and
`H n ≠ 0` (`n ≥ 1`) coincides with `somos4Seq l m r η τ`. -/
theorem eq_somos4Seq_of_isSomos4 {l m r η τ : F} {H : ℕ → F}
    (h0 : H 0 = 1) (h1 : H 1 = l) (h2 : H 2 = m) (h3 : H 3 = r) (h4 : H 4 = η)
    (hrec : IsSomos4 τ H) (hne : ∀ n ≥ 1, H n ≠ 0) (n : ℕ) :
    H n = somos4Seq l m r η τ n := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rcases n with _ | _ | _ | _ | _ | k
  · simp [h0]
  · simp [h1]
  · simp [h2]
  · simp [h3]
  · simp [h4]
  · rw [show k + 5 = (k + 1) + 4 by omega, somos4Seq_add_four l m r η τ (by omega),
      ← ih (k + 4) (by omega), ← ih (k + 2) (by omega), ← ih (k + 3) (by omega),
      ← ih (k + 1) (by omega)]
    exact eq_div_of_mul_eq (hne (k + 1) (by omega)) (hrec (k + 1) (by omega))

/-- Exponentially rescaled sequence `a_n = H_n / l^n` removing the `H_1 = l` scaling. -/
def normalizedSomosSeq (l : F) (H : ℕ → F) (n : ℕ) : F :=
  H n / l ^ n

/-- Definitional expansion of `normalizedSomosSeq`. -/
theorem normalizedSomosSeq_def (l : F) (H : ℕ → F) (n : ℕ) :
    normalizedSomosSeq l H n = H n / l ^ n := by rfl

/-- Recovery `H_n = l^n a_n` for `l ≠ 0`. -/
theorem mul_pow_normalizedSomosSeq {l : F} (hl : l ≠ 0) (H : ℕ → F) (n : ℕ) :
    l ^ n * normalizedSomosSeq l H n = H n := by
  rw [normalizedSomosSeq_def]
  exact mul_div_cancel₀ _ (pow_ne_zero n hl)

/-- Initial normalized values `(a_1, a_2, a_3, a_4) = (1, m / l^2, r / l^3, η / l^4)` (`l ≠ 0`). -/
theorem normalizedSomosSeq_initial {l m r η : F} (hl : l ≠ 0) {H : ℕ → F}
    (h1 : H 1 = l) (h2 : H 2 = m) (h3 : H 3 = r) (h4 : H 4 = η) :
    normalizedSomosSeq l H 1 = 1 ∧
      normalizedSomosSeq l H 2 = m / l ^ 2 ∧
      normalizedSomosSeq l H 3 = r / l ^ 3 ∧
      normalizedSomosSeq l H 4 = η / l ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [normalizedSomosSeq_def, h1, h2, h3, h4, hl]

/-- Exponential `l^n` normalization preserves `IsSomos4 τ` (`l ≠ 0`). -/
theorem isSomos4_normalizedSomosSeq_iff {l τ : F} (hl : l ≠ 0) {H : ℕ → F} :
    IsSomos4 τ (normalizedSomosSeq l H) ↔ IsSomos4 τ H := by
  constructor <;> intro h n hn
  · have hstep := h n hn
    simp only [normalizedSomosSeq_def] at hstep
    have hl1 : l ^ n ≠ 0 := pow_ne_zero n hl
    have hl2 : l ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hl
    have hl3 : l ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) hl
    have hl4 : l ^ (n + 3) ≠ 0 := pow_ne_zero (n + 3) hl
    have hl5 : l ^ (n + 4) ≠ 0 := pow_ne_zero (n + 4) hl
    have hmul : l ^ (2 * n + 4) * (H (n + 4) / l ^ (n + 4) * (H n / l ^ n)) =
        l ^ (2 * n + 4) * (H (n + 3) / l ^ (n + 3) * (H (n + 1) / l ^ (n + 1)) +
          τ * (H (n + 2) / l ^ (n + 2)) ^ 2) := congrArg (l ^ (2 * n + 4) * ·) hstep
    have hleft : l ^ (2 * n + 4) * (H (n + 4) / l ^ (n + 4) * (H n / l ^ n)) =
        H (n + 4) * H n := by
      rw [show 2 * n + 4 = (n + 4) + n by omega, pow_add]
      field_simp
    have hright : l ^ (2 * n + 4) * (H (n + 3) / l ^ (n + 3) * (H (n + 1) / l ^ (n + 1)) +
          τ * (H (n + 2) / l ^ (n + 2)) ^ 2) =
        H (n + 3) * H (n + 1) + τ * H (n + 2) ^ 2 := by
      rw [mul_add]
      congr 1
      · rw [show 2 * n + 4 = (n + 3) + (n + 1) by omega, pow_add]
        field_simp
      · rw [show 2 * n + 4 = (n + 2) * 2 by omega, pow_mul]
        field_simp
    rwa [hleft, hright] at hmul
  · simp only [normalizedSomosSeq_def]
    have hl1 : l ^ n ≠ 0 := pow_ne_zero n hl
    have hl2 : l ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hl
    have hl3 : l ^ (n + 2) ≠ 0 := pow_ne_zero (n + 2) hl
    have hl4 : l ^ (n + 3) ≠ 0 := pow_ne_zero (n + 3) hl
    have hl5 : l ^ (n + 4) ≠ 0 := pow_ne_zero (n + 4) hl
    have hstep := h n hn
    field_simp
    have hpow_eq : l ^ (n + 3) * l ^ (n + 1) = l ^ (n + 4) * l ^ n := by
      rw [← pow_add, ← pow_add, show n + 3 + (n + 1) = n + 4 + n by omega]
    calc
      H (n + 4) * H n * l ^ (n + 3) * l ^ (n + 1) * (l ^ (n + 2)) ^ 2
        = (H (n + 4) * H n) * (l ^ (n + 3) * l ^ (n + 1)) * (l ^ (n + 2)) ^ 2 := by ring
      _ = (H (n + 3) * H (n + 1) + τ * H (n + 2) ^ 2) * (l ^ (n + 4) * l ^ n) *
            (l ^ (n + 2)) ^ 2 := by rw [hstep, hpow_eq]
      _ = l ^ (n + 4) * l ^ n *
            (H (n + 3) * H (n + 1) * (l ^ (n + 2)) ^ 2 +
              l ^ (n + 3) * l ^ (n + 1) * τ * H (n + 2) ^ 2) := by
          rw [hpow_eq]
          ring

end FieldSomos

end Somos4Orbit

section StieltjesConstruction

/-- Explicit low-order ordinary Hankel determinants `H_1, H_2, H_3` of any Stieltjes continued
fraction `PowerSeries.stieltjesFraction c`. -/
theorem shiftedHankelDet_stieltjesFraction_one_two_three {R : Type*} [CommRing R] (c : ℕ → R) :
    PowerSeries.shiftedHankelDet (PowerSeries.stieltjesFraction c) 0 1 = c 0 ∧
      PowerSeries.shiftedHankelDet (PowerSeries.stieltjesFraction c) 0 2 =
        c 0 ^ 2 * c 1 * c 2 ∧
      PowerSeries.shiftedHankelDet (PowerSeries.stieltjesFraction c) 0 3 =
        c 0 ^ 3 * c 1 ^ 2 * c 2 ^ 2 * c 3 * c 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PowerSeries.shiftedHankelDet_stieltjesFraction_zero]
    simp
  · rw [PowerSeries.shiftedHankelDet_stieltjesFraction_zero,
      show Finset.Ico 1 2 = ({1} : Finset ℕ) by rfl]
    simp; ring
  · rw [PowerSeries.shiftedHankelDet_stieltjesFraction_zero,
      show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) by decide]
    simp; ring

variable {F : Type*} [Field F]

/-- Stieltjes continued-fraction coefficient sequence attached to five-parameter `A(1, τ)` data
`(l, m, r, η, τ)`: explicit initial segment `c_0, ..., c_5` followed for `k ≥ 3` by
`c_{2k} = 1 / (c_{2k-2} c_{2k-1})` and `c_{2k+1} = c_{2k-2} + τ / c_{2k-1}`. -/
def somosStieltjesCoeff (l m r η τ : F) : ℕ → F
  | 0 => l
  | 1 => r / l
  | 2 => m / (l * r)
  | 3 => (l * η) / (m * r)
  | 4 => r ^ 2 / (m * η)
  | 5 => (τ * m * r) / (l * η) + m ^ 2 / (l * r)
  | n + 6 =>
    if n % 2 = 0 then
      1 / (somosStieltjesCoeff l m r η τ (n + 4) * somosStieltjesCoeff l m r η τ (n + 5))
    else
      somosStieltjesCoeff l m r η τ (n + 3) + τ / somosStieltjesCoeff l m r η τ (n + 4)
termination_by n => n

@[simp, grind =]
theorem somosStieltjesCoeff_zero (l m r η τ : F) :
    somosStieltjesCoeff l m r η τ 0 = l := by rw [somosStieltjesCoeff]

@[simp, grind =]
theorem somosStieltjesCoeff_one (l m r η τ : F) :
    somosStieltjesCoeff l m r η τ 1 = r / l := by rw [somosStieltjesCoeff]

@[simp, grind =]
theorem somosStieltjesCoeff_two (l m r η τ : F) :
    somosStieltjesCoeff l m r η τ 2 = m / (l * r) := by rw [somosStieltjesCoeff]

@[simp, grind =]
theorem somosStieltjesCoeff_three (l m r η τ : F) :
    somosStieltjesCoeff l m r η τ 3 = (l * η) / (m * r) := by rw [somosStieltjesCoeff]

@[simp, grind =]
theorem somosStieltjesCoeff_four (l m r η τ : F) :
    somosStieltjesCoeff l m r η τ 4 = r ^ 2 / (m * η) := by rw [somosStieltjesCoeff]

@[simp, grind =]
theorem somosStieltjesCoeff_five (l m r η τ : F) :
    somosStieltjesCoeff l m r η τ 5 = (τ * m * r) / (l * η) + m ^ 2 / (l * r) := by
  rw [somosStieltjesCoeff]

/-- Even alternating recurrence `c_{2k} = 1 / (c_{2k-2} c_{2k-1})` for `k ≥ 3`. -/
theorem somosStieltjesCoeff_even {k : ℕ} (hk : 3 ≤ k) (l m r η τ : F) :
    somosStieltjesCoeff l m r η τ (2 * k) =
      1 / (somosStieltjesCoeff l m r η τ (2 * k - 2) *
        somosStieltjesCoeff l m r η τ (2 * k - 1)) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨j, rfl⟩
  rw [show 2 * (3 + j) = (2 * j) + 6 by omega, somosStieltjesCoeff, ite_eq_left (by omega)]
  congr 2

/-- Odd alternating recurrence `c_{2k+1} = c_{2k-2} + τ / c_{2k-1}` for `k ≥ 3`. -/
theorem somosStieltjesCoeff_odd {k : ℕ} (hk : 3 ≤ k) (l m r η τ : F) :
    somosStieltjesCoeff l m r η τ (2 * k + 1) =
      somosStieltjesCoeff l m r η τ (2 * k - 2) +
        τ / somosStieltjesCoeff l m r η τ (2 * k - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨j, rfl⟩
  rw [show 2 * (3 + j) + 1 = (2 * j + 1) + 6 by omega, somosStieltjesCoeff,
    ite_eq_right (by omega)]
  simp [show 2 * j + 1 + 3 = 2 * (3 + j) - 2 by omega,
    show 2 * j + 1 + 4 = 2 * (3 + j) - 1 by omega]

/-- Explicit unfolding of `c_6, c_7, c_8, c_9` matching the first two alternating cycles. -/
theorem somosStieltjesCoeff_six_seven_eight_nine (l m r η τ : F) :
    let c := somosStieltjesCoeff l m r η τ
    c 6 = 1 / (c 4 * c 5) ∧
      c 7 = c 4 + τ / c 5 ∧
      c 8 = 1 / (c 6 * c 7) ∧
      c 9 = c 6 + τ / c 7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using somosStieltjesCoeff_even (k := 3) le_rfl l m r η τ
  · simpa using somosStieltjesCoeff_odd (k := 3) le_rfl l m r η τ
  · simpa using somosStieltjesCoeff_even (k := 4) (by omega) l m r η τ
  · simpa using somosStieltjesCoeff_odd (k := 4) (by omega) l m r η τ

/-- Equivalence of `c_0, ..., c_5` with the normalized Somos parameter expressions in terms of
`a_2 = m / l^2`, `a_3 = r / l^3`, and `a_4 = η / l^4` (`l, m, r, η ≠ 0`). -/
theorem somosStieltjesCoeff_normalized {l m r η τ : F}
    (hl : l ≠ 0) (hm : m ≠ 0) (hr : r ≠ 0) (hη : η ≠ 0) :
    let a₂ := m / l ^ 2
    let a₃ := r / l ^ 3
    let a₄ := η / l ^ 4
    somosStieltjesCoeff l m r η τ 0 = l ∧
      somosStieltjesCoeff l m r η τ 1 = l ^ 2 * a₃ ∧
      somosStieltjesCoeff l m r η τ 2 = a₂ / (l ^ 2 * a₃) ∧
      somosStieltjesCoeff l m r η τ 3 = a₄ / (a₂ * a₃) ∧
      somosStieltjesCoeff l m r η τ 4 = a₃ ^ 2 / (a₂ * a₄) ∧
      somosStieltjesCoeff l m r η τ 5 = τ * (a₂ * a₃ / a₄) + a₂ ^ 2 / a₃ := by
  intro a₂ a₃ a₄
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [somosStieltjesCoeff_one, somosStieltjesCoeff_two, somosStieltjesCoeff_three,
      somosStieltjesCoeff_four, somosStieltjesCoeff_five, a₂, a₃, a₄]; field_simp)

/-- Formal Stieltjes generating series `G_{0; l, m, r, η, τ}(X)` defined as
`PowerSeries.stieltjesFraction (somosStieltjesCoeff l m r η τ)`. -/
noncomputable def selectedStieltjesGF (l m r η τ : F) : F⟦X⟧ :=
  PowerSeries.stieltjesFraction (somosStieltjesCoeff l m r η τ)

/-- Definitional expansion of `selectedStieltjesGF`. -/
theorem selectedStieltjesGF_def (l m r η τ : F) :
    selectedStieltjesGF l m r η τ =
      PowerSeries.stieltjesFraction (somosStieltjesCoeff l m r η τ) := by rfl

/-- Parameters `(l, m, r, η)` and `m η + τ r^2` are automatically nonzero whenever
`somosStieltjesCoeff l m r η τ k ≠ 0` for `0 ≤ k ≤ 5`. -/
theorem params_ne_zero_of_somosStieltjesCoeff_ne_zero {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    l ≠ 0 ∧ m ≠ 0 ∧ r ≠ 0 ∧ η ≠ 0 ∧ m * η + τ * r ^ 2 ≠ 0 := by
  have hl : l ≠ 0 := by simpa using hc 0
  have hr : r ≠ 0 := fun h0 ↦ hc 1 (by simp [h0])
  have hm : m ≠ 0 := fun h0 ↦ hc 2 (by simp [h0])
  have hη : η ≠ 0 := fun h0 ↦ hc 3 (by simp [h0])
  refine ⟨hl, hm, hr, hη, fun h5 ↦ hc 5 ?_⟩
  rw [somosStieltjesCoeff_five]
  have hid : (τ * m * r) / (l * η) + m ^ 2 / (l * r) =
      m * (m * η + τ * r ^ 2) / (l * r * η) := by
    field_simp
    ring
  rw [hid, h5, mul_zero, zero_div]

end StieltjesConstruction

section PairedSomosReconstruction

variable {F : Type*} [Field F]

/-- Specialized paired reconstruction at `k = 1` (`c_1 = H_3 / H_1`) when `H 0 = 1`. -/
theorem pairedStieltjesCoeff_companionHankel_one {H : ℕ → F} (hH0 : H 0 = 1) :
    PowerSeries.pairedStieltjesCoeff H (companionHankel H) 1 = H 3 / H 1 := by
  simpa [hH0] using PowerSeries.pairedStieltjesCoeff_two_mul_add_one H (companionHankel H) 0

/-- Specialized paired reconstruction at `k = 2` (`c_2 = H_2 / (H_1 H_3)`). -/
theorem pairedStieltjesCoeff_companionHankel_two (H : ℕ → F) :
    PowerSeries.pairedStieltjesCoeff H (companionHankel H) 2 = H 2 / (H 1 * H 3) := by
  simpa using PowerSeries.pairedStieltjesCoeff_two_mul_add_two H (companionHankel H) 0

/-- Specialized paired reconstruction at odd index `2n - 1` (`n ≥ 2`):
`c_{2n-1} = (H_{n-1} H_{n+2}) / (H_n H_{n+1})`. -/
theorem pairedStieltjesCoeff_companionHankel_two_mul_sub_one (H : ℕ → F) {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.pairedStieltjesCoeff H (companionHankel H) (2 * n - 1) =
      (H (n - 1) * H (n + 2)) / (H n * H (n + 1)) := by
  rw [PowerSeries.pairedStieltjesCoeff_two_mul_sub_one H (companionHankel H) (by omega),
    companionHankel_eq_of_one_le H (by omega), companionHankel_eq_of_one_le H (by omega),
    show n - 1 + 2 = n + 1 by omega]

/-- Specialized paired reconstruction at even index `2n` (`n ≥ 2`):
`c_{2n} = H_{n+1}^2 / (H_n H_{n+2})`. -/
theorem pairedStieltjesCoeff_companionHankel_two_mul (H : ℕ → F) {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.pairedStieltjesCoeff H (companionHankel H) (2 * n) =
      H (n + 1) ^ 2 / (H n * H (n + 2)) := by
  rw [PowerSeries.pairedStieltjesCoeff_two_mul H (companionHankel H) (by omega),
    companionHankel_eq_of_one_le H (by omega), companionHankel_eq_of_one_le H (by omega),
    show n - 1 + 2 = n + 1 by omega, sq]

/-- **Forward Paired-Hankel Reconstruction**: for any nonvanishing Somos-4 sequence `H` with
`H 0 = 1` and `(H 1, H 2, H 3, H 4) = (l, m, r, η)`, the paired-reconstruction coefficients
`pairedStieltjesCoeff H (companionHankel H)` coincide identically with `somosStieltjesCoeff`. -/
theorem pairedStieltjesCoeff_eq_somosStieltjesCoeff {l m r η τ : F} {H : ℕ → F}
    (h0 : H 0 = 1) (h1 : H 1 = l) (h2 : H 2 = m) (h3 : H 3 = r) (h4 : H 4 = η)
    (hrec : IsSomos4 τ H) (hne : ∀ n ≥ 1, H n ≠ 0) (k : ℕ) :
    PowerSeries.pairedStieltjesCoeff H (companionHankel H) k =
      somosStieltjesCoeff l m r η τ k := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  rcases k with _ | _ | _ | _ | _ | _ | j
  · simp [h1]
  · change PowerSeries.pairedStieltjesCoeff H (companionHankel H) 1 =
      somosStieltjesCoeff l m r η τ 1
    rw [pairedStieltjesCoeff_companionHankel_one h0, h3, h1, somosStieltjesCoeff_one]
  · change PowerSeries.pairedStieltjesCoeff H (companionHankel H) 2 =
      somosStieltjesCoeff l m r η τ 2
    rw [pairedStieltjesCoeff_companionHankel_two, h2, h1, h3, somosStieltjesCoeff_two]
  · change PowerSeries.pairedStieltjesCoeff H (companionHankel H) (2 * 2 - 1) =
      somosStieltjesCoeff l m r η τ 3
    rw [pairedStieltjesCoeff_companionHankel_two_mul_sub_one H le_rfl,
      show 2 - 1 = 1 by rfl, h1, h2, h3, h4, somosStieltjesCoeff_three]
  · change PowerSeries.pairedStieltjesCoeff H (companionHankel H) (2 * 2) =
      somosStieltjesCoeff l m r η τ 4
    rw [pairedStieltjesCoeff_companionHankel_two_mul H le_rfl, h2, h3, h4, somosStieltjesCoeff_four]
  · change PowerSeries.pairedStieltjesCoeff H (companionHankel H) (2 * 3 - 1) =
      somosStieltjesCoeff l m r η τ 5
    rw [pairedStieltjesCoeff_companionHankel_two_mul_sub_one H (by omega),
      show 3 - 1 = 2 by rfl, somosStieltjesCoeff_five]
    have hH5 : H 5 * l = η * m + τ * r ^ 2 := by
      simpa [h1, h2, h3, h4] using hrec 1 le_rfl
    have hl : l ≠ 0 := h1 ▸ hne 1 le_rfl
    have hm : m ≠ 0 := h2 ▸ hne 2 (by omega)
    have hr : r ≠ 0 := h3 ▸ hne 3 (by omega)
    have hη : η ≠ 0 := h4 ▸ hne 4 (by omega)
    rw [h2, h3, h4, show H 5 = (η * m + τ * r ^ 2) / l from eq_div_of_mul_eq hl hH5]
    field_simp
    ring
  · rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hk_eq : t + t + 6 = 2 * (t + 3) := by omega
      rw [hk_eq, somosStieltjesCoeff_even (by omega),
        show 2 * (t + 3) - 2 = 2 * (t + 2) by omega,
        ← ih (2 * (t + 2)) (by omega), ← ih (2 * (t + 3) - 1) (by omega),
        pairedStieltjesCoeff_companionHankel_two_mul H (by omega),
        pairedStieltjesCoeff_companionHankel_two_mul H (by omega),
        pairedStieltjesCoeff_companionHankel_two_mul_sub_one H (by omega),
        show t + 3 - 1 = t + 2 by omega]
      have hne1 : H (t + 2) ≠ 0 := hne (t + 2) (by omega)
      have hne2 : H (t + 3) ≠ 0 := hne (t + 3) (by omega)
      have hne3 : H (t + 4) ≠ 0 := hne (t + 4) (by omega)
      have hne4 : H (t + 5) ≠ 0 := hne (t + 5) (by omega)
      field_simp
    · have hk_eq : 2 * t + 1 + 6 = 2 * (t + 3) + 1 := by omega
      rw [hk_eq, somosStieltjesCoeff_odd (by omega),
        show 2 * (t + 3) - 2 = 2 * (t + 2) by omega,
        ← ih (2 * (t + 2)) (by omega), ← ih (2 * (t + 3) - 1) (by omega),
        show 2 * (t + 3) + 1 = 2 * (t + 4) - 1 by omega,
        pairedStieltjesCoeff_companionHankel_two_mul_sub_one H (by omega),
        pairedStieltjesCoeff_companionHankel_two_mul H (by omega),
        pairedStieltjesCoeff_companionHankel_two_mul_sub_one H (by omega),
        show t + 4 - 1 = t + 3 by omega, show t + 3 - 1 = t + 2 by omega,
        show t + 3 + 2 = t + 5 by omega, show t + 4 + 2 = t + 6 by omega]
      have hne1 : H (t + 2) ≠ 0 := hne (t + 2) (by omega)
      have hne2 : H (t + 3) ≠ 0 := hne (t + 3) (by omega)
      have hne3 : H (t + 4) ≠ 0 := hne (t + 4) (by omega)
      have hne4 : H (t + 5) ≠ 0 := hne (t + 5) (by omega)
      have hstep : H (t + 6) * H (t + 2) = H (t + 5) * H (t + 3) + τ * H (t + 4) ^ 2 := by
        simpa [show t + 2 + 4 = t + 6 by omega, show t + 2 + 3 = t + 5 by omega,
          show t + 2 + 2 = t + 4 by omega, show t + 2 + 1 = t + 3 by omega] using
          hrec (t + 2) (by omega)
      field_simp
      linear_combination hstep

/-- **Inverse Realization in the Nondegenerate S-Fraction Chart**: whenever every term of
`somosStieltjesCoeff l m r η τ` is nonzero, the formal Stieltjes generating series
`G = selectedStieltjesGF l m r η τ` has nonvanishing ordinary Hankel determinants `H_n` satisfying
`(H_0, H_1, H_2, H_3, H_4) = (1, l, m, r, η)` and `IsSomos4 τ H` (hence `H = somos4Seq l m r η τ`),
literal once-shifted Hankel determinants `shiftedHankelDet G 1 n = H (n + 2)` for all `n ≥ 1`, and
initial coefficients `(g_0, g_1) = (l, r)`. -/
theorem selectedStieltjesGF_hankel_somos4 {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    let G := selectedStieltjesGF l m r η τ
    let H := PowerSeries.shiftedHankelDet G 0
    (H 0 = 1 ∧ H 1 = l ∧ H 2 = m ∧ H 3 = r ∧ H 4 = η) ∧
      (∀ n, H n ≠ 0) ∧
      IsSomos4 τ H ∧
      (∀ n, H n = somos4Seq l m r η τ n) ∧
      (∀ n ≥ 1, PowerSeries.shiftedHankelDet G 1 n = H (n + 2)) ∧
      PowerSeries.coeff 0 G = l ∧
      PowerSeries.coeff 1 G = r := by
  intro G H
  obtain ⟨hl, hm, hr, hη, _⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  let c := somosStieltjesCoeff l m r η τ
  let K := PowerSeries.shiftedHankelDet G 1
  have hH_ne : ∀ n, H n ≠ 0 := fun n ↦ by
    dsimp [H, G]
    rw [selectedStieltjesGF_def, PowerSeries.shiftedHankelDet_stieltjesFraction_zero_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ hc k
  have hK_ne : ∀ n, K n ≠ 0 := fun n ↦ by
    dsimp [K, G]
    rw [selectedStieltjesGF_def, PowerSeries.shiftedHankelDet_stieltjesFraction_one_prod]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ hc k
  have hH0 : H 0 = 1 := PowerSeries.shiftedHankelDet_zero G 0
  have hK0 : K 0 = 1 := PowerSeries.shiftedHankelDet_zero G 1
  have h123 := shiftedHankelDet_stieltjesFraction_one_two_three c
  have hH1 : H 1 = l := by
    dsimp [H, G]; rw [selectedStieltjesGF_def, h123.1]; exact somosStieltjesCoeff_zero l m r η τ
  have hH2 : H 2 = m := by
    dsimp [H, G]; rw [selectedStieltjesGF_def, h123.2.1]
    simp only [c, somosStieltjesCoeff_zero, somosStieltjesCoeff_one, somosStieltjesCoeff_two]
    field_simp
  have hH3 : H 3 = r := by
    dsimp [H, G]; rw [selectedStieltjesGF_def, h123.2.2]
    simp only [c, somosStieltjesCoeff_zero, somosStieltjesCoeff_one, somosStieltjesCoeff_two,
      somosStieltjesCoeff_three, somosStieltjesCoeff_four]
    field_simp
  have hK1 : K 1 = r := by
    dsimp [K, G]
    rw [selectedStieltjesGF_def, PowerSeries.shiftedHankelDet_one,
      PowerSeries.coeff_one_stieltjesFraction, somosStieltjesCoeff_zero, somosStieltjesCoeff_one]
    exact mul_div_cancel₀ r hl
  have htriple : ∀ j ≥ 1, c (2 * j + 2) * c (2 * j + 3) * c (2 * j + 4) = 1 := fun j hj ↦ by
    have hev : c (2 * (j + 2)) = 1 / (c (2 * (j + 2) - 2) * c (2 * (j + 2) - 1)) :=
      somosStieltjesCoeff_even (by omega) l m r η τ
    have hev' : c (2 * j + 4) = 1 / (c (2 * j + 2) * c (2 * j + 3)) := by
      simpa only [show 2 * (j + 2) = 2 * j + 4 by omega,
        show 2 * j + 4 - 2 = 2 * j + 2 by omega,
        show 2 * j + 4 - 1 = 2 * j + 3 by omega] using hev
    rw [hev']
    exact mul_one_div_cancel (mul_ne_zero (hc (2 * j + 2)) (hc (2 * j + 3)))
  have hKH_shift : ∀ j : ℕ, K (1 + j) = H (1 + j + 2) := by
    intro j
    induction j with
    | zero => rw [add_zero, hK1, hH3]
    | succ j ih =>
      have hKj : K (1 + j + 1) = K (1 + j) * ∏ k ∈ Finset.range (2 * (1 + j) + 2), c k := by
        dsimp [K, G]
        rw [selectedStieltjesGF_def, PowerSeries.shiftedHankelDet_stieltjesFraction_one_prod,
          PowerSeries.shiftedHankelDet_stieltjesFraction_one_prod, Finset.prod_range_succ]
      have hHj : H (1 + j + 3) = H (1 + j + 2) * ∏ k ∈ Finset.range (2 * (1 + j + 2) + 1), c k := by
        dsimp [H, G]
        rw [selectedStieltjesGF_def, PowerSeries.shiftedHankelDet_stieltjesFraction_zero_prod,
          PowerSeries.shiftedHankelDet_stieltjesFraction_zero_prod,
          show 1 + j + 3 = (1 + j + 2) + 1 by omega, Finset.prod_range_succ]
      have hprod_eq : ∏ k ∈ Finset.range (2 * (1 + j + 2) + 1), c k =
          ∏ k ∈ Finset.range (2 * (1 + j) + 2), c k := by
        rw [show 2 * (1 + j + 2) + 1 = (2 * (1 + j) + 2) + 1 + 1 + 1 by omega,
          Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
          show (2 * (1 + j) + 2) + 1 + 1 = 2 * (1 + j) + 4 by omega,
          show (2 * (1 + j) + 2) + 1 = 2 * (1 + j) + 3 by omega, mul_assoc (_ * _),
          mul_assoc (∏ _ ∈ _, _), ← mul_assoc (c (2 * (1 + j) + 2)),
          htriple (1 + j) (by omega), mul_one]
      rw [show 1 + (j + 1) = 1 + j + 1 by omega, show 1 + j + 1 + 2 = 1 + j + 3 by omega,
        hKj, hHj, ih, hprod_eq]
  have hKH : ∀ n ≥ 1, K n = H (n + 2) := fun n hn ↦ by
    rcases Nat.exists_eq_add_of_le hn with ⟨j, rfl⟩
    exact hKH_shift j
  have hK_eq_comp : ∀ n, K n = companionHankel H n := fun n ↦ by
    cases n with
    | zero => rw [hK0, companionHankel_zero]
    | succ t => rw [companionHankel_succ, hKH (t + 1) (by omega)]
  have hH4 : H 4 = η := by
    rw [← hKH 2 (by omega)]
    dsimp [K, G]
    rw [selectedStieltjesGF_def, PowerSeries.shiftedHankelDet_stieltjesFraction_one,
      show Finset.Ico 1 2 = ({1} : Finset ℕ) by rfl, Finset.prod_singleton,
      show 2 - 1 = 1 by rfl, pow_one, show 2 * 1 = 2 by rfl, show 2 + 1 = 3 by rfl]
    rw [somosStieltjesCoeff_zero, somosStieltjesCoeff_one, somosStieltjesCoeff_two,
      somosStieltjesCoeff_three]
    field_simp
  have hHK_ne : ∀ n ≥ 1, H n * companionHankel H n ≠ 0 := fun n _ ↦
    mul_ne_zero (hH_ne n) (hK_eq_comp n ▸ hK_ne n)
  have hc_recon : ∀ k, c k = PowerSeries.pairedStieltjesCoeff H (companionHankel H) k :=
    PowerSeries.eq_pairedStieltjesCoeff_of_shiftedHankelDet_eq hH0 (companionHankel_zero H) hHK_ne
      (fun n ↦ rfl) (fun n ↦ hK_eq_comp n)
  have hrec : IsSomos4 τ H := by
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hgt
    · have hc5 := hc_recon 5
      rw [show (5 : ℕ) = 2 * 3 - 1 by rfl,
        pairedStieltjesCoeff_companionHankel_two_mul_sub_one H (by omega),
        show 3 - 1 = 2 by rfl] at hc5
      dsimp [c] at hc5
      rw [somosStieltjesCoeff_five, hH2, hH3, hH4] at hc5
      rw [show 1 + 4 = 5 by rfl, show 1 + 3 = 4 by rfl, show 1 + 2 = 3 by rfl,
        show 1 + 1 = 2 by rfl, hH1, hH2, hH3, hH4]
      field_simp at hc5
      linear_combination -hc5
    · rcases Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hgt) with ⟨j, rfl⟩
      have hodd : c (2 * (j + 3) + 1) = c (2 * (j + 3) - 2) + τ / c (2 * (j + 3) - 1) :=
        somosStieltjesCoeff_odd (by omega) l m r η τ
      rw [hc_recon (2 * (j + 3) + 1), hc_recon (2 * (j + 3) - 2), hc_recon (2 * (j + 3) - 1),
        show 2 * (j + 3) + 1 = 2 * (j + 4) - 1 by omega,
        show 2 * (j + 3) - 2 = 2 * (j + 2) by omega,
        pairedStieltjesCoeff_companionHankel_two_mul_sub_one H (by omega),
        pairedStieltjesCoeff_companionHankel_two_mul H (by omega),
        pairedStieltjesCoeff_companionHankel_two_mul_sub_one H (by omega),
        show j + 4 - 1 = j + 3 by omega, show j + 3 - 1 = j + 2 by omega,
        show j + 3 + 2 = j + 5 by omega, show j + 4 + 2 = j + 6 by omega] at hodd
      have hne1 : H (j + 2) ≠ 0 := hH_ne (j + 2)
      have hne2 : H (j + 3) ≠ 0 := hH_ne (j + 3)
      have hne3 : H (j + 4) ≠ 0 := hH_ne (j + 4)
      have hne4 : H (j + 5) ≠ 0 := hH_ne (j + 5)
      field_simp at hodd
      have hgoal : H (j + 6) * H (j + 2) = H (j + 5) * H (j + 3) + τ * H (j + 4) ^ 2 := by
        linear_combination hodd
      simpa only [show Nat.succ 1 + j + 4 = j + 6 by omega,
        show Nat.succ 1 + j + 3 = j + 5 by omega,
        show Nat.succ 1 + j + 2 = j + 4 by omega,
        show Nat.succ 1 + j + 1 = j + 3 by omega,
        show Nat.succ 1 + j = j + 2 by omega] using hgoal
  have hg0 : PowerSeries.coeff 0 G = l := by
    dsimp [G]; rw [selectedStieltjesGF_def, PowerSeries.coeff_zero_stieltjesFraction,
      somosStieltjesCoeff_zero]
  have hg1 : PowerSeries.coeff 1 G = r := by
    rw [← PowerSeries.shiftedHankelDet_one G 1]
    exact hK1
  exact ⟨⟨hH0, hH1, hH2, hH3, hH4⟩, hH_ne, hrec,
    eq_somos4Seq_of_isSomos4 hH0 hH1 hH2 hH3 hH4 hrec fun n _ ↦ hH_ne n, hKH, hg0, hg1⟩

/-- Fifth-order normalized Hankel step `H_5 / l^5 = a_3 a_4 c_5 / a_2 = a_2 a_4 + τ a_3^2` in
the nondegenerate S-fraction chart. -/
theorem fifth_hankel_normalized_step {l m r η τ : F}
    (hc : ∀ k, somosStieltjesCoeff l m r η τ k ≠ 0) :
    let a₂ := m / l ^ 2
    let a₃ := r / l ^ 3
    let a₄ := η / l ^ 4
    let c := somosStieltjesCoeff l m r η τ
    PowerSeries.shiftedHankelDet (selectedStieltjesGF l m r η τ) 0 5 / l ^ 5 =
        a₃ * a₄ * c 5 / a₂ ∧
      a₃ * a₄ * c 5 / a₂ = a₂ * a₄ + τ * a₃ ^ 2 := by
  intro a₂ a₃ a₄ c
  obtain ⟨hl, hm, hr, hη, _⟩ := params_ne_zero_of_somosStieltjesCoeff_ne_zero hc
  have hmain := selectedStieltjesGF_hankel_somos4 hc
  rw [hmain.2.2.2.1 5, somos4Seq_five]
  dsimp [a₂, a₃, a₄, c]
  rw [somosStieltjesCoeff_five]
  constructor <;> (field_simp; ring)

end PairedSomosReconstruction

end Papers.arxiv_2609_15754
