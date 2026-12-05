module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mella, "Completing the Existence
   Problem for Integer Relative Heffter Arrays $\mathrm{H}_k(n;k)$", arXiv:2609.24399,
   https://arxiv.org/abs/2609.24399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HeffterArray.DiagonalExistence
public import Papers.arxiv_2609_24399.SporadicArrays
public import Papers.arxiv_2609_24399.CaseModZero
public import Papers.arxiv_2609_24399.CaseModFour

/-!
# Main Existence Theorems for Integer Relative Heffter Arrays H_k(n; k)

Complete formalization of all propositions, theorems, and corollaries from Section 1 of
Lorenzo Mella, *Completing the Existence Problem for Integer Relative Heffter Arrays
$\mathrm{H}_k(n;k)$* (`arXiv:2609.24399`):
- Necessary conditions for general integer relative Heffter arrays `H_t(n; k)`:
  `prop_nec_relative_one`, `prop_nec_relative_two`, and
  `prop_nec_relative_three`.
- The Costa–Morini–Pasotti–Pellegrini (2020) characterization for `3 ≤ k ≤ n` with `k ≠ 5` and
  for `k = 5` with `n ≢ 0 (mod 4)`: `cmpp_diag_existence_iff_ne_five` and
  `cmpp_five_of_not_mod_four_zero`.
- Main theorem: existence of an integer relative Heffter array `H_5(n; 5)` for
  every `n ≡ 0 (mod 4)` with `8 ≤ n` (`exists_intRelativeHeffterArray_five_of_mod_four_zero` and
  `nonempty_intRelativeHeffterArray_five_of_mod_four_zero`), assembling `n = 8`, `n = 12`, `n ≡
  0 (mod 8)` (`16 ≤ n`), and `n ≡ 4 (mod 8)` (`20 ≤ n`).
- Main corollary: complete necessary-and-sufficient characterization of diagonal integer relative
  Heffter arrays `H_k(n; k)` for all `3 ≤ k ≤ n` (`exists_intRelativeHeffterArray_diag_iff` and
  `nonempty_intRelativeHeffterArray_diag_iff`).

## Main declarations

- `Papers.arxiv_2609_24399.prop_nec_relative_one`,
  `Papers.arxiv_2609_24399.prop_nec_relative_two`,
  `Papers.arxiv_2609_24399.prop_nec_relative_three`.
- `Papers.arxiv_2609_24399.cmpp_diag_existence_iff_ne_five`,
  `Papers.arxiv_2609_24399.cmpp_five_of_not_mod_four_zero`.
- `Papers.arxiv_2609_24399.exists_intRelativeHeffterArray_five_of_mod_four_zero`,
  `Papers.arxiv_2609_24399.nonempty_intRelativeHeffterArray_five_of_mod_four_zero`.
- `Papers.arxiv_2609_24399.exists_intRelativeHeffterArray_diag_iff`,
  `Papers.arxiv_2609_24399.nonempty_intRelativeHeffterArray_diag_iff`.

## Source correspondence

- `main.tex`, Section 1 (lines 152–192):
  -  (lines 152–165):
    `Papers.arxiv_2609_24399.prop_nec_relative_one`,
    `Papers.arxiv_2609_24399.prop_nec_relative_two`,
    `Papers.arxiv_2609_24399.prop_nec_relative_three`.
  - Unlabeled `[CMPP]` Theorem (lines 167–177):
    `Papers.arxiv_2609_24399.cmpp_diag_existence_iff_ne_five`,
    `Papers.arxiv_2609_24399.cmpp_five_of_not_mod_four_zero`.
  -  (lines 180–182):
    `Papers.arxiv_2609_24399.exists_intRelativeHeffterArray_five_of_mod_four_zero`,
    `Papers.arxiv_2609_24399.nonempty_intRelativeHeffterArray_five_of_mod_four_zero`.
  - Unlabeled Corollary (lines 184–192):
    `Papers.arxiv_2609_24399.exists_intRelativeHeffterArray_diag_iff`,
    `Papers.arxiv_2609_24399.nonempty_intRelativeHeffterArray_diag_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24399

open HeffterArray

/-! ### Necessary conditions -/

section NecessaryConditions

/-- First necessary condition of : if an integer relative Heffter array
`H_t(n; k)` exists and `t ∣ n * k`, then either `4 ∣ n * k`, or `4 ∣ n * k + t` with
`t % 4 = 1 ∨ t % 4 = 3`. -/
theorem prop_nec_relative_one {n k t : ℕ}
    {A : Fin n → Fin n → Option (ZMod (2 * n * k + t))}
    (hA : IsIntRelativeHeffterArray n k t A) (hdvd : t ∣ n * k) :
    4 ∣ n * k ∨ (4 ∣ n * k + t ∧ (t % 4 = 1 ∨ t % 4 = 3)) :=
  hA.nec_of_dvd hdvd

/-- Second necessary condition of : if an integer relative Heffter
array `H_t(n; k)` exists and `t = 2 * n * k`, then `k` is even. -/
theorem prop_nec_relative_two {n k t : ℕ}
    {A : Fin n → Fin n → Option (ZMod (2 * n * k + t))}
    (hA : IsIntRelativeHeffterArray n k t A) (hteq : t = 2 * n * k) : Even k :=
  hA.even_of_eq_two_mul hteq

/-- Third necessary condition of : if an integer relative Heffter array
`H_t(n; k)` exists, `t ≠ 2 * n * k`, and `¬ t ∣ n * k`, then `8 ∣ t + 2 * n * k`. -/
theorem prop_nec_relative_three {n k t : ℕ}
    {A : Fin n → Fin n → Option (ZMod (2 * n * k + t))}
    (hA : IsIntRelativeHeffterArray n k t A) (htne : t ≠ 2 * n * k) (hndvd : ¬ t ∣ n * k) :
    8 ∣ t + 2 * n * k :=
  hA.eight_dvd_of_not_dvd htne hndvd

end NecessaryConditions

/-! ### Prior characterization for `k ≠ 5` and `k = 5, n ≢ 0 (mod 4)` -/

section PriorCharacterization

/-- Characterization for `3 ≤ k ≤ n` with `k ≠ 5`: an integer relative Heffter array `H_k(n; k)`
exists if and only if `(Odd k ∧ (n % 4 = 0 ∨ n % 4 = 3)) ∨ (k % 4 = 2 ∧ Even n) ∨ k % 4 = 0`. -/
theorem cmpp_diag_existence_iff_ne_five {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (hne5 : k ≠ 5) :
    (∃ A, IsIntRelativeHeffterArray n k k A) ↔
      (Odd k ∧ (n % 4 = 0 ∨ n % 4 = 3)) ∨ (k % 4 = 2 ∧ Even n) ∨ k % 4 = 0 :=
  exists_intRelativeHeffterArray_diag_iff_ne_five hk hkn hne5

/-- Summary for `k = 5` outside `n ≡ 0 (mod 4)`: an integer relative Heffter array `H_5(n; 5)`
exists when `5 ≤ n` and `n % 4 = 3`, and does not exist when `n % 4 = 1` or `n % 4 = 2`. -/
theorem cmpp_five_of_not_mod_four_zero :
    (∀ n : ℕ, 5 ≤ n → n % 4 = 3 → ∃ A, IsIntRelativeHeffterArray n 5 5 A) ∧
      (∀ n : ℕ, (n % 4 = 1 ∨ n % 4 = 2) → ¬ ∃ A, IsIntRelativeHeffterArray n 5 5 A) :=
  ⟨fun _ hn5 hn3 ↦ exists_intRelativeHeffterArray_five_of_mod_four_eq_three hn5 hn3,
   fun _ hn ↦ not_exists_intRelativeHeffterArray_five_of_mod_four_eq_one_or_two hn⟩

end PriorCharacterization

/-! ### Main Theorem and Complete Diagonal Classification Corollary -/

section MainResults

/-- Main theorem: there exists an integer relative Heffter array `H_5(n; 5)`
over `ZMod (2 * n * 5 + 5)` for every `n ≡ 0 (mod 4)` with `8 ≤ n`. -/
theorem exists_intRelativeHeffterArray_five_of_mod_four_zero {n : ℕ} (hn8 : 8 ≤ n)
    (hn4 : n % 4 = 0) : ∃ A, IsIntRelativeHeffterArray n 5 5 A := by
  by_cases h8eq : n = 8
  · subst h8eq; exact ⟨_, isIntRelativeHeffterArray_heffter5Order8⟩
  · by_cases h12eq : n = 12
    · subst h12eq; exact ⟨_, isIntRelativeHeffterArray_heffter5Order12⟩
    · rcases (show n % 8 = 0 ∨ n % 8 = 4 by omega) with hmod0 | hmod4
      · exact ⟨_, isIntRelativeHeffterArray_heffter5Mod0 (by omega) hmod0⟩
      · exact ⟨_, isIntRelativeHeffterArray_heffter5Mod4 (by omega) hmod4⟩

/-- Bundled version of : `IntRelativeHeffterArray n 5 5` is nonempty for every
`n ≡ 0 (mod 4)` with `8 ≤ n`. -/
theorem nonempty_intRelativeHeffterArray_five_of_mod_four_zero {n : ℕ} (hn8 : 8 ≤ n)
    (hn4 : n % 4 = 0) : Nonempty (IntRelativeHeffterArray n 5 5) := by
  obtain ⟨A, hA⟩ := exists_intRelativeHeffterArray_five_of_mod_four_zero hn8 hn4
  exact ⟨⟨A, hA⟩⟩

/-- Main corollary: for all `3 ≤ k ≤ n`, an integer relative Heffter array `H_k(n; k)` over
`ZMod (2 * n * k + k)` exists if and only if one of the following holds:
1. `k` is odd and `n ≡ 0 (mod 4)` or `n ≡ 3 (mod 4)`;
2. `k ≡ 2 (mod 4)` and `n` is even;
3. `k ≡ 0 (mod 4)`. -/
theorem exists_intRelativeHeffterArray_diag_iff {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    (∃ A, IsIntRelativeHeffterArray n k k A) ↔
      (Odd k ∧ (n % 4 = 0 ∨ n % 4 = 3)) ∨ (k % 4 = 2 ∧ Even n) ∨ k % 4 = 0 := by
  by_cases hne5 : k = 5
  · subst hne5
    constructor
    · rintro ⟨_, hA⟩
      exact hA.diag_necessity hk hkn
    · rintro (⟨_, h0 | h3⟩ | ⟨h2, _⟩ | h0)
      · exact exists_intRelativeHeffterArray_five_of_mod_four_zero (by omega) h0
      · exact exists_intRelativeHeffterArray_five_of_mod_four_eq_three (by omega) h3
      · omega
      · omega
  · exact exists_intRelativeHeffterArray_diag_iff_ne_five hk hkn hne5

/-- Bundled version of the main corollary: `IntRelativeHeffterArray n k k` is nonempty for
`3 ≤ k ≤ n` if and only if `(Odd k ∧ (n % 4 = 0 ∨ n % 4 = 3)) ∨ (k % 4 = 2 ∧ Even n) ∨ k % 4 = 0`.
-/
theorem nonempty_intRelativeHeffterArray_diag_iff {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    Nonempty (IntRelativeHeffterArray n k k) ↔
      (Odd k ∧ (n % 4 = 0 ∨ n % 4 = 3)) ∨ (k % 4 = 2 ∧ Even n) ∨ k % 4 = 0 := by
  rw [← exists_intRelativeHeffterArray_diag_iff hk hkn]
  exact ⟨fun ⟨h⟩ ↦ ⟨h.entries, h.2⟩, fun ⟨A, hA⟩ ↦ ⟨⟨A, hA⟩⟩⟩

end MainResults

end Papers.arxiv_2609_24399
