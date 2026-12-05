module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Zrinka Franušić,
   "$D(N)$-quadruples in upper-triangular $2\times2$ integer matrices", arXiv:2608.29968 (v1),
   https://arxiv.org/abs/2608.29968v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29968.UpperTriangular

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Obstructions to Upper-Triangular Jordan $D(N)$-Quadruples

This module formalizes the core modular obstructions from Section 4 of the paper: the
$\mathbb{Z}_2^2$-argument (Lemma 7), the general parity-obstruction criteria on diagonal and
upper-right entries of upper-triangular Jordan $D(N)$-quadruples, and the nonexistence results
for diagonal residues $2 \pmod 4$ (Proposition 8), $(4k+3, 2m+1, 4n+3)$ (Proposition 9),
$(8k+1, 2m+1, 8n+5)$ and $(8k+5, 2m+1, 8n+1)$ (Proposition 12), and $(8k+5, 2m+1, 8n+5)$
(Proposition 13). All proofs use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_29968.not_exists_zmod2_sym_bilinear`: the $\mathbb{Z}_2^2$-argument
  excluding four pairs $(x_i, y_i) \in \mathbb{Z}^2$ with pairwise odd symmetric bilinear pairing
  $x_i y_j + x_j y_i$.
- `Papers.arxiv_2608_29968.utJordan_diag_sq_top`,
  `Papers.arxiv_2608_29968.utJordan_diag_sq_bot`,
  `Papers.arxiv_2608_29968.utJordan_integrality`,
  `Papers.arxiv_2608_29968.utJordan_upperRight_even_of_same_diag_parity`: entrywise scalar,
  integrality, and square-condition consequences of `HasUTJordanDNProperty`.
- `Papers.arxiv_2608_29968.not_hasUTJordanDNProperty_of_all_same_parity_odd_r`,
  `Papers.arxiv_2608_29968.not_hasUTJordanDNProperty_of_odd_trace_and_two_even_trace`,
  `Papers.arxiv_2608_29968.not_hasUTJordanDNProperty_of_at_most_one_even`: unified parity
  obstructions for odd upper-right entry $r$.
- `Papers.arxiv_2608_29968.not_hasUTJordanDNProperty_diag_two_mod_four`,
  `Papers.arxiv_2608_29968.not_isUTJordanDNMTuple_diag_two_mod_four`: nonexistence when
  $p \equiv 2 \pmod 4$ or $q \equiv 2 \pmod 4$.
- `Papers.arxiv_2608_29968.not_hasUTJordanDNProperty_four_add_three_odd`,
  `Papers.arxiv_2608_29968.not_isUTJordanDNMTuple_four_add_three_odd`: nonexistence for
  $p = 4k+3$, $r = 2m+1$, $q = 4n+3$.
- `Papers.arxiv_2608_29968.not_hasUTJordanDNProperty_eight_one_five_odd`,
  `Papers.arxiv_2608_29968.not_hasUTJordanDNProperty_eight_five_one_odd`,
  `Papers.arxiv_2608_29968.not_isUTJordanDNMTuple_eight_one_five_odd`,
  `Papers.arxiv_2608_29968.not_isUTJordanDNMTuple_eight_five_one_odd`: nonexistence for
  $(8k+1, 2m+1, 8n+5)$ and $(8k+5, 2m+1, 8n+1)$.
- `Papers.arxiv_2608_29968.not_hasUTJordanDNProperty_eight_five_five_odd`,
  `Papers.arxiv_2608_29968.not_isUTJordanDNMTuple_eight_five_five_odd`: nonexistence for
  $(8k+5, 2m+1, 8n+5)$.

## Source correspondence

- `Jordan_quadruples_11.tex` (`arXiv:2608.29968v1`), Section 4
  (shared theorem counter):
  - `\label{lem:tech2}` (Lemma 7): `not_exists_zmod2_sym_bilinear`.
  - `\label{prop:diag-2mod4}` (Proposition 8):
    `not_hasUTJordanDNProperty_diag_two_mod_four`, `not_isUTJordanDNMTuple_diag_two_mod_four`.
  - `\label{prop:4k3-4n3-odd}` (Proposition 9):
    `not_hasUTJordanDNProperty_four_add_three_odd`, `not_isUTJordanDNMTuple_four_add_three_odd`.
  - `\label{prop:8k1-8n5-odd}` (Proposition 12):
    `not_hasUTJordanDNProperty_eight_one_five_odd`,
    `not_hasUTJordanDNProperty_eight_five_one_odd`,
    `not_isUTJordanDNMTuple_eight_one_five_odd`,
    `not_isUTJordanDNMTuple_eight_five_one_odd`.
  - `\label{prop:8k5-8n5-odd}` (Proposition 13):
    `not_hasUTJordanDNProperty_eight_five_five_odd`,
    `not_isUTJordanDNMTuple_eight_five_five_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_29968

/-! ### 1. Elementary modular arithmetic and pigeonhole helpers -/

private lemma not_injective_fin4_fin3 (f : Fin 4 → Fin 3) : ¬ Function.Injective f := by
  intro hf
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have h3 := (f 3).isLt
  have h01 : (f 0 : ℕ) ≠ f 1 := fun h ↦ absurd (hf (Fin.ext h)) (by decide)
  have h02 : (f 0 : ℕ) ≠ f 2 := fun h ↦ absurd (hf (Fin.ext h)) (by decide)
  have h03 : (f 0 : ℕ) ≠ f 3 := fun h ↦ absurd (hf (Fin.ext h)) (by decide)
  have h12 : (f 1 : ℕ) ≠ f 2 := fun h ↦ absurd (hf (Fin.ext h)) (by decide)
  have h13 : (f 1 : ℕ) ≠ f 3 := fun h ↦ absurd (hf (Fin.ext h)) (by decide)
  have h23 : (f 2 : ℕ) ≠ f 3 := fun h ↦ absurd (hf (Fin.ext h)) (by decide)
  omega

private lemma sq_emod_two (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  have hx : x = 2 * (x / 2) + x % 2 := by omega
  have hpow : x ^ 2 = 2 * (2 * (x / 2) ^ 2 + 2 * (x / 2) * (x % 2)) + (x % 2) ^ 2 := by
    calc x ^ 2 = (2 * (x / 2) + x % 2) ^ 2 := by rw [← hx]
      _ = 2 * (2 * (x / 2) ^ 2 + 2 * (x / 2) * (x % 2)) + (x % 2) ^ 2 := by ring
  have hr : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hr with hr | hr <;> rw [hpow, hr] <;> omega

private lemma sq_emod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have hx : x = 4 * (x / 4) + x % 4 := by omega
  have hpow : x ^ 2 = 4 * (4 * (x / 4) ^ 2 + 2 * (x / 4) * (x % 4)) + (x % 4) ^ 2 := by
    calc x ^ 2 = (4 * (x / 4) + x % 4) ^ 2 := by rw [← hx]
      _ = 4 * (4 * (x / 4) ^ 2 + 2 * (x / 4) * (x % 4)) + (x % 4) ^ 2 := by ring
  have hr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hpow, hr] <;> omega

private lemma sq_emod_eight (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have hx : x = 8 * (x / 8) + x % 8 := by omega
  have hpow : x ^ 2 = 8 * (8 * (x / 8) ^ 2 + 2 * (x / 8) * (x % 8)) + (x % 8) ^ 2 := by
    calc x ^ 2 = (8 * (x / 8) + x % 8) ^ 2 := by rw [← hx]
      _ = 8 * (8 * (x / 8) ^ 2 + 2 * (x / 8) * (x % 8)) + (x % 8) ^ 2 := by ring
  have hr : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hpow, hr] <;> omega

private lemma exists_two_ne (i₀ : Fin 4) :
    ∃ i₁ i₂ : Fin 4, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ := by
  fin_cases i₀
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private lemma exists_two_ne_pair {i₀ j₀ : Fin 4} (hne : i₀ ≠ j₀) :
    ∃ i₁ i₂ : Fin 4, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ j₀ ≠ i₁ ∧ j₀ ≠ i₂ ∧ i₁ ≠ i₂ := by
  fin_cases i₀ <;> fin_cases j₀
  · exact absurd rfl hne
  · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd rfl hne
  · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd rfl hne
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
  · exact absurd rfl hne

/-! ### 2. The $\mathbb{Z}_2^2$-argument -/

/-- There do not exist integers $x_i, y_i$ ($i \in \mathrm{Fin}\,4$) such that
$x_i y_j + x_j y_i \equiv 1 \pmod 2$ for all $i < j$. -/
theorem not_exists_zmod2_sym_bilinear :
    ¬ ∃ x y : Fin 4 → ℤ, ∀ i j : Fin 4, i < j → (x i * y j + x j * y i) % 2 = 1 := by
  rintro ⟨x, y, h⟩
  have hne : ∀ i j : Fin 4, i ≠ j → (x i * y j + x j * y i) % 2 = 1 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact h i j hlt
    · simpa [mul_comm, add_comm] using h j i hgt
  have hpair : ∀ i j : Fin 4, i ≠ j →
      ((x i % 2) * (y j % 2) + (x j % 2) * (y i % 2)) % 2 = 1 := by
    intro i j hij
    have h1 := hne i j hij
    rw [Int.add_emod, Int.mul_emod (x i) (y j), Int.mul_emod (x j) (y i)] at h1
    simpa [Int.add_emod, Int.mul_emod] using h1
  have hnz : ∀ i : Fin 4, ¬ (x i % 2 = 0 ∧ y i % 2 = 0) := by
    intro i ⟨hxi, hyi⟩
    obtain ⟨j, _, hij, _, _⟩ := exists_two_ne i
    have hp := hpair i j hij
    rw [hxi, hyi] at hp
    omega
  let f : Fin 4 → Fin 3 := fun i ↦
    if x i % 2 = 0 then 0 else if y i % 2 = 0 then 1 else 2
  refine not_injective_fin4_fin3 f ?_
  intro i j hf
  by_contra hij
  have hp := hpair i j hij
  have hxi : x i % 2 = 0 ∨ x i % 2 = 1 := by omega
  have hyi : y i % 2 = 0 ∨ y i % 2 = 1 := by omega
  have hxj : x j % 2 = 0 ∨ x j % 2 = 1 := by omega
  have hyj : y j % 2 = 0 ∨ y j % 2 = 1 := by omega
  have hnzi := hnz i
  have hnzj := hnz j
  dsimp only [f] at hf
  rcases hxi with hxi | hxi <;> rcases hyi with hyi | hyi <;>
    rcases hxj with hxj | hxj <;> rcases hyj with hyj | hyj <;>
    simp [hxi, hyi, hxj, hyj] at hf hp hnzi hnzj

/-! ### 3. Entrywise consequences and unified parity obstructions -/

private lemma utJordan_entries {p r q : ℤ} {m : ℕ} {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasUTJordanDNProperty (mkUT p r q) A) {i j : Fin m} (hij : i ≠ j) :
    ∃ x z y : ℤ,
      A i 0 0 * A j 0 0 + p = x ^ 2 ∧
      A i 1 1 * A j 1 1 + q = y ^ 2 ∧
      A i 0 1 * (A j 0 0 + A j 1 1) + A j 0 1 * (A i 0 0 + A i 1 1) + 2 * r =
        2 * z * (x + y) := by
  rw [hasUTJordanDNProperty_iff_ne] at h
  obtain ⟨X, hX, hJ⟩ := h.2 i j hij
  rw [eq_mkUT_of_isUpperTriangular (h.1 i), eq_mkUT_of_isUpperTriangular (h.1 j),
    eq_mkUT_of_isUpperTriangular hX, utJordanEq_iff] at hJ
  exact ⟨X 0 0, X 0 1, X 1 1, hJ⟩

/-- The top-left diagonal entries of an upper-triangular Jordan $D(N)$-family satisfy the
scalar $D(p)$-condition $a_i a_j + p = x^2$ for all $i \neq j$. -/
theorem utJordan_diag_sq_top {p r q : ℤ} {m : ℕ} {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasUTJordanDNProperty (mkUT p r q) A) {i j : Fin m} (hij : i ≠ j) :
    ∃ x : ℤ, A i 0 0 * A j 0 0 + p = x ^ 2 := by
  obtain ⟨x, _, _, hx, _, _⟩ := utJordan_entries h hij
  exact ⟨x, hx⟩

/-- The bottom-right diagonal entries of an upper-triangular Jordan $D(N)$-family satisfy the
scalar $D(q)$-condition $d_i d_j + q = y^2$ for all $i \neq j$. -/
theorem utJordan_diag_sq_bot {p r q : ℤ} {m : ℕ} {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasUTJordanDNProperty (mkUT p r q) A) {i j : Fin m} (hij : i ≠ j) :
    ∃ y : ℤ, A i 1 1 * A j 1 1 + q = y ^ 2 := by
  obtain ⟨_, _, y, _, hy, _⟩ := utJordan_entries h hij
  exact ⟨y, hy⟩

/-- Integrality condition on the upper-right entry of $A_i \circ A_j$:
$b_i (a_j + d_j) + b_j (a_i + d_i)$ is always even for $i \neq j$. -/
theorem utJordan_integrality {p r q : ℤ} {m : ℕ} {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasUTJordanDNProperty (mkUT p r q) A) {i j : Fin m} (hij : i ≠ j) :
    (A i 0 1 * (A j 0 0 + A j 1 1) + A j 0 1 * (A i 0 0 + A i 1 1)) % 2 = 0 := by
  obtain ⟨x, z, y, _, _, h01⟩ := utJordan_entries h hij
  have heq : A i 0 1 * (A j 0 0 + A j 1 1) + A j 0 1 * (A i 0 0 + A i 1 1) =
      2 * (z * (x + y) - r) := by
    linarith
  rw [heq]
  omega

/-- Square condition on the upper-right entry when both traces $a_i + d_i = 2 c_i$,
$a_j + d_j = 2 c_j$ are even and the two diagonal entries of $A_i \circ A_j + N$ have the
same parity: $b_i c_j + b_j c_i + r$ must be even. -/
theorem utJordan_upperRight_even_of_same_diag_parity {p r q : ℤ} {m : ℕ}
    {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasUTJordanDNProperty (mkUT p r q) A) {i j : Fin m} (hij : i ≠ j)
    {ci cj : ℤ} (hci : A i 0 0 + A i 1 1 = 2 * ci) (hcj : A j 0 0 + A j 1 1 = 2 * cj)
    (hpar : (A i 0 0 * A j 0 0 + p) % 2 = (A i 1 1 * A j 1 1 + q) % 2) :
    (A i 0 1 * cj + A j 0 1 * ci + r) % 2 = 0 := by
  obtain ⟨x, z, y, hx, hy, h01⟩ := utJordan_entries h hij
  have hxy_sq : x ^ 2 % 2 = y ^ 2 % 2 := by rw [← hx, ← hy, hpar]
  have hxy : x % 2 = y % 2 := by
    rw [sq_emod_two, sq_emod_two] at hxy_sq
    exact hxy_sq
  have heq : A i 0 1 * cj + A j 0 1 * ci + r = z * (x + y) := by
    rw [hci, hcj] at h01
    linarith
  have hsum : (x + y) % 2 = 0 := by omega
  rw [heq, Int.mul_emod, hsum]
  omega

/-- Unified all-even-trace obstruction: if $r$ is odd, every $A_i$ has even trace
$a_i + d_i$, and for every $i < j$ the two diagonal entries of $A_i \circ A_j + N$ have the
same parity, then $(A_0, A_1, A_2, A_3)$ cannot have the upper-triangular Jordan
$D(N)$-property. -/
theorem not_hasUTJordanDNProperty_of_all_same_parity_odd_r {p r q : ℤ}
    {A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ}
    (hr : r % 2 = 1)
    (htr : ∀ i : Fin 4, (A i 0 0 + A i 1 1) % 2 = 0)
    (hpar : ∀ i j : Fin 4, i < j →
      (A i 0 0 * A j 0 0 + p) % 2 = (A i 1 1 * A j 1 1 + q) % 2) :
    ¬ HasUTJordanDNProperty (mkUT p r q) A := by
  intro h
  refine not_exists_zmod2_sym_bilinear ⟨fun i ↦ A i 0 1, fun i ↦ (A i 0 0 + A i 1 1) / 2, ?_⟩
  intro i j hij
  have hci : A i 0 0 + A i 1 1 = 2 * ((A i 0 0 + A i 1 1) / 2) := by
    have := htr i
    omega
  have hcj : A j 0 0 + A j 1 1 = 2 * ((A j 0 0 + A j 1 1) / 2) := by
    have := htr j
    omega
  have hev := utJordan_upperRight_even_of_same_diag_parity h hij.ne hci hcj (hpar i j hij)
  dsimp only
  omega

/-- Unified integrality-plus-square obstruction: if $r$ is odd and there are three distinct
indices $i_0, i_1, i_2$ such that $A_{i_0}$ has odd trace, $A_{i_1}$ and $A_{i_2}$ have even
trace, and the two diagonal entries of $A_{i_1} \circ A_{i_2} + N$ have the same parity, then
the upper-triangular Jordan $D(N)$-property fails. -/
theorem not_hasUTJordanDNProperty_of_odd_trace_and_two_even_trace {p r q : ℤ} {m : ℕ}
    {A : Fin m → Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasUTJordanDNProperty (mkUT p r q) A) (hr : r % 2 = 1)
    {i₀ i₁ i₂ : Fin m} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂)
    (htr0 : (A i₀ 0 0 + A i₀ 1 1) % 2 = 1)
    (htr1 : (A i₁ 0 0 + A i₁ 1 1) % 2 = 0)
    (htr2 : (A i₂ 0 0 + A i₂ 1 1) % 2 = 0)
    (hpar : (A i₁ 0 0 * A i₂ 0 0 + p) % 2 = (A i₁ 1 1 * A i₂ 1 1 + q) % 2) :
    False := by
  have hint1 := utJordan_integrality h h01
  have hint2 := utJordan_integrality h h02
  have hb1 : A i₁ 0 1 % 2 = 0 := by
    have hmul : (A i₀ 0 1 * (A i₁ 0 0 + A i₁ 1 1)) % 2 = 0 := by
      rw [Int.mul_emod, htr1]
      omega
    have hmul2 : (A i₁ 0 1 * (A i₀ 0 0 + A i₀ 1 1)) % 2 = A i₁ 0 1 % 2 := by
      rw [Int.mul_emod, htr0]
      omega
    omega
  have hb2 : A i₂ 0 1 % 2 = 0 := by
    have hmul : (A i₀ 0 1 * (A i₂ 0 0 + A i₂ 1 1)) % 2 = 0 := by
      rw [Int.mul_emod, htr2]
      omega
    have hmul2 : (A i₂ 0 1 * (A i₀ 0 0 + A i₀ 1 1)) % 2 = A i₂ 0 1 % 2 := by
      rw [Int.mul_emod, htr0]
      omega
    omega
  have hc1 : A i₁ 0 0 + A i₁ 1 1 = 2 * ((A i₁ 0 0 + A i₁ 1 1) / 2) := by omega
  have hc2 : A i₂ 0 0 + A i₂ 1 1 = 2 * ((A i₂ 0 0 + A i₂ 1 1) / 2) := by omega
  have hev := utJordan_upperRight_even_of_same_diag_parity h h12 hc1 hc2 hpar
  have hm1 : (A i₁ 0 1 * ((A i₂ 0 0 + A i₂ 1 1) / 2)) % 2 = 0 := by
    rw [Int.mul_emod, hb1]
    omega
  have hm2 : (A i₂ 0 1 * ((A i₁ 0 0 + A i₁ 1 1) / 2)) % 2 = 0 := by
    rw [Int.mul_emod, hb2]
    omega
  omega

/-- Unified at-most-one-even obstruction: if $p \equiv q \pmod 2$, $r$ is odd, and each
diagonal sequence $(a_i)$ and $(d_i)$ contains at most one even entry, then
$(A_0, A_1, A_2, A_3)$ cannot have the upper-triangular Jordan $D(N)$-property. -/
theorem not_hasUTJordanDNProperty_of_at_most_one_even {p r q : ℤ}
    {A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ}
    (h : HasUTJordanDNProperty (mkUT p r q) A)
    (hpq : p % 2 = q % 2)
    (hr : r % 2 = 1)
    (ha : ∀ i j : Fin 4, i ≠ j → A i 0 0 % 2 = 0 → A j 0 0 % 2 ≠ 0)
    (hd : ∀ i j : Fin 4, i ≠ j → A i 1 1 % 2 = 0 → A j 1 1 % 2 ≠ 0) :
    False := by
  by_cases hEa : ∃ i : Fin 4, A i 0 0 % 2 = 0
  · by_cases hEd : ∃ j : Fin 4, A j 1 1 % 2 = 0
    · obtain ⟨i₀, hi₀⟩ := hEa
      obtain ⟨j₀, hj₀⟩ := hEd
      by_cases heq : i₀ = j₀
      · subst j₀
        refine not_hasUTJordanDNProperty_of_all_same_parity_odd_r hr ?_ ?_ h
        · intro i
          by_cases hi : i = i₀
          · subst i
            omega
          · have hai := ha i₀ i (Ne.symm hi) hi₀
            have hdi := hd i₀ i (Ne.symm hi) hj₀
            omega
        · intro i j hij
          by_cases hi : i = i₀
          · subst i
            have hm1 : (A i₀ 0 0 * A j 0 0) % 2 = 0 := by rw [Int.mul_emod, hi₀]; omega
            have hm2 : (A i₀ 1 1 * A j 1 1) % 2 = 0 := by rw [Int.mul_emod, hj₀]; omega
            omega
          · by_cases hj : j = i₀
            · subst j
              have hm1 : (A i 0 0 * A i₀ 0 0) % 2 = 0 := by rw [Int.mul_emod, hi₀]; omega
              have hm2 : (A i 1 1 * A i₀ 1 1) % 2 = 0 := by rw [Int.mul_emod, hj₀]; omega
              omega
            · have hai : A i 0 0 % 2 = 1 := by have := ha i₀ i (Ne.symm hi) hi₀; omega
              have haj : A j 0 0 % 2 = 1 := by have := ha i₀ j (Ne.symm hj) hi₀; omega
              have hdi : A i 1 1 % 2 = 1 := by have := hd i₀ i (Ne.symm hi) hj₀; omega
              have hdj : A j 1 1 % 2 = 1 := by have := hd i₀ j (Ne.symm hj) hj₀; omega
              have hm1 : (A i 0 0 * A j 0 0) % 2 = 1 := by rw [Int.mul_emod, hai, haj]; omega
              have hm2 : (A i 1 1 * A j 1 1) % 2 = 1 := by rw [Int.mul_emod, hdi, hdj]; omega
              omega
      · obtain ⟨i₁, i₂, h01, h02, h11, h12, hne⟩ := exists_two_ne_pair heq
        have hd0 : A i₀ 1 1 % 2 = 1 := by have := hd j₀ i₀ (Ne.symm heq) hj₀; omega
        have ha1 : A i₁ 0 0 % 2 = 1 := by have := ha i₀ i₁ h01 hi₀; omega
        have ha2 : A i₂ 0 0 % 2 = 1 := by have := ha i₀ i₂ h02 hi₀; omega
        have hd1 : A i₁ 1 1 % 2 = 1 := by have := hd j₀ i₁ h11 hj₀; omega
        have hd2 : A i₂ 1 1 % 2 = 1 := by have := hd j₀ i₂ h12 hj₀; omega
        refine not_hasUTJordanDNProperty_of_odd_trace_and_two_even_trace h hr h01 h02 hne
          (by omega) (by omega) (by omega) ?_
        have hm1 : (A i₁ 0 0 * A i₂ 0 0) % 2 = 1 := by rw [Int.mul_emod, ha1, ha2]; omega
        have hm2 : (A i₁ 1 1 * A i₂ 1 1) % 2 = 1 := by rw [Int.mul_emod, hd1, hd2]; omega
        omega
    · obtain ⟨i₀, hi₀⟩ := hEa
      obtain ⟨i₁, i₂, h01, h02, h12⟩ := exists_two_ne i₀
      have hoddD : ∀ i : Fin 4, A i 1 1 % 2 = 1 := by
        intro i
        have : A i 1 1 % 2 ≠ 0 := fun h0 ↦ hEd ⟨i, h0⟩
        omega
      have ha1 : A i₁ 0 0 % 2 = 1 := by have := ha i₀ i₁ h01 hi₀; omega
      have ha2 : A i₂ 0 0 % 2 = 1 := by have := ha i₀ i₂ h02 hi₀; omega
      have hd0 := hoddD i₀
      have hd1 := hoddD i₁
      have hd2 := hoddD i₂
      refine not_hasUTJordanDNProperty_of_odd_trace_and_two_even_trace h hr h01 h02 h12
        (by omega) (by omega) (by omega) ?_
      have hm1 : (A i₁ 0 0 * A i₂ 0 0) % 2 = 1 := by rw [Int.mul_emod, ha1, ha2]; omega
      have hm2 : (A i₁ 1 1 * A i₂ 1 1) % 2 = 1 := by rw [Int.mul_emod, hd1, hd2]; omega
      omega
  · by_cases hEd : ∃ j : Fin 4, A j 1 1 % 2 = 0
    · obtain ⟨i₀, hi₀⟩ := hEd
      obtain ⟨i₁, i₂, h01, h02, h12⟩ := exists_two_ne i₀
      have hoddA : ∀ i : Fin 4, A i 0 0 % 2 = 1 := by
        intro i
        have : A i 0 0 % 2 ≠ 0 := fun h0 ↦ hEa ⟨i, h0⟩
        omega
      have ha0 := hoddA i₀
      have ha1 := hoddA i₁
      have ha2 := hoddA i₂
      have hd1 : A i₁ 1 1 % 2 = 1 := by have := hd i₀ i₁ h01 hi₀; omega
      have hd2 : A i₂ 1 1 % 2 = 1 := by have := hd i₀ i₂ h02 hi₀; omega
      refine not_hasUTJordanDNProperty_of_odd_trace_and_two_even_trace h hr h01 h02 h12
        (by omega) (by omega) (by omega) ?_
      have hm1 : (A i₁ 0 0 * A i₂ 0 0) % 2 = 1 := by rw [Int.mul_emod, ha1, ha2]; omega
      have hm2 : (A i₁ 1 1 * A i₂ 1 1) % 2 = 1 := by rw [Int.mul_emod, hd1, hd2]; omega
      omega
    · have hoddA : ∀ i : Fin 4, A i 0 0 % 2 = 1 := by
        intro i
        have : A i 0 0 % 2 ≠ 0 := fun h0 ↦ hEa ⟨i, h0⟩
        omega
      have hoddD : ∀ i : Fin 4, A i 1 1 % 2 = 1 := by
        intro i
        have : A i 1 1 % 2 ≠ 0 := fun h0 ↦ hEd ⟨i, h0⟩
        omega
      refine not_hasUTJordanDNProperty_of_all_same_parity_odd_r hr ?_ ?_ h
      · intro i
        have := hoddA i
        have := hoddD i
        omega
      · intro i j _
        have hm1 : (A i 0 0 * A j 0 0) % 2 = 1 := by
          rw [Int.mul_emod, hoddA i, hoddA j]
          omega
        have hm2 : (A i 1 1 * A j 1 1) % 2 = 1 := by
          rw [Int.mul_emod, hoddD i, hoddD j]
          omega
        omega

/-! ### 4. Scalar modular lemmas -/

private lemma not_scalar_dn_mod_four_two {p : ℤ} (hp : p % 4 = 2) {a : Fin 4 → ℤ}
    (ha : ∀ i j : Fin 4, i ≠ j → ∃ x : ℤ, a i * a j + p = x ^ 2) : False := by
  let f : Fin 4 → Fin 3 := fun i ↦
    if a i % 2 = 0 then 0 else if a i % 4 = 1 then 1 else 2
  refine not_injective_fin4_fin3 f ?_
  intro i j hf
  by_contra hij
  obtain ⟨x, hx⟩ := ha i j hij
  have hsq := sq_emod_four x
  rw [← hx] at hsq
  have hmod : (a i * a j + p) % 4 = ((a i % 4) * (a j % 4) + 2) % 4 := by
    rw [Int.add_emod, Int.mul_emod, hp]
    simp [Int.add_emod]
  rw [hmod] at hsq
  have hi : a i % 4 = 0 ∨ a i % 4 = 1 ∨ a i % 4 = 2 ∨ a i % 4 = 3 := by omega
  have hj : a j % 4 = 0 ∨ a j % 4 = 1 ∨ a j % 4 = 2 ∨ a j % 4 = 3 := by omega
  have hi2 : a i % 2 = (a i % 4) % 2 := by omega
  have hj2 : a j % 2 = (a j % 4) % 2 := by omega
  dsimp only [f] at hf
  rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
    simp [hi, hj, hi2, hj2] at hf hsq

private lemma scalar_dn_mod_four_three_at_most_one_even {p : ℤ} (hp : p % 4 = 3)
    {a : Fin 4 → ℤ} (ha : ∀ i j : Fin 4, i ≠ j → ∃ x : ℤ, a i * a j + p = x ^ 2)
    {i j : Fin 4} (hij : i ≠ j) (hi : a i % 2 = 0) : a j % 2 ≠ 0 := by
  intro hj
  obtain ⟨x, hx⟩ := ha i j hij
  have hsq := sq_emod_four x
  rw [← hx] at hsq
  have h4 : (a i * a j) % 4 = 0 := by
    have h1 : a i = 2 * (a i / 2) := by omega
    have h2 : a j = 2 * (a j / 2) := by omega
    have hprod : a i * a j = 4 * ((a i / 2) * (a j / 2)) := by
      calc a i * a j = (2 * (a i / 2)) * (2 * (a j / 2)) := by rw [← h1, ← h2]
        _ = 4 * ((a i / 2) * (a j / 2)) := by ring
    rw [hprod]
    omega
  omega

private lemma scalar_dn_mod_eight_five_all_two_mod_four {q : ℤ} (hq : q % 8 = 5)
    {d : Fin 4 → ℤ} (hd : ∀ i j : Fin 4, i ≠ j → ∃ y : ℤ, d i * d j + q = y ^ 2) :
    ∀ i : Fin 4, d i % 4 = 2 := by
  have hcompat : ∀ i j : Fin 4, i ≠ j → d i % 4 = 2 → d j % 4 = 2 := by
    intro i j hij hi
    obtain ⟨y, hy⟩ := hd i j hij
    have hsq8 := sq_emod_eight y
    have hsq4 := sq_emod_four y
    rw [← hy] at hsq8 hsq4
    have hj : d j % 4 = 0 ∨ d j % 4 = 1 ∨ d j % 4 = 2 ∨ d j % 4 = 3 := by omega
    rcases hj with hj | hj | hj | hj
    · have hprod : (d i * d j) % 8 = 0 := by
        have h1 : d i = 2 * (d i / 2) := by omega
        have h2 : d j = 4 * (d j / 4) := by omega
        have hp : d i * d j = 8 * ((d i / 2) * (d j / 4)) := by
          calc d i * d j = (2 * (d i / 2)) * (4 * (d j / 4)) := by rw [← h1, ← h2]
            _ = 8 * ((d i / 2) * (d j / 4)) := by ring
        rw [hp]
        omega
      omega
    · have hprod : (d i * d j) % 4 = 2 := by rw [Int.mul_emod, hi, hj]; omega
      omega
    · exact hj
    · have hprod : (d i * d j) % 4 = 2 := by rw [Int.mul_emod, hi, hj]; omega
      omega
  intro i₀
  by_contra hne2
  have hall : ∀ i : Fin 4, d i % 4 ≠ 2 := by
    intro i hi
    by_cases hEq : i = i₀
    · subst hEq
      exact hne2 hi
    · exact hne2 (hcompat i i₀ hEq hi)
  let f : Fin 4 → Fin 3 := fun i ↦
    if d i % 4 = 0 then 0 else if d i % 4 = 1 then 1 else 2
  refine not_injective_fin4_fin3 f ?_
  intro i j hf
  by_contra hij
  obtain ⟨y, hy⟩ := hd i j hij
  have hsq8 := sq_emod_eight y
  have hsq4 := sq_emod_four y
  rw [← hy] at hsq8 hsq4
  have hi4 := hall i
  have hj4 := hall j
  have hi : d i % 4 = 0 ∨ d i % 4 = 1 ∨ d i % 4 = 3 := by omega
  have hj : d j % 4 = 0 ∨ d j % 4 = 1 ∨ d j % 4 = 3 := by omega
  dsimp only [f] at hf
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj
  · have hprod : (d i * d j) % 8 = 0 := by
      have h1 : d i = 4 * (d i / 4) := by omega
      have h2 : d j = 4 * (d j / 4) := by omega
      have hp : d i * d j = 8 * (2 * (d i / 4) * (d j / 4)) := by
        calc d i * d j = (4 * (d i / 4)) * (4 * (d j / 4)) := by rw [← h1, ← h2]
          _ = 8 * (2 * (d i / 4) * (d j / 4)) := by ring
      rw [hp]
      omega
    omega
  · simp [hi, hj] at hf
  · simp [hi, hj] at hf
  · simp [hi, hj] at hf
  · have hprod : (d i * d j) % 4 = 1 := by rw [Int.mul_emod, hi, hj]; omega
    omega
  · simp [hi, hj] at hf
  · simp [hi, hj] at hf
  · simp [hi, hj] at hf
  · have hprod : (d i * d j) % 4 = 1 := by rw [Int.mul_emod, hi, hj]; omega
    omega

private lemma scalar_dn_mod_four_one_exists_two_even {p : ℤ} (hp : p % 4 = 1)
    {a : Fin 4 → ℤ} (ha : ∀ i j : Fin 4, i ≠ j → ∃ x : ℤ, a i * a j + p = x ^ 2) :
    ∃ i₁ i₂ : Fin 4, i₁ ≠ i₂ ∧ a i₁ % 2 = 0 ∧ a i₂ % 2 = 0 := by
  have hodd_ne : ∀ i j : Fin 4, i ≠ j → a i % 2 ≠ 0 → a j % 2 ≠ 0 → a i % 4 ≠ a j % 4 := by
    intro i j hij hi hj hEq
    obtain ⟨x, hx⟩ := ha i j hij
    have hsq := sq_emod_four x
    rw [← hx] at hsq
    have hcases : a i % 4 = 1 ∨ a i % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · have hprod : (a i * a j) % 4 = 1 := by rw [Int.mul_emod, ← hEq, h1]; omega
      omega
    · have hprod : (a i * a j) % 4 = 1 := by rw [Int.mul_emod, ← hEq, h3]; omega
      omega
  have hnot3 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ¬ (a i % 2 ≠ 0 ∧ a j % 2 ≠ 0 ∧ a k % 2 ≠ 0) := by
    intro i j k hij hik hjk ⟨hi, hj, hk⟩
    have h1 := hodd_ne i j hij hi hj
    have h2 := hodd_ne i k hik hi hk
    have h3 := hodd_ne j k hjk hj hk
    omega
  by_cases h0 : a 0 % 2 = 0 <;> by_cases h1 : a 1 % 2 = 0 <;>
    by_cases h2 : a 2 % 2 = 0 <;> by_cases h3 : a 3 % 2 = 0
  · exact ⟨0, 1, by decide, h0, h1⟩
  · exact ⟨0, 1, by decide, h0, h1⟩
  · exact ⟨0, 1, by decide, h0, h1⟩
  · exact ⟨0, 1, by decide, h0, h1⟩
  · exact ⟨0, 2, by decide, h0, h2⟩
  · exact ⟨0, 2, by decide, h0, h2⟩
  · exact ⟨0, 3, by decide, h0, h3⟩
  · exact absurd ⟨h1, h2, h3⟩ (hnot3 1 2 3 (by decide) (by decide) (by decide))
  · exact ⟨1, 2, by decide, h1, h2⟩
  · exact ⟨1, 2, by decide, h1, h2⟩
  · exact ⟨1, 3, by decide, h1, h3⟩
  · exact absurd ⟨h0, h2, h3⟩ (hnot3 0 2 3 (by decide) (by decide) (by decide))
  · exact ⟨2, 3, by decide, h2, h3⟩
  · exact absurd ⟨h0, h1, h3⟩ (hnot3 0 1 3 (by decide) (by decide) (by decide))
  · exact absurd ⟨h0, h1, h2⟩ (hnot3 0 1 2 (by decide) (by decide) (by decide))
  · exact absurd ⟨h0, h1, h2⟩ (hnot3 0 1 2 (by decide) (by decide) (by decide))

/-! ### 5. Nonexistence for diagonal entry $\equiv 2 \pmod 4$ -/

/-- If $p \equiv 2 \pmod 4$ or $q \equiv 2 \pmod 4$, then no four matrices in $UT_2(\mathbb{Z})$
have the upper-triangular Jordan $D(N)$-property for
$N = \begin{pmatrix} p & r \\ 0 & q \end{pmatrix}$. -/
theorem not_hasUTJordanDNProperty_diag_two_mod_four {p r q : ℤ}
    (h : p % 4 = 2 ∨ q % 4 = 2) (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ HasUTJordanDNProperty (mkUT p r q) A := by
  intro hDN
  rcases h with hp | hq
  · exact not_scalar_dn_mod_four_two hp (fun i j hij ↦ utJordan_diag_sq_top hDN hij)
  · have hswap := hasUTJordanDNProperty_swapDiag hDN
    exact not_scalar_dn_mod_four_two hq (fun i j hij ↦ utJordan_diag_sq_top hswap hij)

/-- If $p \equiv 2 \pmod 4$ or $q \equiv 2 \pmod 4$, then there is no upper-triangular Jordan
$D(N)$-quadruple for $N = \begin{pmatrix} p & r \\ 0 & q \end{pmatrix}$. -/
theorem not_isUTJordanDNMTuple_diag_two_mod_four {p r q : ℤ}
    (h : p % 4 = 2 ∨ q % 4 = 2) (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsUTJordanDNMTuple (mkUT p r q) A :=
  fun hT ↦ not_hasUTJordanDNProperty_diag_two_mod_four h A
    ((isUTJordanDNMTuple_def _ _).mp hT).2.2

/-! ### 6. Nonexistence for $(4k+3, 2m+1, 4n+3)$ -/

/-- For $N = \begin{pmatrix} 4k+3 & 2m+1 \\ 0 & 4n+3 \end{pmatrix}$, no four matrices in
$UT_2(\mathbb{Z})$ have the upper-triangular Jordan $D(N)$-property. -/
theorem not_hasUTJordanDNProperty_four_add_three_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ HasUTJordanDNProperty (mkUT (4 * k + 3) (2 * m + 1) (4 * n + 3)) A := by
  intro hDN
  refine not_hasUTJordanDNProperty_of_at_most_one_even hDN (by omega) (by omega) ?_ ?_
  · intro i j hij hi
    exact scalar_dn_mod_four_three_at_most_one_even (by omega)
      (fun u v huv ↦ utJordan_diag_sq_top hDN huv) hij hi
  · intro i j hij hi
    exact scalar_dn_mod_four_three_at_most_one_even (by omega)
      (fun u v huv ↦ utJordan_diag_sq_bot hDN huv) hij hi

/-- For $N = \begin{pmatrix} 4k+3 & 2m+1 \\ 0 & 4n+3 \end{pmatrix}$, there is no
upper-triangular Jordan $D(N)$-quadruple. -/
theorem not_isUTJordanDNMTuple_four_add_three_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsUTJordanDNMTuple (mkUT (4 * k + 3) (2 * m + 1) (4 * n + 3)) A :=
  fun hT ↦ not_hasUTJordanDNProperty_four_add_three_odd k m n A
    ((isUTJordanDNMTuple_def _ _).mp hT).2.2

/-! ### 7. Nonexistence for $(8k+1, 2m+1, 8n+5)$, $(8k+5, 2m+1, 8n+1)$, $(8k+5, 2m+1, 8n+5)$ -/

/-- For $N = \begin{pmatrix} 8k+1 & 2m+1 \\ 0 & 8n+5 \end{pmatrix}$, no four matrices in
$UT_2(\mathbb{Z})$ have the upper-triangular Jordan $D(N)$-property. -/
theorem not_hasUTJordanDNProperty_eight_one_five_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ HasUTJordanDNProperty (mkUT (8 * k + 1) (2 * m + 1) (8 * n + 5)) A := by
  intro hDN
  have hd_all : ∀ i : Fin 4, A i 1 1 % 2 = 0 := by
    intro i
    have h4 := scalar_dn_mod_eight_five_all_two_mod_four (by omega)
      (fun u v huv ↦ utJordan_diag_sq_bot hDN huv) i
    omega
  obtain ⟨i₁, i₂, h12, ha1, ha2⟩ := scalar_dn_mod_four_one_exists_two_even (by omega)
    (fun u v huv ↦ utJordan_diag_sq_top hDN huv)
  by_cases hall : ∀ i : Fin 4, A i 0 0 % 2 = 0
  · refine not_hasUTJordanDNProperty_of_all_same_parity_odd_r (by omega) ?_ ?_ hDN
    · intro i
      have := hall i
      have := hd_all i
      omega
    · intro i j _
      have hm1 : (A i 0 0 * A j 0 0) % 2 = 0 := by rw [Int.mul_emod, hall i, hall j]; omega
      have hm2 : (A i 1 1 * A j 1 1) % 2 = 0 := by rw [Int.mul_emod, hd_all i, hd_all j]; omega
      omega
  · push Not at hall
    obtain ⟨i₀, ha0⟩ := hall
    have h01 : i₀ ≠ i₁ := fun h ↦ ha0 (h ▸ ha1)
    have h02 : i₀ ≠ i₂ := fun h ↦ ha0 (h ▸ ha2)
    have hd0 := hd_all i₀
    have hd1 := hd_all i₁
    have hd2 := hd_all i₂
    refine not_hasUTJordanDNProperty_of_odd_trace_and_two_even_trace hDN (by omega) h01 h02 h12
      (by omega) (by omega) (by omega) ?_
    have hm1 : (A i₁ 0 0 * A i₂ 0 0) % 2 = 0 := by rw [Int.mul_emod, ha1, ha2]; omega
    have hm2 : (A i₁ 1 1 * A i₂ 1 1) % 2 = 0 := by rw [Int.mul_emod, hd1, hd2]; omega
    omega

/-- For $N = \begin{pmatrix} 8k+5 & 2m+1 \\ 0 & 8n+1 \end{pmatrix}$, no four matrices in
$UT_2(\mathbb{Z})$ have the upper-triangular Jordan $D(N)$-property. -/
theorem not_hasUTJordanDNProperty_eight_five_one_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ HasUTJordanDNProperty (mkUT (8 * k + 5) (2 * m + 1) (8 * n + 1)) A :=
  fun hDN ↦ not_hasUTJordanDNProperty_eight_one_five_odd n m k
    (fun i ↦ swapDiagUT (A i)) (hasUTJordanDNProperty_swapDiag hDN)

/-- For $N = \begin{pmatrix} 8k+1 & 2m+1 \\ 0 & 8n+5 \end{pmatrix}$, there is no
upper-triangular Jordan $D(N)$-quadruple. -/
theorem not_isUTJordanDNMTuple_eight_one_five_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsUTJordanDNMTuple (mkUT (8 * k + 1) (2 * m + 1) (8 * n + 5)) A :=
  fun hT ↦ not_hasUTJordanDNProperty_eight_one_five_odd k m n A
    ((isUTJordanDNMTuple_def _ _).mp hT).2.2

/-- For $N = \begin{pmatrix} 8k+5 & 2m+1 \\ 0 & 8n+1 \end{pmatrix}$, there is no
upper-triangular Jordan $D(N)$-quadruple. -/
theorem not_isUTJordanDNMTuple_eight_five_one_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsUTJordanDNMTuple (mkUT (8 * k + 5) (2 * m + 1) (8 * n + 1)) A :=
  fun hT ↦ not_hasUTJordanDNProperty_eight_five_one_odd k m n A
    ((isUTJordanDNMTuple_def _ _).mp hT).2.2

/-- For $N = \begin{pmatrix} 8k+5 & 2m+1 \\ 0 & 8n+5 \end{pmatrix}$, no four matrices in
$UT_2(\mathbb{Z})$ have the upper-triangular Jordan $D(N)$-property. -/
theorem not_hasUTJordanDNProperty_eight_five_five_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ HasUTJordanDNProperty (mkUT (8 * k + 5) (2 * m + 1) (8 * n + 5)) A := by
  intro hDN
  have ha_all : ∀ i : Fin 4, A i 0 0 % 2 = 0 := by
    intro i
    have h4 := scalar_dn_mod_eight_five_all_two_mod_four (by omega)
      (fun u v huv ↦ utJordan_diag_sq_top hDN huv) i
    omega
  have hd_all : ∀ i : Fin 4, A i 1 1 % 2 = 0 := by
    intro i
    have h4 := scalar_dn_mod_eight_five_all_two_mod_four (by omega)
      (fun u v huv ↦ utJordan_diag_sq_bot hDN huv) i
    omega
  refine not_hasUTJordanDNProperty_of_all_same_parity_odd_r (by omega) ?_ ?_ hDN
  · intro i
    have := ha_all i
    have := hd_all i
    omega
  · intro i j _
    have hm1 : (A i 0 0 * A j 0 0) % 2 = 0 := by rw [Int.mul_emod, ha_all i, ha_all j]; omega
    have hm2 : (A i 1 1 * A j 1 1) % 2 = 0 := by rw [Int.mul_emod, hd_all i, hd_all j]; omega
    omega

/-- For $N = \begin{pmatrix} 8k+5 & 2m+1 \\ 0 & 8n+5 \end{pmatrix}$, there is no
upper-triangular Jordan $D(N)$-quadruple. -/
theorem not_isUTJordanDNMTuple_eight_five_five_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsUTJordanDNMTuple (mkUT (8 * k + 5) (2 * m + 1) (8 * n + 5)) A :=
  fun hT ↦ not_hasUTJordanDNProperty_eight_five_five_odd k m n A
    ((isUTJordanDNMTuple_def _ _).mp hT).2.2

end Papers.arxiv_2608_29968
