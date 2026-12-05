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
import Papers.arxiv_2608_29968.ModularObstructions

/-!
# Modulo-16 Modular Obstructions to Upper-Triangular Jordan $D(N)$-Quadruples

This module formalizes the modulo-16 nonexistence results from Section 4 (Cases III and IV) of
the paper:
- $(16k+12, m, 16n+12)$ with $4 \nmid m$,
- $(16k+4, 2m+1, 16n+12)$ and $(16k+12, 2m+1, 16n+4)$,
- $(16k+8, 2m+1, 16n+8)$.

All proofs use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_29968.not_hasUTJordanDNProperty_sixteen_twelve_twelve`,
  `Papers.arxiv_2608_29968.not_isUTJordanDNMTuple_sixteen_twelve_twelve`: nonexistence for
  $(16k+12, m, 16n+12)$ with $4 \nmid m$.
- `Papers.arxiv_2608_29968.not_hasUTJordanDNProperty_sixteen_four_twelve_odd`,
  `Papers.arxiv_2608_29968.not_hasUTJordanDNProperty_sixteen_twelve_four_odd`,
  `Papers.arxiv_2608_29968.not_isUTJordanDNMTuple_sixteen_four_twelve_odd`,
  `Papers.arxiv_2608_29968.not_isUTJordanDNMTuple_sixteen_twelve_four_odd`: nonexistence for
  $(16k+4, 2m+1, 16n+12)$ and $(16k+12, 2m+1, 16n+4)$.
- `Papers.arxiv_2608_29968.not_hasUTJordanDNProperty_sixteen_eight_eight_odd`,
  `Papers.arxiv_2608_29968.not_isUTJordanDNMTuple_sixteen_eight_eight_odd`: nonexistence for
  $(16k+8, 2m+1, 16n+8)$.

## Source correspondence

- `Jordan_quadruples_11.tex` (`arXiv:2608.29968v1`), Section 4
  (Cases III and IV; shared theorem counter):
  - `\label{prop:16k12-16n12-m}` (Proposition 15):
    `not_hasUTJordanDNProperty_sixteen_twelve_twelve`,
    `not_isUTJordanDNMTuple_sixteen_twelve_twelve`.
  - `\label{prop:16k4-odd-16m12}` (Proposition 17):
    `not_hasUTJordanDNProperty_sixteen_four_twelve_odd`,
    `not_hasUTJordanDNProperty_sixteen_twelve_four_odd`,
    `not_isUTJordanDNMTuple_sixteen_four_twelve_odd`,
    `not_isUTJordanDNMTuple_sixteen_twelve_four_odd`.
  - `\label{prop:16k8-odd-16m8}` (Proposition 18):
    `not_hasUTJordanDNProperty_sixteen_eight_eight_odd`,
    `not_isUTJordanDNMTuple_sixteen_eight_eight_odd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_29968

/-! ### 1. Elementary modulo-16 arithmetic and finite-index helpers -/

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

private lemma exists_three_ne (i₀ : Fin 4) :
    ∃ j₁ j₂ j₃ : Fin 4,
      i₀ ≠ j₁ ∧ i₀ ≠ j₂ ∧ i₀ ≠ j₃ ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ := by
  fin_cases i₀
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩

private lemma exists_two_ne_satisfying {i₀ : Fin 4} {P : Fin 4 → Prop}
    (hP : ∀ u v : Fin 4, u ≠ v → ¬ P u → P v) :
    ∃ i₁ i₂ : Fin 4, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧ P i₁ ∧ P i₂ := by
  obtain ⟨j₁, j₂, j₃, h01, h02, h03, h12, h13, h23⟩ := exists_three_ne i₀
  by_cases hp1 : P j₁
  · by_cases hp2 : P j₂
    · exact ⟨j₁, j₂, h01, h02, h12, hp1, hp2⟩
    · exact ⟨j₁, j₃, h01, h03, h13, hp1, hP j₂ j₃ h23 hp2⟩
  · exact ⟨j₂, j₃, h02, h03, h23, hP j₁ j₂ h12 hp1, hP j₁ j₃ h13 hp1⟩

private lemma sq_emod_sixteen (x : ℤ) :
    x ^ 2 % 16 = 0 ∨ x ^ 2 % 16 = 1 ∨ x ^ 2 % 16 = 4 ∨ x ^ 2 % 16 = 9 := by
  have hx : x = 8 * (x / 8) + x % 8 := by omega
  have hpow : x ^ 2 = 16 * (4 * (x / 8) ^ 2 + (x / 8) * (x % 8)) + (x % 8) ^ 2 := by
    calc x ^ 2 = (8 * (x / 8) + x % 8) ^ 2 := by rw [← hx]
      _ = 16 * (4 * (x / 8) ^ 2 + (x / 8) * (x % 8)) + (x % 8) ^ 2 := by ring
  have hr : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hpow, hr] <;> omega

private lemma emod_four_of_sq_emod_sixteen_zero {x : ℤ} (h : x ^ 2 % 16 = 0) : x % 4 = 0 := by
  have hx : x = 4 * (x / 4) + x % 4 := by omega
  have hpow : x ^ 2 = 16 * (x / 4) ^ 2 + 8 * (x / 4) * (x % 4) + (x % 4) ^ 2 := by
    calc x ^ 2 = (4 * (x / 4) + x % 4) ^ 2 := by rw [← hx]
      _ = 16 * (x / 4) ^ 2 + 8 * (x / 4) * (x % 4) + (x % 4) ^ 2 := by ring
  have hr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hpow, hr] at h <;> omega

private lemma emod_four_of_sq_emod_sixteen_four {x : ℤ} (h : x ^ 2 % 16 = 4) : x % 4 = 2 := by
  have hx : x = 4 * (x / 4) + x % 4 := by omega
  have hpow : x ^ 2 = 16 * (x / 4) ^ 2 + 8 * (x / 4) * (x % 4) + (x % 4) ^ 2 := by
    calc x ^ 2 = (4 * (x / 4) + x % 4) ^ 2 := by rw [← hx]
      _ = 16 * (x / 4) ^ 2 + 8 * (x / 4) * (x % 4) + (x % 4) ^ 2 := by ring
  have hr : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hpow, hr] at h <;> omega

private lemma mul_emod_four_zero_of_even {u v : ℤ} (hu : u % 2 = 0) (hv : v % 2 = 0) :
    (u * v) % 4 = 0 := by
  have h1 : u = 2 * (u / 2) := by omega
  have h2 : v = 2 * (v / 2) := by omega
  have hp : u * v = 4 * ((u / 2) * (v / 2)) := by
    calc u * v = (2 * (u / 2)) * (2 * (v / 2)) := by rw [← h1, ← h2]
      _ = 4 * ((u / 2) * (v / 2)) := by ring
  rw [hp]
  omega

private lemma mul_emod_sixteen_zero_of_mod_four_zero {u v : ℤ}
    (hu : u % 4 = 0) (hv : v % 4 = 0) : (u * v) % 16 = 0 := by
  have h1 : u = 4 * (u / 4) := by omega
  have h2 : v = 4 * (v / 4) := by omega
  have hp : u * v = 16 * ((u / 4) * (v / 4)) := by
    calc u * v = (4 * (u / 4)) * (4 * (v / 4)) := by rw [← h1, ← h2]
      _ = 16 * ((u / 4) * (v / 4)) := by ring
  rw [hp]
  omega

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

/-! ### 2. Scalar modulo-8 and modulo-16 $D(p)$-lemmas -/

private lemma not_three_odd_of_mod_eight_four {p : ℤ} (hp : p % 8 = 4) {a : Fin 4 → ℤ}
    (ha : ∀ i j : Fin 4, i ≠ j → ∃ x : ℤ, a i * a j + p = x ^ 2)
    (i j l : Fin 4) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : a i % 2 = 1) (hj : a j % 2 = 1) (hl : a l % 2 = 1) : False := by
  have hpair : ∀ u v : Fin 4, u ≠ v → a u % 2 = 1 → a v % 2 = 1 → (a u * a v) % 8 = 5 := by
    intro u v huv hu hv
    obtain ⟨x, hx⟩ := ha u v huv
    have hsq := sq_emod_sixteen x
    rw [← hx] at hsq
    have hodd : (a u * a v) % 2 = 1 := by rw [Int.mul_emod, hu, hv]; omega
    omega
  have hij5 := hpair i j hij hi hj
  have hil5 := hpair i l hil hi hl
  have hjl5 := hpair j l hjl hj hl
  have hsqi : (a i ^ 2) % 8 = 1 := by
    have hsq := sq_emod_sixteen (a i)
    have hodd : (a i ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, hi]; omega
    omega
  have hlhs : ((a i * a j) * (a i * a l)) % 8 = 1 := by
    rw [Int.mul_emod, hij5, hil5]
    omega
  have hrhs : (a i ^ 2 * (a j * a l)) % 8 = 5 := by
    rw [Int.mul_emod, hsqi, hjl5]
    omega
  have heq : (a i * a j) * (a i * a l) = a i ^ 2 * (a j * a l) := by ring
  rw [heq] at hlhs
  omega

private lemma scalar_dn_mod_eight_four_exists_two_even {p : ℤ} (hp : p % 8 = 4) {a : Fin 4 → ℤ}
    (ha : ∀ i j : Fin 4, i ≠ j → ∃ x : ℤ, a i * a j + p = x ^ 2) :
    ∃ i₁ i₂ : Fin 4, i₁ ≠ i₂ ∧ a i₁ % 2 = 0 ∧ a i₂ % 2 = 0 := by
  by_cases h0 : a 0 % 2 = 0 <;> by_cases h1 : a 1 % 2 = 0 <;>
    by_cases h2 : a 2 % 2 = 0 <;> by_cases h3 : a 3 % 2 = 0
  · exact ⟨0, 1, by decide, h0, h1⟩
  · exact ⟨0, 1, by decide, h0, h1⟩
  · exact ⟨0, 1, by decide, h0, h1⟩
  · exact ⟨0, 1, by decide, h0, h1⟩
  · exact ⟨0, 2, by decide, h0, h2⟩
  · exact ⟨0, 2, by decide, h0, h2⟩
  · exact ⟨0, 3, by decide, h0, h3⟩
  · exact False.elim
      (not_three_odd_of_mod_eight_four hp ha 1 2 3
        (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
  · exact ⟨1, 2, by decide, h1, h2⟩
  · exact ⟨1, 2, by decide, h1, h2⟩
  · exact ⟨1, 3, by decide, h1, h3⟩
  · exact False.elim
      (not_three_odd_of_mod_eight_four hp ha 0 2 3
        (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
  · exact ⟨2, 3, by decide, h2, h3⟩
  · exact False.elim
      (not_three_odd_of_mod_eight_four hp ha 0 1 3
        (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
  · exact False.elim
      (not_three_odd_of_mod_eight_four hp ha 0 1 2
        (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))
  · exact False.elim
      (not_three_odd_of_mod_eight_four hp ha 0 1 2
        (by decide) (by decide) (by decide) (by omega) (by omega) (by omega))

private lemma scalar_dn_mod_sixteen_twelve {p : ℤ} (hp : p % 16 = 12) {a : Fin 4 → ℤ}
    (ha : ∀ i j : Fin 4, i ≠ j → ∃ x : ℤ, a i * a j + p = x ^ 2) :
    (∀ i : Fin 4, a i % 2 = 0) ∧ (∀ i j : Fin 4, i ≠ j → a i % 4 = 0 → a j % 4 = 2) := by
  have hnot_both_zero : ∀ u v : Fin 4, u ≠ v → a u % 4 = 0 → a v % 4 ≠ 0 := by
    intro u v huv hu hv
    obtain ⟨x, hx⟩ := ha u v huv
    have hsq := sq_emod_sixteen x
    rw [← hx] at hsq
    have hprod := mul_emod_sixteen_zero_of_mod_four_zero hu hv
    omega
  have hnot_odd_two : ∀ u v : Fin 4, u ≠ v → a u % 2 = 1 → a v % 4 ≠ 2 := by
    intro u v huv hu hv
    obtain ⟨x, hx⟩ := ha u v huv
    have hsq := sq_emod_sixteen x
    rw [← hx] at hsq
    have hprod : (a u * a v) % 4 = 2 := by
      have hu4 : a u % 4 = 1 ∨ a u % 4 = 3 := by omega
      rcases hu4 with hu4 | hu4 <;> rw [Int.mul_emod, hu4, hv] <;> omega
    omega
  have hall_even : ∀ i : Fin 4, a i % 2 = 0 := by
    intro i₀
    by_contra hodd
    have hi₀ : a i₀ % 2 = 1 := by omega
    obtain ⟨i₁, i₂, h12, he1, he2⟩ := scalar_dn_mod_eight_four_exists_two_even (by omega) ha
    have h01 : i₀ ≠ i₁ := fun h ↦ hodd (h ▸ he1)
    have h02 : i₀ ≠ i₂ := fun h ↦ hodd (h ▸ he2)
    have hz1 : a i₁ % 4 = 0 := by
      have := hnot_odd_two i₀ i₁ h01 hi₀
      omega
    have hz2 : a i₂ % 4 = 0 := by
      have := hnot_odd_two i₀ i₂ h02 hi₀
      omega
    exact hnot_both_zero i₁ i₂ h12 hz1 hz2
  refine ⟨hall_even, fun i j hij hi ↦ ?_⟩
  have hj := hall_even j
  have hnz := hnot_both_zero i j hij hi
  omega

private lemma sq_emod_four_of_mod_sixteen_twelve {p x u v : ℤ}
    (hp : p % 16 = 12) (hsq : u * v + p = x ^ 2) :
    (u % 4 = 2 ∧ v % 4 = 2 → x % 4 = 0) ∧
    ((u % 4 = 0 ∧ v % 4 = 2) ∨ (u % 4 = 2 ∧ v % 4 = 0) → x % 4 = 2) := by
  have hx16 := sq_emod_sixteen x
  constructor
  · rintro ⟨hu, hv⟩
    have h1 : u = 4 * (u / 4) + 2 := by omega
    have h2 : v = 4 * (v / 4) + 2 := by omega
    have hprod : u * v = 8 * (2 * (u / 4) * (v / 4) + (u / 4) + (v / 4)) + 4 := by
      calc u * v = (4 * (u / 4) + 2) * (4 * (v / 4) + 2) := by rw [← h1, ← h2]
        _ = 8 * (2 * (u / 4) * (v / 4) + (u / 4) + (v / 4)) + 4 := by ring
    have h0 : x ^ 2 % 16 = 0 := by omega
    exact emod_four_of_sq_emod_sixteen_zero h0
  · intro hcases
    have hmul8 : (u * v) % 8 = 0 := by
      rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have h1 : u = 4 * (u / 4) := by omega
        have h2 : v = 2 * (v / 2) := by omega
        have hp' : u * v = 8 * ((u / 4) * (v / 2)) := by
          calc u * v = (4 * (u / 4)) * (2 * (v / 2)) := by rw [← h1, ← h2]
            _ = 8 * ((u / 4) * (v / 2)) := by ring
        rw [hp']
        omega
      · have h1 : u = 2 * (u / 2) := by omega
        have h2 : v = 4 * (v / 4) := by omega
        have hp' : u * v = 8 * ((u / 2) * (v / 4)) := by
          calc u * v = (2 * (u / 2)) * (4 * (v / 4)) := by rw [← h1, ← h2]
            _ = 8 * ((u / 2) * (v / 4)) := by ring
        rw [hp']
        omega
    have h4 : x ^ 2 % 16 = 4 := by omega
    exact emod_four_of_sq_emod_sixteen_four h4

private lemma scalar_dn_mod_sixteen_eight_at_most_one_even {p : ℤ} (hp : p % 16 = 8)
    {a : Fin 4 → ℤ} (ha : ∀ i j : Fin 4, i ≠ j → ∃ x : ℤ, a i * a j + p = x ^ 2)
    {i j : Fin 4} (hij : i ≠ j) (hi : a i % 2 = 0) : a j % 2 ≠ 0 := by
  intro hj
  have hnot_both_zero : ∀ u v : Fin 4, u ≠ v → a u % 4 = 0 → a v % 4 ≠ 0 := by
    intro u v huv hu hv
    obtain ⟨x, hx⟩ := ha u v huv
    have hsq := sq_emod_sixteen x
    rw [← hx] at hsq
    have hprod := mul_emod_sixteen_zero_of_mod_four_zero hu hv
    omega
  have hnot_two_odd : ∀ u v : Fin 4, u ≠ v → a u % 4 = 2 → a v % 2 = 0 := by
    intro u v huv hu
    by_contra hv
    obtain ⟨x, hx⟩ := ha u v huv
    have hsq := sq_emod_sixteen x
    rw [← hx] at hsq
    have hv4 : a v % 4 = 1 ∨ a v % 4 = 3 := by omega
    have hprod : (a u * a v) % 4 = 2 := by
      rcases hv4 with hv4 | hv4 <;> rw [Int.mul_emod, hu, hv4] <;> omega
    omega
  have hex_two : ∃ r : Fin 4, a r % 4 = 2 := by
    by_cases hi4 : a i % 4 = 0
    · have hj4 := hnot_both_zero i j hij hi4
      exact ⟨j, by omega⟩
    · exact ⟨i, by omega⟩
  obtain ⟨r, hr⟩ := hex_two
  have hall_even : ∀ u : Fin 4, a u % 2 = 0 := by
    intro u
    by_cases hur : u = r
    · subst hur
      omega
    · exact hnot_two_odd r u (Ne.symm hur) hr
  have hnot_same_mod8 : ∀ u v : Fin 4, u ≠ v →
      (a u % 8 = 2 ∧ a v % 8 = 2) ∨ (a u % 8 = 6 ∧ a v % 8 = 6) → False := by
    intro u v huv hcases
    obtain ⟨x, hx⟩ := ha u v huv
    have hsq := sq_emod_sixteen x
    rw [← hx] at hsq
    rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have h1 : a u = 8 * (a u / 8) + 2 := by omega
      have h2 : a v = 8 * (a v / 8) + 2 := by omega
      have hprod : a u * a v = 16 * (4 * (a u / 8) * (a v / 8) + (a u / 8) + (a v / 8)) + 4 := by
        calc a u * a v = (8 * (a u / 8) + 2) * (8 * (a v / 8) + 2) := by rw [← h1, ← h2]
          _ = 16 * (4 * (a u / 8) * (a v / 8) + (a u / 8) + (a v / 8)) + 4 := by ring
      omega
    · have h1 : a u = 8 * (a u / 8) + 6 := by omega
      have h2 : a v = 8 * (a v / 8) + 6 := by omega
      have hprod : a u * a v =
          16 * (4 * (a u / 8) * (a v / 8) + 3 * (a u / 8) + 3 * (a v / 8) + 2) + 4 := by
        calc a u * a v = (8 * (a u / 8) + 6) * (8 * (a v / 8) + 6) := by rw [← h1, ← h2]
          _ = 16 * (4 * (a u / 8) * (a v / 8) + 3 * (a u / 8) + 3 * (a v / 8) + 2) + 4 := by ring
      omega
  let f : Fin 4 → Fin 3 := fun u ↦
    if a u % 4 = 0 then 0 else if a u % 8 = 2 then 1 else 2
  refine not_injective_fin4_fin3 f ?_
  intro u v hf
  by_contra huv
  have hu := hall_even u
  have hv := hall_even v
  dsimp only [f] at hf
  by_cases hu4 : a u % 4 = 0
  · by_cases hv4 : a v % 4 = 0
    · exact hnot_both_zero u v huv hu4 hv4
    · simp only [hu4, hv4, ↓reduceIte] at hf
      split_ifs at hf <;> exact absurd hf (by decide)
  · by_cases hv4 : a v % 4 = 0
    · simp only [hu4, hv4, ↓reduceIte] at hf
      split_ifs at hf <;> exact absurd hf (by decide)
    · by_cases hu8 : a u % 8 = 2
      · by_cases hv8 : a v % 8 = 2
        · exact hnot_same_mod8 u v huv (Or.inl ⟨hu8, hv8⟩)
        · simp [hu4, hv4, hu8, hv8] at hf
      · by_cases hv8 : a v % 8 = 2
        · simp [hu4, hv4, hu8, hv8] at hf
        · exact hnot_same_mod8 u v huv (Or.inr ⟨by omega, by omega⟩)

/-! ### 3. Nonexistence for $(16k+12, m, 16n+12)$ with $4 \nmid m$ -/

/-- For $N = \begin{pmatrix} 16k+12 & m \\ 0 & 16n+12 \end{pmatrix}$ with $4 \nmid m$, no four
matrices in $UT_2(\mathbb{Z})$ have the upper-triangular Jordan $D(N)$-property. -/
theorem not_hasUTJordanDNProperty_sixteen_twelve_twelve {k m n : ℤ} (hm : ¬ (4 ∣ m))
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ HasUTJordanDNProperty (mkUT (16 * k + 12) m (16 * n + 12)) A := by
  intro hDN
  have ⟨ha_even, ha_one⟩ := scalar_dn_mod_sixteen_twelve (by omega)
    (fun u v huv ↦ utJordan_diag_sq_top hDN huv)
  have ⟨hd_even, hd_one⟩ := scalar_dn_mod_sixteen_twelve (by omega)
    (fun u v huv ↦ utJordan_diag_sq_bot hDN huv)
  have hm4 : m % 4 ≠ 0 := fun h ↦ hm (Int.dvd_iff_emod_eq_zero.mpr h)
  by_cases hm_odd : m % 2 = 1
  · refine not_hasUTJordanDNProperty_of_all_same_parity_odd_r hm_odd ?_ ?_ hDN
    · intro i
      have := ha_even i
      have := hd_even i
      omega
    · intro i j _
      have hm1 : (A i 0 0 * A j 0 0) % 2 = 0 := by
        rw [Int.mul_emod, ha_even i, ha_even j]
        omega
      have hm2 : (A i 1 1 * A j 1 1) % 2 = 0 := by
        rw [Int.mul_emod, hd_even i, hd_even j]
        omega
      omega
  · have hm2 : m % 4 = 2 := by omega
    let c : Fin 4 → ℤ := fun i ↦ (A i 0 0 + A i 1 1) / 2
    have hc_mul : ∀ i : Fin 4, A i 0 0 + A i 1 1 = 2 * c i := by
      intro i
      have := ha_even i
      have := hd_even i
      dsimp only [c]
      omega
    have hc_par : ∀ i : Fin 4, c i % 2 = 0 ↔ A i 0 0 % 4 = A i 1 1 % 4 := by
      intro i
      have := ha_even i
      have := hd_even i
      dsimp only [c]
      omega
    by_cases hall_c : ∀ i : Fin 4, c i % 2 = 0
    · refine not_exists_zmod2_sym_bilinear ⟨fun i ↦ A i 0 1, fun i ↦ c i / 2, ?_⟩
      intro i j hij
      obtain ⟨x, z, y, hx, hy, h01⟩ := utJordan_entries hDN hij.ne
      have hsame_i : A i 0 0 % 4 = A i 1 1 % 4 := (hc_par i).mp (hall_c i)
      have hsame_j : A j 0 0 % 4 = A j 1 1 % 4 := (hc_par j).mp (hall_c j)
      have hax := sq_emod_four_of_mod_sixteen_twelve (by omega) hx
      have hdy := sq_emod_four_of_mod_sixteen_twelve (by omega) hy
      have hxy4 : (x + y) % 4 = 0 := by
        by_cases hai0 : A i 0 0 % 4 = 0
        · have haj2 : A j 0 0 % 4 = 2 := ha_one i j hij.ne hai0
          have hx2 : x % 4 = 2 := hax.2 (Or.inl ⟨hai0, haj2⟩)
          have hy2 : y % 4 = 2 := hdy.2 (Or.inl ⟨by omega, by omega⟩)
          omega
        · have hai2 : A i 0 0 % 4 = 2 := by have := ha_even i; omega
          by_cases haj0 : A j 0 0 % 4 = 0
          · have hx2 : x % 4 = 2 := hax.2 (Or.inr ⟨hai2, haj0⟩)
            have hy2 : y % 4 = 2 := hdy.2 (Or.inr ⟨by omega, by omega⟩)
            omega
          · have haj2 : A j 0 0 % 4 = 2 := by have := ha_even j; omega
            have hx0 : x % 4 = 0 := hax.1 ⟨hai2, haj2⟩
            have hy0 : y % 4 = 0 := hdy.1 ⟨by omega, by omega⟩
            omega
      have heq : A i 0 1 * c j + A j 0 1 * c i + m = z * (x + y) := by
        rw [hc_mul i, hc_mul j] at h01
        linarith
      have hdiv4 : (z * (x + y)) % 4 = 0 := by
        rw [Int.mul_emod, hxy4]
        omega
      have hci : c i = 2 * (c i / 2) := by have := hall_c i; omega
      have hcj : c j = 2 * (c j / 2) := by have := hall_c j; omega
      have h2 : 2 * (A i 0 1 * (c j / 2) + A j 0 1 * (c i / 2)) + m = z * (x + y) := by
        calc 2 * (A i 0 1 * (c j / 2) + A j 0 1 * (c i / 2)) + m
            = A i 0 1 * (2 * (c j / 2)) + A j 0 1 * (2 * (c i / 2)) + m := by ring
          _ = A i 0 1 * c j + A j 0 1 * c i + m := by rw [← hci, ← hcj]
          _ = z * (x + y) := heq
      dsimp only
      omega
    · push Not at hall_c
      obtain ⟨i₀, hc₀⟩ := hall_c
      have hci₀ : c i₀ % 2 = 1 := by omega
      have hne₀ : A i₀ 0 0 % 4 ≠ A i₀ 1 1 % 4 := fun h ↦ hc₀ ((hc_par i₀).mpr h)
      have hex_pair : ∃ i₁ i₂ : Fin 4, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧
          A i₁ 0 0 % 4 = 2 ∧ A i₁ 1 1 % 4 = 2 ∧
          A i₂ 0 0 % 4 = 2 ∧ A i₂ 1 1 % 4 = 2 := by
        by_cases ha0 : A i₀ 0 0 % 4 = 0
        · obtain ⟨i₁, i₂, h01, h02, h12, hd1, hd2⟩ :=
            exists_two_ne_satisfying (i₀ := i₀) (P := fun u ↦ A u 1 1 % 4 = 2)
              (fun u v huv hu ↦ hd_one u v huv (by have := hd_even u; omega))
          exact ⟨i₁, i₂, h01, h02, h12, ha_one i₀ i₁ h01 ha0, hd1, ha_one i₀ i₂ h02 ha0, hd2⟩
        · have hd0 : A i₀ 1 1 % 4 = 0 := by have := ha_even i₀; have := hd_even i₀; omega
          obtain ⟨i₁, i₂, h01, h02, h12, ha1, ha2⟩ :=
            exists_two_ne_satisfying (i₀ := i₀) (P := fun u ↦ A u 0 0 % 4 = 2)
              (fun u v huv hu ↦ ha_one u v huv (by have := ha_even u; omega))
          exact ⟨i₁, i₂, h01, h02, h12, ha1, hd_one i₀ i₁ h01 hd0, ha2, hd_one i₀ i₂ h02 hd0⟩
      obtain ⟨i₁, i₂, h01, h02, h12, ha1, hd1, ha2, hd2⟩ := hex_pair
      have hc1 : c i₁ % 2 = 0 := (hc_par i₁).mpr (by omega)
      have hc2 : c i₂ % 2 = 0 := (hc_par i₂).mpr (by omega)
      have heven_b : ∀ u : Fin 4, i₀ ≠ u → c u % 2 = 0 → A u 0 1 % 2 = 0 := by
        intro u hu0 hcu
        have hpar : (A u 0 0 * A i₀ 0 0 + (16 * k + 12)) % 2 =
            (A u 1 1 * A i₀ 1 1 + (16 * n + 12)) % 2 := by
          have hm1 : (A u 0 0 * A i₀ 0 0) % 2 = 0 := by
            rw [Int.mul_emod, ha_even u, ha_even i₀]
            omega
          have hm2 : (A u 1 1 * A i₀ 1 1) % 2 = 0 := by
            rw [Int.mul_emod, hd_even u, hd_even i₀]
            omega
          omega
        have hev := utJordan_upperRight_even_of_same_diag_parity hDN (Ne.symm hu0)
          (hc_mul u) (hc_mul i₀) hpar
        have ht1 : (A u 0 1 * c i₀) % 2 = A u 0 1 % 2 := by rw [Int.mul_emod, hci₀]; omega
        have ht2 : (A i₀ 0 1 * c u) % 2 = 0 := by rw [Int.mul_emod, hcu]; omega
        omega
      have hb1 : A i₁ 0 1 % 2 = 0 := heven_b i₁ h01 hc1
      have hb2 : A i₂ 0 1 % 2 = 0 := heven_b i₂ h02 hc2
      obtain ⟨x, z, y, hx, hy, h01_12⟩ := utJordan_entries hDN h12
      have hx0 : x % 4 = 0 := (sq_emod_four_of_mod_sixteen_twelve (by omega) hx).1 ⟨ha1, ha2⟩
      have hy0 : y % 4 = 0 := (sq_emod_four_of_mod_sixteen_twelve (by omega) hy).1 ⟨hd1, hd2⟩
      have heq : A i₁ 0 1 * c i₂ + A i₂ 0 1 * c i₁ + m = z * (x + y) := by
        rw [hc_mul i₁, hc_mul i₂] at h01_12
        linarith
      have hterm1 : (A i₁ 0 1 * c i₂) % 4 = 0 := mul_emod_four_zero_of_even hb1 hc2
      have hterm2 : (A i₂ 0 1 * c i₁) % 4 = 0 := mul_emod_four_zero_of_even hb2 hc1
      have hsum4 : (x + y) % 4 = 0 := by omega
      have hrhs4 : (z * (x + y)) % 4 = 0 := by rw [Int.mul_emod, hsum4]; omega
      omega

/-- For $N = \begin{pmatrix} 16k+12 & m \\ 0 & 16n+12 \end{pmatrix}$ with $4 \nmid m$, there is
no upper-triangular Jordan $D(N)$-quadruple. -/
theorem not_isUTJordanDNMTuple_sixteen_twelve_twelve {k m n : ℤ} (hm : ¬ (4 ∣ m))
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsUTJordanDNMTuple (mkUT (16 * k + 12) m (16 * n + 12)) A :=
  fun hT ↦ not_hasUTJordanDNProperty_sixteen_twelve_twelve hm A
    ((isUTJordanDNMTuple_def _ _).mp hT).2.2

/-! ### 4. Nonexistence for $(16k+4, 2m+1, 16n+12)$ and $(16k+12, 2m+1, 16n+4)$ -/

/-- For $N = \begin{pmatrix} 16k+4 & 2m+1 \\ 0 & 16n+12 \end{pmatrix}$, no four matrices in
$UT_2(\mathbb{Z})$ have the upper-triangular Jordan $D(N)$-property. -/
theorem not_hasUTJordanDNProperty_sixteen_four_twelve_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ HasUTJordanDNProperty (mkUT (16 * k + 4) (2 * m + 1) (16 * n + 12)) A := by
  intro hDN
  have hd_even : ∀ i : Fin 4, A i 1 1 % 2 = 0 :=
    (scalar_dn_mod_sixteen_twelve (by omega)
      (fun u v huv ↦ utJordan_diag_sq_bot hDN huv)).1
  obtain ⟨i₁, i₂, h12, ha1, ha2⟩ := scalar_dn_mod_eight_four_exists_two_even (by omega)
    (fun u v huv ↦ utJordan_diag_sq_top hDN huv)
  by_cases hall : ∀ i : Fin 4, A i 0 0 % 2 = 0
  · refine not_hasUTJordanDNProperty_of_all_same_parity_odd_r (by omega) ?_ ?_ hDN
    · intro i
      have := hall i
      have := hd_even i
      omega
    · intro i j _
      have hm1 : (A i 0 0 * A j 0 0) % 2 = 0 := by rw [Int.mul_emod, hall i, hall j]; omega
      have hm2 : (A i 1 1 * A j 1 1) % 2 = 0 := by rw [Int.mul_emod, hd_even i, hd_even j]; omega
      omega
  · push Not at hall
    obtain ⟨i₀, ha0⟩ := hall
    have h01 : i₀ ≠ i₁ := fun h ↦ ha0 (h ▸ ha1)
    have h02 : i₀ ≠ i₂ := fun h ↦ ha0 (h ▸ ha2)
    have hd0 := hd_even i₀
    have hd1 := hd_even i₁
    have hd2 := hd_even i₂
    refine not_hasUTJordanDNProperty_of_odd_trace_and_two_even_trace hDN (by omega) h01 h02 h12
      (by omega) (by omega) (by omega) ?_
    have hm1 : (A i₁ 0 0 * A i₂ 0 0) % 2 = 0 := by rw [Int.mul_emod, ha1, ha2]; omega
    have hm2 : (A i₁ 1 1 * A i₂ 1 1) % 2 = 0 := by rw [Int.mul_emod, hd1, hd2]; omega
    omega

/-- For $N = \begin{pmatrix} 16k+12 & 2m+1 \\ 0 & 16n+4 \end{pmatrix}$, no four matrices in
$UT_2(\mathbb{Z})$ have the upper-triangular Jordan $D(N)$-property. -/
theorem not_hasUTJordanDNProperty_sixteen_twelve_four_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ HasUTJordanDNProperty (mkUT (16 * k + 12) (2 * m + 1) (16 * n + 4)) A :=
  fun hDN ↦ not_hasUTJordanDNProperty_sixteen_four_twelve_odd n m k
    (fun i ↦ swapDiagUT (A i)) (hasUTJordanDNProperty_swapDiag hDN)

/-- For $N = \begin{pmatrix} 16k+4 & 2m+1 \\ 0 & 16n+12 \end{pmatrix}$, there is no
upper-triangular Jordan $D(N)$-quadruple. -/
theorem not_isUTJordanDNMTuple_sixteen_four_twelve_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsUTJordanDNMTuple (mkUT (16 * k + 4) (2 * m + 1) (16 * n + 12)) A :=
  fun hT ↦ not_hasUTJordanDNProperty_sixteen_four_twelve_odd k m n A
    ((isUTJordanDNMTuple_def _ _).mp hT).2.2

/-- For $N = \begin{pmatrix} 16k+12 & 2m+1 \\ 0 & 16n+4 \end{pmatrix}$, there is no
upper-triangular Jordan $D(N)$-quadruple. -/
theorem not_isUTJordanDNMTuple_sixteen_twelve_four_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsUTJordanDNMTuple (mkUT (16 * k + 12) (2 * m + 1) (16 * n + 4)) A :=
  fun hT ↦ not_hasUTJordanDNProperty_sixteen_twelve_four_odd k m n A
    ((isUTJordanDNMTuple_def _ _).mp hT).2.2

/-! ### 5. Nonexistence for $(16k+8, 2m+1, 16n+8)$ -/

/-- For $N = \begin{pmatrix} 16k+8 & 2m+1 \\ 0 & 16n+8 \end{pmatrix}$, no four matrices in
$UT_2(\mathbb{Z})$ have the upper-triangular Jordan $D(N)$-property. -/
theorem not_hasUTJordanDNProperty_sixteen_eight_eight_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ HasUTJordanDNProperty (mkUT (16 * k + 8) (2 * m + 1) (16 * n + 8)) A := by
  intro hDN
  refine not_hasUTJordanDNProperty_of_at_most_one_even hDN (by omega) (by omega) ?_ ?_
  · intro i j hij hi
    exact scalar_dn_mod_sixteen_eight_at_most_one_even (by omega)
      (fun u v huv ↦ utJordan_diag_sq_top hDN huv) hij hi
  · intro i j hij hi
    exact scalar_dn_mod_sixteen_eight_at_most_one_even (by omega)
      (fun u v huv ↦ utJordan_diag_sq_bot hDN huv) hij hi

/-- For $N = \begin{pmatrix} 16k+8 & 2m+1 \\ 0 & 16n+8 \end{pmatrix}$, there is no
upper-triangular Jordan $D(N)$-quadruple. -/
theorem not_isUTJordanDNMTuple_sixteen_eight_eight_odd (k m n : ℤ)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ) :
    ¬ IsUTJordanDNMTuple (mkUT (16 * k + 8) (2 * m + 1) (16 * n + 8)) A :=
  fun hT ↦ not_hasUTJordanDNProperty_sixteen_eight_eight_odd k m n A
    ((isUTJordanDNMTuple_def _ _).mp hT).2.2

end Papers.arxiv_2608_29968
