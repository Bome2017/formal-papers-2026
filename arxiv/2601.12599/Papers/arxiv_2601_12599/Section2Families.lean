module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Kinyon and Desmond MacHale, "Elementary Proofs of Ring Commutativity Theorems",
arXiv:2601.12599, https://arxiv.org/abs/2601.12599 (also published in Irish Mathematical Society
Bulletin, 96, Winter 2025/26, pp. 53-62, DOI: 10.33232/BIMS.0096.53.62). Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RingTheory.Noncommutative.Commutativity.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2601_12599.Section2

import Mathlib.Tactic.Abel

/-!
# Section 2: Jacobson's Theorem for $n = 7$ and Infinite Even Families

Formalization of the remaining Section 2 results of Michael Kinyon and Desmond MacHale,
*Elementary Proofs of Ring Commutativity Theorems* (`arXiv:2601.12599`), covering $7$-potent rings
(`Thm:x7=x`), the inductive family $n = 2^i + 2^j$ with $i > j \ge 1$ (`Thm:xgen=x`), the infinite
family $n = 2^i + 2$ with $i > 1$ (`Cor:x6or10=x`, covering $n = 6, 10, 18, 34, \ldots$), and
non-degenerate intended-domain witnesses (`ZMod 2`, `ZMod 3`, `ZMod 5`, `ZMod 7`, and finite-support
sequences in `ZMod 2` having no left or two-sided multiplicative identity).

## Main declarations

- `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_seven` (`Thm:x7=x`)
- `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_two_pow_add_two_pow` (`Thm:xgen=x`)
- `Papers.arxiv_2601_12599.mul_comm_of_isNPotent_two_pow_add_two` (`Cor:x6or10=x`)
- `Papers.arxiv_2601_12599.witness_isNPotent_two_zmod2`,
  `Papers.arxiv_2601_12599.witness_isNPotent_three_zmod3`,
  `Papers.arxiv_2601_12599.witness_isNPotent_four_zmod2`,
  `Papers.arxiv_2601_12599.witness_isNPotent_five_zmod5`,
  `Papers.arxiv_2601_12599.witness_isNPotent_seven_zmod7`,
  `Papers.arxiv_2601_12599.witness_isNPotent_two_pow_add_two_pow`,
  `Papers.arxiv_2601_12599.witness_isNPotent_two_pow_add_two`,
  `Papers.arxiv_2601_12599.witness_nonUnital_isNPotent_two`

## Source correspondence

All references are to `commutativity_theorems_bims.tex`:
- Theorem  (lines 300–328): `mul_comm_of_isNPotent_seven`.
- Theorem  (lines 334–356): `mul_comm_of_isNPotent_two_pow_add_two_pow`.
- Corollary  (lines 358–364): `mul_comm_of_isNPotent_two_pow_add_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12599

open PaperLib Semigroup PaperLib.Ring

/-! ### Commutativity of 7-Potent Rings -/

section ExponentSeven

variable {R : Type*} [NonUnitalRing R]

private lemma ppow_two (x : R) : ppow x 2 = x * x := by
  simp [show (2 : ℕ+) = 1 + 1 from rfl, ppow_succ]

private lemma ppow_three (x : R) : ppow x 3 = x * x * x := by
  simp [show (3 : ℕ+) = 2 + 1 from rfl, ppow_succ, ppow_two]

private lemma ppow_four (x : R) : ppow x 4 = x * x * x * x := by
  simp [show (4 : ℕ+) = 3 + 1 from rfl, ppow_succ, ppow_three]

private lemma ppow_five (x : R) : ppow x 5 = x * x * x * x * x := by
  simp [show (5 : ℕ+) = 4 + 1 from rfl, ppow_succ, ppow_four]

private lemma ppow_six (x : R) : ppow x 6 = x * x * x * x * x * x := by
  simp [show (6 : ℕ+) = 5 + 1 from rfl, ppow_succ, ppow_five]

private lemma ppow_mul_sq_add_self (z : R) (a : ℕ+) :
    ppow z a * (z * z + z) = ppow z (a + 2) + ppow z (a + 1) := by
  calc ppow z a * (z * z + z) = ppow z a * ppow z 2 + ppow z a * ppow z 1 := by
        rw [mul_add, ppow_two, ppow_one]
    _ = ppow z (a + 2) + ppow z (a + 1) := by rw [← ppow_add, ← ppow_add]

/-- **Theorem (`Thm:x7=x`)**: every `7`-potent non-unital ring is commutative. -/
theorem mul_comm_of_isNPotent_seven [IsNPotent R 7] (x y : R) : x * y = y * x := by
  have : IsNPotent R (2 * 3 + 1) := by
    simpa only [show (2 * 3 + 1 : ℕ+) = 7 from rfl] using (inferInstance : IsNPotent R 7)
  have hcube_center : ∀ z : R, ppow z 3 ∈ NonUnitalSubring.center R := fun z ↦
    buckley_ppow_mem_center (R := R) 3 z
  have hp : ∀ z : R, ∀ k : ℕ+, ppow z (k + 6) = ppow z k := fun z k ↦ by
    rcases eq_or_lt_of_le (show (1 : ℕ+) ≤ k from k.pos) with rfl | h1k
    · simpa [show (1 + 6 : ℕ+) = 7 from rfl] using IsNPotent.ppow_eq (n := 7) z
    · have h1k_nat : 1 < (k : ℕ) := h1k
      let km : ℕ+ := ⟨(k : ℕ) - 1, Nat.sub_pos_of_lt h1k_nat⟩
      have hsplit : k + 6 = 7 + km := PNat.eq (by
        rw [PNat.add_coe, PNat.add_coe]; change (k : ℕ) + 6 = 7 + ((k : ℕ) - 1); omega)
      have h1km : 1 + km = k := PNat.eq (by
        rw [PNat.add_coe, PNat.one_coe]; change 1 + ((k : ℕ) - 1) = (k : ℕ); omega)
      calc ppow z (k + 6) = ppow z (7 + km) := by rw [hsplit]
        _ = ppow z 7 * ppow z km := ppow_add z 7 km
        _ = z * ppow z km := by rw [IsNPotent.ppow_eq (n := 7) z]
        _ = ppow z 1 * ppow z km := rfl
        _ = ppow z (1 + km) := (ppow_add z 1 km).symm
        _ = ppow z k := by rw [h1km]
  -- Step 1: `3 • (z^2 + z)` is central for all `z`.
  have h3sum_center : ∀ z : R, 3 • (z * z + z) ∈ NonUnitalSubring.center R := fun z ↦ by
    have h3_54 : 3 • (ppow z 5 + ppow z 4) ∈ NonUnitalSubring.center R := by
      have heq : 3 • (ppow z 5 + ppow z 4) = ppow (z * z + z) 3 - ppow z 6 - ppow z 3 := by
        simp only [ppow_three, ppow_four, ppow_five, ppow_six, add_mul, mul_add, mul_assoc,
          smul_add, three_nsmul]
        abel
      rw [heq]
      have h6_center : ppow z 6 ∈ NonUnitalSubring.center R := by
        rw [show (6 : ℕ+) = 3 + 3 from rfl, ppow_add]
        exact mul_mem (hcube_center z) (hcube_center z)
      exact sub_mem (sub_mem (hcube_center (z * z + z)) h6_center) (hcube_center z)
    have hmul : 3 • (z * z + z) = (3 • (ppow z 5 + ppow z 4)) * ppow z 3 := by
      rw [smul_mul_assoc, add_mul, ← ppow_add, ← ppow_add,
        show (5 + 3 : ℕ+) = 2 + 6 from rfl, hp z 2,
        show (4 + 3 : ℕ+) = 1 + 6 from rfl, hp z 1, ppow_two, ppow_one]
    rw [hmul]
    exact mul_mem h3_54 (hcube_center z)
  -- Step 2: `3 • (a * b + b * a)` is central, hence `3 • (z * z)` and `3 • z` are central.
  have h3sq_center : ∀ z : R, 3 • (z * z) ∈ NonUnitalSubring.center R := by
    have hanti : ∀ a b : R, (3 : ℤ) • (a * b + b * a) ∈ NonUnitalSubring.center R := by
      intro a b
      have hsplit : (3 : ℤ) • (a * b + b * a) =
          3 • ((a + b) * (a + b) + (a + b)) - 3 • (a * a + a) - 3 • (b * b + b) := by
        change ((3 : ℕ) : ℤ) • (a * b + b * a) = _
        rw [natCast_zsmul]
        simp only [add_mul, mul_add, smul_add, three_nsmul]
        abel
      rw [hsplit]
      exact sub_mem (sub_mem (h3sum_center (a + b)) (h3sum_center a)) (h3sum_center b)
    intro z
    have h3z := zsmul_sq_mem_center_of_anticommutator 3 hanti z
    have hcast : (3 : ℤ) • (z * z) = (3 : ℕ) • (z * z) := by
      change ((3 : ℕ) : ℤ) • (z * z) = (3 : ℕ) • (z * z)
      exact natCast_zsmul (z * z) 3
    exact hcast ▸ h3z
  have h3_center : ∀ z : R, 3 • z ∈ NonUnitalSubring.center R := fun z ↦ by
    have : 3 • z = 3 • (z * z + z) - 3 • (z * z) := by rw [smul_add]; abel
    rw [this]
    exact sub_mem (h3sum_center z) (h3sq_center z)
  -- Step 3: Expand `(z^2 + z)^7 = z^2 + z` to get `2z^5 + 2z^4 + z^2 + z ∈ Z(R)`.
  have hpoly_center : ∀ z : R,
      2 • ppow z 5 + 2 • ppow z 4 + ppow z 2 + z ∈ NonUnitalSubring.center R := fun z ↦ by
    have h2s : ppow (z * z + z) 2 = ppow z 4 + 2 • ppow z 3 + ppow z 2 := by
      simp only [ppow_two, ppow_three, ppow_four, add_mul, mul_add, mul_assoc, two_nsmul]
      abel
    have h3s : ppow (z * z + z) 3 = ppow z 6 + 3 • ppow z 5 + 3 • ppow z 4 + ppow z 3 := by
      rw [show (3 : ℕ+) = 2 + 1 from rfl, ppow_succ, h2s, add_mul, add_mul, smul_mul_assoc,
        ppow_mul_sq_add_self z 4, ppow_mul_sq_add_self z 3, ppow_mul_sq_add_self z 2,
        show (4 + 2 : ℕ+) = 6 from rfl,
        show (4 + 1 : ℕ+) = 5 from rfl, show (3 + 2 : ℕ+) = 5 from rfl,
        show (3 + 1 : ℕ+) = 4 from rfl, show (2 + 2 : ℕ+) = 4 from rfl,
        show (2 + 1 : ℕ+) = 3 from rfl, smul_add, two_nsmul, three_nsmul]
      abel
    have h4s : ppow (z * z + z) 4 =
        ppow z 2 + 4 • ppow z 1 + 6 • ppow z 6 + 4 • ppow z 5 + ppow z 4 := by
      rw [show (4 : ℕ+) = 3 + 1 from rfl, ppow_succ, h3s, add_mul, add_mul, add_mul,
        smul_mul_assoc, smul_mul_assoc, ppow_mul_sq_add_self z 6, ppow_mul_sq_add_self z 5,
        ppow_mul_sq_add_self z 4, ppow_mul_sq_add_self z 3,
        show (6 + 2 : ℕ+) = 2 + 6 from rfl, hp z 2,
        show (6 + 1 : ℕ+) = 1 + 6 from rfl, hp z 1,
        show (5 + 2 : ℕ+) = 1 + 6 from rfl, hp z 1,
        show (5 + 1 : ℕ+) = 6 from rfl, show (4 + 2 : ℕ+) = 6 from rfl,
        show (4 + 1 : ℕ+) = 5 from rfl, show (3 + 2 : ℕ+) = 5 from rfl,
        show (3 + 1 : ℕ+) = 4 from rfl]
      have : ∀ (a b c d e : R),
          (a + b) + 3 • (b + c) + 3 • (c + d) + (d + e) = a + 4 • b + 6 • c + 4 • d + e := by
        intro a b c d e
        simp only [smul_add, show (4 : ℕ) = 1 + 3 from rfl, show (6 : ℕ) = 3 + 3 from rfl,
          add_nsmul, one_nsmul]
        abel
      exact this (ppow z 2) (ppow z 1) (ppow z 6) (ppow z 5) (ppow z 4)
    have h5s : ppow (z * z + z) 5 =
        ppow z 4 + 5 • ppow z 3 + 10 • ppow z 2 + 10 • ppow z 1 + 5 • ppow z 6 + ppow z 5 := by
      rw [show (5 : ℕ+) = 4 + 1 from rfl, ppow_succ, h4s, add_mul, add_mul, add_mul, add_mul,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        ppow_mul_sq_add_self z 2, ppow_mul_sq_add_self z 1, ppow_mul_sq_add_self z 6,
        ppow_mul_sq_add_self z 5, ppow_mul_sq_add_self z 4,
        show (6 + 2 : ℕ+) = 2 + 6 from rfl, hp z 2,
        show (6 + 1 : ℕ+) = 1 + 6 from rfl, hp z 1,
        show (5 + 2 : ℕ+) = 1 + 6 from rfl, hp z 1,
        show (5 + 1 : ℕ+) = 6 from rfl, show (4 + 2 : ℕ+) = 6 from rfl,
        show (4 + 1 : ℕ+) = 5 from rfl, show (2 + 2 : ℕ+) = 4 from rfl,
        show (2 + 1 : ℕ+) = 3 from rfl, show (1 + 2 : ℕ+) = 3 from rfl,
        show (1 + 1 : ℕ+) = 2 from rfl]
      have : ∀ (a b c d e f : R),
          (a + b) + 4 • (b + c) + 6 • (c + d) + 4 • (d + e) + (e + f) =
            a + 5 • b + 10 • c + 10 • d + 5 • e + f := by
        intro a b c d e f
        simp only [smul_add, show (5 : ℕ) = 1 + 4 from rfl, show (10 : ℕ) = 4 + 6 from rfl,
          add_nsmul, one_nsmul]
        abel
      exact this (ppow z 4) (ppow z 3) (ppow z 2) (ppow z 1) (ppow z 6) (ppow z 5)
    have h6s : ppow (z * z + z) 6 =
        ppow z 6 + 6 • ppow z 5 + 15 • ppow z 4 + 20 • ppow z 3 + 15 • ppow z 2 +
          6 • ppow z 1 + ppow z 6 := by
      rw [show (6 : ℕ+) = 5 + 1 from rfl, ppow_succ, h5s, add_mul, add_mul, add_mul, add_mul,
        add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        ppow_mul_sq_add_self z 4, ppow_mul_sq_add_self z 3, ppow_mul_sq_add_self z 2,
        ppow_mul_sq_add_self z 1, ppow_mul_sq_add_self z 6, ppow_mul_sq_add_self z 5,
        show (6 + 2 : ℕ+) = 2 + 6 from rfl, hp z 2,
        show (6 + 1 : ℕ+) = 1 + 6 from rfl, hp z 1,
        show (5 + 2 : ℕ+) = 1 + 6 from rfl, hp z 1,
        show (5 + 1 : ℕ+) = 6 from rfl, show (4 + 2 : ℕ+) = 6 from rfl,
        show (4 + 1 : ℕ+) = 5 from rfl, show (3 + 2 : ℕ+) = 5 from rfl,
        show (3 + 1 : ℕ+) = 4 from rfl, show (2 + 2 : ℕ+) = 4 from rfl,
        show (2 + 1 : ℕ+) = 3 from rfl, show (1 + 2 : ℕ+) = 3 from rfl,
        show (1 + 1 : ℕ+) = 2 from rfl]
      have : ∀ (a b c d e f : R),
          (a + b) + 5 • (b + c) + 10 • (c + d) + 10 • (d + e) + 5 • (e + f) + (f + a) =
            a + 6 • b + 15 • c + 20 • d + 15 • e + 6 • f + a := by
        intro a b c d e f
        simp only [smul_add, show (6 : ℕ) = 1 + 5 from rfl, show (15 : ℕ) = 5 + 10 from rfl,
          show (20 : ℕ) = 10 + 10 from rfl, add_nsmul, one_nsmul]
        abel
      exact this (ppow z 6) (ppow z 5) (ppow z 4) (ppow z 3) (ppow z 2) (ppow z 1)
    have h7s : ppow (z * z + z) 7 =
        ppow z 2 + 7 • z + 21 • ppow z 6 + 35 • ppow z 5 + 35 • ppow z 4 +
          21 • ppow z 3 + 7 • ppow z 2 + z := by
      rw [show (7 : ℕ+) = 6 + 1 from rfl, ppow_succ, h6s, add_mul, add_mul, add_mul, add_mul,
        add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, ppow_mul_sq_add_self z 6, ppow_mul_sq_add_self z 5,
        ppow_mul_sq_add_self z 4, ppow_mul_sq_add_self z 3, ppow_mul_sq_add_self z 2,
        ppow_mul_sq_add_self z 1,
        show (6 + 2 : ℕ+) = 2 + 6 from rfl, hp z 2,
        show (6 + 1 : ℕ+) = 1 + 6 from rfl, hp z 1,
        show (5 + 2 : ℕ+) = 1 + 6 from rfl, hp z 1,
        show (5 + 1 : ℕ+) = 6 from rfl, show (4 + 2 : ℕ+) = 6 from rfl,
        show (4 + 1 : ℕ+) = 5 from rfl, show (3 + 2 : ℕ+) = 5 from rfl,
        show (3 + 1 : ℕ+) = 4 from rfl, show (2 + 2 : ℕ+) = 4 from rfl,
        show (2 + 1 : ℕ+) = 3 from rfl, show (1 + 2 : ℕ+) = 3 from rfl,
        show (1 + 1 : ℕ+) = 2 from rfl, ppow_one]
      have : ∀ (p1 p2 p3 p4 p5 p6 : R),
          (p2 + p1) + 6 • (p1 + p6) + 15 • (p6 + p5) + 20 • (p5 + p4) + 15 • (p4 + p3) +
            6 • (p3 + p2) + (p2 + p1) =
            p2 + 7 • p1 + 21 • p6 + 35 • p5 + 35 • p4 + 21 • p3 + 7 • p2 + p1 := by
        intro p1 p2 p3 p4 p5 p6
        simp only [smul_add, show (7 : ℕ) = 1 + 6 from rfl, show (21 : ℕ) = 6 + 15 from rfl,
          show (35 : ℕ) = 15 + 20 from rfl, add_nsmul, one_nsmul]
        abel
      exact this z (ppow z 2) (ppow z 3) (ppow z 4) (ppow z 5) (ppow z 6)
    have hrel : 2 • ppow z 5 + 2 • ppow z 4 + ppow z 2 + z =
        -(3 • (2 • z + 7 • ppow z 6 + 11 • ppow z 5 + 11 • ppow z 4 + 7 • ppow z 3 +
          2 • ppow z 2)) := by
      have hz7 : z * z + z = ppow (z * z + z) 7 := (IsNPotent.ppow_eq (n := 7) (z * z + z)).symm
      rw [h7s, ← ppow_two] at hz7
      have h0 : 0 = 7 • z + 21 • ppow z 6 + 35 • ppow z 5 + 35 • ppow z 4 +
          21 • ppow z 3 + 7 • ppow z 2 := by
        have h' : (ppow z 2 + z) + 0 = (ppow z 2 + z) +
            (7 • z + 21 • ppow z 6 + 35 • ppow z 5 + 35 • ppow z 4 +
              21 • ppow z 3 + 7 • ppow z 2) := by
          rw [add_zero]
          calc ppow z 2 + z = _ := hz7
            _ = (ppow z 2 + z) + (7 • z + 21 • ppow z 6 + 35 • ppow z 5 + 35 • ppow z 4 +
                  21 • ppow z 3 + 7 • ppow z 2) := by abel
        exact add_left_cancel h'
      have hsplit : 3 • (2 • z + 7 • ppow z 6 + 11 • ppow z 5 + 11 • ppow z 4 + 7 • ppow z 3 +
          2 • ppow z 2) + (2 • ppow z 5 + 2 • ppow z 4 + ppow z 2 + z) = 0 := by
        have hs : 3 • (2 • z + 7 • ppow z 6 + 11 • ppow z 5 + 11 • ppow z 4 + 7 • ppow z 3 +
            2 • ppow z 2) + (2 • ppow z 5 + 2 • ppow z 4 + ppow z 2 + z) =
            7 • z + 21 • ppow z 6 + 35 • ppow z 5 + 35 • ppow z 4 +
              21 • ppow z 3 + 7 • ppow z 2 := by
          simp only [smul_add, ← mul_nsmul]
          have : ∀ (a b c d e f : R),
              (6 • a + 21 • b + 33 • c + 33 • d + 21 • e + 6 • f) +
                (2 • c + 2 • d + f + a) =
                7 • a + 21 • b + 35 • c + 35 • d + 21 • e + 7 • f := fun a b c d e f ↦ by
            simp only [show (7 : ℕ) = 6 + 1 from rfl, show (35 : ℕ) = 33 + 2 from rfl,
              add_nsmul, one_nsmul]
            abel
          exact this z (ppow z 6) (ppow z 5) (ppow z 4) (ppow z 3) (ppow z 2)
        rw [hs, ← h0]
      exact eq_neg_of_add_eq_zero_right hsplit
    rw [hrel]
    exact neg_mem (h3_center _)
  -- Step 4: Replace `x` with `-x` and add to get `4x^4 + 2x^2 ∈ Z(R)`, then `x^4 - x^2 ∈ Z(R)`.
  have hneg_even : ∀ n : ℕ+, Even (n : ℕ) → ppow (-x) n = ppow x n := fun n hn ↦
    ppow_neg_of_even x hn
  have hneg_odd5 : ppow (-x) 5 = -ppow x 5 := by
    rw [show (5 : ℕ+) = 4 + 1 from rfl, ppow_succ, hneg_even 4 ⟨2, rfl⟩, mul_neg, ← ppow_succ]
  have h42_center : 4 • ppow x 4 + 2 • ppow x 2 ∈ NonUnitalSubring.center R := by
    have hadd : 4 • ppow x 4 + 2 • ppow x 2 =
        (2 • ppow x 5 + 2 • ppow x 4 + ppow x 2 + x) +
          (2 • ppow (-x) 5 + 2 • ppow (-x) 4 + ppow (-x) 2 + (-x)) := by
      rw [hneg_odd5, hneg_even 4 ⟨2, rfl⟩, hneg_even 2 ⟨1, rfl⟩, smul_neg]
      have : ∀ a b c d : R,
          4 • b + 2 • c = (2 • a + 2 • b + c + d) + (-(2 • a) + 2 • b + c + -d) := fun a b c d ↦ by
        simp only [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul]; abel
      exact this (ppow x 5) (ppow x 4) (ppow x 2) x
    rw [hadd]
    exact add_mem (hpoly_center x) (hpoly_center (-x))
  have h4sub2_center : ppow x 4 - ppow x 2 ∈ NonUnitalSubring.center R := by
    have heq : ppow x 4 - ppow x 2 =
        (4 • ppow x 4 + 2 • ppow x 2) - 3 • (ppow x 4 + ppow x 2) := by
      simp only [smul_add, show (4 : ℕ) = 3 + 1 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
        add_nsmul, one_nsmul]
      abel
    rw [heq]
    exact sub_mem h42_center (h3_center _)
  -- Step 5: `(x^4 - x^2)^2 + 2(x^3)^2 = x^8 + x^4 = x^2 + x^4 ∈ Z(R)`, hence `2x^2, x^2, x ∈ Z(R)`.
  have h2add4_center : ppow x 2 + ppow x 4 ∈ NonUnitalSubring.center R := by
    have heq : ppow x 2 + ppow x 4 =
        (ppow x 4 - ppow x 2) * (ppow x 4 - ppow x 2) + 2 • (ppow x 3 * ppow x 3) := by
      rw [sub_mul, mul_sub, mul_sub, ← ppow_add, ← ppow_add, ← ppow_add, ← ppow_add, ← ppow_add,
        show (4 + 4 : ℕ+) = 2 + 6 from rfl, hp x 2,
        show (4 + 2 : ℕ+) = 6 from rfl, show (2 + 4 : ℕ+) = 6 from rfl,
        show (3 + 3 : ℕ+) = 6 from rfl, show (2 + 2 : ℕ+) = 4 from rfl, two_nsmul]
      abel
    rw [heq]
    have h6_center : ppow x 3 * ppow x 3 ∈ NonUnitalSubring.center R :=
      mul_mem (hcube_center x) (hcube_center x)
    exact add_mem (mul_mem h4sub2_center h4sub2_center) (nsmul_mem h6_center 2)
  have h2sq_center : 2 • ppow x 2 ∈ NonUnitalSubring.center R := by
    have heq : 2 • ppow x 2 = (ppow x 2 + ppow x 4) - (ppow x 4 - ppow x 2) := by
      rw [two_nsmul]; abel
    rw [heq]
    exact sub_mem h2add4_center h4sub2_center
  have hsq_center : ppow x 2 ∈ NonUnitalSubring.center R := by
    have heq : ppow x 2 = 3 • (x * x) - 2 • ppow x 2 := by
      rw [← ppow_two, show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul]; abel
    rw [heq]
    exact sub_mem (h3sq_center x) h2sq_center
  have hx_center : x ∈ NonUnitalSubring.center R := by
    have heq : x = ppow x 2 * ppow x 2 * ppow x 3 := by
      rw [← ppow_add, ← ppow_add, show (2 + 2 + 3 : ℕ+) = 7 from rfl, IsNPotent.ppow_eq (n := 7) x]
    rw [heq]
    exact mul_mem (mul_mem hsq_center hsq_center) (hcube_center x)
  exact (NonUnitalSubring.mem_center_iff.mp hx_center y).symm

end ExponentSeven

/-! ### Infinite Even Families `2^i + 2^j` and `2^i + 2` -/

section InfiniteEvenFamilies

/-- **Theorem (`Thm:xgen=x`)**: let $j \ge 1$ be an integer and assume that every
$2^{j+1}$-potent non-unital ring is commutative. Let $i > j$ and let $R$ be a
$(2^i + 2^j)$-potent non-unital ring. Then $R$ is commutative. -/
theorem mul_comm_of_isNPotent_two_pow_add_two_pow.{u} {j i : ℕ} (hj : 1 ≤ j) (hij : j < i)
    (hcomm : ∀ (S : Type u) [NonUnitalRing S]
      [IsNPotent S (⟨2 ^ (j + 1), Nat.two_pow_pos (j + 1)⟩ : ℕ+)],
      ∀ a b : S, a * b = b * a)
    {R : Type u} [NonUnitalRing R]
    [IsNPotent R (⟨2 ^ i + 2 ^ j, Nat.add_pos_left (Nat.two_pow_pos i) _⟩ : ℕ+)]
    (x y : R) : x * y = y * x := by
  let n : ℕ+ := ⟨2 ^ i + 2 ^ j, Nat.add_pos_left (Nat.two_pow_pos i) _⟩
  let pi : ℕ+ := ⟨2 ^ i, Nat.two_pow_pos i⟩
  let pj : ℕ+ := ⟨2 ^ j, Nat.two_pow_pos j⟩
  let pi1 : ℕ+ := ⟨2 ^ (i + 1), Nat.two_pow_pos (i + 1)⟩
  let pj1 : ℕ+ := ⟨2 ^ (j + 1), Nat.two_pow_pos (j + 1)⟩
  have hneven : Even (n : ℕ) := by
    change Even (2 ^ i + 2 ^ j)
    have hi : 1 ≤ i := by omega
    exact (Even.pow_of_ne_zero even_two (by omega)).add (Even.pow_of_ne_zero even_two (by omega))
  have h2 : ∀ z : R, 2 • z = 0 := IsNPotent.two_nsmul_eq_zero_of_even (n := n) hneven
  have hneg_eq : ∀ z : R, -z = z := IsNPotent.neg_eq_self_of_even (n := n) hneven
  have hpow_j1 : ∀ z : R, ppow z pj1 = z := by
    intro z
    have hcomm_z : (z * z) * z = z * (z * z) := by simp only [mul_assoc]
    have hni : n = pi + pj := PNat.eq (by rw [PNat.add_coe]; rfl)
    have hsq_p : ∀ m : ℕ,
        ppow (z * z) (⟨2 ^ m, Nat.two_pow_pos m⟩ : ℕ+) =
          ppow z (⟨2 ^ (m + 1), Nat.two_pow_pos (m + 1)⟩ : ℕ+) := fun m ↦ by
      let pm : ℕ+ := ⟨2 ^ m, Nat.two_pow_pos m⟩
      let pm1 : ℕ+ := ⟨2 ^ (m + 1), Nat.two_pow_pos (m + 1)⟩
      have hm : 2 * pm = pm1 := PNat.eq (by
        rw [PNat.mul_coe]; change 2 * 2 ^ m = 2 ^ (m + 1); rw [pow_succ'])
      calc ppow (z * z) pm = ppow (ppow z 2) pm := by rw [ppow_two]
        _ = ppow z (2 * pm) := (ppow_mul z 2 pm).symm
        _ = ppow z pm1 := by rw [hm]
    have hstep1 : z * z + z =
        z * z + ppow z (pj + 1) + ppow z (pi + 1) + z := by
      have h0 : z * z + z = ppow (z * z + z) n := (IsNPotent.ppow_eq (n := n) (z * z + z)).symm
      have h_i : ppow (z * z + z) pi = ppow z pi1 + ppow z pi := by
        simpa only [hsq_p i] using add_ppow_two_pow_of_two_nsmul_eq_zero h2 hcomm_z i
      have h_j : ppow (z * z + z) pj = ppow z pj1 + ppow z pj := by
        simpa only [hsq_p j] using add_ppow_two_pow_of_two_nsmul_eq_zero h2 hcomm_z j
      rw [hni, ppow_add, h_i, h_j, add_mul, mul_add, mul_add,
        ← ppow_add, ← ppow_add, ← ppow_add, ← ppow_add] at h0
      have e1 : pi1 + pj1 = n + n := PNat.eq (by
        rw [PNat.add_coe, PNat.add_coe]
        change 2 ^ (i + 1) + 2 ^ (j + 1) = (2 ^ i + 2 ^ j) + (2 ^ i + 2 ^ j)
        rw [pow_succ, pow_succ]; omega)
      have e2 : pi1 + pj = n + pi := PNat.eq (by
        rw [PNat.add_coe, PNat.add_coe]
        change 2 ^ (i + 1) + 2 ^ j = (2 ^ i + 2 ^ j) + 2 ^ i
        rw [pow_succ]; omega)
      have e3 : pi + pj1 = n + pj := PNat.eq (by
        rw [PNat.add_coe, PNat.add_coe]
        change 2 ^ i + 2 ^ (j + 1) = (2 ^ i + 2 ^ j) + 2 ^ j
        rw [pow_succ]; omega)
      have hnn : ppow z (n + n) = z * z := by
        rw [ppow_add, IsNPotent.ppow_eq (n := n) z]
      have hnpi : ppow z (n + pi) = ppow z (pi + 1) := by
        calc ppow z (n + pi) = ppow z n * ppow z pi := ppow_add z n pi
          _ = ppow z 1 * ppow z pi := by rw [IsNPotent.ppow_eq (n := n) z, ppow_one]
          _ = ppow z (1 + pi) := (ppow_add z 1 pi).symm
          _ = ppow z (pi + 1) := by rw [add_comm]
      have hnpj : ppow z (n + pj) = ppow z (pj + 1) := by
        calc ppow z (n + pj) = ppow z n * ppow z pj := ppow_add z n pj
          _ = ppow z 1 * ppow z pj := by rw [IsNPotent.ppow_eq (n := n) z, ppow_one]
          _ = ppow z (1 + pj) := (ppow_add z 1 pj).symm
          _ = ppow z (pj + 1) := by rw [add_comm]
      rw [e1, e2, e3, ← hni, hnn, hnpi, hnpj, IsNPotent.ppow_eq (n := n) z] at h0
      calc z * z + z = z * z + ppow z (pi + 1) + (ppow z (pj + 1) + z) := h0
        _ = z * z + ppow z (pj + 1) + ppow z (pi + 1) + z := by abel
    have hsum0 : ppow z (pj + 1) + ppow z (pi + 1) = 0 := by
      have h1 : (z * z + z) + (ppow z (pj + 1) + ppow z (pi + 1)) = (z * z + z) + 0 := by
        rw [add_zero]
        calc (z * z + z) + (ppow z (pj + 1) + ppow z (pi + 1))
            = z * z + ppow z (pj + 1) + ppow z (pi + 1) + z := by abel
          _ = z * z + z := hstep1.symm
      exact add_left_cancel h1
    have heq_p : ppow z (pi + 1) = ppow z (pj + 1) := by
      calc ppow z (pi + 1) = -(ppow z (pj + 1)) := eq_neg_of_add_eq_zero_right hsum0
        _ = ppow z (pj + 1) := hneg_eq _
    have h2j_gt1 : 1 < 2 ^ j := by
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    let pjm : ℕ+ := ⟨2 ^ j - 1, Nat.sub_pos_of_lt h2j_gt1⟩
    have hn_split : n = (pi + 1) + pjm := PNat.eq (by
      rw [PNat.add_coe, PNat.add_coe, PNat.one_coe]
      change 2 ^ i + 2 ^ j = (2 ^ i + 1) + (2 ^ j - 1); omega)
    have hj1_split : (pj + 1) + pjm = pj1 := PNat.eq (by
      rw [PNat.add_coe, PNat.add_coe, PNat.one_coe]
      change (2 ^ j + 1) + (2 ^ j - 1) = 2 ^ (j + 1); rw [pow_succ]; omega)
    calc ppow z pj1 = ppow z ((pj + 1) + pjm) := by rw [hj1_split]
      _ = ppow z (pj + 1) * ppow z pjm := ppow_add z (pj + 1) pjm
      _ = ppow z (pi + 1) * ppow z pjm := by rw [heq_p]
      _ = ppow z ((pi + 1) + pjm) := (ppow_add z (pi + 1) pjm).symm
      _ = ppow z n := by rw [← hn_split]
      _ = z := IsNPotent.ppow_eq (n := n) z
  have h1lt_j1 : (1 : ℕ+) < pj1 := by
    change 1 < 2 ^ (j + 1)
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : IsNPotent R pj1 := ⟨h1lt_j1, hpow_j1⟩
  exact hcomm R x y

/-- **Corollary (`Cor:x6or10=x`)**: for every integer $i > 1$, every $(2^i + 2)$-potent non-unital
ring is commutative (covering $n = 6, 10, 18, 34, \ldots$). -/
theorem mul_comm_of_isNPotent_two_pow_add_two {i : ℕ} (hi : 1 < i) {R : Type*} [NonUnitalRing R]
    [IsNPotent R (⟨2 ^ i + 2, Nat.add_pos_right _ (by norm_num)⟩ : ℕ+)] (x y : R) :
    x * y = y * x := by
  have : IsNPotent R (⟨2 ^ i + 2 ^ 1, Nat.add_pos_left (Nat.two_pow_pos i) _⟩ : ℕ+) := by
    simpa only [pow_one] using
      (inferInstance : IsNPotent R (⟨2 ^ i + 2, Nat.add_pos_right _ (by norm_num)⟩ : ℕ+))
  refine mul_comm_of_isNPotent_two_pow_add_two_pow (j := 1) le_rfl hi (fun S _ _ a b ↦ ?_) x y
  let p4 : ℕ+ := ⟨2 ^ (1 + 1), Nat.two_pow_pos (1 + 1)⟩
  have h4eq : p4 = (4 : ℕ+) := PNat.eq (by change 2 ^ (1 + 1) = 4; decide)
  have : IsNPotent S 4 := h4eq ▸ (inferInstance : IsNPotent S p4)
  exact mul_comm_of_isNPotent_four a b

end InfiniteEvenFamilies

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- `ZMod 2` is a nontrivial `2`-potent ring. -/
theorem witness_isNPotent_two_zmod2 : Nontrivial (ZMod 2) ∧ IsNPotent (ZMod 2) 2 := by
  refine ⟨⟨0, 1, by decide⟩, ⟨by decide, fun x ↦ ?_⟩⟩
  rw [ppow_eq_pow]
  exact (by decide : ∀ a : ZMod 2, a ^ 2 = a) x

/-- `ZMod 3` is a nontrivial `3`-potent ring. -/
theorem witness_isNPotent_three_zmod3 : Nontrivial (ZMod 3) ∧ IsNPotent (ZMod 3) 3 := by
  refine ⟨⟨0, 1, by decide⟩, ⟨by decide, fun x ↦ ?_⟩⟩
  rw [ppow_eq_pow]
  exact (by decide : ∀ a : ZMod 3, a ^ 3 = a) x

/-- `ZMod 2` is a nontrivial `4`-potent ring. -/
theorem witness_isNPotent_four_zmod2 : Nontrivial (ZMod 2) ∧ IsNPotent (ZMod 2) 4 := by
  refine ⟨⟨0, 1, by decide⟩, ⟨by decide, fun x ↦ ?_⟩⟩
  rw [ppow_eq_pow]
  exact (by decide : ∀ a : ZMod 2, a ^ 4 = a) x

/-- `ZMod 5` is a nontrivial `5`-potent ring. -/
theorem witness_isNPotent_five_zmod5 : Nontrivial (ZMod 5) ∧ IsNPotent (ZMod 5) 5 := by
  refine ⟨⟨0, 1, by decide⟩, ⟨by decide, fun x ↦ ?_⟩⟩
  rw [ppow_eq_pow]
  exact (by decide : ∀ a : ZMod 5, a ^ 5 = a) x

/-- `ZMod 7` is a nontrivial `7`-potent ring. -/
theorem witness_isNPotent_seven_zmod7 : Nontrivial (ZMod 7) ∧ IsNPotent (ZMod 7) 7 := by
  refine ⟨⟨0, 1, by decide⟩, ⟨by decide, fun x ↦ ?_⟩⟩
  rw [ppow_eq_pow]
  exact (by decide : ∀ a : ZMod 7, a ^ 7 = a) x

/-- `ZMod 2` is a nontrivial `(2^i + 2^j)`-potent ring for all `1 ≤ j < i`. -/
theorem witness_isNPotent_two_pow_add_two_pow {j i : ℕ} (hj : 1 ≤ j) (hij : j < i) :
    Nontrivial (ZMod 2) ∧
      IsNPotent (ZMod 2) (⟨2 ^ i + 2 ^ j, Nat.add_pos_left (Nat.two_pow_pos i) _⟩ : ℕ+) := by
  let n : ℕ+ := ⟨2 ^ i + 2 ^ j, Nat.add_pos_left (Nat.two_pow_pos i) _⟩
  refine ⟨⟨0, 1, by decide⟩, ⟨?_, fun x ↦ ?_⟩⟩
  · change 1 < 2 ^ i + 2 ^ j
    have h2j : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    have h2i : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  · have hpow2 : ∀ (m : ℕ), 1 ≤ m → ∀ a : ZMod 2, a ^ (2 ^ m) = a := by
      intro m hm a
      induction m with
      | zero => omega
      | succ m ih =>
        rcases m with _ | m
        · exact (by decide : ∀ z : ZMod 2, z ^ (2 ^ 1) = z) a
        · rw [pow_succ, pow_mul, ih (Nat.succ_pos m)]
          exact (by decide : ∀ z : ZMod 2, z ^ 2 = z) a
    have hn : ppow x n = x ^ (2 ^ i + 2 ^ j) := ppow_eq_pow x n
    change ppow x n = x
    rw [hn, pow_add, hpow2 i (by omega) x, hpow2 j hj x]
    exact (by decide : ∀ z : ZMod 2, z * z = z) x

/-- `ZMod 2` is a nontrivial `(2^i + 2)`-potent ring for all `i > 1`. -/
theorem witness_isNPotent_two_pow_add_two {i : ℕ} (hi : 1 < i) :
    Nontrivial (ZMod 2) ∧
      IsNPotent (ZMod 2) (⟨2 ^ i + 2, Nat.add_pos_right _ (by norm_num)⟩ : ℕ+) := by
  have h := witness_isNPotent_two_pow_add_two_pow (j := 1) le_rfl hi
  have heq : (⟨2 ^ i + 2 ^ 1, Nat.add_pos_left (Nat.two_pow_pos i) _⟩ : ℕ+) =
      ⟨2 ^ i + 2, Nat.add_pos_right _ (by norm_num)⟩ :=
    PNat.eq (by simp)
  exact heq ▸ h

/-- The finite-support direct sum inside `ℕ → ZMod 2` is a genuinely non-unital, nontrivial
`2`-potent ring having no left (or two-sided) multiplicative identity, witnessing that Section 2
theorems apply strictly beyond unital rings. -/
theorem witness_nonUnital_isNPotent_two :
    ∃ (S : NonUnitalSubring (ℕ → ZMod 2)),
      Nontrivial S ∧ (¬ ∃ e : S, ∀ x : S, e * x = x) ∧ IsNPotent S 2 := by
  let S : NonUnitalSubring (ℕ → ZMod 2) :=
    { carrier := { f | Set.Finite (Function.support f) }
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg ↦ (hf.union hg).subset (Function.support_add f g)
      neg_mem' := fun {f} hf ↦ by simpa [Function.support_neg] using hf
      mul_mem' := fun {f g} hf _ ↦ hf.subset (fun n hn ↦ by
        simp only [Function.mem_support, Pi.mul_apply, ne_eq] at hn ⊢
        intro h0; exact hn (by rw [h0, zero_mul])) }
  refine ⟨S, ?_, ?_, ⟨by decide, fun x ↦ ?_⟩⟩
  · refine ⟨⟨0, by simp [S]⟩, ⟨fun n ↦ if n = 0 then 1 else 0,
      (Set.finite_singleton 0).subset (fun n hn ↦ by simpa using hn)⟩, ?_⟩
    intro h
    have h0 := congrArg (fun u ↦ u.1 0) h
    simp at h0
  · rintro ⟨e, he⟩
    obtain ⟨n, hn⟩ := Set.Infinite.exists_notMem_finite Set.infinite_univ e.2
    have hn0 : e.1 n = 0 := Classical.not_not.mp (by simpa [Function.mem_support] using hn)
    let δ : S := ⟨fun k ↦ if k = n then 1 else 0,
      (Set.finite_singleton n).subset (fun k hk ↦ by simpa using hk)⟩
    have hmul := congrArg (fun u ↦ u.1 n) (he δ)
    change e.1 n * δ.1 n = δ.1 n at hmul
    simp [δ, hn0] at hmul
  · ext n
    change x.1 n * x.1 n = x.1 n
    exact (by decide : ∀ a : ZMod 2, a * a = a) (x.1 n)

end Witnesses

end Papers.arxiv_2601_12599
