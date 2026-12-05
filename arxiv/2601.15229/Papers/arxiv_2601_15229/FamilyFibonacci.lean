module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Franz Lemmermeyer, "Vieta jumping and small norms in quadratic number fields", arXiv:2601.15229
(v1, 2026-01-21, vieta-buq.tex), https://arxiv.org/abs/2601.15229. Original paper copyright (c)
2026 Franz Lemmermeyer, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Int.Fib.Basic
public import Papers.arxiv_2601_15229.Basic
public import Papers.arxiv_2601_15229.FamilyEquations
import Mathlib.Tactic

/-!
# Fibonacci Quotients and Conics in Section 2

Formalization under standard Lean axioms of the Fibonacci quotient proposition, Figure 3, and
related conics $x^2 - 3 x y + y^2 = 1$ and $x^2 + 12 x y + y^2 = 4$ in Section 2 of Franz
Lemmermeyer, *Vieta jumping and small norms in quadratic number fields* (`arXiv:2601.15229v1`,
`vieta-buq.tex`, lines 400–468).

## Main declarations

- `Papers.arxiv_2601_15229.thpqSeq_three_eq_int_fib`,
  `Papers.arxiv_2601_15229.prop_fib_vieta_quotient_eq_one_int`,
  `Papers.arxiv_2601_15229.prop_fib_vieta_quotient_eq_one`,
  `Papers.arxiv_2601_15229.prop_fib_vieta_iff`,
  `Papers.arxiv_2601_15229.prop_fib_vieta_nat_iff`,
  `Papers.arxiv_2601_15229.prop_fib_vieta_one_one_not_pos_index`,
  `Papers.arxiv_2601_15229.fib_vieta_chain_steps`: identification of `thpqSeq 3` with
  `Int.fib`, classification of positive integers with $(3 x y - 1) \mid (x^2 + y^2)$, and the
  $(1, 1)$ indexing witness.
- `Papers.arxiv_2601_15229.int_fib_even_mul_add_four`,
  `Papers.arxiv_2601_15229.vietaConic_three_one_int_fib`,
  `Papers.arxiv_2601_15229.vietaConic_three_one_iff`,
  `Papers.arxiv_2601_15229.vietaConic_three_one_nat_iff`,
  `Papers.arxiv_2601_15229.vietaConic_three_one_chain_steps`,
  `Papers.arxiv_2601_15229.prop_fib_vieta_neg_quotient_isSquare`,
  `Papers.arxiv_2601_15229.vietaConic_neg_twelve_four_chain_steps`: integral points on
  $x^2 - 3 x y + y^2 = 1$, negative-$y$ quotient squareness, and the $k = -4$ Vieta chain on
  $x^2 + 12 x y + y^2 = 4$.

## Source correspondence

- Unlabelled Fibonacci Proposition & Figure 3 (`vieta-buq.tex`, lines 402–445):
  `thpqSeq_three_eq_int_fib`, `prop_fib_vieta_quotient_eq_one_int`,
  `prop_fib_vieta_quotient_eq_one`, `prop_fib_vieta_iff`, `prop_fib_vieta_nat_iff`,
  `prop_fib_vieta_one_one_not_pos_index`, `fib_vieta_chain_steps`.
- Chains on $x^2 - 3 x y + y^2 = 1$, negative-$y$ quotient squareness, and
  $x^2 + 12 x y + y^2 = 4$ (`vieta-buq.tex`, lines 454–466): `int_fib_even_mul_add_four`,
  `vietaConic_three_one_int_fib`, `vietaConic_three_one_iff`, `vietaConic_three_one_nat_iff`,
  `vietaConic_three_one_chain_steps`, `prop_fib_vieta_neg_quotient_isSquare`,
  `vietaConic_neg_twelve_four_chain_steps`.

## Formalization Notes

- Indexing and proof typo in the unlabelled Fibonacci Proposition (`vieta-buq.tex`, lines 406–409,
  439, `arXiv:2601.15229v1`): under standard natural-number Fibonacci indexing ($F_0 = 0, F_1 = 1$),
  the formula $(F_{2n-1}, F_{2n+1})$ for $n \ge 1$ omits the base solution $(1, 1)$
  (`prop_fib_vieta_one_one_not_pos_index`), which corresponds to $n = 0$ via `Int.fib` with
  $F_{-1} = 1$ (`prop_fib_vieta_iff`, `prop_fib_vieta_nat_iff`). In line 439 of the proof,
  `$k = -1$` is written for `$k = 1$` (so that $-k = -1$).
-/

public section

namespace Papers.arxiv_2601_15229

/-! ### Bidirectional Fibonacci sequence and quotient theorem -/

private lemma int_fib_add_four (k : ℤ) : Int.fib (k + 4) = 3 * Int.fib (k + 2) - Int.fib k := by
  have h1 := Int.fib_add_two k
  have h2 := Int.fib_add_two (k + 1)
  have h3 := Int.fib_add_two (k + 2)
  rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at h2
  rw [show k + 2 + 2 = k + 4 by ring, show k + 2 + 1 = k + 3 by ring] at h3
  linarith

private lemma int_fib_two_mul_add_one_neg (n : ℤ) :
    Int.fib (-(2 * n + 1)) = Int.fib (2 * n + 1) := by
  rw [Int.fib_neg]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (Int.not_even_iff_odd.mpr ⟨n, rfl⟩)

private lemma int_fib_two_mul_neg (n : ℤ) : Int.fib (-(2 * n)) = -Int.fib (2 * n) := by
  rw [Int.fib_neg]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (even_two_mul n) h

/-- Identification `thpqSeq 3 n = Int.fib (2 * n - 1)` for all $n \in \mathbb{Z}$. -/
theorem thpqSeq_three_eq_int_fib (n : ℤ) : thpqSeq 3 n = Int.fib (2 * n - 1) := by
  suffices hboth :
      thpqSeq 3 n = Int.fib (2 * n - 1) ∧ thpqSeq 3 (n + 1) = Int.fib (2 * n + 1) from
    hboth.1
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    refine ⟨by rw [show 2 * ((i : ℤ) + 1) - 1 = 2 * (i : ℤ) + 1 by ring]; exact ih.2, ?_⟩
    have hrec1 :
        thpqSeq 3 ((i : ℤ) + 1 + 1) = 3 * thpqSeq 3 ((i : ℤ) + 1) - thpqSeq 3 (i : ℤ) := by
      simpa [add_assoc] using thpqSeq_rec 3 (i : ℤ)
    have hrec2 : Int.fib (2 * ((i : ℤ) + 1) + 1) =
        3 * Int.fib (2 * (i : ℤ) + 1) - Int.fib (2 * (i : ℤ) - 1) := by
      simpa [show 2 * (i : ℤ) - 1 + 4 = 2 * ((i : ℤ) + 1) + 1 by ring,
        show 2 * (i : ℤ) - 1 + 2 = 2 * (i : ℤ) + 1 by ring] using
        int_fib_add_four (2 * (i : ℤ) - 1)
    linarith [ih.1, ih.2]
  | pred i ih =>
    have hrec1 :
        thpqSeq 3 (-(i : ℤ) + 1) = 3 * thpqSeq 3 (-(i : ℤ)) - thpqSeq 3 (-(i : ℤ) - 1) := by
      simpa [show -(i : ℤ) - 1 + 2 = -(i : ℤ) + 1 by omega,
        show -(i : ℤ) - 1 + 1 = -(i : ℤ) by omega] using thpqSeq_rec 3 (-(i : ℤ) - 1)
    have hrec2 : Int.fib (2 * (-(i : ℤ)) + 1) =
        3 * Int.fib (2 * (-(i : ℤ)) - 1) - Int.fib (2 * (-(i : ℤ) - 1) - 1) := by
      simpa [show 2 * (-(i : ℤ) - 1) - 1 + 4 = 2 * (-(i : ℤ)) + 1 by ring,
        show 2 * (-(i : ℤ) - 1) - 1 + 2 = 2 * (-(i : ℤ)) - 1 by ring] using
        int_fib_add_four (2 * (-(i : ℤ) - 1) - 1)
    refine ⟨by linarith [ih.1, ih.2], ?_⟩
    rw [show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring,
      show 2 * (-(i : ℤ) - 1) + 1 = 2 * (-(i : ℤ)) - 1 by ring]
    exact ih.1

private lemma thpqSeq_three_pos (n : ℤ) : 0 < thpqSeq 3 n := by
  rw [thpqSeq_three_eq_int_fib, show 2 * n - 1 = 2 * (n - 1) + 1 by ring]
  exact Int.fib_two_mul_add_one_pos

/-- For positive integers $x, y$ with $(3 x y - 1) \mid (x^2 + y^2)$, the quotient
$(x^2 + y^2) / (3 x y - 1)$ equals $1$. -/
theorem prop_fib_vieta_quotient_eq_one_int {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hdvd : 3 * x * y - 1 ∣ x ^ 2 + y ^ 2) :
    (x ^ 2 + y ^ 2) / (3 * x * y - 1) = 1 := by
  set k : ℤ := (x ^ 2 + y ^ 2) / (3 * x * y - 1)
  have hmul : (3 * x * y - 1) * k = x ^ 2 + y ^ 2 := Int.mul_ediv_cancel' hdvd
  have hden : 2 ≤ 3 * x * y - 1 := by nlinarith
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hle : (3 * x * y - 1) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    nlinarith
  by_contra hk1; have hk2 : 2 ≤ k := by omega
  exact theorem_Thpq_part1 (p := 3 * k) (q := -k) (x := x) (y := y) (by omega) (by omega) (by omega)
    (by rw [vietaConic_iff]; linarith)

/-- Natural-number version of `prop_fib_vieta_quotient_eq_one_int`: if $x, y > 0$ satisfy
$(3 x y - 1) \mid (x^2 + y^2)$, then $(x^2 + y^2) / (3 x y - 1) = 1$. -/
theorem prop_fib_vieta_quotient_eq_one {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hdvd : 3 * x * y - 1 ∣ x ^ 2 + y ^ 2) :
    (x ^ 2 + y ^ 2) / (3 * x * y - 1) = 1 := by
  have h3xy : 1 ≤ 3 * x * y := by nlinarith
  have hsub : ((3 * x * y - 1 : ℕ) : ℤ) = 3 * (x : ℤ) * y - 1 := by
    rw [Int.natCast_sub h3xy]; push_cast; rfl
  have hdvd' : 3 * (x : ℤ) * y - 1 ∣ (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := by
    rw [← hsub]; exact_mod_cast hdvd
  have hq := prop_fib_vieta_quotient_eq_one_int (Int.natCast_pos.mpr hx)
    (Int.natCast_pos.mpr hy) hdvd'
  have hdiv_cast : (((x ^ 2 + y ^ 2) / (3 * x * y - 1) : ℕ) : ℤ) =
      ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) / (3 * (x : ℤ) * y - 1) := by
    rw [← hsub]; push_cast; rfl
  omega

/-- Bidirectional Fibonacci characterization of positive integer solutions to
$(3 x y - 1) \mid (x^2 + y^2)$: they are precisely the pairs $(F_{2 n - 1}, F_{2 n + 1})$ and
$(F_{2 n + 1}, F_{2 n - 1})$ for $n \in \mathbb{N}$ via `Int.fib` (where $n = 0$ gives $(1, 1)$). -/
theorem prop_fib_vieta_iff {x y : ℤ} (hx : 0 < x) (hy : 0 < y) :
    3 * x * y - 1 ∣ x ^ 2 + y ^ 2 ↔
      ∃ n : ℕ,
        (x = Int.fib (2 * n - 1) ∧ y = Int.fib (2 * n + 1)) ∨
          (x = Int.fib (2 * n + 1) ∧ y = Int.fib (2 * n - 1)) := by
  constructor
  · intro hdvd
    have hquot := prop_fib_vieta_quotient_eq_one_int hx hy hdvd
    have hmul : (3 * x * y - 1) * 1 = x ^ 2 + y ^ 2 := by
      simpa [hquot] using Int.mul_ediv_cancel' hdvd
    have hconic : vietaConic 3 (-1) x y := by rw [vietaConic_iff]; linarith
    obtain ⟨m, hm⟩ := (theorem_Thpq_part2 (p := 3) (by omega)).mp hconic
    rcases hm with ⟨rfl, rfl⟩ | ⟨hx_eq, hy_eq⟩
    · rcases le_or_gt 0 m with hm0 | hm_neg
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
        refine ⟨n, Or.inl ⟨thpqSeq_three_eq_int_fib n, ?_⟩⟩
        simpa [show 2 * ((n : ℤ) + 1) - 1 = 2 * (n : ℤ) + 1 by ring] using
          thpqSeq_three_eq_int_fib (n + 1)
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m - 1)
        have hm_eq : m = -(n : ℤ) - 1 := by omega
        subst hm_eq
        refine ⟨n + 1, Or.inr ⟨?_, ?_⟩⟩
        · rw [thpqSeq_three_eq_int_fib,
            show 2 * (-(n : ℤ) - 1) - 1 = -(2 * ((n : ℤ) + 1) + 1) by ring,
            int_fib_two_mul_add_one_neg]
          push_cast; rfl
        · rw [thpqSeq_three_eq_int_fib,
            show 2 * ((-(n : ℤ) - 1) + 1) - 1 = -(2 * (n : ℤ) + 1) by ring,
            int_fib_two_mul_add_one_neg]
          push_cast; ring_nf
    · exfalso; have hpos := thpqSeq_three_pos m; linarith
  · rintro ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hconic : vietaConic 3 (-1) (Int.fib (2 * (n : ℤ) - 1)) (Int.fib (2 * (n : ℤ) + 1)) := by
        simpa [thpqSeq_three_eq_int_fib, show 2 * ((n : ℤ) + 1) - 1 = 2 * (n : ℤ) + 1 by ring]
          using vietaConic_thpqSeq 3 n
      rw [vietaConic_iff] at hconic; exact ⟨1, by linarith⟩
    · have hconic : vietaConic 3 (-1) (Int.fib (2 * (n : ℤ) + 1)) (Int.fib (2 * (n : ℤ) - 1)) :=
        vietaConic_symm (by
          simpa [thpqSeq_three_eq_int_fib, show 2 * ((n : ℤ) + 1) - 1 = 2 * (n : ℤ) + 1 by ring]
            using vietaConic_thpqSeq 3 n)
      rw [vietaConic_iff] at hconic; exact ⟨1, by linarith⟩

/-- Natural-number Fibonacci characterization of positive integers $x, y > 0$ with
$(3 x y - 1) \mid (x^2 + y^2)$: either $(x, y) = (1, 1)$ or $(x, y) = (F_{2n-1}, F_{2n+1})$ or
$(F_{2n+1}, F_{2n-1})$ for some $n \ge 1$ in `Nat.fib`. -/
theorem prop_fib_vieta_nat_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    3 * x * y - 1 ∣ x ^ 2 + y ^ 2 ↔
      (x = 1 ∧ y = 1) ∨
        ∃ n : ℕ, 1 ≤ n ∧
          ((x = Nat.fib (2 * n - 1) ∧ y = Nat.fib (2 * n + 1)) ∨
            (x = Nat.fib (2 * n + 1) ∧ y = Nat.fib (2 * n - 1))) := by
  have hx' : (0 : ℤ) < x := Int.natCast_pos.mpr hx
  have hy' : (0 : ℤ) < y := Int.natCast_pos.mpr hy
  have h3xy : 1 ≤ 3 * x * y := by nlinarith
  have hsub_eq : ((3 * x * y - 1 : ℕ) : ℤ) = 3 * (x : ℤ) * y - 1 := by
    rw [Int.natCast_sub h3xy]; push_cast; rfl
  have hdvd_iff : (3 * x * y - 1 ∣ x ^ 2 + y ^ 2) ↔
      (3 * (x : ℤ) * y - 1 ∣ (x : ℤ) ^ 2 + (y : ℤ) ^ 2) := by
    rw [Int.natCast_dvd_natCast.symm, hsub_eq]; push_cast; rfl
  rw [hdvd_iff, prop_fib_vieta_iff hx' hy']
  constructor
  · rintro ⟨n, hn⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, mul_zero, zero_sub, zero_add, Int.fib_neg_one, Int.fib_one] at hn
      rcases hn with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ <;> exact Or.inl ⟨by omega, by omega⟩
    · refine Or.inr ⟨n, Nat.pos_of_ne_zero hn0, ?_⟩
      have hsub : (2 * (n : ℤ) - 1) = ((2 * n - 1 : ℕ) : ℤ) := by omega
      have hadd : (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) := by omega
      rw [hsub, hadd, Int.fib_natCast, Int.fib_natCast] at hn
      exact hn.elim (fun h ↦ Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩)
        fun h ↦ Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨n, hn1, hn⟩)
    · exact ⟨0, Or.inl ⟨by simp, by simp⟩⟩
    · refine ⟨n, ?_⟩
      have hsub : (2 * (n : ℤ) - 1) = ((2 * n - 1 : ℕ) : ℤ) := by omega
      have hadd : (2 * (n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) := by omega
      rw [hsub, hadd, Int.fib_natCast, Int.fib_natCast]
      rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Witness that the base solution $(1, 1)$ satisfies $(3 x y - 1) \mid (x^2 + y^2)$ yet does not
arise as $(F_{2 n - 1}, F_{2 n + 1})$ or $(F_{2 n + 1}, F_{2 n - 1})$ for any positive index
$n \ge 1$ under standard Fibonacci indexing `Nat.fib`. -/
theorem prop_fib_vieta_one_one_not_pos_index :
    (3 * 1 * 1 - 1 ∣ 1 ^ 2 + 1 ^ 2) ∧
      ∀ n : ℕ, 1 ≤ n →
        ¬ ((1 = Nat.fib (2 * n - 1) ∧ 1 = Nat.fib (2 * n + 1)) ∨
            (1 = Nat.fib (2 * n + 1) ∧ 1 = Nat.fib (2 * n - 1))) := by
  refine ⟨by norm_num, fun n hn h ↦ ?_⟩
  have hge : 2 ≤ Nat.fib (2 * n + 1) := by
    have hmono : Nat.fib 3 ≤ Nat.fib (2 * n + 1) := Nat.fib_mono (by omega)
    simpa [Nat.fib_add_two] using hmono
  rcases h with ⟨_, h1⟩ | ⟨h1, _⟩ <;> omega

/-- First-quadrant Vieta jumping chain on $x^2 - 3 x y + y^2 = -1$ through $(1, 1)$. -/
theorem fib_vieta_chain_steps :
    vietaSharp 3 (5, 2) = (5, 13) ∧ vietaFlat 3 (2, 1) = (1, 1) ∧
      vietaSharp 3 (2, 1) = (2, 5) ∧ vietaFlat 3 (2, 5) = (13, 5) ∧
      vietaSharp 3 (1, 1) = (1, 2) ∧ vietaFlat 3 (1, 2) = (5, 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> simp [vietaFlat_apply, vietaSharp_apply]

/-! ### Integral points on $x^2 - 3 x y + y^2 = 1$ and the $k = -4$ example -/

/-- Determinant identity $F_{2 n} F_{2 n + 4} = F_{2 n + 2}^2 - 1$ for even-indexed `Int.fib`. -/
theorem int_fib_even_mul_add_four (n : ℤ) :
    Int.fib (2 * n) * Int.fib (2 * n + 4) = Int.fib (2 * n + 2) ^ 2 - 1 := by
  have hrec : ∀ k : ℤ, Int.fib (2 * (k + 2)) = 3 * Int.fib (2 * (k + 1)) - Int.fib (2 * k) := by
    intro k
    simpa [show 2 * (k + 2) = 2 * k + 4 by ring, show 2 * (k + 1) = 2 * k + 2 by ring] using
      int_fib_add_four (2 * k)
  have hdet := recSeq_det_const (f := fun k ↦ Int.fib (2 * k)) hrec n
  have h02 : Int.fib (2 * 0) * Int.fib (2 * 2) - Int.fib (2 * 1) ^ 2 = -1 := by
    rw [mul_zero, Int.fib_zero, zero_mul, mul_one, Int.fib_two]; norm_num
  rw [h02, show 2 * (n + 2) = 2 * n + 4 by ring, show 2 * (n + 1) = 2 * n + 2 by ring] at hdet
  linarith

/-- Even-indexed pairs $(F_{2 n}, F_{2 n + 2})$ of `Int.fib` lie on $x^2 - 3 x y + y^2 = 1$. -/
theorem vietaConic_three_one_int_fib (n : ℤ) :
    vietaConic 3 1 (Int.fib (2 * n)) (Int.fib (2 * n + 2)) := by
  have hdet := int_fib_even_mul_add_four n
  have hrec := int_fib_add_four (2 * n)
  rw [vietaConic_iff]
  linear_combination -hdet + Int.fib (2 * n) * hrec

private lemma in_fib_three_one_of_nonneg {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : vietaConic 3 1 x y) :
    ∃ n : ℤ,
      (x = Int.fib (2 * n) ∧ y = Int.fib (2 * n + 2)) ∨
        (x = Int.fib (2 * n + 2) ∧ y = Int.fib (2 * n)) := by
  suffices hdesc :
      ∀ s : ℕ, ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a + b = s → vietaConic 3 1 a b →
        ∃ n : ℤ,
          (a = Int.fib (2 * n) ∧ b = Int.fib (2 * n + 2)) ∨
            (a = Int.fib (2 * n + 2) ∧ b = Int.fib (2 * n)) by
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x + y)
    exact hdesc s x y hx hy hs h
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b ha0 hb0 hsum hab
    have hle_step : ∀ u v : ℤ, 0 ≤ u → u ≤ v → u + v = s → vietaConic 3 1 u v →
        ∃ n : ℤ,
          (u = Int.fib (2 * n) ∧ v = Int.fib (2 * n + 2)) ∨
            (u = Int.fib (2 * n + 2) ∧ v = Int.fib (2 * n)) := by
      intro u v hu0 huv huv_sum huv_sol
      rcases eq_or_lt_of_le hu0 with rfl | hu_pos
      · rw [vietaConic_iff] at huv_sol
        have hv1 : v = 1 := by nlinarith
        subst hv1
        exact ⟨0, Or.inl ⟨by simp, by simp⟩⟩
      · rcases eq_or_lt_of_le huv with rfl | hlt
        · rw [vietaConic_iff] at huv_sol; nlinarith
        · rcases eq_or_lt_of_le (by omega : 1 ≤ u) with rfl | hu2
          · rw [vietaConic_iff] at huv_sol
            have hv3 : v = 3 := by nlinarith
            subst hv3
            refine ⟨1, Or.inl ⟨by simp, ?_⟩⟩
            rw [show 2 * (1 : ℤ) + 2 = ((4 : ℕ) : ℤ) by norm_num, Int.fib_natCast]; decide
          · rw [vietaConic_iff] at huv_sol
            have hfac : (v - u) * (v - 2 * u) = u ^ 2 + 1 := by linarith
            have hv_gt : 2 * u < v := by
              by_contra hle
              have h1 : v - 2 * u ≤ 0 := by omega
              have h2 : 0 ≤ v - u := by omega
              nlinarith
            set v' : ℤ := 3 * u - v
            have hprod : v * v' = u ^ 2 - 1 :=
              vietaSharp_root_mul (p := 3) (q := 1) (z := (u, v))
                (by rw [vietaConic_iff]; linarith)
            have hv_pos : 0 < v := by omega
            have hv'_pos : 0 < v' := by nlinarith
            have huv'_sol : vietaConic 3 1 u v' :=
              (vietaConic_vietaSharp_iff (p := 3) (q := 1) (z := (u, v))).mpr
                (by rw [vietaConic_iff]; linarith)
            obtain ⟨s', hs'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ u + v')
            obtain ⟨n, hn⟩ := ih s' (by omega) u v' (by omega) (by omega) hs' huv'_sol
            rcases hn with ⟨hu_eq, hv'_eq⟩ | ⟨hu_eq, hv'_eq⟩
            · refine ⟨n - 1, Or.inr ⟨?_, ?_⟩⟩
              · rw [show 2 * (n - 1) + 2 = 2 * n by ring]; exact hu_eq
              · have hrec := int_fib_add_four (2 * (n - 1))
                rw [show 2 * (n - 1) + 4 = 2 * n + 2 by ring,
                  show 2 * (n - 1) + 2 = 2 * n by ring] at hrec
                linarith
            · refine ⟨n + 1, Or.inl ⟨?_, ?_⟩⟩
              · rw [show 2 * (n + 1) = 2 * n + 2 by ring]; exact hu_eq
              · rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring, int_fib_add_four (2 * n)]; linarith
    rcases le_total a b with hab_le | hba_le
    · exact hle_step a b ha0 hab_le hsum hab
    · obtain ⟨n, hn⟩ := hle_step b a hb0 hba_le (by omega) (vietaConic_symm hab)
      rcases hn with ⟨hb_eq, ha_eq⟩ | ⟨hb_eq, ha_eq⟩
      · exact ⟨n, Or.inr ⟨ha_eq, hb_eq⟩⟩
      · exact ⟨n, Or.inl ⟨ha_eq, hb_eq⟩⟩

/-- Full classification of integral points on $x^2 - 3 x y + y^2 = 1$ via bidirectional even-indexed
Fibonacci numbers `(Int.fib (2 * n), Int.fib (2 * n + 2))` and their coordinate swaps. -/
theorem vietaConic_three_one_iff (x y : ℤ) :
    vietaConic 3 1 x y ↔
      ∃ n : ℤ,
        (x = Int.fib (2 * n) ∧ y = Int.fib (2 * n + 2)) ∨
          (x = Int.fib (2 * n + 2) ∧ y = Int.fib (2 * n)) := by
  refine ⟨fun hsol ↦ ?_,
    fun ⟨n, h⟩ ↦ h.elim (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ vietaConic_three_one_int_fib n)
      fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ vietaConic_symm (vietaConic_three_one_int_fib n)⟩
  rcases le_or_gt 0 x with hx0 | hx_neg
  · rcases le_or_gt 0 y with hy0 | hy_neg
    · exact in_fib_three_one_of_nonneg hx0 hy0 hsol
    · rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · rw [vietaConic_iff] at hsol; have hy1 : y = -1 := by nlinarith
        subst hy1; exact ⟨-1, Or.inr ⟨by simp, by simp⟩⟩
      · rw [vietaConic_iff] at hsol; nlinarith
  · rcases le_or_gt y 0 with hy0 | hy_pos
    · obtain ⟨n, hn⟩ := in_fib_three_one_of_nonneg (by omega) (by omega) (vietaConic_neg hsol)
      refine ⟨-n - 1, ?_⟩
      have hk1 : 2 * (-n - 1) = -(2 * (n + 1)) := by ring
      have hk2 : 2 * (-n - 1) + 2 = -(2 * n) := by ring
      rw [hk2, hk1, int_fib_two_mul_neg, int_fib_two_mul_neg]
      rcases hn with ⟨hx_eq, hy_eq⟩ | ⟨hx_eq, hy_eq⟩
      · exact Or.inr ⟨by linarith, by rw [show 2 * (n + 1) = 2 * n + 2 by ring]; linarith⟩
      · exact Or.inl ⟨by rw [show 2 * (n + 1) = 2 * n + 2 by ring]; linarith, by linarith⟩
    · rw [vietaConic_iff] at hsol; nlinarith

/-- Nonnegative-index classification of integral points on $x^2 - 3 x y + y^2 = 1$ in terms of
$(\pm F_{2 n}, \pm F_{2 n + 2})$ and $(\pm F_{2 n + 2}, \pm F_{2 n})$ for $n \in \mathbb{N}$ via
`Nat.fib`. -/
theorem vietaConic_three_one_nat_iff (x y : ℤ) :
    vietaConic 3 1 x y ↔
      ∃ n : ℕ,
        (x = (Nat.fib (2 * n) : ℤ) ∧ y = (Nat.fib (2 * n + 2) : ℤ)) ∨
          (x = -(Nat.fib (2 * n) : ℤ) ∧ y = -(Nat.fib (2 * n + 2) : ℤ)) ∨
          (x = (Nat.fib (2 * n + 2) : ℤ) ∧ y = (Nat.fib (2 * n) : ℤ)) ∨
          (x = -(Nat.fib (2 * n + 2) : ℤ) ∧ y = -(Nat.fib (2 * n) : ℤ)) := by
  have hcast0 : ∀ n : ℕ, Int.fib (2 * (n : ℤ)) = (Nat.fib (2 * n) : ℤ) := fun n ↦ by
    rw [show 2 * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; rfl, Int.fib_natCast]
  have hcast2 : ∀ n : ℕ, Int.fib (2 * (n : ℤ) + 2) = (Nat.fib (2 * n + 2) : ℤ) := fun n ↦ by
    rw [show 2 * (n : ℤ) + 2 = ((2 * n + 2 : ℕ) : ℤ) by push_cast; rfl, Int.fib_natCast]
  rw [vietaConic_three_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    rcases le_or_gt 0 m with hm0 | hm_neg
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
      rw [hcast0, hcast2] at hm
      exact hm.elim (fun h ↦ ⟨n, Or.inl h⟩) (fun h ↦ ⟨n, Or.inr (Or.inr (Or.inl h))⟩)
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m - 1)
      have hm_eq : m = -(n : ℤ) - 1 := by omega
      subst hm_eq
      have h1 : 2 * (-(n : ℤ) - 1) = -(2 * ((n + 1 : ℕ) : ℤ)) := by push_cast; ring
      have h2 : 2 * (-(n : ℤ) - 1) + 2 = -(2 * (n : ℤ)) := by ring
      rw [h2, h1, int_fib_two_mul_neg, int_fib_two_mul_neg, hcast0 (n + 1), hcast0 n,
        show 2 * (n + 1) = 2 * n + 2 by omega] at hm
      exact hm.elim (fun h ↦ ⟨n, Or.inr (Or.inr (Or.inr h))⟩) (fun h ↦ ⟨n, Or.inr (Or.inl h)⟩)
  · rintro ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨n, Or.inl ⟨(hcast0 n).symm, (hcast2 n).symm⟩⟩
    · refine ⟨-(n : ℤ) - 1, Or.inr ⟨?_, ?_⟩⟩
      · rw [show 2 * (-(n : ℤ) - 1) + 2 = -(2 * (n : ℤ)) by ring, int_fib_two_mul_neg, hcast0]
      · rw [show 2 * (-(n : ℤ) - 1) = -(2 * ((n + 1 : ℕ) : ℤ)) by push_cast; ring,
          int_fib_two_mul_neg, show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by push_cast; ring,
          hcast2]
    · exact ⟨n, Or.inr ⟨(hcast2 n).symm, (hcast0 n).symm⟩⟩
    · refine ⟨-(n : ℤ) - 1, Or.inl ⟨?_, ?_⟩⟩
      · rw [show 2 * (-(n : ℤ) - 1) = -(2 * ((n + 1 : ℕ) : ℤ)) by push_cast; ring,
          int_fib_two_mul_neg, show 2 * ((n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 by push_cast; ring,
          hcast2]
      · rw [show 2 * (-(n : ℤ) - 1) + 2 = -(2 * (n : ℤ)) by ring, int_fib_two_mul_neg, hcast0]

/-- Explicit Vieta jumping steps along the two chains of integral points on
$x^2 - 3 x y + y^2 = 1$. -/
theorem vietaConic_three_one_chain_steps :
    (vietaSharp 3 (-3, -1) = (-3, -8) ∧ vietaFlat 3 (-3, -1) = (0, -1) ∧
      vietaSharp 3 (0, -1) = (0, 1) ∧ vietaFlat 3 (0, 1) = (3, 1) ∧
      vietaSharp 3 (3, 1) = (3, 8)) ∧
    (vietaFlat 3 (-1, -3) = (-8, -3) ∧ vietaSharp 3 (-1, -3) = (-1, 0) ∧
      vietaFlat 3 (-1, 0) = (1, 0) ∧ vietaSharp 3 (1, 0) = (1, 3) ∧
      vietaFlat 3 (1, 3) = (8, 3)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
    ext <;> simp [vietaFlat_apply, vietaSharp_apply]

/-- For integers $x > 0$ and $y \le 0$ with $(3 x y - 1) \mid (x^2 + y^2)$, the negated quotient
$-((x^2 + y^2) / (3 x y - 1))$ is a square in $\mathbb{Z}$. -/
theorem prop_fib_vieta_neg_quotient_isSquare {x y : ℤ} (hx : 0 < x) (hy : y ≤ 0)
    (hdvd : 3 * x * y - 1 ∣ x ^ 2 + y ^ 2) :
    IsSquare (-((x ^ 2 + y ^ 2) / (3 * x * y - 1))) := by
  set m : ℤ := -((x ^ 2 + y ^ 2) / (3 * x * y - 1))
  have hmul : (3 * x * y - 1) * (-m) = x ^ 2 + y ^ 2 := by
    simpa [m] using Int.mul_ediv_cancel' hdvd
  have hden : 3 * x * y - 1 ≤ -1 := by nlinarith
  have hm_pos : 0 < m := by
    by_contra hm0
    have hprod : (3 * x * y - 1) * (-m) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    nlinarith
  exact theorem_TM1 (p := 3 * m) (q := m) (x := x) (y := -y) (by omega) hm_pos (by omega)
    (by rw [vietaConic_iff]; linarith)

/-- Vieta jumping chain from $(2, 0)$ for $k = -4$ on $x^2 + 12 x y + y^2 = 4$, giving
$(2, 0) \mapsto (2, -24) \mapsto (286, -24)$ with $(x^2 + y^2) / (3 x y - 1) = -4$. -/
theorem vietaConic_neg_twelve_four_chain_steps :
    vietaSharp (-12) (2, 0) = (2, -24) ∧ vietaFlat (-12) (2, -24) = (286, -24) ∧
      vietaConic (-12) 4 2 0 ∧ vietaConic (-12) 4 2 (-24) ∧ vietaConic (-12) 4 286 (-24) ∧
      ((2 : ℤ) ^ 2 + 0 ^ 2) / (3 * 2 * 0 - 1) = -4 ∧
      ((2 : ℤ) ^ 2 + (-24) ^ 2) / (3 * 2 * (-24) - 1) = -4 ∧
      ((286 : ℤ) ^ 2 + (-24) ^ 2) / (3 * 286 * (-24) - 1) = -4 := by
  refine ⟨?_, ?_, by simp [vietaConic_iff], by simp [vietaConic_iff], by simp [vietaConic_iff],
    by norm_num, by norm_num, by norm_num⟩ <;> ext <;> simp [vietaSharp_apply, vietaFlat_apply]

end Papers.arxiv_2601_15229
