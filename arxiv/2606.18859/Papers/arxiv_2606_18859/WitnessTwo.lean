module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassane Bakkaoui, "Unconditional Primality
   Certificates for the Hexagonal 3-smooth Family p = 3m(m+1) + 1: Deterministic Pocklington
   Witnesses and Arithmetic Filters", arXiv:2606.18859 (v1), https://arxiv.org/abs/2606.18859.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18859.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Deterministic Quadratic Pocklington Witness ($w_2 = 5$)

This module formalizes the quadratic witness characterization for the $3$-smooth centred hexagonal
family $p(a, b) = 3m(a, b)(m(a, b) + 1) + 1$, $m(a, b) = 2^a 3^b - 1$. Specifically, it proves
that for $p(a, b)$ prime, $w_2 = 5$ is a valid Pocklington witness for the prime factor $q = 2$ if
and only if $m(a, b) \equiv 1 \text{ or } 3 \pmod{5}$, equivalently
$a - b \equiv 1 \text{ or } 2 \pmod{4}$, and establishes the deterministic selection rule choosing
$w_2 = 5$ in these residue classes and the least quadratic non-residue otherwise.

## Main declarations

- `Papers.«arxiv-2606.18859».hexagonalNumber_mod_five`: reduction of $H(m) \bmod 5$.
- `Papers.«arxiv-2606.18859».not_five_dvd_hexagonalNumber`: $5 \nmid H(m)$ for all
  $m \in \mathbb{N}$.
- `Papers.«arxiv-2606.18859».subfamilyM_mod_five_iff`: equivalence
  $m(a, b) \equiv 1, 3 \pmod{5} \iff a - b \equiv 1, 2 \pmod{4}$.
- `Papers.«arxiv-2606.18859».isPocklingtonWitness_subfamilyP_two_five_iff_mod_five`:
  characterization of $w_2 = 5$ in terms of $m(a, b) \bmod 5$.
- `Papers.«arxiv-2606.18859».isPocklingtonWitness_subfamilyP_two_five_iff`: characterization of
  $w_2 = 5$ in terms of $a - b \bmod 4$.
- `Papers.«arxiv-2606.18859».not_isPocklingtonWitness_subfamilyP_two_five`: failure of $w_2 = 5$
  when $a - b \equiv 0, 3 \pmod{4}$.
- `Papers.«arxiv-2606.18859».isSquare_five_subfamilyP_of_mod_four`: $5$ is a quadratic residue
  modulo $p(a, b)$ when $a - b \equiv 0, 3 \pmod{4}$.
- `Papers.«arxiv-2606.18859».exists_quadNonResidue`: existence of a quadratic non-residue in
  $[2, p - 1]$ for every odd prime $p$.
- `Papers.«arxiv-2606.18859».leastQuadNonResidue`: the least quadratic non-residue modulo $p$.
- `Papers.«arxiv-2606.18859».selectW2`: the deterministic $w_2$ selection rule.
- `Papers.«arxiv-2606.18859».isPocklingtonWitness_selectW2`: validity of `selectW2 a b` for every
  prime $p(a, b)$ with $a, b \ge 1$.

## Source correspondence

- `paper_IV.tex` (`\label{eq:wit}`, `\label{thm:w2}`):
  `hexagonalNumber_mod_five`, `not_five_dvd_hexagonalNumber`, `subfamilyM_mod_five_iff`,
  `isPocklingtonWitness_subfamilyP_two_five_iff_mod_five`,
  `isPocklingtonWitness_subfamilyP_two_five_iff`.
- `paper_IV.tex` (Remark after `\label{thm:w2}`):
  `not_isPocklingtonWitness_subfamilyP_two_five`, `isSquare_five_subfamilyP_of_mod_four`.
- `paper_IV.tex` (`\label{cor:det}`):
  `exists_quadNonResidue`, `leastQuadNonResidue`, `selectW2`, `isPocklingtonWitness_selectW2`.
-/

public section

namespace Papers.arxiv_2606_18859

/-! ### 1. Private Helpers for Odd-Prime Quadratic Witnesses -/

private theorem hexagonalNumber_mod_six (m : ℕ) : hexagonalNumber m % 6 = 1 := by
  rw [hexagonalNumber_def]
  have hlt : m % 6 < 6 := Nat.mod_lt m (by decide)
  have h1 : (3 * m * (m + 1) + 1) % 6 = (3 * (m % 6) * (m % 6 + 1) + 1) % 6 := by
    have hm : m ≡ m % 6 [MOD 6] := (Nat.mod_modEq m 6).symm
    exact ((hm.mul_left 3).mul (hm.add_right 1)).add_right 1
  rw [h1]
  interval_cases h : m % 6 <;> decide

private theorem subfamilyP_mod_six (a b : ℕ) : subfamilyP a b % 6 = 1 :=
  hexagonalNumber_mod_six (subfamilyM a b)

private theorem subfamilyP_ne_two (a b : ℕ) : subfamilyP a b ≠ 2 := by
  have := subfamilyP_mod_six a b
  omega

private theorem isPocklingtonWitness_two_iff_not_isSquare {p w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsPocklingtonWitness p 2 w ↔ ¬ IsSquare (w : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hdiv : (p - 1) / 2 = Fintype.card (ZMod p) / 2 := by
    rw [ZMod.card]
    obtain ⟨k, rfl⟩ := hp_odd
    omega
  rw [isPocklingtonWitness_iff, isUnit_iff_ne_zero, sub_ne_zero]
  by_cases hw0 : (w : ZMod p) = 0
  · rw [hw0]
    have hp1 : p - 1 ≠ 0 := by
      have := hp.two_le
      omega
    simp [zero_pow hp1]
  · have hfermat : (w : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hw0
    have hring : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp2
    rw [hdiv, FiniteField.isSquare_iff hring hw0]
    exact ⟨fun ⟨_, hne⟩ => hne, fun hne => ⟨hfermat, hne⟩⟩

/-! ### 2. Modulo 5 Reductions for `hexagonalNumber` and `subfamilyM` -/

/-- Modulo $5$, $H(m) = 3m(m + 1) + 1$ depends only on $m \bmod 5$ and takes values
$1, 2, 4, 2, 1$ for $m \equiv 0, 1, 2, 3, 4 \pmod{5}$. -/
theorem hexagonalNumber_mod_five (m : ℕ) :
    hexagonalNumber m % 5 = (3 * (m % 5) * (m % 5 + 1) + 1) % 5 := by
  rw [hexagonalNumber_def]
  have h1 : 3 * m * (m + 1) + 1 ≡ 3 * (m % 5) * (m % 5 + 1) + 1 [MOD 5] := by
    have hm : m ≡ m % 5 [MOD 5] := (Nat.mod_modEq m 5).symm
    exact ((hm.mul_left 3).mul (hm.add_right 1)).add_right 1
  exact h1

/-- No centred hexagonal number $H(m) = 3m(m + 1) + 1$ is divisible by $5$. -/
theorem not_five_dvd_hexagonalNumber (m : ℕ) : ¬ 5 ∣ hexagonalNumber m := by
  rw [Nat.dvd_iff_mod_eq_zero, hexagonalNumber_mod_five]
  have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
  interval_cases h : m % 5 <;> decide

/-- In particular, $p(a, b) \ne 5$ for all $a, b \in \mathbb{N}$. -/
theorem subfamilyP_ne_five (a b : ℕ) : subfamilyP a b ≠ 5 := by
  intro h
  exact not_five_dvd_hexagonalNumber (subfamilyM a b) (h ▸ dvd_rfl)

/-- For $p(a, b) = H(m(a, b))$, we have $p(a, b) \equiv 2 \text{ or } 3 \pmod{5}$ (in fact
$p(a, b) \equiv 2 \pmod{5}$, as $3$ never occurs) if and only if
$m(a, b) \equiv 1 \text{ or } 3 \pmod{5}$. -/
theorem subfamilyP_mod_five_iff (a b : ℕ) :
    (subfamilyP a b % 5 = 2 ∨ subfamilyP a b % 5 = 3) ↔
      (subfamilyM a b % 5 = 1 ∨ subfamilyM a b % 5 = 3) := by
  rw [subfamilyP_def, hexagonalNumber_mod_five]
  have hlt : subfamilyM a b % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases h : subfamilyM a b % 5 <;> decide

/-- Characterization of $m(a, b) = 2^a 3^b - 1 \equiv 1 \text{ or } 3 \pmod{5}$ in terms of
$a - b \bmod 4$: since $m(a, b) + 1 = 2^a 3^b \equiv 2^{a + 3b} \pmod{5}$ and
$\mathrm{ord}_5(2) = 4$, $m(a, b) \equiv 1, 3 \pmod{5} \iff a - b \equiv 1, 2 \pmod{4}$. -/
theorem subfamilyM_mod_five_iff (a b : ℕ) :
    (subfamilyM a b % 5 = 1 ∨ subfamilyM a b % 5 = 3) ↔
      ((a : ℤ) - (b : ℤ) ≡ 1 [ZMOD 4] ∨ (a : ℤ) - (b : ℤ) ≡ 2 [ZMOD 4]) := by
  have hpow : (2 ^ a * 3 ^ b) % 5 = 2 ^ ((a + 3 * b) % 4) % 5 := by
    have h3 : (3 : ZMod 5) = (2 : ZMod 5) ^ 3 := by decide
    have h2_4 : ((2 : ZMod 5) ^ 4) = 1 := by decide
    have hcast : (((2 ^ a * 3 ^ b : ℕ) : ZMod 5)) =
        (((2 ^ ((a + 3 * b) % 4) : ℕ) : ZMod 5)) := by
      push_cast
      rw [h3, ← pow_mul, ← pow_add]
      conv_lhs => rw [← Nat.div_add_mod (a + 3 * b) 4]
      rw [pow_add, pow_mul, h2_4, one_pow, one_mul]
    have hmod := congrArg ZMod.val hcast
    simpa only [ZMod.val_natCast] using hmod
  have hm1 : (subfamilyM a b + 1) % 5 = 2 ^ ((a + 3 * b) % 4) % 5 := by
    rw [subfamilyM_add_one, hpow]
  have hm_lt : subfamilyM a b % 5 < 5 := Nat.mod_lt _ (by decide)
  have hk_lt : (a + 3 * b) % 4 < 4 := Nat.mod_lt _ (by decide)
  have hstep1 : (subfamilyM a b % 5 = 1 ∨ subfamilyM a b % 5 = 3) ↔
      ((a + 3 * b) % 4 = 1 ∨ (a + 3 * b) % 4 = 2) := by
    have hmod_add : (subfamilyM a b + 1) % 5 = (subfamilyM a b % 5 + 1) % 5 := by omega
    rw [hmod_add] at hm1
    interval_cases hk : (a + 3 * b) % 4 <;>
      interval_cases hm : subfamilyM a b % 5 <;> simp_all
  rw [hstep1]
  have hdiff : ((a : ℤ) - (b : ℤ)) % 4 = (((a + 3 * b) % 4 : ℕ) : ℤ) := by
    omega
  rw [Int.ModEq, Int.ModEq, hdiff]
  have h1 : (((a + 3 * b) % 4 : ℕ) : ℤ) = (1 : ℤ) % 4 ↔ (a + 3 * b) % 4 = 1 := by omega
  have h2 : (((a + 3 * b) % 4 : ℕ) : ℤ) = (2 : ℤ) % 4 ↔ (a + 3 * b) % 4 = 2 := by omega
  rw [h1, h2]

/-! ### 3. Theorem 4.1 and Remark 4.2: Quadratic Witness $w_2 = 5$ -/

private theorem not_isSquare_zmod_five_iff (r : ℕ) (hr : r < 5) :
    ¬ IsSquare (r : ZMod 5) ↔ r = 2 ∨ r = 3 := by
  interval_cases r <;> decide

/-- For $p(a, b)$ prime with $a, b \ge 1$, $w_2 = 5$ is a valid Pocklington witness for $q = 2$
if and only if $m(a, b) \equiv 1 \text{ or } 3 \pmod{5}$. -/
theorem isPocklingtonWitness_subfamilyP_two_five_iff_mod_five {a b : ℕ}
    (_ha : 1 ≤ a) (_hb : 1 ≤ b) (hp : (subfamilyP a b).Prime) :
    IsPocklingtonWitness (subfamilyP a b) 2 5 ↔
      (subfamilyM a b % 5 = 1 ∨ subfamilyM a b % 5 = 3) := by
  have hp2 : subfamilyP a b ≠ 2 := subfamilyP_ne_two a b
  have h5_fact : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp_fact : Fact (subfamilyP a b).Prime := ⟨hp⟩
  have h5cast : ((5 : ℕ) : ZMod (subfamilyP a b)) = ((5 : ℤ) : ZMod (subfamilyP a b)) := by
    norm_num
  have h5int : (5 : ℤ) = ((5 : ℕ) : ℤ) := rfl
  rw [isPocklingtonWitness_two_iff_not_isSquare hp hp2, h5cast,
    ← @legendreSym.eq_neg_one_iff (subfamilyP a b) hp_fact (5 : ℤ), h5int,
    @legendreSym.quadratic_reciprocity_one_mod_four 5 (subfamilyP a b) h5_fact hp_fact
      (by decide : 5 % 4 = 1) hp2,
    @legendreSym.eq_neg_one_iff 5 h5_fact (subfamilyP a b : ℤ)]
  have hcast : (((subfamilyP a b : ℤ) : ZMod 5)) =
      (((subfamilyP a b % 5 : ℕ) : ZMod 5)) := by
    rw [Int.cast_natCast, ← ZMod.natCast_mod]
  rw [hcast, not_isSquare_zmod_five_iff _ (Nat.mod_lt _ (by decide)), subfamilyP_mod_five_iff]

/-- For $p(a, b)$ prime with $a, b \ge 1$, $w_2 = 5$ is a valid Pocklington witness for $q = 2$
if and only if $a - b \equiv 1 \text{ or } 2 \pmod{4}$. -/
theorem isPocklingtonWitness_subfamilyP_two_five_iff {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : (subfamilyP a b).Prime) :
    IsPocklingtonWitness (subfamilyP a b) 2 5 ↔
      ((a : ℤ) - (b : ℤ) ≡ 1 [ZMOD 4] ∨ (a : ℤ) - (b : ℤ) ≡ 2 [ZMOD 4]) :=
  (isPocklingtonWitness_subfamilyP_two_five_iff_mod_five ha hb hp).trans
    (subfamilyM_mod_five_iff a b)

/-- When $a - b \equiv 0 \text{ or } 3 \pmod{4}$, the fixed witness $w_2 = 5$ is not a valid
Pocklington witness for $p(a, b)$. -/
theorem not_isPocklingtonWitness_subfamilyP_two_five {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : (subfamilyP a b).Prime)
    (hmod : (a : ℤ) - (b : ℤ) ≡ 0 [ZMOD 4] ∨ (a : ℤ) - (b : ℤ) ≡ 3 [ZMOD 4]) :
    ¬ IsPocklingtonWitness (subfamilyP a b) 2 5 := by
  rw [isPocklingtonWitness_subfamilyP_two_five_iff ha hb hp]
  rw [Int.ModEq, Int.ModEq] at hmod ⊢
  omega

/-- When $a - b \equiv 0 \text{ or } 3 \pmod{4}$ and $p(a, b)$ is prime, $5$ is a quadratic residue
modulo $p(a, b)$. -/
theorem isSquare_five_subfamilyP_of_mod_four {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : (subfamilyP a b).Prime)
    (hmod : (a : ℤ) - (b : ℤ) ≡ 0 [ZMOD 4] ∨ (a : ℤ) - (b : ℤ) ≡ 3 [ZMOD 4]) :
    IsSquare (5 : ZMod (subfamilyP a b)) := by
  have hnot := not_isPocklingtonWitness_subfamilyP_two_five ha hb hp hmod
  rw [isPocklingtonWitness_two_iff_not_isSquare hp (subfamilyP_ne_two a b), not_not] at hnot
  exact hnot

/-! ### 4. Deterministic Selection Rule for $w_2$ -/

/-- Every odd prime $p$ admits a quadratic non-residue $w$ with $2 \le w < p$. -/
theorem exists_quadNonResidue {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ w : ℕ, 2 ≤ w ∧ w < p ∧ ¬ IsSquare (w : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hring : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod p) hring
  refine ⟨x.val, ?_, ZMod.val_lt x, ?_⟩
  · have hne0 : x.val ≠ 0 := by
      intro h0
      have hx0 : x = 0 := (ZMod.val_eq_zero x).mp h0
      rw [hx0] at hx
      exact hx IsSquare.zero
    have hne1 : x.val ≠ 1 := by
      intro h1
      have hx1 : x = 1 := by
        rw [← ZMod.natCast_zmod_val x, h1, Nat.cast_one]
      rw [hx1] at hx
      exact hx IsSquare.one
    omega
  · rw [ZMod.natCast_zmod_val]
    exact hx

/-- The least quadratic non-residue $w \ge 2$ modulo $p$ (defaulting to $2$ when none exists,
e.g. for $p = 2$). -/
noncomputable def leastQuadNonResidue (p : ℕ) : ℕ := by
  classical
  exact if h : ∃ w : ℕ, 2 ≤ w ∧ w < p ∧ ¬ IsSquare (w : ZMod p) then Nat.find h else 2

/-- For every odd prime $p$, `leastQuadNonResidue p` lies in $[2, p - 1]$ and is a quadratic
non-residue modulo $p$. -/
theorem leastQuadNonResidue_spec {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ≤ leastQuadNonResidue p ∧
      leastQuadNonResidue p < p ∧
      ¬ IsSquare (leastQuadNonResidue p : ZMod p) := by
  classical
  have hex : ∃ w : ℕ, 2 ≤ w ∧ w < p ∧ ¬ IsSquare (w : ZMod p) := exists_quadNonResidue hp hp2
  have hdef : leastQuadNonResidue p = Nat.find hex := by
    unfold leastQuadNonResidue
    split_ifs
    rfl
  rw [hdef]
  exact Nat.find_spec hex

/-- Minimality of `leastQuadNonResidue p`: any quadratic non-residue $w \ge 2$ modulo $p$
satisfies `leastQuadNonResidue p ≤ w`. -/
theorem leastQuadNonResidue_le {p w : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hw2 : 2 ≤ w) (hwp : w < p) (hnsq : ¬ IsSquare (w : ZMod p)) :
    leastQuadNonResidue p ≤ w := by
  classical
  have hex : ∃ u : ℕ, 2 ≤ u ∧ u < p ∧ ¬ IsSquare (u : ZMod p) := exists_quadNonResidue hp hp2
  have hdef : leastQuadNonResidue p = Nat.find hex := by
    unfold leastQuadNonResidue
    split_ifs
    rfl
  rw [hdef]
  exact Nat.find_min' hex ⟨hw2, hwp, hnsq⟩

/-- For every odd prime $p$, `leastQuadNonResidue p` is a valid Pocklington witness for $q = 2$. -/
theorem isPocklingtonWitness_two_leastQuadNonResidue {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsPocklingtonWitness p 2 (leastQuadNonResidue p) := by
  rw [isPocklingtonWitness_two_iff_not_isSquare hp hp2]
  exact (leastQuadNonResidue_spec hp hp2).2.2

/-- Deterministic quadratic witness selection rule: choose $w_2 = 5$ when
$a - b \equiv 1 \text{ or } 2 \pmod{4}$, and the least quadratic non-residue modulo $p(a, b)$
otherwise. -/
noncomputable def selectW2 (a b : ℕ) : ℕ := by
  classical
  exact if (a : ℤ) - (b : ℤ) ≡ 1 [ZMOD 4] ∨ (a : ℤ) - (b : ℤ) ≡ 2 [ZMOD 4] then
    5
  else
    leastQuadNonResidue (subfamilyP a b)

/-- When $a - b \equiv 1 \text{ or } 2 \pmod{4}$, `selectW2 a b = 5`. -/
@[simp]
theorem selectW2_eq_five_of_mod_four {a b : ℕ}
    (hmod : (a : ℤ) - (b : ℤ) ≡ 1 [ZMOD 4] ∨ (a : ℤ) - (b : ℤ) ≡ 2 [ZMOD 4]) :
    selectW2 a b = 5 := by
  classical
  unfold selectW2
  split_ifs
  rfl

/-- When $a - b \not\equiv 1, 2 \pmod{4}$, `selectW2 a b = leastQuadNonResidue (subfamilyP a b)`. -/
@[simp]
theorem selectW2_eq_leastQuadNonResidue_of_not_mod_four {a b : ℕ}
    (hmod : ¬ ((a : ℤ) - (b : ℤ) ≡ 1 [ZMOD 4] ∨ (a : ℤ) - (b : ℤ) ≡ 2 [ZMOD 4])) :
    selectW2 a b = leastQuadNonResidue (subfamilyP a b) := by
  classical
  unfold selectW2
  split_ifs
  rfl

/-- For every prime $p(a, b)$ with $a, b \ge 1$, the deterministic choice `selectW2 a b` is a
valid Pocklington witness for the prime divisor $q = 2$. -/
theorem isPocklingtonWitness_selectW2 {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : (subfamilyP a b).Prime) :
    IsPocklingtonWitness (subfamilyP a b) 2 (selectW2 a b) := by
  by_cases hmod : (a : ℤ) - (b : ℤ) ≡ 1 [ZMOD 4] ∨ (a : ℤ) - (b : ℤ) ≡ 2 [ZMOD 4]
  · rw [selectW2_eq_five_of_mod_four hmod]
    exact (isPocklingtonWitness_subfamilyP_two_five_iff ha hb hp).mpr hmod
  · rw [selectW2_eq_leastQuadNonResidue_of_not_mod_four hmod]
    exact isPocklingtonWitness_two_leastQuadNonResidue hp (subfamilyP_ne_two a b)

end Papers.arxiv_2606_18859
