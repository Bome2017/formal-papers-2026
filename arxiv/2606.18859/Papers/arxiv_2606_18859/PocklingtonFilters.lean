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

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2606_18859.Defs

import PaperLib.NumberTheory.Pseudoprime.Pocklington
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Pocklington Primality Criterion and Arithmetic Filters for the Hexagonal $3$-Smooth Family

This module formalizes Sections 2 and 3 of Bakkaoui (`arXiv:2606.18859v1`), establishing the
explicit factorisation $p(a, b) - 1 = F(a, b) m(a, b)$ with
$F(a, b) = 2^a 3^{b + 1} > \sqrt{p(a, b)}$, the two-witness Pocklington--Lehmer primality
criterion for $q \in \{2, 3\}$, the quadratic and cubic non-residuosity characterisation of
valid witnesses when $p$ is prime, and the three arithmetic filters (congruence
$p(a, b) \equiv 1 \pmod{6}$, the $(-3)$-quadratic-residue sieve for primes $q \equiv 2 \pmod{3}$,
and the $6$ forbidden residue classes modulo $(3, 6)$ where $7 \mid p(a, b)$).

## Main declarations

- `Papers.«arxiv-2606.18859».subfamilyP_sub_one_eq`,
  `Papers.«arxiv-2606.18859».subfamilyP_lt_subfamilyF_sq`,
  `Papers.«arxiv-2606.18859».sqrt_subfamilyP_lt_subfamilyF`: explicit factorisation
  $p(a, b) - 1 = F(a, b) m(a, b)$ and threshold bound $\sqrt{p(a, b)} < F(a, b)$.
- `Papers.«arxiv-2606.18859».prime_dvd_subfamilyF_iff`,
  `Papers.«arxiv-2606.18859».subfamilyP_prime_of_witnesses`,
  `Papers.«arxiv-2606.18859».subfamilyP_prime_iff_pocklington`: two-witness Pocklington
  primality criterion for $p(a, b)$.
- `Papers.«arxiv-2606.18859».isPocklingtonWitness_two_iff`,
  `Papers.«arxiv-2606.18859».isPocklingtonWitness_two_iff_legendreSym`,
  `Papers.«arxiv-2606.18859».isPocklingtonWitness_three_iff`: quadratic and cubic non-residuosity
  characterisations of Pocklington witnesses modulo $p \equiv 1 \pmod{6}$.
- `Papers.«arxiv-2606.18859».subfamilyP_mod_six`: congruence $p(a, b) \equiv 1 \pmod{6}$.
- `Papers.«arxiv-2606.18859».not_prime_dvd_hexagonalNumber_of_mod_three_eq_two`,
  `Papers.«arxiv-2606.18859».prime_mod_three_eq_one_of_dvd_subfamilyP`,
  `Papers.«arxiv-2606.18859».prime_mod_three_eq_one_of_dvd_subfamilyP_le`: the $(-3)$-sieve
  ruling out prime divisors $q \equiv 2 \pmod{3}$.
- `Papers.«arxiv-2606.18859».table_t_mod_seven`,
  `Papers.«arxiv-2606.18859».seven_dvd_subfamilyP_iff`,
  `Papers.«arxiv-2606.18859».forbiddenMod7Set_fraction`: classification of residue classes
  $(a \bmod 3, b \bmod 6)$ with $7 \mid p(a, b)$ and its $1/3$ density.

## Source correspondence

- `paper_IV.tex` (`\label{lem:F}`):
  `subfamilyP_sub_one_eq`, `subfamilyP_lt_subfamilyF_sq`, `sqrt_subfamilyP_lt_subfamilyF`.
- `paper_IV.tex` (`\label{thm:pock}`, `\label{cor:two}`,
  `\eqref{eq:wit}`): `prime_dvd_subfamilyF_iff`, `subfamilyP_prime_of_witnesses`,
  `subfamilyP_prime_iff_pocklington`, `isPocklingtonWitness_two_iff`,
  `isPocklingtonWitness_two_iff_legendreSym`, `isPocklingtonWitness_three_iff`.
- `paper_IV.tex` (`\label{thm:mod6}`): `subfamilyP_mod_six`.
- `paper_IV.tex` (`\label{thm:sieve}`, `\label{cor:sieve}`):
  `not_prime_dvd_hexagonalNumber_of_mod_three_eq_two`,
  `prime_mod_three_eq_one_of_dvd_subfamilyP`, `prime_mod_three_eq_one_of_dvd_subfamilyP_le`.
- `paper_IV.tex` (`\label{thm:mod7}`, `\label{tab:t}`):
  `table_t_mod_seven`, `seven_dvd_subfamilyP_iff`, `forbiddenMod7Set_fraction`.
-/

public section

namespace Papers.arxiv_2606_18859

/-! ### 1. Explicit Factorisation and Threshold Bound (Lemma 2.2) -/

/-- Explicit factorisation $p(a, b) - 1 = F(a, b) m(a, b) = 2^a 3^{b + 1} m(a, b)$. -/
theorem subfamilyP_sub_one_eq (a b : ℕ) :
    subfamilyP a b - 1 = subfamilyF a b * subfamilyM a b := by
  rw [subfamilyP_eq, Nat.add_sub_cancel, subfamilyF_eq_three_mul]
  ring

/-- Quadratic bound $p(a, b) < F(a, b)^2$. -/
theorem subfamilyP_lt_subfamilyF_sq (a b : ℕ) :
    subfamilyP a b < (subfamilyF a b) ^ 2 := by
  rw [subfamilyP_def, hexagonalNumber_eq_sq, subfamilyF_eq_three_mul]
  nlinarith

/-- Threshold inequality $\sqrt{p(a, b)} < F(a, b)$ ensuring Pocklington's criterion applies
unconditionally for all $a, b \ge 1$. -/
theorem sqrt_subfamilyP_lt_subfamilyF (a b : ℕ) :
    Real.sqrt (subfamilyP a b) < subfamilyF a b := by
  rw [Real.sqrt_lt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact_mod_cast subfamilyP_lt_subfamilyF_sq a b

/-! ### 2. Mod-6 Congruence and Two-Witness Pocklington Criterion (Theorem 2.3, Corollary 2.4,
Theorem 3.1) -/

/-- For all $a, b \ge 1$, $p(a, b) \equiv 1 \pmod{6}$. -/
theorem subfamilyP_mod_six {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    subfamilyP a b % 6 = 1 := by
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have h3 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
  have h6 : 6 ∣ subfamilyM a b + 1 := by
    rw [subfamilyM_add_one]
    exact mul_dvd_mul h2 h3
  obtain ⟨k, hk⟩ := h6
  have hrew : subfamilyP a b = 6 * (3 * subfamilyM a b * k) + 1 := by
    rw [subfamilyP_eq, hk]
    ring
  omega

/-- Any prime divisor of $F(a, b) = 2^a 3^{b + 1}$ is equal to $2$ or $3$. -/
theorem prime_eq_two_or_three_of_dvd_subfamilyF {q a b : ℕ} (hq : q.Prime)
    (hdvd : q ∣ subfamilyF a b) : q = 2 ∨ q = 3 := by
  rw [subfamilyF_def] at hdvd
  rcases hq.dvd_mul.mp hdvd with h2 | h3
  · left
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
  · right
    exact (Nat.prime_dvd_prime_iff_eq hq (by decide : (3 : ℕ).Prime)).mp (hq.dvd_of_dvd_pow h3)

/-- For $1 \le a$, the prime divisors of $F(a, b) = 2^a 3^{b + 1}$ are precisely $2$ and $3$. -/
theorem prime_dvd_subfamilyF_iff {q a b : ℕ} (ha : 1 ≤ a) (hq : q.Prime) :
    q ∣ subfamilyF a b ↔ q = 2 ∨ q = 3 := by
  refine ⟨prime_eq_two_or_three_of_dvd_subfamilyF hq, ?_⟩
  rintro (rfl | rfl)
  · rw [subfamilyF_def]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
  · rw [subfamilyF_def]
    exact dvd_mul_of_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero b)) _

/-- Sufficiency of Pocklington witnesses for $q = 2$ and $q = 3$: if $a, b \ge 1$ and $w_2, w_3$
are valid Pocklington witnesses for $p(a, b)$ at $2$ and $3$, then $p(a, b)$ is prime. -/
theorem subfamilyP_prime_of_witnesses {a b w₂ w₃ : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hw₂ : IsPocklingtonWitness (subfamilyP a b) 2 w₂)
    (hw₃ : IsPocklingtonWitness (subfamilyP a b) 3 w₃) :
    (subfamilyP a b).Prime := by
  refine Nat.prime_of_pocklington (one_lt_subfamilyP ha hb)
    ⟨subfamilyM a b, subfamilyP_sub_one_eq a b⟩ ?_ ?_
  · have hlt := subfamilyP_lt_subfamilyF_sq a b
    have hpos := subfamilyF_pos a b
    nlinarith
  · intro q hq hqF
    rcases (prime_dvd_subfamilyF_iff ha hq).mp hqF with rfl | rfl
    · exact ⟨(w₂ : ZMod (subfamilyP a b)), hw₂⟩
    · exact ⟨(w₃ : ZMod (subfamilyP a b)), hw₃⟩

private lemma exists_isPocklingtonWitness_of_prime {p q : ℕ} [Fact p.Prime]
    (hq : 1 < q) (hq_dvd : q ∣ p - 1) :
    ∃ w : ℕ, IsPocklingtonWitness p q w := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_eq : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  refine ⟨(g : ZMod p).val, ?_, ?_⟩
  · have hw : ((g : ZMod p).val : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
    rw [hw, ← Units.val_pow_eq_pow_val, ← hord_eq, pow_orderOf_eq_one, Units.val_one]
  · rw [isUnit_iff_ne_zero, sub_ne_zero]
    have hw : ((g : ZMod p).val : ZMod p) = (g : ZMod p) := ZMod.natCast_zmod_val _
    rw [hw]
    intro hpow
    have hgp : g ^ ((p - 1) / q) = 1 := by
      ext
      simpa using hpow
    have hord_dvd : orderOf g ∣ (p - 1) / q := orderOf_dvd_of_pow_eq_one hgp
    rw [hord_eq] at hord_dvd
    have hp1 : 0 < p - 1 := by
      have := (Fact.out : p.Prime).two_le
      omega
    have hdiv_pos : 0 < (p - 1) / q :=
      Nat.div_pos (Nat.le_of_dvd hp1 hq_dvd) (by omega)
    have hle : p - 1 ≤ (p - 1) / q := Nat.le_of_dvd hdiv_pos hord_dvd
    have hlt : (p - 1) / q < p - 1 := Nat.div_lt_self hp1 hq
    omega

/-- Two-witness Pocklington--Lehmer primality criterion: for $a, b \ge 1$, $p(a, b)$ is prime if
and only if there exist valid Pocklington witnesses $w_2$ and $w_3$ for $q = 2$ and $q = 3$. -/
theorem subfamilyP_prime_iff_pocklington {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (subfamilyP a b).Prime ↔
      (∃ w₂, IsPocklingtonWitness (subfamilyP a b) 2 w₂) ∧
      (∃ w₃, IsPocklingtonWitness (subfamilyP a b) 3 w₃) := by
  refine ⟨fun hp ↦ ?_, fun ⟨⟨w₂, hw₂⟩, ⟨w₃, hw₃⟩⟩ ↦
    subfamilyP_prime_of_witnesses ha hb hw₂ hw₃⟩
  have : Fact (subfamilyP a b).Prime := ⟨hp⟩
  have hmod6 := subfamilyP_mod_six ha hb
  exact ⟨exists_isPocklingtonWitness_of_prime (by decide) (by omega),
    exists_isPocklingtonWitness_of_prime (by decide) (by omega)⟩

/-! ### 3. Quadratic and Cubic Non-Residuosity Witness Characterisation (`\eqref{eq:wit}`) -/

private lemma isPocklingtonWitness_iff_ne_zero_and_pow_ne_one {p q w : ℕ} [Fact p.Prime] :
    IsPocklingtonWitness p q w ↔
      (w : ZMod p) ≠ 0 ∧ (w : ZMod p) ^ ((p - 1) / q) ≠ 1 := by
  rw [isPocklingtonWitness_iff, isUnit_iff_ne_zero, sub_ne_zero]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨ZMod.pow_card_sub_one_eq_one h1, h2⟩⟩
  intro hw0
  have hp1 : p - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  rw [hw0, zero_pow hp1] at h1
  exact zero_ne_one h1

private lemma exists_pow_eq_iff_pow_div_eq_one {p q : ℕ} [Fact p.Prime]
    (hq : 1 ≤ q) (hq_dvd : q ∣ p - 1) {a : ZMod p} (ha : a ≠ 0) :
    (∃ x : ZMod p, x ^ q = a) ↔ a ^ ((p - 1) / q) = 1 := by
  let u : (ZMod p)ˣ := Units.mk0 a ha
  have hu_val : (u : ZMod p) = a := Units.val_mk0 ha
  have hex_iff : (∃ x : ZMod p, x ^ q = a) ↔ (∃ y : (ZMod p)ˣ, y ^ q = u) := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_,
      fun ⟨y, hy⟩ ↦ ⟨(y : ZMod p), by rw [← Units.val_pow_eq_pow_val, hy, hu_val]⟩⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hx
      exact ha hx.symm
    refine ⟨Units.mk0 x hx0, ?_⟩
    ext
    simpa [hu_val] using hx
  rw [hex_iff]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_eq : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    rw [← hu_val, ← hy, ← Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_div_cancel' hq_dvd,
      ← ZMod.card_units p, pow_card_eq_one, Units.val_one]
  · intro hpow
    obtain ⟨k, hk⟩ := hg u
    have hgk : g ^ k = u := hk
    have hgp : g ^ (k * ((p - 1) / q : ℕ)) = 1 := by
      rw [zpow_mul, hgk, zpow_natCast]
      ext
      simpa [hu_val] using hpow
    have hord_dvd : (orderOf g : ℤ) ∣ k * ((p - 1) / q : ℕ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hgp
    rw [hord_eq] at hord_dvd
    have hm_ne : (p - 1) / q ≠ 0 := by
      have hp1 : 0 < p - 1 := by
        have := (Fact.out : p.Prime).two_le
        omega
      exact (Nat.div_pos (Nat.le_of_dvd hp1 hq_dvd) (by omega)).ne'
    have hqm : ((p - 1 : ℕ) : ℤ) = (q : ℤ) * ((p - 1) / q : ℕ) := by
      exact_mod_cast (Nat.mul_div_cancel' hq_dvd).symm
    rw [hqm] at hord_dvd
    have hqk : (q : ℤ) ∣ k :=
      (mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hm_ne)).mp hord_dvd
    obtain ⟨r, rfl⟩ := hqk
    refine ⟨g ^ r, ?_⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, hgk]

/-- For a prime $p \equiv 1 \pmod{6}$, $w$ is a valid Pocklington witness for $q = 2$ if and only
if $w \not\equiv 0 \pmod{p}$ and $w$ is a quadratic non-residue modulo $p$. -/
theorem isPocklingtonWitness_two_iff {p w : ℕ} [Fact p.Prime] (hp : p % 6 = 1) :
    IsPocklingtonWitness p 2 w ↔ (w : ZMod p) ≠ 0 ∧ ¬ IsSquare (w : ZMod p) := by
  rw [isPocklingtonWitness_iff_ne_zero_and_pow_ne_one]
  refine and_congr_right fun hw0 ↦ ?_
  rw [not_iff_not, ← exists_pow_eq_iff_pow_div_eq_one (by decide) (by omega) hw0]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa [sq] using hx.symm⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, by simpa [sq] using hx.symm⟩⟩

/-- Legendre-symbol reformulation: for a prime $p \equiv 1 \pmod{6}$, $w$ is a valid Pocklington
witness for $q = 2$ if and only if $\left(\frac{w}{p}\right) = -1$. -/
theorem isPocklingtonWitness_two_iff_legendreSym {p w : ℕ} [Fact p.Prime] (hp : p % 6 = 1) :
    IsPocklingtonWitness p 2 w ↔ legendreSym p w = -1 := by
  rw [isPocklingtonWitness_two_iff hp, legendreSym.eq_neg_one_iff, Int.cast_natCast]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  intro hw0
  apply h
  rw [hw0]
  exact ⟨0, by simp⟩

/-- For a prime $p \equiv 1 \pmod{6}$, $w$ is a valid Pocklington witness for $q = 3$ if and only
if $w \not\equiv 0 \pmod{p}$ and $w$ is a cubic non-residue modulo $p$. -/
theorem isPocklingtonWitness_three_iff {p w : ℕ} [Fact p.Prime] (hp : p % 6 = 1) :
    IsPocklingtonWitness p 3 w ↔ (w : ZMod p) ≠ 0 ∧ ¬ ∃ x : ZMod p, x ^ 3 = (w : ZMod p) := by
  rw [isPocklingtonWitness_iff_ne_zero_and_pow_ne_one]
  refine and_congr_right fun hw0 ↦ ?_
  rw [not_iff_not, exists_pow_eq_iff_pow_div_eq_one (by decide) (by omega) hw0]

/-! ### 4. The $(-3)$-Quadratic-Residue Sieve (Theorem 3.2 and Corollary 3.3) -/

/-- The $(-3)$-sieve: for $m \ge 1$ and any prime $q \ge 5$ with $q \equiv 2 \pmod{3}$, $q$ does
not divide $H(m) = 3m(m + 1) + 1$. -/
theorem not_prime_dvd_hexagonalNumber_of_mod_three_eq_two {m q : ℕ} (hm : 1 ≤ m) (hq : q.Prime)
    (hq5 : 5 ≤ q) (hq3 : q % 3 = 2) :
    ¬ q ∣ hexagonalNumber m := by
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  have hp_gt : 1 < hexagonalNumber m := one_lt_hexagonalNumber hm
  have hsq_int : (6 * (m : ℤ) + 3) ^ 2 = 12 * (hexagonalNumber m : ℤ) - 3 := by
    rw [hexagonalNumber_eq_sq]
    push_cast
    ring
  have hmod0 : ((hexagonalNumber m : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hsq_zmod : (((6 * (m : ℤ) + 3 : ℤ) : ZMod q)) ^ 2 = ((-3 : ℤ) : ZMod q) := by
    have hcast := congrArg (Int.cast : ℤ → ZMod q) hsq_int
    push_cast at hcast
    rw [hmod0] at hcast
    simpa using hcast
  have hsq_neg3 : IsSquare ((-3 : ℤ) : ZMod q) :=
    ⟨((6 * (m : ℤ) + 3 : ℤ) : ZMod q), by simpa [sq] using hsq_zmod.symm⟩
  have hleg_ne : legendreSym q (-3 : ℤ) ≠ -1 := by
    rw [ne_eq, legendreSym.eq_neg_one_iff]
    exact not_not.mpr hsq_neg3
  have hrec := legendreSym.quadratic_reciprocity
    (by omega : q ≠ 2) (by decide : 3 ≠ 2) (by omega : q ≠ 3)
  have h3_div : (3 : ℕ) / 2 = 1 := rfl
  rw [h3_div, mul_one] at hrec
  have hleg3 : legendreSym 3 q = -1 := by
    have hq_mod3 : (q : ℤ) % (3 : ℕ) = 2 := by exact_mod_cast hq3
    rw [legendreSym.mod 3 q, hq_mod3]
    decide
  have hleg_neg1 : legendreSym q (-1) = (-1 : ℤ) ^ (q / 2) := by
    rw [legendreSym.at_neg_one (by omega : q ≠ 2), ZMod.χ₄_nat_eq_if_mod_four]
    have hq_mod2 : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
    have hmod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · have heven : Even (q / 2) := ⟨q / 4, by omega⟩
      simp [h1, hq_mod2, heven.neg_one_pow]
    · have hodd : Odd (q / 2) := ⟨q / 4, by omega⟩
      simp [h3, hq_mod2, hodd.neg_one_pow]
  have hleg_neg3 : legendreSym q (-3 : ℤ) = -1 := by
    have hsplit : (-3 : ℤ) = (-1 : ℤ) * 3 := by norm_num
    rw [hsplit, legendreSym.mul, hleg_neg1]
    rw [hleg3] at hrec
    norm_num at hrec
    have hq3_eq : legendreSym q 3 = -((-1 : ℤ) ^ (q / 2)) := by linarith
    have hsq : ((-1 : ℤ) ^ (q / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm (q / 2) 2, pow_mul, neg_one_sq, one_pow]
    rw [hq3_eq]
    linarith
  exact hleg_ne hleg_neg3

/-- Every prime divisor $q$ of $p(a, b)$ ($a, b \ge 1$) satisfies $q \equiv 1 \pmod{3}$. -/
theorem prime_mod_three_eq_one_of_dvd_subfamilyP {a b q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq : q.Prime) (hdvd : q ∣ subfamilyP a b) :
    q % 3 = 1 := by
  have hmod6 := subfamilyP_mod_six ha hb
  have hmod3 : q % 3 < 3 := Nat.mod_lt q (by decide)
  have hne0 : q % 3 ≠ 0 := by
    intro h0
    have hq3 : 3 = q :=
      (Nat.prime_dvd_prime_iff_eq (by decide : (3 : ℕ).Prime) hq).mp (Nat.dvd_of_mod_eq_zero h0)
    subst hq3
    omega
  have hne2 : q % 3 ≠ 2 := by
    intro h2
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      omega
    have hq5 : 5 ≤ q := by omega
    exact not_prime_dvd_hexagonalNumber_of_mod_three_eq_two
      (subfamilyM_pos ha hb) hq hq5 h2 hdvd
  omega

/-- Trial-division corollary: any prime $q \le L$ dividing $p(a, b)$ satisfies
$q \equiv 1 \pmod{3}$. -/
theorem prime_mod_three_eq_one_of_dvd_subfamilyP_le {a b q L : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hq : q.Prime) (_hqL : q ≤ L) (hdvd : q ∣ subfamilyP a b) :
    q % 3 = 1 :=
  prime_mod_three_eq_one_of_dvd_subfamilyP ha hb hq hdvd

/-! ### 5. Forbidden Residue Classes Modulo $7$ (Theorem 3.4 and Table 1) -/

/-- Table 1 enumeration: for $(r, s) \in (\mathbb{Z}/3\mathbb{Z}) \times (\mathbb{Z}/6\mathbb{Z})$,
$2^r 3^s \bmod 7 \in \{2, 6\}$ if and only if $(r, s) \in \mathcal{F}_7$. -/
theorem table_t_mod_seven (r : ZMod 3) (s : ZMod 6) :
    2 ^ r.val * 3 ^ s.val % 7 ∈ ({2, 6} : Finset ℕ) ↔ (r, s) ∈ forbiddenMod7Set := by
  revert r s
  decide

private lemma two_pow_mul_three_pow_mod_seven (a b : ℕ) :
    2 ^ a * 3 ^ b % 7 = 2 ^ (a : ZMod 3).val * 3 ^ (b : ZMod 6).val % 7 := by
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have h2_3 : (2 : ZMod 7) ^ 3 = 1 := by decide
  have h3_6 : (3 : ZMod 7) ^ 6 = 1 := by decide
  have ha : (2 : ZMod 7) ^ a = (2 : ZMod 7) ^ (a : ZMod 3).val := by
    simp only [ZMod.val_natCast]
    conv_lhs => rw [← Nat.div_add_mod a 3, pow_add, pow_mul, h2_3, one_pow, one_mul]
  have hb : (3 : ZMod 7) ^ b = (3 : ZMod 7) ^ (b : ZMod 6).val := by
    simp only [ZMod.val_natCast]
    conv_lhs => rw [← Nat.div_add_mod b 6, pow_add, pow_mul, h3_6, one_pow, one_mul]
  simpa using congrArg₂ (· * ·) ha hb

/-- Forbidden classes modulo $7$: $7 \mid p(a, b)$ if and only if
$(a \bmod 3, b \bmod 6) \in \mathcal{F}_7$. -/
theorem seven_dvd_subfamilyP_iff (a b : ℕ) :
    7 ∣ subfamilyP a b ↔ ((a : ZMod 3), (b : ZMod 6)) ∈ forbiddenMod7Set := by
  rw [← table_t_mod_seven (a : ZMod 3) (b : ZMod 6), ← two_pow_mul_three_pow_mod_seven a b,
    ← ZMod.natCast_eq_zero_iff]
  set t : ℕ := 2 ^ a * 3 ^ b % 7
  have ht_lt : t < 7 := Nat.mod_lt _ (by decide)
  have hm_cast : ((subfamilyM a b : ℕ) : ZMod 7) = (t : ZMod 7) - 1 := by
    apply eq_sub_of_add_eq
    have h1 : ((subfamilyM a b : ℕ) : ZMod 7) + 1 = ((subfamilyM a b + 1 : ℕ) : ZMod 7) := by
      push_cast
      rfl
    rw [h1, subfamilyM_add_one, ← ZMod.natCast_mod]
  have hp_cast :
      ((subfamilyP a b : ℕ) : ZMod 7) = 3 * ((t : ZMod 7) - 1) * (t : ZMod 7) + 1 := by
    rw [subfamilyP_eq]
    push_cast
    rw [hm_cast, sub_add_cancel]
  rw [hp_cast]
  have hcheck : ∀ x : ℕ, x < 7 →
      (3 * ((x : ZMod 7) - 1) * (x : ZMod 7) + 1 = 0 ↔ x ∈ ({2, 6} : Finset ℕ)) := by
    decide
  exact hcheck t ht_lt

/-- Exact proportion of forbidden residue classes modulo $7$: $|\mathcal{F}_7| / 18 = 1 / 3$. -/
theorem forbiddenMod7Set_fraction :
    (forbiddenMod7Set.card : ℚ) / (Fintype.card (ZMod 3 × ZMod 6) : ℚ) = 1 / 3 := by
  have hcard : Fintype.card (ZMod 3 × ZMod 6) = 18 := by decide
  rw [card_forbiddenMod7Set, hcard]
  norm_num

end Papers.arxiv_2606_18859
