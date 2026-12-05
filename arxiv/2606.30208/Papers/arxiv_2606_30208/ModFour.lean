module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "On a two-color partition series and its companions", arXiv:2606.30208v1,
   https://arxiv.org/abs/2606.30208v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2606_30208.Defs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Papers.arxiv_2606_30208.Analytic

/-!
# Modulo-Four Congruences, Arithmetic Progressions, and Companion Parity Transfer

Complete modulo-four and parity characterizations for the two-color partition coefficients
$s_1(n)$, arithmetic-progression criteria modulo $8A$ and modulo odd primes $p$, concrete
progressions for $p \in \{3, 5, 7\}$, companion transfer identities between $t_o(n)$ and
$s_1(n+1)$, and the binary quadratic form equivalence for $x^2 + 2y^2$ underlying the companion
parity conjecture for George E. Andrews and Mohamed El Bachraoui, *"On a two-color partition
series and its companions"* (`arXiv:2606.30208`), proved under standard Lean axioms.

## Main declarations

* `S1Series_zmod_two`, `S1Series_zmod_four`: reductions of $S_1(q)$ to $\Theta(q)$ over `ZMod 2`
  and `ZMod 4`.
* `epsTriangular`, `s1Coeff_succ_eq`, `four_mul_toCoeff_eq`,
  `four_mul_toCount_eq_s1Count_of_not_isTriangular`,
  `toCount_eq_s1Count_div_four_of_not_isTriangular`,
  `two_pow_dvd_toCount_iff_of_not_isTriangular`: signed triangular indicator and companion
  transfer between $t_o(n)$ and $s_1(n+1)$.
* `s1Coeff_modEq_four_epsTriangular`, `s1Coeff_modEq_four_tri`, `intCast_s1Count_modEq_four_tri`,
  `s1Coeff_modEq_four_of_not_isTriangular`, `s1Count_mod_four_of_not_isTriangular`,
  `s1Coeff_modEq_four_zero_iff`, `s1Count_mod_four_eq_zero_iff`, `odd_s1Coeff_iff_isTriangular`,
  `odd_s1Count_iff_isTriangular`: modulo-four and parity evaluations of $s_1(n)$.
* `isTriangular_iff_eight_mul_add_one`, `forall_s1Coeff_prog_modEq_four_iff`,
  `forall_s1Count_prog_mod_four_iff`, `isSquare_eight_mul_add_one_zmod_eight_mul_prime_iff`,
  `forall_s1Coeff_prime_prog_iff`, `forall_s1Count_prime_prog_iff`,
  `card_prime_mod_four_progressions`, `card_prime_mod_four_count_progressions`: modulo-$8A$ and
  prime-modulus progression criteria, $(p-1)/2$ count, and progressions for $p \in \{3, 5, 7\}$.
* `sq_add_two_sq_iff_even_padicValNat`, `exists_odd_padicValNat_mod_eight_iff_not_sq_add_two_sq`,
  `ToParityConjecture`, `toParityConjecture_iff_not_sq_add_two_sq`: binary quadratic form
  equivalence for $x^2 + 2y^2$ and the companion parity conjecture.

## Source correspondence

Corresponds to `arXiv:2606.30208`, Section 1 (`thm:mod4`, `rem:parity-from-andrews`,
`cor:progressions`, `cor:prime-modulus`, lines 169–178), Section 5 (lines 670–676), and
Section 11 (lines 1122–1142 and `conj:T-parity` on lines 1144–1149).
-/

public section

namespace Papers.arxiv_2606_30208

open PowerSeries

/-! ### Power-Series Reductions Modulo Two and Modulo Four -/

/-- Over `ZMod 2`, the two-color partition series $S_1(q)$ coincides with the triangular series
$\Theta(q)$. -/
theorem S1Series_zmod_two : S1Series (ZMod 2) = thetaSeries (ZMod 2) := by
  have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
    rw [← map_ofNat C 2, (by decide : (2 : ZMod 2) = 0), map_zero]
  have hneg : -(thetaSeries (ZMod 2)) = thetaSeries (ZMod 2) :=
    neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, h2, zero_mul])
  rw [S1Series_eq_neg_theta_add_two_mul (ZMod 2), h2, zero_mul, zero_mul, add_zero, hneg]

/-- Over `ZMod 4`, the two-color partition series $S_1(q)$ coincides with the alternating
triangular series $\Theta(q)$. -/
theorem S1Series_zmod_four : S1Series (ZMod 4) = thetaSeries (ZMod 4) := by
  have h4 : (4 : (ZMod 4)⟦X⟧) = 0 := by
    rw [← map_ofNat C 4, (by decide : (4 : ZMod 4) = 0), map_zero]
  rw [S1Series_eq_theta_add (ZMod 4), h4, zero_mul, zero_mul, add_zero]

/-! ### Signed Triangular Indicator, Companion Transfer, and Modulo-Four Evaluation -/

/-- Signed triangular indicator $\varepsilon(m) = [q^m] \Theta(q)$, equal to $(-1)^r$ when
$m = r(r+1)/2$ and $0$ otherwise. -/
noncomputable def epsTriangular (m : ℕ) : ℤ := coeff m (thetaSeries ℤ)

theorem epsTriangular_def (m : ℕ) : epsTriangular m = coeff m (thetaSeries ℤ) := by rfl

@[simp, grind =] theorem epsTriangular_tri (r : ℕ) :
    epsTriangular (r * (r + 1) / 2) = (-1 : ℤ) ^ r := by
  rw [epsTriangular_def, coeff_thetaSeries_tri]

theorem epsTriangular_of_not_isTriangular {m : ℕ} (hm : ¬ IsTriangular m) :
    epsTriangular m = 0 := by
  rw [epsTriangular_def, coeff_thetaSeries_of_not_isTriangular hm]

@[simp, grind =] theorem epsTriangular_zero : epsTriangular 0 = 1 := by
  simpa using epsTriangular_tri 0

/-- Exact recurrence $s_1(n + 1) = \varepsilon(n + 1) + 4 t_o(n)$ relating coefficients of
$S_1(q)$, $\Theta(q)$, and $T_o(q)$. -/
theorem s1Coeff_succ_eq (n : ℕ) : s1Coeff (n + 1) = epsTriangular (n + 1) + 4 * toCoeff n := by
  rw [s1Coeff_def, S1Series_eq_theta_add ℤ, map_add, ← epsTriangular_def, mul_assoc (4 : ℤ⟦X⟧),
    ← map_ofNat C 4, coeff_C_mul, coeff_succ_X_mul, ← toCoeff_def]

/-- Companion difference formula $4 t_o(n) = s_1(n + 1) - \varepsilon(n + 1)$. -/
theorem four_mul_toCoeff_eq (n : ℕ) :
    4 * toCoeff n = s1Coeff (n + 1) - epsTriangular (n + 1) := by
  linarith [s1Coeff_succ_eq n]

/-- When $n + 1$ is not triangular, $4 t_o(n) = s_1(n + 1)$ as natural numbers. -/
theorem four_mul_toCount_eq_s1Count_of_not_isTriangular {n : ℕ} (hn : ¬ IsTriangular (n + 1)) :
    4 * toCount n = s1Count (n + 1) := by
  suffices h : ((4 * toCount n : ℕ) : ℤ) = (s1Count (n + 1) : ℤ) from Nat.cast_injective h
  rw [Nat.cast_mul, Nat.cast_ofNat, intCast_toCount, intCast_s1Count, four_mul_toCoeff_eq,
    epsTriangular_of_not_isTriangular hn, sub_zero]

/-- Exact quotient identity $t_o(n) = s_1(n + 1) / 4$ whenever $n + 1$ is not triangular. -/
theorem toCount_eq_s1Count_div_four_of_not_isTriangular {n : ℕ} (hn : ¬ IsTriangular (n + 1)) :
    toCount n = s1Count (n + 1) / 4 := by
  rw [← four_mul_toCount_eq_s1Count_of_not_isTriangular hn, Nat.mul_div_right _ (by omega)]

/-- Direct transfer of $2$-adic divisibility from $s_1(n + 1)$ to $t_o(n)$ when $n + 1$ is not
triangular. -/
theorem two_pow_dvd_toCount_iff_of_not_isTriangular {n k : ℕ} (hn : ¬ IsTriangular (n + 1)) :
    2 ^ k ∣ toCount n ↔ 2 ^ (k + 2) ∣ s1Count (n + 1) := by
  rw [← four_mul_toCount_eq_s1Count_of_not_isTriangular hn,
    show 2 ^ (k + 2) = 4 * 2 ^ k by ring]
  exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 4)).symm

/-- For every $n \ge 0$, the coefficient $s_1(n)$ is congruent to $\varepsilon(n)$ modulo $4$. -/
theorem s1Coeff_modEq_four_epsTriangular (n : ℕ) : s1Coeff n ≡ epsTriangular n [ZMOD 4] := by
  rcases n with _ | n
  · rw [s1Coeff_zero, epsTriangular_zero]
  · exact Int.modEq_iff_dvd.mpr ⟨-toCoeff n, by linarith [s1Coeff_succ_eq n]⟩

/-- At triangular indices $n = r(r + 1)/2$, $s_1(r(r + 1)/2) \equiv (-1)^r \pmod 4$. -/
theorem s1Coeff_modEq_four_tri (r : ℕ) : s1Coeff (r * (r + 1) / 2) ≡ (-1 : ℤ) ^ r [ZMOD 4] := by
  simpa [epsTriangular_tri] using s1Coeff_modEq_four_epsTriangular (r * (r + 1) / 2)

/-- Natural-count cast form of the modulo-four congruence at triangular indices:
$(s_1(r(r + 1)/2) : \mathbb{Z}) \equiv (-1)^r \pmod 4$. -/
theorem intCast_s1Count_modEq_four_tri (r : ℕ) :
    (s1Count (r * (r + 1) / 2) : ℤ) ≡ (-1 : ℤ) ^ r [ZMOD 4] := by
  rw [intCast_s1Count]; exact s1Coeff_modEq_four_tri r

/-- At non-triangular indices $n$, $s_1(n) \equiv 0 \pmod 4$. -/
theorem s1Coeff_modEq_four_of_not_isTriangular {n : ℕ} (hn : ¬ IsTriangular n) :
    s1Coeff n ≡ 0 [ZMOD 4] := by
  rw [← epsTriangular_of_not_isTriangular hn]; exact s1Coeff_modEq_four_epsTriangular n

/-- At non-triangular indices $n$, the natural count $s_1(n)$ is divisible by $4$. -/
theorem s1Count_mod_four_of_not_isTriangular {n : ℕ} (hn : ¬ IsTriangular n) :
    s1Count n % 4 = 0 := by
  have hmod := s1Coeff_modEq_four_of_not_isTriangular hn
  rw [← intCast_s1Count, Int.modEq_zero_iff_dvd] at hmod
  exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp hmod)

/-- Complete characterization of vanishing modulo $4$: $s_1(n) \equiv 0 \pmod 4$ if and only if
$n$ is not triangular. -/
theorem s1Coeff_modEq_four_zero_iff (n : ℕ) : s1Coeff n ≡ 0 [ZMOD 4] ↔ ¬ IsTriangular n := by
  refine ⟨fun h0 htri ↦ ?_, s1Coeff_modEq_four_of_not_isTriangular⟩
  obtain ⟨r, rfl⟩ := isTriangular_iff.mp htri
  have h1 := Int.modEq_zero_iff_dvd.mp ((s1Coeff_modEq_four_tri r).symm.trans h0)
  rcases Nat.even_or_odd r with hr | hr <;> rw [hr.neg_one_pow] at h1 <;> omega

/-- Natural-count characterization of divisibility by $4$: $s_1(n) \bmod 4 = 0$ if and only if
$n$ is not triangular. -/
theorem s1Count_mod_four_eq_zero_iff (n : ℕ) : s1Count n % 4 = 0 ↔ ¬ IsTriangular n := by
  rw [← s1Coeff_modEq_four_zero_iff, ← intCast_s1Count, Int.modEq_zero_iff_dvd,
    ← Nat.dvd_iff_mod_eq_zero]
  exact (Int.natCast_dvd_natCast (m := 4) (n := s1Count n)).symm

/-- Parity characterization of `s1Coeff`: $s_1(n)$ is odd if and only if $n$ is triangular. -/
theorem odd_s1Coeff_iff_isTriangular (n : ℕ) : Odd (s1Coeff n) ↔ IsTriangular n := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun htri ↦ ?_⟩
  · by_contra hnt
    obtain ⟨k, hk⟩ := Int.modEq_zero_iff_dvd.mp (s1Coeff_modEq_four_of_not_isTriangular hnt)
    omega
  · obtain ⟨r, rfl⟩ := isTriangular_iff.mp htri
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (s1Coeff_modEq_four_tri r)
    rcases Nat.even_or_odd r with hr | hr <;> rw [hr.neg_one_pow] at hk
    · exact ⟨-2 * k, by omega⟩
    · exact ⟨-2 * k - 1, by omega⟩

/-- Parity characterization of `s1Count`: the natural count $s_1(n)$ is odd if and only if $n$ is
triangular. -/
theorem odd_s1Count_iff_isTriangular (n : ℕ) : Odd (s1Count n) ↔ IsTriangular n := by
  rw [← Int.odd_natCast, intCast_s1Count, odd_s1Coeff_iff_isTriangular]

/-! ### Arithmetic Progressions Modulo $8A$ -/

/-- Odd-square characterization of triangular numbers: $n$ is triangular if and only if
$8n + 1 = (2r + 1)^2$ for some $r \ge 0$. -/
theorem isTriangular_iff_eight_mul_add_one (n : ℕ) :
    IsTriangular n ↔ ∃ r : ℕ, 8 * n + 1 = (2 * r + 1) ^ 2 := by
  rw [isTriangular_iff]
  refine exists_congr fun r ↦ ?_
  have hmul : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
  constructor <;> intro h <;> nlinarith

private lemma exists_ge_isTriangular_prog_of_isSquare {A B : ℕ} (hA : 1 ≤ A) (hB : B < A)
    (hsq : IsSquare ((8 * B + 1 : ℕ) : ZMod (8 * A))) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ IsTriangular (A * m + B) := by
  have : NeZero (8 * A) := ⟨by omega⟩
  obtain ⟨x, hx⟩ := hsq
  set M : ℕ := x.val + (8 * A) * (N + 1)
  have hM_cast : (M : ZMod (8 * A)) = x := by
    dsimp [M]
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  have hM_mod : ((M ^ 2 : ℕ) : ZMod (8 * A)) = ((8 * B + 1 : ℕ) : ZMod (8 * A)) := by
    rw [Nat.cast_pow, hM_cast, sq, ← hx]
  have hM_ge : 8 * A * N + (8 * B + 1) ≤ M ^ 2 := by
    have h1 : 8 * A * (N + 1) ≤ M := by dsimp [M]; omega
    have h2 : 8 ≤ M := by nlinarith
    nlinarith
  have hdvd : 8 * A ∣ M ^ 2 - (8 * B + 1) :=
    (Nat.modEq_iff_dvd' (by omega)).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hM_mod).symm
  obtain ⟨m, hm⟩ := hdvd
  have hM_eq : M ^ 2 = 8 * (A * m + B) + 1 := by
    linarith [Nat.sub_add_cancel (by omega : 8 * B + 1 ≤ M ^ 2)]
  have hodd : M % 2 = 1 := by
    by_contra h0; let q := M / 2
    have hsq_even : M ^ 2 = 4 * q ^ 2 := by rw [show M = 2 * q by omega]; ring
    omega
  refine ⟨m, by nlinarith, (isTriangular_iff_eight_mul_add_one _).mpr ⟨M / 2, ?_⟩⟩
  rw [show 2 * (M / 2) + 1 = M by omega, hM_eq]

private lemma isSquare_of_isTriangular_prog {A B n : ℕ} (htri : IsTriangular (A * n + B)) :
    IsSquare ((8 * B + 1 : ℕ) : ZMod (8 * A)) := by
  obtain ⟨r, hr⟩ := (isTriangular_iff_eight_mul_add_one _).mp htri
  refine ⟨((2 * r + 1 : ℕ) : ZMod (8 * A)), ?_⟩
  have hlhs : ((8 * (A * n + B) + 1 : ℕ) : ZMod (8 * A)) =
      ((8 * B + 1 : ℕ) : ZMod (8 * A)) := by
    rw [show 8 * (A * n + B) + 1 = (8 * A) * n + (8 * B + 1) by ring, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, zero_add]
  rw [← hlhs, congrArg Nat.cast hr, Nat.cast_pow, sq]

/-- Arithmetic-progression criterion modulo $4$: for $A \ge 1$ and $B < A$, we have
$s_1(An + B) \equiv 0 \pmod 4$ for every $n \ge 0$ if and only if $8B + 1$ is not a square in
`ZMod (8 * A)`. -/
theorem forall_s1Coeff_prog_modEq_four_iff {A B : ℕ} (hA : 1 ≤ A) (hB : B < A) :
    (∀ n : ℕ, s1Coeff (A * n + B) ≡ 0 [ZMOD 4]) ↔
      ¬ IsSquare ((8 * B + 1 : ℕ) : ZMod (8 * A)) := by
  simp_rw [s1Coeff_modEq_four_zero_iff]
  refine ⟨fun hall hsq ↦ ?_, fun hnsq n htri ↦ hnsq (isSquare_of_isTriangular_prog htri)⟩
  obtain ⟨m, _, hm⟩ := exists_ge_isTriangular_prog_of_isSquare hA hB hsq 0
  exact hall m hm

/-- Natural-count form of the modulo-$8A$ arithmetic-progression criterion: for $A \ge 1$ and
$B < A$, $s_1(An + B) \bmod 4 = 0$ for every $n \ge 0$ if and only if $8B + 1$ is not a square
modulo $8A$. -/
theorem forall_s1Count_prog_mod_four_iff {A B : ℕ} (hA : 1 ≤ A) (hB : B < A) :
    (∀ n : ℕ, s1Count (A * n + B) % 4 = 0) ↔
      ¬ IsSquare ((8 * B + 1 : ℕ) : ZMod (8 * A)) := by
  simp_rw [s1Count_mod_four_eq_zero_iff, ← s1Coeff_modEq_four_zero_iff]
  exact forall_s1Coeff_prog_modEq_four_iff hA hB

/-- Unrestricted-offset modulo-$8A$ progression criterion: for any $A \ge 1$ and $B \ge 0$,
$s_1(An + B) \equiv 0 \pmod 4$ holds for all $n \ge 0$ if and only if $8B + 1$ is not a square in
`ZMod (8 * A)`. -/
theorem forall_s1Coeff_prog_modEq_four_iff_of_pos {A : ℕ} (hA : 1 ≤ A) (B : ℕ) :
    (∀ n : ℕ, s1Coeff (A * n + B) ≡ 0 [ZMOD 4]) ↔
      ¬ IsSquare ((8 * B + 1 : ℕ) : ZMod (8 * A)) := by
  simp_rw [s1Coeff_modEq_four_zero_iff]
  refine ⟨fun hall hsq ↦ ?_, fun hnsq n htri ↦ hnsq (isSquare_of_isTriangular_prog htri)⟩
  have hcast_eq : ((8 * (B % A) + 1 : ℕ) : ZMod (8 * A)) = ((8 * B + 1 : ℕ) : ZMod (8 * A)) := by
    symm
    rw [show 8 * B + 1 = (8 * A) * (B / A) + (8 * (B % A) + 1) by linarith [Nat.div_add_mod B A],
      Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [← hcast_eq] at hsq
  obtain ⟨m, hm_ge, htri⟩ :=
    exists_ge_isTriangular_prog_of_isSquare hA (Nat.mod_lt B (by omega)) hsq (B / A)
  have heq : A * (m - B / A) + B = A * m + B % A := by
    have hsub : A * (m - B / A) + A * (B / A) = A * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hm_ge]
    linarith [Nat.div_add_mod B A]
  exact hall (m - B / A) (heq.symm ▸ htri)

/-! ### Prime-Modulus Progressions, Exact Count, and Concrete Examples -/

private lemma not_dvd_eight_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ∣ 8 := fun hdvd ↦ by
  rcases (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hdvd)) with
    rfl | rfl
  exacts [hp.ne_one rfl, hp2 rfl]

/-- For an odd prime $p$, $8B + 1$ is a square modulo $8p$ if and only if it is a square modulo
$p$. -/
theorem isSquare_eight_mul_add_one_zmod_eight_mul_prime_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (B : ℕ) :
    IsSquare ((8 * B + 1 : ℕ) : ZMod (8 * p)) ↔ IsSquare ((8 * B + 1 : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  let e : ZMod (8 * p) ≃+* ZMod 8 × ZMod p :=
    ZMod.chineseRemainder (hp.coprime_iff_not_dvd.mpr (not_dvd_eight_of_prime hp hp2)).symm
  have he_sq : ∀ z : ZMod (8 * p), IsSquare z ↔ IsSquare (e z) := fun z ↦
    ⟨fun ⟨x, hx⟩ ↦ ⟨e x, by rw [hx, map_mul]⟩,
      fun ⟨y, hy⟩ ↦ ⟨e.symm y, by rw [← map_mul, ← hy, RingEquiv.symm_apply_apply]⟩⟩
  rw [he_sq, map_natCast e (8 * B + 1)]
  have hsq8 : IsSquare ((8 * B + 1 : ℕ) : ZMod 8) :=
    ⟨1, by push_cast; rw [(by decide : (8 : ZMod 8) = 0), zero_mul, zero_add, mul_one]⟩
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u.2, congrArg Prod.snd hu⟩,
    fun ⟨v, hv⟩ ↦ by obtain ⟨u, hu⟩ := hsq8; exact ⟨(u, v), Prod.ext hu hv⟩⟩

/-- Legendre-symbol criterion for prime-modulus progressions: for an odd prime $p$ and any
$B \ge 0$, $s_1(pn + B) \equiv 0 \pmod 4$ for all $n \ge 0$ if and only if
$\left(\frac{8B + 1}{p}\right) = -1$. -/
theorem forall_s1Coeff_prime_prog_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (B : ℕ) :
    (∀ n : ℕ, s1Coeff (p * n + B) ≡ 0 [ZMOD 4]) ↔ legendreSym p (8 * B + 1) = -1 := by
  have hp : p.Prime := Fact.out
  rw [forall_s1Coeff_prog_modEq_four_iff_of_pos hp.pos B,
    isSquare_eight_mul_add_one_zmod_eight_mul_prime_iff hp2 B, legendreSym.eq_neg_one_iff]
  push_cast; rfl

/-- Natural-count Legendre-symbol criterion for odd primes $p$: $s_1(pn + B) \bmod 4 = 0$ for all
$n \ge 0$ if and only if $\left(\frac{8B + 1}{p}\right) = -1$. -/
theorem forall_s1Count_prime_prog_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (B : ℕ) :
    (∀ n : ℕ, s1Count (p * n + B) % 4 = 0) ↔ legendreSym p (8 * B + 1) = -1 := by
  simp_rw [s1Count_mod_four_eq_zero_iff, ← s1Coeff_modEq_four_zero_iff]
  exact forall_s1Coeff_prime_prog_iff hp2 B

private lemma card_not_isSquare_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((Finset.univ : Finset (ZMod p)).filter fun a : ZMod p ↦ ¬ IsSquare a).card =
      (p - 1) / 2 := by
  classical
  have hp : p.Prime := Fact.out
  set S := (Finset.univ : Finset (ZMod p)).filter fun a : ZMod p ↦ ¬ IsSquare a
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hterm : ∀ a : ZMod p, (1 : ℤ) - quadraticChar (ZMod p) a =
      (if a = 0 then 1 else 0) + (if ¬ IsSquare a then 2 else 0) := fun a ↦ by
    by_cases ha : a = 0
    · subst ha; simp [show IsSquare (0 : ZMod p) from IsSquare.zero]
    · by_cases hsq : IsSquare a
      · simp [ha, hsq, (quadraticChar_one_iff_isSquare ha).mpr hsq]
      · simp [ha, hsq, quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
  have hsum_lhs : ∑ a : ZMod p, ((1 : ℤ) - quadraticChar (ZMod p) a) = (p : ℤ) := by
    rw [Finset.sum_sub_distrib, quadraticChar_sum_zero hchar, sub_zero, Finset.sum_const,
      Finset.card_univ, ZMod.card p]; simp
  have hsum_rhs : ∑ a : ZMod p,
      ((if a = 0 then (1 : ℤ) else 0) + (if ¬ IsSquare a then (2 : ℤ) else 0)) =
      1 + 2 * (S.card : ℤ) := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ a : ZMod p, if a = 0 then (1 : ℤ) else 0) = 1 := by simp
    have h2 : (∑ a : ZMod p, if ¬ IsSquare a then (2 : ℤ) else 0) = 2 * (S.card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [h1, h2]
  have heq : (p : ℤ) = 1 + 2 * (S.card : ℤ) := by
    rw [← hsum_lhs, ← hsum_rhs]; exact Finset.sum_congr rfl fun a _ ↦ hterm a
  have := hp.two_le; omega

/-- Constructive decidability of modulo-four vanishing of `s1Coeff` along $An + B$. -/
scoped instance instDecidableForallS1CoeffProgModEqFour (A B : ℕ) :
    Decidable (∀ n : ℕ, s1Coeff (A * n + B) ≡ 0 [ZMOD 4]) :=
  match A with
  | 0 =>
    decidable_of_iff (8 * B + 1 ≠ (2 * (Nat.sqrt (8 * B + 1) / 2) + 1) ^ 2) <| by
      simp_rw [zero_mul, zero_add, forall_const, s1Coeff_modEq_four_zero_iff,
        isTriangular_iff_eight_mul_add_one]
      refine not_congr ⟨fun h ↦ ⟨_, h⟩, fun ⟨r, hr⟩ ↦ ?_⟩
      rw [hr, sq, Nat.sqrt_eq, show (2 * r + 1) / 2 = r by omega]; ring
  | k + 1 =>
    let _ : NeZero (8 * (k + 1)) := ⟨by omega⟩
    decidable_of_iff (¬ IsSquare ((8 * B + 1 : ℕ) : ZMod (8 * (k + 1)))) <| by
      exact (forall_s1Coeff_prog_modEq_four_iff_of_pos (by omega) B).symm

/-- Constructive decidability of divisibility by $4$ of `s1Count` along $An + B$. -/
scoped instance instDecidableForallS1CountProgModFour (A B : ℕ) :
    Decidable (∀ n : ℕ, s1Count (A * n + B) % 4 = 0) :=
  decidable_of_iff (∀ n : ℕ, s1Coeff (A * n + B) ≡ 0 [ZMOD 4]) <| by
    exact forall_congr' fun n ↦ by rw [s1Coeff_modEq_four_zero_iff, s1Count_mod_four_eq_zero_iff]

/-- For each odd prime $p$, there are exactly $(p - 1)/2$ residue classes $0 \le B < p$ for which
$s_1(pn + B) \equiv 0 \pmod 4$ holds for all $n \ge 0$. -/
theorem card_prime_mod_four_progressions {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((Finset.range p).filter fun B ↦ ∀ n : ℕ, s1Coeff (p * n + B) ≡ 0 [ZMOD 4]).card =
      (p - 1) / 2 := by
  classical
  have hp : p.Prime := Fact.out
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [show (8 : ZMod p) = ((8 : ℕ) : ZMod p) by norm_num]
    exact fun h0 ↦ not_dvd_eight_of_prime hp hp2 ((ZMod.natCast_eq_zero_iff 8 p).mp h0)
  have hfilter : ((Finset.range p).filter fun B ↦ ∀ n : ℕ, s1Coeff (p * n + B) ≡ 0 [ZMOD 4]) =
      (Finset.range p).filter fun (B : ℕ) ↦ ¬ IsSquare ((8 * B + 1 : ℕ) : ZMod p) := by
    refine Finset.filter_congr fun B _ ↦ ?_
    rw [forall_s1Coeff_prime_prog_iff hp2 B, legendreSym.eq_neg_one_iff]; push_cast; rfl
  rw [hfilter, ← card_not_isSquare_zmod hp2]
  refine Finset.card_bij (fun (B : ℕ) _ ↦ ((8 * B + 1 : ℕ) : ZMod p)) (fun B hB ↦ ?_)
    (fun B₁ hB₁ B₂ hB₂ heq ↦ ?_) (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hB ⊢; exact hB.2
  · simp only [Finset.mem_filter, Finset.mem_range] at hB₁ hB₂; push_cast at heq
    rw [← ZMod.val_natCast_of_lt hB₁.1, ← ZMod.val_natCast_of_lt hB₂.1,
      mul_left_cancel₀ h8 (add_right_cancel heq)]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    let x : ZMod p := (8 : ZMod p)⁻¹ * (a - 1)
    have hx_eq : 8 * x + 1 = a := by
      dsimp [x]; rw [← mul_assoc, mul_inv_cancel₀ h8, one_mul, sub_add_cancel]
    refine ⟨x.val, ?_, by push_cast; rw [ZMod.natCast_zmod_val, hx_eq]⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    push_cast; rw [ZMod.natCast_zmod_val, hx_eq]; exact ⟨ZMod.val_lt x, ha⟩

/-- Natural-count formulation of the $(p - 1)/2$ prime-progression count. -/
theorem card_prime_mod_four_count_progressions {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((Finset.range p).filter fun B ↦ ∀ n : ℕ, s1Count (p * n + B) % 4 = 0).card =
      (p - 1) / 2 := by
  have hcongr : ((Finset.range p).filter fun B ↦ ∀ n : ℕ, s1Count (p * n + B) % 4 = 0) =
      (Finset.range p).filter fun B ↦ ∀ n : ℕ, s1Coeff (p * n + B) ≡ 0 [ZMOD 4] :=
    Finset.filter_congr fun B _ ↦ forall_congr' fun n ↦ by
      rw [s1Count_mod_four_eq_zero_iff, s1Coeff_modEq_four_zero_iff]
  rw [hcongr, card_prime_mod_four_progressions hp2]

private lemma s1Count_prime_prog_mod_four {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (B : ℕ)
    (hnsq : ¬ IsSquare ((8 * B + 1 : ℕ) : ZMod p)) (n : ℕ) : s1Count (p * n + B) % 4 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  exact (forall_s1Count_prime_prog_iff hp2 B).mpr
    (by rw [legendreSym.eq_neg_one_iff]; simpa using hnsq) n

/-- Modulo-four vanishing along $3n + 2$: $s_1(3n + 2) \bmod 4 = 0$ for all $n \ge 0$. -/
theorem s1Count_three_mul_add_two_mod_four (n : ℕ) : s1Count (3 * n + 2) % 4 = 0 := by
  exact s1Count_prime_prog_mod_four (by decide) (by decide) 2 (by decide) n

/-- Modulo-four vanishing along $5n + 2$: $s_1(5n + 2) \bmod 4 = 0$ for all $n \ge 0$. -/
theorem s1Count_five_mul_add_two_mod_four (n : ℕ) : s1Count (5 * n + 2) % 4 = 0 := by
  exact s1Count_prime_prog_mod_four (by decide) (by decide) 2 (by decide) n

/-- Modulo-four vanishing along $5n + 4$: $s_1(5n + 4) \bmod 4 = 0$ for all $n \ge 0$. -/
theorem s1Count_five_mul_add_four_mod_four (n : ℕ) : s1Count (5 * n + 4) % 4 = 0 := by
  exact s1Count_prime_prog_mod_four (by decide) (by decide) 4 (by decide) n

/-- Modulo-four vanishing along $7n + 2$: $s_1(7n + 2) \bmod 4 = 0$ for all $n \ge 0$. -/
theorem s1Count_seven_mul_add_two_mod_four (n : ℕ) : s1Count (7 * n + 2) % 4 = 0 := by
  exact s1Count_prime_prog_mod_four (by decide) (by decide) 2 (by decide) n

/-- Modulo-four vanishing along $7n + 4$: $s_1(7n + 4) \bmod 4 = 0$ for all $n \ge 0$. -/
theorem s1Count_seven_mul_add_four_mod_four (n : ℕ) : s1Count (7 * n + 4) % 4 = 0 := by
  exact s1Count_prime_prog_mod_four (by decide) (by decide) 4 (by decide) n

/-- Modulo-four vanishing along $7n + 5$: $s_1(7n + 5) \bmod 4 = 0$ for all $n \ge 0$. -/
theorem s1Count_seven_mul_add_five_mod_four (n : ℕ) : s1Count (7 * n + 5) % 4 = 0 := by
  exact s1Count_prime_prog_mod_four (by decide) (by decide) 5 (by decide) n

/-! ### Binary Quadratic Form $x^2 + 2y^2$ and the Companion Parity Conjecture -/

private lemma sq_add_two_sq_mul {a b x₁ y₁ x₂ y₂ : ℤ}
    (ha : x₁ ^ 2 + 2 * y₁ ^ 2 = a) (hb : x₂ ^ 2 + 2 * y₂ ^ 2 = b) :
    (x₁ * x₂ - 2 * y₁ * y₂) ^ 2 + 2 * (x₁ * y₂ + y₁ * x₂) ^ 2 = a * b := by
  rw [← ha, ← hb]; ring

private lemma prime_dvd_of_dvd_sq_add_two_sq {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) {x y : ℤ} (hdvd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hnsq : ¬ IsSquare ((-2 : ℤ) : ZMod p) := fun hsq ↦ by
    have := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mp (by simpa using hsq); omega
  exact legendreSym.prime_dvd_of_eq_neg_one (by rwa [legendreSym.eq_neg_one_iff])
    (by simpa [sub_neg_eq_add] using hdvd)

private lemma even_padicValNat_of_sq_add_two_sq {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 5 ∨ p % 8 = 7) :
    ∀ m : ℕ, m ≠ 0 → (∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (m : ℤ)) → Even (padicValNat p m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm ⟨x, y, hxy⟩
    by_cases hdvd : p ∣ m
    · obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ :=
        prime_dvd_of_dvd_sq_add_two_sq hp hp8 (hxy ▸ Int.natCast_dvd_natCast.mpr hdvd)
      have hfactor : (p : ℤ) ^ 2 * (x' ^ 2 + 2 * y' ^ 2) = (m : ℤ) := by
        linarith [show (p * x') ^ 2 + 2 * (p * y') ^ 2 =
          (p : ℤ) ^ 2 * (x' ^ 2 + 2 * y' ^ 2) by ring]
      have hdvd2 : p ^ 2 ∣ m :=
        Int.natCast_dvd_natCast.mp ⟨x' ^ 2 + 2 * y' ^ 2, by push_cast; exact hfactor.symm⟩
      set k := m / p ^ 2
      have hmk : p ^ 2 * k = m := Nat.mul_div_cancel' hdvd2
      have hk_ne : k ≠ 0 := fun hk0 ↦ hm (by rw [← hmk, hk0, mul_zero])
      have hk_lt : k < m := hmk ▸
        lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk_ne) (by have := hp.two_le; nlinarith)
      have hk_eq : x' ^ 2 + 2 * y' ^ 2 = (k : ℤ) :=
        mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero))
          (by rw [hfactor, ← hmk]; push_cast; ring)
      rw [← hmk, Nat.padicValNat_def, multiplicity_base_pow_mul hp.one_lt hk_ne 2,
        ← Nat.padicValNat_def]
      exact (ih k hk_lt hk_ne ⟨x', y', hk_eq⟩).add ⟨1, rfl⟩
    · have hzero : padicValNat p m = 0 := by
        rw [Nat.padicValNat_def]; by_contra hne
        exact hdvd (dvd_of_one_le_multiplicity (Nat.pos_of_ne_zero hne))
      rw [hzero]; exact Even.zero

private lemma sq_add_two_sq_of_prime_mod_eight {p : ℕ} (hp : p.Prime)
    (hp8 : p % 8 = 1 ∨ p % 8 = 3) : ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mpr hp8
  let s := Nat.sqrt p + 1
  let S : Finset (ℕ × ℕ) := Finset.range s ×ˢ Finset.range s
  have hcard : (Finset.univ : Finset (ZMod p)).card < S.card := by
    rw [Finset.card_univ, ZMod.card p, Finset.card_product, Finset.card_range]
    exact Nat.lt_succ_sqrt p
  obtain ⟨ab₁, hab₁, ab₂, hab₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun ab : ℕ × ℕ ↦ (ab.1 : ZMod p) + u * (ab.2 : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
  set x : ℤ := (ab₁.1 : ℤ) - (ab₂.1 : ℤ)
  set y : ℤ := (ab₁.2 : ℤ) - (ab₂.2 : ℤ)
  have hxy_pos : 0 < x ^ 2 + 2 * y ^ 2 := by
    by_contra hle
    have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact hne (Prod.ext (by omega) (by omega))
  have hsqrt_lt : (Nat.sqrt p : ℤ) ^ 2 < (p : ℤ) := by
    have hlt : Nat.sqrt p * Nat.sqrt p < p := lt_of_le_of_ne (Nat.sqrt_le p) fun heq ↦ by
      rcases hp.eq_one_or_self_of_dvd (Nat.sqrt p) ⟨Nat.sqrt p, heq.symm⟩ with _ | _ <;>
        · have := hp.two_le; nlinarith
    exact_mod_cast (by rwa [sq] : Nat.sqrt p ^ 2 < p)
  simp only [S, Finset.mem_product, Finset.mem_range, s] at hab₁ hab₂
  have hx_lt : x ^ 2 < (p : ℤ) := by
    have : -(Nat.sqrt p : ℤ) ≤ x ∧ x ≤ (Nat.sqrt p : ℤ) := ⟨by omega, by omega⟩; nlinarith
  have hy_lt : y ^ 2 < (p : ℤ) := by
    have : -(Nat.sqrt p : ℤ) ≤ y ∧ y ≤ (Nat.sqrt p : ℤ) := ⟨by omega, by omega⟩; nlinarith
  have hdvd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hx_mod : (x : ZMod p) = -u * (y : ZMod p) := by
      dsimp [x, y] at *; push_cast; linear_combination hfeq
    push_cast; rw [hx_mod]
    calc (-u * (y : ZMod p)) ^ 2 + 2 * (y : ZMod p) ^ 2
        = (u * u + 2) * (y : ZMod p) ^ 2 := by ring
      _ = 0 := by rw [← hu]; ring
  obtain ⟨k, hk⟩ := hdvd
  have hk_cases : k = 1 ∨ k = 2 := by
    have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have : 1 ≤ k ∧ k ≤ 2 := ⟨by nlinarith, by nlinarith⟩; omega
  rcases hk_cases with rfl | rfl
  · exact ⟨x, y, by simpa using hk⟩
  · have hx_even : 2 ∣ x := by
      by_contra hodd
      have h1 : (2 * (x / 2) + 1) ^ 2 = 4 * (x / 2) ^ 2 + 4 * (x / 2) + 1 := by ring
      rw [show x = 2 * (x / 2) + 1 by omega, h1] at hk; omega
    obtain ⟨z, hz⟩ := hx_even; rw [hz] at hk
    exact ⟨y, z, by linarith [show (2 * z) ^ 2 + 2 * y ^ 2 = 2 * (y ^ 2 + 2 * z ^ 2) by ring]⟩

private lemma padicValNat_div_of_coprime {q d m : ℕ} (hq : q.Prime) (hcop : Nat.Coprime q d)
    (hdvd : d ∣ m) : padicValNat q (m / d) = padicValNat q m := by
  have : Fact q.Prime := ⟨hq⟩
  rw [Nat.padicValNat_def, Nat.multiplicity_div' hcop hdvd, ← Nat.padicValNat_def]

/-- Positive-integer representation criterion for $x^2 + 2y^2$: for $m \ne 0$, $m = x^2 + 2y^2$
is solvable in integers if and only if every prime $p \equiv 5, 7 \pmod 8$ divides $m$ to an
even power. -/
theorem sq_add_two_sq_iff_even_padicValNat {m : ℕ} (hm : m ≠ 0) :
    (∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (m : ℤ)) ↔
      ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (padicValNat p m) := by
  refine ⟨fun hrep p hp hp8 ↦ even_padicValNat_of_sq_add_two_sq hp hp8 m hm hrep, ?_⟩
  revert hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm heven
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨1, 0, by norm_num⟩
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hdvd : p ∣ m := Nat.minFac_dvd m
      by_cases hp2 : p = 2
      · rw [hp2] at hdvd
        set k := m / 2
        have hmk : 2 * k = m := Nat.mul_div_cancel' hdvd
        have hk_ne : k ≠ 0 := fun hk0 ↦ hm (by rw [← hmk, hk0, mul_zero])
        have hk_even : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (padicValNat q k) :=
          fun q hq hq8 ↦ by
            have hcop : Nat.Coprime q 2 := hq.coprime_iff_not_dvd.mpr fun hq2 ↦ by
              rcases (Nat.dvd_prime Nat.prime_two).mp hq2 with rfl | rfl <;> omega
            rw [padicValNat_div_of_coprime hq hcop hdvd]; exact heven q hq hq8
        obtain ⟨x₂, y₂, hxy₂⟩ := ih k (by omega) hk_ne hk_even
        refine ⟨0 * x₂ - 2 * 1 * y₂, 0 * y₂ + 1 * x₂, ?_⟩
        rw [sq_add_two_sq_mul (a := 2) (b := (k : ℤ)) (by norm_num) hxy₂, ← hmk]; push_cast; ring
      · by_cases hp13 : p % 8 = 1 ∨ p % 8 = 3
        · set k := m / p
          have hmk : p * k = m := Nat.mul_div_cancel' hdvd
          have hk_ne : k ≠ 0 := fun hk0 ↦ hm (by rw [← hmk, hk0, mul_zero])
          have hk_lt : k < m := hmk ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk_ne) hp.one_lt
          have hk_even : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (padicValNat q k) :=
            fun q hq hq8 ↦ by
              rw [padicValNat_div_of_coprime hq ((Nat.coprime_primes hq hp).mpr (by omega)) hdvd]
              exact heven q hq hq8
          obtain ⟨x₁, y₁, hxy₁⟩ := sq_add_two_sq_of_prime_mod_eight hp hp13
          obtain ⟨x₂, y₂, hxy₂⟩ := ih k hk_lt hk_ne hk_even
          refine ⟨x₁ * x₂ - 2 * y₁ * y₂, x₁ * y₂ + y₁ * x₂, ?_⟩
          rw [sq_add_two_sq_mul hxy₁ hxy₂, ← hmk]; push_cast; ring
        · have hp57 : p % 8 = 5 ∨ p % 8 = 7 := by
            have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2); omega
          have : Fact p.Prime := ⟨hp⟩
          have hev_p : Even (padicValNat p m) := heven p hp hp57
          have hge2 : 2 ≤ padicValNat p m := by
            have h1 : 1 ≤ padicValNat p m := by
              rw [Nat.padicValNat_def]; exact one_le_multiplicity_of_dvd hm hdvd
            obtain ⟨t, ht⟩ := hev_p; omega
          have hdvd2 : p ^ 2 ∣ m :=
            (multiplicity_dvd_iff_le hm).mpr (by rwa [← Nat.padicValNat_def])
          set k := m / p ^ 2
          have hmk : p ^ 2 * k = m := Nat.mul_div_cancel' hdvd2
          have hk_ne : k ≠ 0 := fun hk0 ↦ hm (by rw [← hmk, hk0, mul_zero])
          have hk_lt : k < m := hmk ▸
            lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk_ne) (by have := hp.two_le; nlinarith)
          have hk_even : ∀ q : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) → Even (padicValNat q k) :=
            fun q hq hq8 ↦ by
              by_cases hqp : q = p
              · subst hqp
                rw [Nat.padicValNat_def, Nat.multiplicity_div_pow hdvd2, ← Nat.padicValNat_def]
                obtain ⟨t, ht⟩ := hev_p; exact ⟨t - 1, by omega⟩
              · rw [padicValNat_div_of_coprime hq
                  (((Nat.coprime_primes hq hp).mpr hqp).pow_right 2) hdvd2]
                exact heven q hq hq8
          obtain ⟨x₂, y₂, hxy₂⟩ := ih k hk_lt hk_ne hk_even
          have hp_rep : (p : ℤ) ^ 2 + 2 * (0 : ℤ) ^ 2 = ((p ^ 2 : ℕ) : ℤ) := by push_cast; ring
          refine ⟨(p : ℤ) * x₂ - 2 * 0 * y₂, (p : ℤ) * y₂ + 0 * x₂, ?_⟩
          rw [sq_add_two_sq_mul hp_rep hxy₂, ← hmk]; push_cast; ring

/-- Arithmetic equivalence for $8n + 9$: $8n + 9$ has a prime factor $p \equiv 5, 7 \pmod 8$ to
an odd exponent if and only if $8n + 9$ is not represented by $x^2 + 2y^2$. -/
theorem exists_odd_padicValNat_mod_eight_iff_not_sq_add_two_sq (n : ℕ) :
    (∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ Odd (padicValNat p (8 * n + 9))) ↔
      ¬ ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (8 * n + 9 : ℤ) := by
  have h := sq_add_two_sq_iff_even_padicValNat (m := 8 * n + 9) (by omega)
  have hcast : ((8 * n + 9 : ℕ) : ℤ) = (8 * n + 9 : ℤ) := by push_cast; ring
  rw [← hcast, h]; push Not; rfl

/-- Conjectural parity law for the odd companion coefficients $t_o(n)$: whenever $8n + 9$ has a
prime divisor $p \equiv 5, 7 \pmod 8$ to odd exponent, $t_o(n)$ is even. -/
def ToParityConjecture : Prop :=
  ∀ n : ℕ, (∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ Odd (padicValNat p (8 * n + 9))) →
    Even (toCount n)

theorem toParityConjecture_def : ToParityConjecture =
    ∀ n : ℕ, (∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ Odd (padicValNat p (8 * n + 9))) →
      Even (toCount n) := by rfl

@[simp, grind =] theorem toParityConjecture_iff : ToParityConjecture ↔
    ∀ n : ℕ, (∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ Odd (padicValNat p (8 * n + 9))) →
      Even (toCount n) := by rfl

/-- Equivalent formulation of `ToParityConjecture` in terms of non-representation of $8n + 9$ by
the binary quadratic form $x^2 + 2y^2$. -/
theorem toParityConjecture_iff_not_sq_add_two_sq : ToParityConjecture ↔
    ∀ n : ℕ, (¬ ∃ x y : ℤ, x ^ 2 + 2 * y ^ 2 = (8 * n + 9 : ℤ)) → Even (toCount n) := by
  rw [toParityConjecture_iff]
  exact forall_congr' fun n ↦ by rw [exists_odd_padicValNat_mod_eight_iff_not_sq_add_two_sq]

end Papers.arxiv_2606_30208
