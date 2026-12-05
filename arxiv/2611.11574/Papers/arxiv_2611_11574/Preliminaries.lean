module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franco Golfieri and Victor N. Schv\"ollner,
   "On the $\Delta$-primitive squares conjecture", arXiv:2611.11574 (v1),
   https://arxiv.org/abs/2611.11574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11574.Defs
public import PaperLib.NumberTheory.LucasLehmer.StrongDivisibility
public import PaperLib.NumberTheory.LucasLehmer.ModPrime
public import PaperLib.NumberTheory.Diophantine.FourTermProgression

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Preliminaries for "On the $\Delta$-primitive squares conjecture"

This module formalizes Section 1 (`eq:fermat`) and Section 2 (`sec:tools`) of Franco Golfieri and
Victor N. Schvöllner, *On the $\Delta$-primitive squares conjecture* (`arXiv:2611.11574v1`).

## Main declarations

* `Papers.«arxiv-2611.11574».mem_factorDiffSet_iff_isSquare`,
  `Papers.«arxiv-2611.11574».hasDeltaProperty_iff_exists_sq`: Fermat's factorization criterion
  (`eq:fermat`).
* `Papers.«arxiv-2611.11574».isDeltaTriple_eq_iff`,
  `Papers.«arxiv-2611.11574».hasDeltaProperty_iff_exists_isDeltaTriple`: characterization of
  $\mathbb{N}(\Delta)$ via $\Delta$-triples (`tool:caracterizacion`, `eq:tool-delta`,
  `eq:tool-delta2`).
* `Papers.«arxiv-2611.11574».HasDeltaProperty.mul_sq`,
  `Papers.«arxiv-2611.11574».exists_isDeltaPrimitive_mul_sq`,
  `Papers.«arxiv-2611.11574».isDeltaTriple_F1`: square closure and $F_1$ (`tool:rescaling`).
* `Papers.«arxiv-2611.11574».pellU_sq_sub_three_mul_pellV_sq`,
  `Papers.«arxiv-2611.11574».pell_eq_iff_exists`,
  `Papers.«arxiv-2611.11574».pellU_even_iff_odd`, `Papers.«arxiv-2611.11574».pellV_two_mul`,
  `Papers.«arxiv-2611.11574».gcd_pellV`,
  `Papers.«arxiv-2611.11574».pellV_rank_dvd_sub_legendreSym`,
  `Papers.«arxiv-2611.11574».prime_dvd_pellV_iff_lucasRank_dvd`: Pell sequence $(u_k, v_k)$
  properties, strong divisibility, and rank of apparition via `LucasSequence`.
* `Papers.«arxiv-2611.11574».lt_and_lt_two_mul_of_isDeltaTriple`: `tool:y/x` ($1 < y/x < 2$).
* `Papers.«arxiv-2611.11574».no_duplicatedDeltaTriple_of_isSquare`: `thm:no-dup-squares` via
  Euler's theorem (`Int.not_isSquare_four_ap_prod`).
* `Papers.«arxiv-2611.11574».exists_duplicatedDeltaTriple_iff_sq_add`: characterization of
  duplicated $\Delta$-triples in terms of $h^2 + n$ and $h^2 + 4n$.
* `Papers.«arxiv-2611.11574».isDeltaTriple_n1`, `Papers.«arxiv-2611.11574».isSquare_n1_iff`,
  `Papers.«arxiv-2611.11574».n1_eq_sq_of_pellU`: the family $n_1(t)$ (`thm:F1`).
-/

public section

namespace Papers.arxiv_2611_11574

open PaperLib

/-! ### Fermat's factorization criterion (`eq:fermat`) -/

/-- `eq:fermat`: For $n \ge 1$, $h \in D^*_n$ if and only if $h^2 + 4n$ is a perfect square. -/
theorem mem_factorDiffSet_iff_isSquare {n h : ℕ} (hn : 1 ≤ n) :
    h ∈ factorDiffSet n ↔ IsSquare (h ^ 2 + 4 * n) := by
  rw [mem_factorDiffSet_ordered_iff]
  constructor
  · rintro ⟨a, b, _, hle, rfl, rfl⟩
    refine ⟨a + b, ?_⟩
    have hZ : ((b - a : ℕ) : ℤ) ^ 2 + 4 * ((a : ℤ) * b) = ((a : ℤ) + b) ^ 2 := by
      have hsub : ((b - a : ℕ) : ℤ) = b - a := Int.ofNat_sub hle
      rw [hsub]
      ring
    have hN : (b - a) ^ 2 + 4 * (a * b) = (a + b) ^ 2 := by exact_mod_cast hZ
    rw [hN, sq]
  · rintro ⟨w, hw⟩
    have hsq : h ^ 2 + 4 * n = w ^ 2 := by rw [hw, sq]
    have hhw : h < w := by
      by_contra hle
      push Not at hle
      have : w ^ 2 ≤ h ^ 2 := Nat.pow_le_pow_left hle 2
      omega
    have hmod : (w - h) % 2 = 0 ∧ (w + h) % 2 = 0 := by
      have hpar : w ^ 2 % 2 = h ^ 2 % 2 := by omega
      have hwh : w % 2 = h % 2 := by
        have hw2 : w ^ 2 % 2 = (w % 2) ^ 2 % 2 := Nat.pow_mod w 2 2
        have hh2 : h ^ 2 % 2 = (h % 2) ^ 2 % 2 := Nat.pow_mod h 2 2
        rcases Nat.mod_two_eq_zero_or_one w with hw0 | hw1 <;>
          rcases Nat.mod_two_eq_zero_or_one h with hh0 | hh1 <;>
          simp_all
      omega
    let a := (w - h) / 2
    let b := (w + h) / 2
    have ha2 : 2 * a = w - h := by omega
    have hb2 : 2 * b = w + h := by omega
    have ha1 : 1 ≤ a := by omega
    have hle : a ≤ b := by omega
    have hab : a * b = n := by
      have h4 : 4 * (a * b) = (2 * a) * (2 * b) := by ring
      rw [ha2, hb2, mul_comm (w - h) (w + h), ← Nat.sq_sub_sq] at h4
      omega
    exact ⟨a, b, ha1, hle, hab, by omega⟩

/-- `eq:fermat` (additive form): For $n \ge 1$, $n \in \mathbb{N}(\Delta)$ if and only if there
exist positive integers $h_1, h_2 \ge 1$ such that $h_1^2 + 4n$, $h_2^2 + 4n$, and
$(h_1 + h_2)^2 + 4n$ are all perfect squares. -/
theorem hasDeltaProperty_iff_exists_sq {n : ℕ} (hn : 1 ≤ n) :
    HasDeltaProperty n ↔
      ∃ h₁ h₂ : ℕ, 1 ≤ h₁ ∧ 1 ≤ h₂ ∧
        IsSquare (h₁ ^ 2 + 4 * n) ∧ IsSquare (h₂ ^ 2 + 4 * n) ∧
          IsSquare ((h₁ + h₂) ^ 2 + 4 * n) := by
  rw [hasDeltaProperty_def]
  constructor
  · rintro ⟨_, ⟨s, hs1, hs2⟩⟩
    rw [mem_factorDiffSumSet_iff] at hs2
    rcases hs2 with ⟨h₁, h₂, hh1, h1ne, hh2, h2ne, rfl⟩
    refine ⟨h₁, h₂, Nat.pos_of_ne_zero h1ne, Nat.pos_of_ne_zero h2ne, ?_, ?_, ?_⟩
    · exact (mem_factorDiffSet_iff_isSquare hn).mp hh1
    · exact (mem_factorDiffSet_iff_isSquare hn).mp hh2
    · exact (mem_factorDiffSet_iff_isSquare hn).mp hs1
  · rintro ⟨h₁, h₂, h1pos, h2pos, hs1, hs2, hs3⟩
    refine ⟨hn, ⟨h₁ + h₂, ?_, ?_⟩⟩
    · exact (mem_factorDiffSet_iff_isSquare hn).mpr hs3
    · rw [mem_factorDiffSumSet_iff]
      exact ⟨h₁, h₂, (mem_factorDiffSet_iff_isSquare hn).mpr hs1, by omega,
        (mem_factorDiffSet_iff_isSquare hn).mpr hs2, by omega, rfl⟩

/-- For $n \ge 1$, $0 \in D^*_n$ if and only if $n$ is a perfect square (`sec:intro`). -/
theorem zero_mem_factorDiffSet_iff {n : ℕ} (hn : 1 ≤ n) :
    0 ∈ factorDiffSet n ↔ IsSquare n := by
  rw [mem_factorDiffSet_iff_isSquare hn, zero_pow two_ne_zero, zero_add]
  constructor
  · rintro ⟨w, hw⟩
    have h2 : 2 ∣ w := by
      have : 2 ∣ w ^ 2 := ⟨2 * n, by rw [sq, ← hw]; ring⟩
      exact Nat.prime_two.dvd_of_dvd_pow this
    rcases h2 with ⟨k, rfl⟩
    exact ⟨k, by linarith⟩
  · rintro ⟨k, rfl⟩
    exact ⟨2 * k, by ring⟩

/-! ### Characterization via $\Delta$-triples (`tool:caracterizacion`) -/

private lemma div_sub_lt_div_sub_of_lt {n d₁ d₂ : ℕ} (hd1 : 1 ≤ d₁) (hd12 : d₁ < d₂)
    (h1 : d₁ ∣ n) (h2 : d₂ ∣ n) (hd2_sq : d₂ ^ 2 < n) :
    n / d₂ - d₂ < n / d₁ - d₁ := by
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hd2_sq
  have h1q : d₁ * (n / d₁) = n := Nat.mul_div_cancel' h1
  have h2q : d₂ * (n / d₂) = n := Nat.mul_div_cancel' h2
  have hd2q : d₂ < n / d₂ := by
    by_contra hle
    push Not at hle
    have : n = d₂ * (n / d₂) := h2q.symm
    nlinarith [sq d₂]
  have hq : n / d₂ ≤ n / d₁ := by
    by_contra hlt
    push Not at hlt
    have : d₁ * (n / d₁) < d₂ * (n / d₂) := by nlinarith
    omega
  omega

/-- `eq:tool-delta` $\leftrightarrow$ `eq:tool-delta2`: algebraic equivalence for divisors
$1 < x < y \le z$ of $n$ with $x^2, y^2, z^2 < n$. -/
theorem isDeltaTriple_eq_iff {n x y z : ℕ} (hx : 1 < x) (hxy : x < y) (hyz : y ≤ z)
    (hz2 : z ^ 2 < n) (hxn : x ∣ n) (hyn : y ∣ n) (hzn : z ∣ n) :
    n / x - x = (n / y - y) + (n / z - z) ↔
      (x * y + x * z - y * z) * n = x * y * z * (z + y - x) := by
  have hx2 : x ^ 2 < n := lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hz2
  have hy2 : y ^ 2 < n := lt_of_le_of_lt (Nat.pow_le_pow_left hyz 2) hz2
  have hxq : x * (n / x) = n := Nat.mul_div_cancel' hxn
  have hyq : y * (n / y) = n := Nat.mul_div_cancel' hyn
  have hzq : z * (n / z) = n := Nat.mul_div_cancel' hzn
  have hx_lt : x < n / x := by
    by_contra hle; push Not at hle
    nlinarith [sq x]
  have hy_lt : y < n / y := by
    by_contra hle; push Not at hle
    nlinarith [sq y]
  have hz_lt : z < n / z := by
    by_contra hle; push Not at hle
    nlinarith [sq z]
  have hzy_gt_x : x < z + y := by omega
  have hxqZ : (x : ℤ) * ((n / x : ℕ) : ℤ) = n := by exact_mod_cast hxq
  have hyqZ : (y : ℤ) * ((n / y : ℕ) : ℤ) = n := by exact_mod_cast hyq
  have hzqZ : (z : ℤ) * ((n / z : ℕ) : ℤ) = n := by exact_mod_cast hzq
  have hidZ :
      ((x * y + x * z - y * z : ℤ) * n - (x * y * z : ℤ) * (z + y - x)) =
        (x : ℤ) * y * z *
          ((((n / y : ℕ) : ℤ) - y) + (((n / z : ℕ) : ℤ) - z) -
            (((n / x : ℕ) : ℤ) - x)) := by
    calc ((x * y + x * z - y * z : ℤ) * n - (x * y * z : ℤ) * (z + y - x))
      _ = (y * z : ℤ) * (x * ((n / x : ℕ) : ℤ)) * (-1) +
            (x * z : ℤ) * (y * ((n / y : ℕ) : ℤ)) +
            (x * y : ℤ) * (z * ((n / z : ℕ) : ℤ)) -
            (x * y * z : ℤ) * (z + y - x) := by
          rw [hxqZ, hyqZ, hzqZ]; ring
      _ = (x : ℤ) * y * z *
            ((((n / y : ℕ) : ℤ) - y) + (((n / z : ℕ) : ℤ) - z) -
              (((n / x : ℕ) : ℤ) - x)) := by
          ring
  have hxyz_pos : (0 : ℤ) < (x : ℤ) * y * z := by
    have hx0 : 0 < x := by omega
    have hy0 : 0 < y := by omega
    have hz0 : 0 < z := by omega
    positivity
  constructor
  · intro h
    have hZ : (((n / x : ℕ) : ℤ) - x) =
        (((n / y : ℕ) : ℤ) - y) + (((n / z : ℕ) : ℤ) - z) := by
      have h' : ((n / x - x : ℕ) : ℤ) =
          ((n / y - y : ℕ) : ℤ) + ((n / z - z : ℕ) : ℤ) := by
        exact_mod_cast h
      rwa [Int.ofNat_sub hx_lt.le, Int.ofNat_sub hy_lt.le, Int.ofNat_sub hz_lt.le] at h'
    have halg : (x * y + x * z - y * z : ℤ) * n = (x * y * z : ℤ) * (z + y - x) := by
      have hzero : (((n / y : ℕ) : ℤ) - y) + (((n / z : ℕ) : ℤ) - z) -
          (((n / x : ℕ) : ℤ) - x) = 0 := by linarith
      rw [hzero, mul_zero] at hidZ
      linarith
    have hpos : (0 : ℤ) < (x * y + x * z - y * z : ℤ) * n := by
      rw [halg]
      have : (0 : ℤ) < (z : ℤ) + y - x := by omega
      positivity
    have hn_pos : (0 : ℤ) < n := by
      have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hz2
      exact_mod_cast this
    have hxy_yz : y * z ≤ x * y + x * z := by
      have : (0 : ℤ) < x * y + x * z - y * z := by nlinarith
      omega
    have hcast :
        (((x * y + x * z - y * z) * n : ℕ) : ℤ) = ((x * y * z * (z + y - x) : ℕ) : ℤ) := by
      push_cast [Int.ofNat_sub hxy_yz, Int.ofNat_sub hzy_gt_x.le]
      exact halg
    exact_mod_cast hcast
  · intro h
    have hrhs_pos : 0 < x * y * z * (z + y - x) := by
      have : 0 < x := by omega
      have : 0 < y := by omega
      have : 0 < z := by omega
      have : 0 < z + y - x := by omega
      positivity
    have hlhs_pos : 0 < (x * y + x * z - y * z) * n := h ▸ hrhs_pos
    have hxy_yz : y * z < x * y + x * z := by
      by_contra hle; push Not at hle
      have : x * y + x * z - y * z = 0 := by omega
      simp [this] at hlhs_pos
    have halg : (x * y + x * z - y * z : ℤ) * n = (x * y * z : ℤ) * (z + y - x) := by
      have hcast : (((x * y + x * z - y * z) * n : ℕ) : ℤ) =
          ((x * y * z * (z + y - x) : ℕ) : ℤ) := by
        exact_mod_cast h
      rwa [Nat.cast_mul, Nat.cast_mul, Int.ofNat_sub hxy_yz.le, Int.ofNat_sub hzy_gt_x.le,
        Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_mul] at hcast
    have hprod : (x : ℤ) * y * z *
        ((((n / y : ℕ) : ℤ) - y) + (((n / z : ℕ) : ℤ) - z) -
          (((n / x : ℕ) : ℤ) - x)) = 0 := by
      linarith [hidZ, halg]
    have hzero := (mul_eq_zero.mp hprod).resolve_left hxyz_pos.ne'
    have hZ : (((n / x : ℕ) : ℤ) - x) =
        (((n / y : ℕ) : ℤ) - y) + (((n / z : ℕ) : ℤ) - z) := by
      linarith
    have hZ' : ((n / x - x : ℕ) : ℤ) = ((n / y - y + (n / z - z) : ℕ) : ℤ) := by
      push_cast [Int.ofNat_sub hx_lt.le, Int.ofNat_sub hy_lt.le, Int.ofNat_sub hz_lt.le]
      exact hZ
    exact_mod_cast hZ'

/-- Any $\Delta$-triple $(x, y, z)$ for $n$ witnesses $n \in \mathbb{N}(\Delta)$. -/
theorem HasDeltaProperty.of_isDeltaTriple {n x y z : ℕ} (h : IsDeltaTriple n x y z) :
    HasDeltaProperty n := by
  rw [isDeltaTriple_def] at h
  rcases h with ⟨hx, hxy, hyz, hz2, hxn, hyn, hzn, heq⟩
  have hn1 : 1 ≤ n := by nlinarith
  have hx2 : x ^ 2 < n := lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hz2
  have hy2 : y ^ 2 < n := lt_of_le_of_lt (Nat.pow_le_pow_left hyz 2) hz2
  have hxq : x * (n / x) = n := Nat.mul_div_cancel' hxn
  have hyq : y * (n / y) = n := Nat.mul_div_cancel' hyn
  have hzq : z * (n / z) = n := Nat.mul_div_cancel' hzn
  have hx_lt : x < n / x := by
    by_contra hle; push Not at hle; nlinarith [sq x]
  have hy_lt : y < n / y := by
    by_contra hle; push Not at hle; nlinarith [sq y]
  have hz_lt : z < n / z := by
    by_contra hle; push Not at hle; nlinarith [sq z]
  have hmem : ∀ d, 1 ≤ d → d < n / d → d * (n / d) = n →
      n / d - d ∈ factorDiffSet n := by
    intro d hd hlt hmul
    exact mem_factorDiffSet_ordered_iff.mpr ⟨d, n / d, hd, hlt.le, hmul, rfl⟩
  rw [hasDeltaProperty_def]
  refine ⟨hn1, ⟨n / x - x, hmem x (by omega) hx_lt hxq, ?_⟩⟩
  rw [mem_factorDiffSumSet_iff]
  exact ⟨n / y - y, n / z - z, hmem y (by omega) hy_lt hyq, by omega,
    hmem z (by omega) hz_lt hzq, by omega, heq⟩

/-- `tool:caracterizacion`: A natural number $n$ lies in $\mathbb{N}(\Delta)$ if and only if
it admits a $\Delta$-triple $(x, y, z)$. -/
theorem hasDeltaProperty_iff_exists_isDeltaTriple {n : ℕ} :
    HasDeltaProperty n ↔ ∃ x y z : ℕ, IsDeltaTriple n x y z := by
  constructor
  · intro hn
    rw [hasDeltaProperty_def] at hn
    rcases hn with ⟨hn1, ⟨s, hs1, hs2⟩⟩
    rw [mem_factorDiffSumSet_iff] at hs2
    rcases hs2 with ⟨h₁, h₂, hh1, h1ne, hh2, h2ne, rfl⟩
    rw [mem_factorDiffSet_ordered_iff] at hs1 hh1 hh2
    rcases hs1 with ⟨x, a, hx1, hxa, hxmul, hsa⟩
    rcases hh1 with ⟨y, b, hy1, hyb, hymul, hh1b⟩
    rcases hh2 with ⟨z, c, hz1, hzc, hzmul, hh2c⟩
    have hx_lt_a : x < a := by omega
    have hy_lt_b : y < b := by omega
    have hz_lt_c : z < c := by omega
    have hxn : x ∣ n := ⟨a, hxmul.symm⟩
    have hyn : y ∣ n := ⟨b, hymul.symm⟩
    have hzn : z ∣ n := ⟨c, hzmul.symm⟩
    have ha_eq : a = n / x := (Nat.mul_div_cancel_left a (by omega : 0 < x)).symm.trans
      (by rw [hxmul])
    have hb_eq : b = n / y := (Nat.mul_div_cancel_left b (by omega : 0 < y)).symm.trans
      (by rw [hymul])
    have hc_eq : c = n / z := (Nat.mul_div_cancel_left c (by omega : 0 < z)).symm.trans
      (by rw [hzmul])
    have hx2 : x ^ 2 < n := by
      rw [← hxmul, sq]; exact Nat.mul_lt_mul_of_pos_left hx_lt_a (by omega)
    have hy2 : y ^ 2 < n := by
      rw [← hymul, sq]; exact Nat.mul_lt_mul_of_pos_left hy_lt_b (by omega)
    have hz2 : z ^ 2 < n := by
      rw [← hzmul, sq]; exact Nat.mul_lt_mul_of_pos_left hz_lt_c (by omega)
    have hmain : ∀ y' z' : ℕ, 1 ≤ y' → 1 ≤ z' → y' ≤ z' → y' ^ 2 < n →
        z' ^ 2 < n → y' ∣ n → z' ∣ n → 0 < n / y' - y' → 0 < n / z' - z' →
        n / x - x = (n / y' - y') + (n / z' - z') →
        IsDeltaTriple n x y' z' := by
      intro y' z' hy'1 hz'1 hyz' hy'2 hz'2 hy'n hz'n hdy hdz heq'
      have hy'_gt1 : 1 < y' := by
        by_contra hle; have hy'eq : y' = 1 := by omega
        subst hy'eq
        simp only [Nat.div_one] at heq'
        have hx_le : n / x - x ≤ n - 1 := by
          have : n / x ≤ n := Nat.div_le_self n x
          omega
        omega
      have hz'_gt1 : 1 < z' := by omega
      have hdivy : n / y' ≤ n / 2 := Nat.div_le_div_left hy'_gt1 (by omega)
      have hdivz : n / z' ≤ n / 2 := Nat.div_le_div_left hz'_gt1 (by omega)
      have hx_gt1 : 1 < x := by
        by_contra hle; have hxeq : x = 1 := by omega
        subst hxeq
        simp only [Nat.div_one] at heq'
        omega
      have hlt_xy : x < y' := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hyx
        · omega
        · have := div_sub_lt_div_sub_of_lt hy'1 hyx hy'n hxn hx2
          omega
      rw [isDeltaTriple_def]
      exact ⟨hx_gt1, hlt_xy, hyz', hz'2, hxn, hy'n, hz'n, heq'⟩
    rcases le_total y z with hyz | hzy
    · refine ⟨x, y, z, hmain y z hy1 hz1 hyz hy2 hz2 hyn hzn ?_ ?_ ?_⟩
      · omega
      · omega
      · omega
    · refine ⟨x, z, y, hmain z y hz1 hy1 hzy hz2 hy2 hzn hyn ?_ ?_ ?_⟩
      · omega
      · omega
      · omega
  · rintro ⟨x, y, z, h⟩
    exact HasDeltaProperty.of_isDeltaTriple h

/-- $1 \notin \mathbb{N}(\Delta)$ (`prop:min-S`). -/
theorem not_hasDeltaProperty_one : ¬ HasDeltaProperty 1 := by
  rw [hasDeltaProperty_iff_exists_isDeltaTriple]
  rintro ⟨x, y, z, h⟩
  rw [isDeltaTriple_def] at h
  rcases h with ⟨hx, _, _, hz2, _⟩
  nlinarith

/-- $9 \notin \mathbb{N}(\Delta)$ (`thm:main`). -/
theorem not_hasDeltaProperty_nine : ¬ HasDeltaProperty 9 := by
  rw [hasDeltaProperty_iff_exists_isDeltaTriple]
  rintro ⟨x, y, z, h⟩
  rw [isDeltaTriple_def] at h
  rcases h with ⟨hx, hxy, hyz, hz2, _⟩
  have hlt : z < 3 := by nlinarith
  omega

/-! ### Rescaling and the family $F_1$ (`tool:rescaling`) -/

/-- `tool:rescaling` (part 1): If $n \in \mathbb{N}(\Delta)$, then
$\alpha^2 n \in \mathbb{N}(\Delta)$ for every $\alpha \ge 1$. -/
theorem HasDeltaProperty.mul_sq {n : ℕ} (hn : HasDeltaProperty n) {α : ℕ} (hα : 1 ≤ α) :
    HasDeltaProperty (α ^ 2 * n) := by
  rw [hasDeltaProperty_iff_exists_isDeltaTriple] at hn ⊢
  rcases hn with ⟨x, y, z, h⟩
  rw [isDeltaTriple_def] at h
  rcases h with ⟨hx, hxy, hyz, hz2, hxn, hyn, hzn, heq⟩
  refine ⟨α * x, α * y, α * z, ?_⟩
  rw [isDeltaTriple_def]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_, ?_⟩
  · calc (α * z) ^ 2 = α ^ 2 * z ^ 2 := by ring
      _ < α ^ 2 * n := Nat.mul_lt_mul_of_pos_left hz2 (by positivity)
  · rcases hxn with ⟨q, rfl⟩
    exact ⟨α * q, by ring⟩
  · rcases hyn with ⟨q, rfl⟩
    exact ⟨α * q, by ring⟩
  · rcases hzn with ⟨q, rfl⟩
    exact ⟨α * q, by ring⟩
  · have hdiv : ∀ d : ℕ, 1 ≤ d → d ∣ n → (α ^ 2 * n) / (α * d) = α * (n / d) := by
      intro d hd ⟨q, hq⟩
      have hq' : n / d = q := by rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
      rw [hq', hq, show α ^ 2 * (d * q) = (α * d) * (α * q) by ring,
        Nat.mul_div_cancel_left (α * q) (by positivity)]
    have hx_le : x ≤ n / x := by
      rcases hxn with ⟨q, hq⟩
      have hq' : n / x = q := by rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
      have hx2 : x ^ 2 < n := lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) 2) hz2
      nlinarith
    have hy_le : y ≤ n / y := by
      rcases hyn with ⟨q, hq⟩
      have hq' : n / y = q := by rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
      have hy2 : y ^ 2 < n := lt_of_le_of_lt (Nat.pow_le_pow_left hyz 2) hz2
      nlinarith
    have hz_le : z ≤ n / z := by
      rcases hzn with ⟨q, hq⟩
      have hq' : n / z = q := by rw [hq]; exact Nat.mul_div_cancel_left q (by omega)
      nlinarith
    rw [hdiv x (by omega) hxn, hdiv y (by omega) hyn, hdiv z (by omega) hzn,
      ← Nat.mul_sub, ← Nat.mul_sub, ← Nat.mul_sub, ← Nat.mul_add, heq]

/-- `tool:rescaling` (part 2): Every $n \in \mathbb{N}(\Delta)$ is either $\Delta$-primitive or of
the form $\alpha^2 m$ with $\alpha \ge 2$ and $m$ $\Delta$-primitive. -/
theorem exists_isDeltaPrimitive_mul_sq {n : ℕ} (hn : HasDeltaProperty n) :
    IsDeltaPrimitive n ∨ ∃ α m : ℕ, 2 ≤ α ∧ n = α ^ 2 * m ∧ IsDeltaPrimitive m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hp : IsDeltaPrimitive n
    · exact Or.inl hp
    · right
      rw [isDeltaPrimitive_def] at hp
      have hex : ∃ α m : ℕ,
          2 ≤ α ∧ 2 ≤ m ∧ n = α ^ 2 * m ∧ HasDeltaProperty m := by
        by_contra hnot
        exact hp ⟨hn, hnot⟩
      rcases hex with ⟨α, m, hα, hm2, rfl, hm⟩
      have hm_lt : m < α ^ 2 * m := by
        have hα2 : 4 ≤ α ^ 2 := by nlinarith
        nlinarith
      rcases ih m hm_lt hm with hm_prim | ⟨β, m', hβ, rfl, hm'_prim⟩
      · exact ⟨α, m, hα, rfl, hm_prim⟩
      · refine ⟨α * β, m', by nlinarith, by ring, hm'_prim⟩

/-- `tool:rescaling` (part 3): For every $x \ge 2$, $(x, 2x - 1, 2x - 1)$ is a $\Delta$-triple
for $F_1(x) = x(2x - 1)(3x - 2)$. -/
theorem isDeltaTriple_F1 {x : ℕ} (hx : 2 ≤ x) :
    IsDeltaTriple (F1 x) x (2 * x - 1) (2 * x - 1) := by
  rw [isDeltaTriple_def, F1_apply]
  have h1 : 1 < x := hx
  have h2 : x < 2 * x - 1 := by omega
  have h3 : 2 * x - 1 ≤ 2 * x - 1 := le_rfl
  have h4 : (2 * x - 1) ^ 2 < x * (2 * x - 1) * (3 * x - 2) := by
    have h3x : 4 ≤ 3 * x - 2 := by omega
    have h2x_le : 2 * x - 1 ≤ 2 * x := Nat.sub_le _ _
    have : 2 * x - 1 < x * (3 * x - 2) := by nlinarith
    calc (2 * x - 1) ^ 2 = (2 * x - 1) * (2 * x - 1) := sq _
      _ < x * (3 * x - 2) * (2 * x - 1) := Nat.mul_lt_mul_of_pos_right this (by omega)
      _ = x * (2 * x - 1) * (3 * x - 2) := by ring
  have hdx : x ∣ x * (2 * x - 1) * (3 * x - 2) := ⟨(2 * x - 1) * (3 * x - 2), by ring⟩
  have hdy : 2 * x - 1 ∣ x * (2 * x - 1) * (3 * x - 2) := ⟨x * (3 * x - 2), by ring⟩
  have hdivx : x * (2 * x - 1) * (3 * x - 2) / x = (2 * x - 1) * (3 * x - 2) := by
    rw [show x * (2 * x - 1) * (3 * x - 2) = x * ((2 * x - 1) * (3 * x - 2)) by ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  have hdivy : x * (2 * x - 1) * (3 * x - 2) / (2 * x - 1) = x * (3 * x - 2) := by
    rw [show x * (2 * x - 1) * (3 * x - 2) = (2 * x - 1) * (x * (3 * x - 2)) by ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  refine ⟨h1, h2, h3, h4, hdx, hdy, hdy, ?_⟩
  rw [hdivx, hdivy]
  have hZ : (((2 * x - 1) * (3 * x - 2) - x : ℕ) : ℤ) =
      2 * (((x * (3 * x - 2) - (2 * x - 1) : ℕ) : ℤ)) := by
    have ha : x ≤ (2 * x - 1) * (3 * x - 2) := by nlinarith
    have hb : 2 * x - 1 ≤ x * (3 * x - 2) := by nlinarith
    have hc : 1 ≤ 2 * x := by omega
    have hd : 2 ≤ 3 * x := by omega
    rw [Int.ofNat_sub ha, Int.ofNat_sub hb]
    push_cast [Int.ofNat_sub hc, Int.ofNat_sub hd]
    ring
  have hN : (2 * x - 1) * (3 * x - 2) - x = 2 * (x * (3 * x - 2) - (2 * x - 1)) := by
    exact_mod_cast hZ
  omega

/-- For every $x \ge 2$, $F_1(x) \in \mathbb{N}(\Delta)$. -/
theorem hasDeltaProperty_F1 {x : ℕ} (hx : 2 ≤ x) : HasDeltaProperty (F1 x) :=
  HasDeltaProperty.of_isDeltaTriple (isDeltaTriple_F1 hx)

/-! ### Pell sequence $(u_k, v_k)$ for $u^2 - 3v^2 = 1$ (`sec:tools`) -/

/-- The Pell pair $(u_k, v_k)$ satisfies $u_k^2 - 3 v_k^2 = 1$ (`eq:pell`). -/
theorem pellU_sq_sub_three_mul_pellV_sq (k : ℕ) :
    (pellU k : ℤ) ^ 2 - 3 * (pellV k : ℤ) ^ 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pellU_succ, pellV_succ]
    push_cast
    linear_combination ih

/-- $u_k \ge 1$ for all $k \ge 0$. -/
theorem pellU_pos (k : ℕ) : 1 ≤ pellU k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pellU_succ]; omega

/-- $v_k \ge 1$ for all $k \ge 1$. -/
theorem pellV_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ pellV k := by
  rcases k with _ | k
  · omega
  · rw [pellV_succ]
    have := pellU_pos k
    omega

/-- $(u_k)_{k \ge 0}$ is strictly increasing. -/
theorem pellU_strictMono : StrictMono pellU := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [pellU_succ]
  have := pellU_pos k
  omega

/-- $(v_k)_{k \ge 0}$ is strictly increasing. -/
theorem pellV_strictMono : StrictMono pellV := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [pellV_succ]
  have := pellU_pos k
  omega

/-- Second-order recurrence for $u_k$: $u_{k + 2} = 4 u_{k + 1} - u_k$. -/
theorem pellU_add_two (k : ℕ) : pellU (k + 2) + pellU k = 4 * pellU (k + 1) := by
  simp only [pellU_succ, pellV_succ]
  ring

/-- Second-order recurrence for $v_k$: $v_{k + 2} = 4 v_{k + 1} - v_k$. -/
theorem pellV_add_two (k : ℕ) : pellV (k + 2) + pellV k = 4 * pellV (k + 1) := by
  simp only [pellU_succ, pellV_succ]
  ring

/-- Identification with `LinearRecurrence.lucasU 4 1`: $(v_k : \mathbb{Z}) = U_k(4, 1)$. -/
theorem pellV_eq_lucasU (k : ℕ) : (pellV k : ℤ) = LinearRecurrence.lucasU (4 : ℤ) 1 k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hrec : (pellV (k + 2) : ℤ) = 4 * (pellV (k + 1) : ℤ) - (pellV k : ℤ) := by
      have := congrArg (Nat.cast (R := ℤ)) (pellV_add_two k)
      push_cast at this
      linarith
    rw [hrec, LinearRecurrence.lucasU_add_two, one_mul, ih0, ih1]

/-- Identification with `LinearRecurrence.lucasV 4 1`: $2 u_k = V_k(4, 1)$. -/
theorem two_mul_pellU_eq_lucasV (k : ℕ) :
    2 * (pellU k : ℤ) = LinearRecurrence.lucasV (4 : ℤ) 1 k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    have hrec : (pellU (k + 2) : ℤ) = 4 * (pellU (k + 1) : ℤ) - (pellU k : ℤ) := by
      have := congrArg (Nat.cast (R := ℤ)) (pellU_add_two k)
      push_cast at this
      linarith
    rw [LinearRecurrence.lucasV_add_two, one_mul, ← ih0, ← ih1]
    linarith

/-- $u_k$ is even if and only if $k$ is odd (`sec:tools`). -/
theorem pellU_even_iff_odd (k : ℕ) : Even (pellU k) ↔ Odd k := by
  have hpar : ∀ m : ℕ, Even (pellU (2 * m + 1)) ∧ Odd (pellU (2 * m)) := by
    intro m
    induction m with
    | zero => exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
    | succ m ih =>
      have h1 : pellU (2 * (m + 1)) + pellU (2 * m) = 4 * pellU (2 * m + 1) := pellU_add_two _
      have h2 : pellU (2 * (m + 1) + 1) + pellU (2 * m + 1) = 4 * pellU (2 * (m + 1)) :=
        pellU_add_two _
      have hodd : Odd (pellU (2 * (m + 1))) := by
        rcases ih.2 with ⟨a, ha⟩
        refine ⟨2 * pellU (2 * m + 1) - a - 1, ?_⟩
        omega
      have heven : Even (pellU (2 * (m + 1) + 1)) := by
        rcases ih.1 with ⟨b, hb⟩
        refine ⟨2 * pellU (2 * (m + 1)) - b, ?_⟩
        omega
      exact ⟨heven, hodd⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hodd := (hpar m).2
    rw [show m + m = 2 * m by omega]
    constructor
    · intro he
      exfalso
      exact Nat.not_odd_iff_even.mpr he hodd
    · intro ho
      exfalso
      exact Nat.not_even_iff_odd.mpr ho ⟨m, by ring⟩
  · constructor
    · intro _
      exact ⟨m, rfl⟩
    · intro _
      exact (hpar m).1

/-- Double-angle identity $v_{2k} = 2 u_k v_k$ (`sec:tools`). -/
theorem pellV_two_mul (k : ℕ) : pellV (2 * k) = 2 * pellU k * pellV k := by
  have hZ : (pellV (2 * k) : ℤ) = (2 * pellU k * pellV k : ℕ) := by
    rw [pellV_eq_lucasU, LinearRecurrence.lucasU_two_mul, ← pellV_eq_lucasU,
      ← two_mul_pellU_eq_lucasV]
    push_cast
    ring
  exact_mod_cast hZ

/-- Strong divisibility for $(v_k)$ (`eq:strong`): $\gcd(v_j, v_k) = v_{\gcd(j, k)}$. -/
theorem gcd_pellV (j k : ℕ) : Nat.gcd (pellV j) (pellV k) = pellV (Nat.gcd j k) := by
  have h := LucasSequence.gcd_lucasU (P := 4) (Q := 1) isCoprime_one_right j k
  rw [← pellV_eq_lucasU j, ← pellV_eq_lucasU k, ← pellV_eq_lucasU (j.gcd k),
    Int.natAbs_natCast] at h
  exact h

/-- All positive integer solutions of $u^2 - 3v^2 = 1$ are $(u_k, v_k)$ with $k \ge 1$
(`eq:pell`). -/
theorem pell_eq_iff_exists {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (u : ℤ) ^ 2 - 3 * (v : ℤ) ^ 2 = 1 ↔
      ∃ k : ℕ, 1 ≤ k ∧ u = pellU k ∧ v = pellV k := by
  constructor
  · intro heq
    induction u using Nat.strong_induction_on generalizing v with
    | ind u ih =>
      have hu2 : 2 ≤ u := by
        by_contra hlt
        have : u = 1 := by omega
        subst this
        have hv1Z : (1 : ℤ) ≤ v := by exact_mod_cast hv
        norm_num at heq
        nlinarith
      rcases eq_or_lt_of_le hu2 with rfl | hu_gt2
      · have hv1 : v = 1 := by
          by_contra hlt
          have hv2Z : (2 : ℤ) ≤ v := by omega
          norm_num at heq
          nlinarith
        subst hv1
        exact ⟨1, le_rfl, rfl, rfl⟩
      · have hv2 : 2 ≤ v := by
          by_contra hlt
          have : v = 1 := by omega
          subst this
          have hu3Z : (3 : ℤ) ≤ u := by exact_mod_cast hu_gt2
          norm_num at heq
          nlinarith
        have hlt1 : 3 * v < 2 * u := by
          have h1 : (2 * (u : ℤ)) ^ 2 - (3 * (v : ℤ)) ^ 2 = 3 * (v : ℤ) ^ 2 + 4 := by
            linear_combination 4 * heq
          have hv1Z : (1 : ℤ) ≤ v := by exact_mod_cast hv
          have : (3 * (v : ℤ)) ^ 2 < (2 * (u : ℤ)) ^ 2 := by nlinarith
          nlinarith
        have hlt2 : u < 2 * v := by
          have h2 : (2 * (v : ℤ)) ^ 2 - (u : ℤ) ^ 2 = (v : ℤ) ^ 2 - 1 := by
            linear_combination -heq
          have hv2Z : (2 : ℤ) ≤ v := by exact_mod_cast hv2
          have : (u : ℤ) ^ 2 < (2 * (v : ℤ)) ^ 2 := by nlinarith
          nlinarith
        have hlt3 : 2 * u - 3 * v < u := by
          have h3 : (3 * (v : ℤ)) ^ 2 - (u : ℤ) ^ 2 = 6 * (v : ℤ) ^ 2 - 1 := by
            linear_combination -heq
          have hv1Z : (1 : ℤ) ≤ v := by exact_mod_cast hv
          have : (u : ℤ) ^ 2 < (3 * (v : ℤ)) ^ 2 := by nlinarith
          have : (u : ℤ) < 3 * v := by nlinarith
          omega
        let u' := 2 * u - 3 * v
        let v' := 2 * v - u
        have hu'1 : 1 ≤ u' := by omega
        have hv'1 : 1 ≤ v' := by omega
        have heq' : (u' : ℤ) ^ 2 - 3 * (v' : ℤ) ^ 2 = 1 := by
          have hu'Z : (u' : ℤ) = 2 * u - 3 * v := by exact_mod_cast Int.ofNat_sub hlt1.le
          have hv'Z : (v' : ℤ) = 2 * v - u := by exact_mod_cast Int.ofNat_sub hlt2.le
          rw [hu'Z, hv'Z]
          linear_combination heq
        obtain ⟨k, hk1, hu'k, hv'k⟩ := ih u' hlt3 hu'1 hv'1 heq'
        refine ⟨k + 1, by omega, ?_, ?_⟩
        · rw [pellU_succ, ← hu'k, ← hv'k]
          omega
        · rw [pellV_succ, ← hu'k, ← hv'k]
          omega
  · rintro ⟨k, _, rfl, rfl⟩
    exact pellU_sq_sub_three_mul_pellV_sq k

/-- Rank of apparition for $(v_m)$ modulo a prime $\ell \ge 5$: $\ell \mid v_m$ if and only if
$r(\ell) \mid m$, where $r(\ell) = \mathrm{lucasRank}(4, 1, \ell)$. -/
theorem prime_dvd_pellV_iff_lucasRank_dvd {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ5 : 5 ≤ ℓ) (m : ℕ) :
    ℓ ∣ pellV m ↔ lucasRank 4 1 ℓ ∣ m := by
  have hℓ2 : ℓ ≠ 2 := by omega
  have hQ : ¬ (ℓ : ℤ) ∣ 1 := fun h ↦ hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp h)
  have hZ : ℓ ∣ pellV m ↔ (ℓ : ℤ) ∣ LinearRecurrence.lucasU 4 1 m := by
    rw [← pellV_eq_lucasU, Int.natCast_dvd_natCast]
  exact hZ.trans (LucasSequence.int_dvd_lucasU_iff_lucasRank_dvd hℓ hℓ2 hQ m)

/-- For a prime $\ell \ge 5$, the rank of apparition $r(\ell)$ satisfies $2 \le r(\ell)$ and
$r(\ell) \mid \bigl|\ell - \left(\frac{3}{\ell}\right)\bigr|$ (`sec:tools`). -/
theorem pellV_rank_dvd_sub_legendreSym {ℓ : ℕ} [Fact ℓ.Prime] (hℓ5 : 5 ≤ ℓ) :
    2 ≤ lucasRank 4 1 ℓ ∧
      lucasRank 4 1 ℓ ∣ ((ℓ : ℤ) - legendreSym ℓ 3).natAbs := by
  have hℓ : ℓ.Prime := Fact.out
  have hℓ2 : ℓ ≠ 2 := by omega
  have hQ : ¬ (ℓ : ℤ) ∣ 1 := fun h ↦ hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp h)
  have hr2 := LucasSequence.two_le_lucasRank_of_prime_not_dvd_Q (P := 4) hℓ hQ
  have hdvd := LucasSequence.lucasRank_dvd_sub_legendreSym (p := ℓ) (P := 4) (Q := 1) hℓ2 hQ
  have h2z : ((2 : ℤ) : ZMod ℓ) ≠ 0 := by
    intro h0
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 ℓ).mp h0
    have h2' : ℓ ∣ 2 := Int.natCast_dvd_natCast.mp this
    have := Nat.le_of_dvd (by decide) h2'
    omega
  have hleg : legendreSym ℓ (4 ^ 2 - 4 * 1) = legendreSym ℓ 3 := by
    rw [show (4 ^ 2 - 4 * 1 : ℤ) = 2 ^ 2 * 3 by norm_num,
      legendreSym.mul, legendreSym.sq_one' ℓ h2z, one_mul]
  rw [hleg] at hdvd
  exact ⟨hr2, hdvd⟩

/-! ### Ratio bound and non-existence of duplicated $\Delta$-triples on squares -/

/-- `tool:y/x`: If $(x, y, z)$ is a $\Delta$-triple for $n$, then $x < y < 2x$. -/
theorem lt_and_lt_two_mul_of_isDeltaTriple {n x y z : ℕ} (h : IsDeltaTriple n x y z) :
    x < y ∧ y < 2 * x := by
  rw [isDeltaTriple_def] at h
  rcases h with ⟨hx, hxy, hyz, hz2, hxn, hyn, hzn, heq⟩
  refine ⟨hxy, ?_⟩
  have h2 := (isDeltaTriple_eq_iff hx hxy hyz hz2 hxn hyn hzn).mp heq
  have hrhs_pos : 0 < x * y * z * (z + y - x) := by
    have : 0 < x := by omega
    have : 0 < y := by omega
    have : 0 < z := by omega
    have : 0 < z + y - x := by omega
    positivity
  have hlhs_pos : 0 < (x * y + x * z - y * z) * n := h2 ▸ hrhs_pos
  have hlt : y * z < x * y + x * z := by
    by_contra hle; push Not at hle
    have : x * y + x * z - y * z = 0 := by omega
    simp [this] at hlhs_pos
  by_contra hle
  push Not at hle
  have h1 : x * z ≤ (y - x) * z := Nat.mul_le_mul_right z (by omega)
  have h2' : x * y ≤ x * z := Nat.mul_le_mul_left x hyz
  have h3 : (y - x) * z + x * z = y * z := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : x ≤ y)]
  omega

/-- `thm:no-dup-squares`: A perfect square has no duplicated $\Delta$-triple. -/
theorem no_duplicatedDeltaTriple_of_isSquare {n : ℕ} (hn : IsSquare n) {x y z : ℕ} :
    ¬ IsDuplicatedDeltaTriple n x y z := by
  intro hdup
  rw [isDuplicatedDeltaTriple_def] at hdup
  rcases hdup with ⟨hdt, rfl⟩
  obtain ⟨_, h2xy⟩ := lt_and_lt_two_mul_of_isDeltaTriple hdt
  rw [isDeltaTriple_def] at hdt
  rcases hdt with ⟨hx, hxy, _, hz2, hxn, hyn, _, heq⟩
  have heq2 := (isDeltaTriple_eq_iff hx hxy le_rfl hz2 hxn hyn hyn).mp heq
  let c := 2 * x - y
  let δ := y - x
  have hc1 : 1 ≤ c := by omega
  have hδ1 : 1 ≤ δ := by omega
  have hx_eq : x = c + δ := by omega
  have hy_eq : y = c + 2 * δ := by omega
  have hprod : c ^ 2 * n = c * (c + δ) * (c + 2 * δ) * (c + 3 * δ) := by
    have hmul : c * n = x * y * (2 * y - x) := by
      have hc' : x * y + x * y - y * y = y * c := by
        rw [Nat.mul_sub_left_distrib, show y * (2 * x) = x * y + x * y by ring]
      have h2yx : y + y - x = 2 * y - x := by omega
      rw [hc', h2yx] at heq2
      have hy0 : 0 < y := by omega
      have hcancel : y * (c * n) = y * (x * y * (2 * y - x)) := by
        calc y * (c * n) = y * c * n := by ring
          _ = x * y * y * (2 * y - x) := heq2
          _ = y * (x * y * (2 * y - x)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hy0 hcancel
    calc c ^ 2 * n = c * (c * n) := by ring
      _ = c * (x * y * (2 * y - x)) := by rw [hmul]
      _ = c * (c + δ) * (c + 2 * δ) * (c + 3 * δ) := by
          rw [hx_eq, hy_eq, show 2 * (c + 2 * δ) - (c + δ) = c + 3 * δ by omega]
          ring
  let g := c.gcd δ
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left δ hc1
  let c' := c / g
  let δ' := δ / g
  have hc_eq : c = g * c' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left c δ)).symm
  have hδ_eq : δ = g * δ' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right c δ)).symm
  have hc'1 : 1 ≤ c' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hc_eq; omega
  have hδ'1 : 1 ≤ δ' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hδ_eq; omega
  have hcop : c'.Coprime δ' := Nat.coprime_div_gcd_div_gcd hg_pos
  rcases hn with ⟨k, rfl⟩
  have hg2 : g ^ 2 * (c' * (c' + δ') * (c' + 2 * δ') * (c' + 3 * δ')) = (c' * k) ^ 2 := by
    have hg4 : g ^ 2 * (g ^ 2 * (c' * (c' + δ') * (c' + 2 * δ') * (c' + 3 * δ'))) =
        g ^ 2 * (c' * k) ^ 2 := by
      calc g ^ 2 * (g ^ 2 * (c' * (c' + δ') * (c' + 2 * δ') * (c' + 3 * δ')))
        _ = (g * c') * (g * c' + g * δ') * (g * c' + 2 * (g * δ')) *
              (g * c' + 3 * (g * δ')) := by ring
        _ = c * (c + δ) * (c + 2 * δ) * (c + 3 * δ) := by rw [← hc_eq, ← hδ_eq]
        _ = c ^ 2 * (k * k) := hprod.symm
        _ = (g * c') ^ 2 * (k * k) := by rw [← hc_eq]
        _ = g ^ 2 * (c' * k) ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) hg4
  have hg_dvd : g ∣ c' * k := (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨_, hg2.symm⟩
  obtain ⟨w, hw⟩ := hg_dvd
  have hsq : IsSquare (c' * (c' + δ') * (c' + 2 * δ') * (c' + 3 * δ')) := by
    refine ⟨w, ?_⟩
    have hmul : g ^ 2 * (c' * (c' + δ') * (c' + 2 * δ') * (c' + 3 * δ')) = g ^ 2 * (w * w) := by
      rw [hg2, hw]
      ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) hmul
  exact Nat.not_isSquare_four_ap_prod hc'1 hδ'1 hcop hsq

/-- `sec:tools` (L217): For $n \ge 1$, $n$ admits a duplicated $\Delta$-triple if and only if
there exists $h \ge 1$ such that both $h^2 + n$ and $h^2 + 4n$ are perfect squares. -/
theorem exists_duplicatedDeltaTriple_iff_sq_add {n : ℕ} (hn : 1 ≤ n) :
    (∃ x y z : ℕ, IsDuplicatedDeltaTriple n x y z) ↔
      ∃ h : ℕ, 1 ≤ h ∧ IsSquare (h ^ 2 + n) ∧ IsSquare (h ^ 2 + 4 * n) := by
  constructor
  · rintro ⟨x, y, z, hdup⟩
    rw [isDuplicatedDeltaTriple_def] at hdup
    rcases hdup with ⟨hdt, rfl⟩
    rw [isDeltaTriple_def] at hdt
    rcases hdt with ⟨hx, hxy, hyz, hz2, hxn, hyn, hzn, heq⟩
    let h := n / y - y
    have hyq : y * (n / y) = n := Nat.mul_div_cancel' hyn
    have hy_lt : y < n / y := by
      by_contra hle; push Not at hle
      nlinarith [sq y]
    have hh1 : 1 ≤ h := by omega
    have hh_mem : h ∈ factorDiffSet n :=
      mem_factorDiffSet_ordered_iff.mpr ⟨y, n / y, by omega, hy_lt.le, hyq, rfl⟩
    have h2h_eq : n / x - x = 2 * h := by omega
    have hxq : x * (n / x) = n := Nat.mul_div_cancel' hxn
    have hx2 : x ^ 2 < n := lt_of_le_of_lt (Nat.pow_le_pow_left hxy.le 2) hz2
    have hx_lt : x < n / x := by
      by_contra hle; push Not at hle
      nlinarith [sq x]
    have h2h_mem : 2 * h ∈ factorDiffSet n :=
      mem_factorDiffSet_ordered_iff.mpr ⟨x, n / x, by omega, hx_lt.le, hxq, h2h_eq⟩
    have hs1 : IsSquare (h ^ 2 + 4 * n) := (mem_factorDiffSet_iff_isSquare hn).mp hh_mem
    have hs2 : IsSquare ((2 * h) ^ 2 + 4 * n) := (mem_factorDiffSet_iff_isSquare hn).mp h2h_mem
    have hs3 : IsSquare (h ^ 2 + n) := by
      rcases hs2 with ⟨w, hw⟩
      have h4 : 4 * (h ^ 2 + n) = w ^ 2 := by rw [sq w, ← hw]; ring
      have h2w : 2 ∣ w := Nat.prime_two.dvd_of_dvd_pow ⟨2 * (h ^ 2 + n), by rw [← h4]; ring⟩
      rcases h2w with ⟨u, rfl⟩
      exact ⟨u, by linarith⟩
    exact ⟨h, hh1, hs3, hs1⟩
  · rintro ⟨h, hh1, ⟨u, hu⟩, hs1⟩
    have hs2 : IsSquare ((2 * h) ^ 2 + 4 * n) := by
      refine ⟨2 * u, ?_⟩
      have hu' : h ^ 2 + n = u * u := hu
      linarith
    have hh_mem : h ∈ factorDiffSet n := (mem_factorDiffSet_iff_isSquare hn).mpr hs1
    have h2h_mem : 2 * h ∈ factorDiffSet n := (mem_factorDiffSet_iff_isSquare hn).mpr hs2
    rw [mem_factorDiffSet_ordered_iff] at hh_mem h2h_mem
    rcases hh_mem with ⟨y, b, hy1, hyb, hy_mul, hby⟩
    rcases h2h_mem with ⟨x, a, hx1, hxa, hx_mul, hax⟩
    have hy_lt_b : y < b := by omega
    have hx_lt_a : x < a := by omega
    have hxn : x ∣ n := ⟨a, hx_mul.symm⟩
    have hyn : y ∣ n := ⟨b, hy_mul.symm⟩
    have ha_eq : a = n / x := (Nat.mul_div_cancel_left a (by omega : 0 < x)).symm.trans
      (by rw [hx_mul])
    have hb_eq : b = n / y := (Nat.mul_div_cancel_left b (by omega : 0 < y)).symm.trans
      (by rw [hy_mul])
    have hx2 : x ^ 2 < n := by
      rw [← hx_mul, sq]
      exact Nat.mul_lt_mul_of_pos_left hx_lt_a (by omega)
    have hy2 : y ^ 2 < n := by
      rw [← hy_mul, sq]
      exact Nat.mul_lt_mul_of_pos_left hy_lt_b (by omega)
    have heq : n / x - x = (n / y - y) + (n / y - y) := by omega
    have hy_gt1 : 1 < y := by
      by_contra hle
      have hy_eq : y = 1 := by omega
      subst hy_eq
      simp only [Nat.div_one] at heq
      have hdivx : n / x - x ≤ n - 1 := by
        have := Nat.div_le_self n x
        omega
      omega
    have hx_gt1 : 1 < x := by
      by_contra hle
      have hx_eq : x = 1 := by omega
      subst hx_eq
      simp only [Nat.div_one] at heq
      have hdivy : n / y ≤ n / 2 := Nat.div_le_div_left hy_gt1 (by omega)
      omega
    have hxy : x < y := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hyx
      · omega
      · have := div_sub_lt_div_sub_of_lt hy1 hyx hyn hxn hx2
        omega
    refine ⟨x, y, y, ?_⟩
    rw [isDuplicatedDeltaTriple_def, isDeltaTriple_def]
    exact ⟨⟨hx_gt1, hxy, le_rfl, hy2, hxn, hyn, hyn, heq⟩, rfl⟩

/-! ### The family $n_1(t) = 3 t^2 (4 t^2 - 1)$ (`thm:F1`) -/

/-- `thm:F1` (part 1): For every $t \ge 2$, $(t, 2t - 1, 2t + 1)$ is a $\Delta$-triple for
$n_1(t) = 3 t^2 (4 t^2 - 1)$. -/
theorem isDeltaTriple_n1 {t : ℕ} (ht : 2 ≤ t) :
    IsDeltaTriple (n1 t) t (2 * t - 1) (2 * t + 1) := by
  rw [isDeltaTriple_def, n1_apply]
  have h1 : 1 < t := ht
  have h2 : t < 2 * t - 1 := by omega
  have h3 : 2 * t - 1 ≤ 2 * t + 1 := by omega
  have hfac : 3 * t ^ 2 * (4 * t ^ 2 - 1) = 3 * t ^ 2 * (2 * t - 1) * (2 * t + 1) := by
    have h4t : 1 ≤ 4 * t ^ 2 := by nlinarith
    have h2t : 1 ≤ 2 * t := by omega
    have hZ : (3 * (t : ℤ) ^ 2 * (4 * t ^ 2 - 1)) =
        3 * t ^ 2 * (2 * t - 1) * (2 * t + 1) := by ring
    have hZ' : ((3 * t ^ 2 * (4 * t ^ 2 - 1) : ℕ) : ℤ) =
        ((3 * t ^ 2 * (2 * t - 1) * (2 * t + 1) : ℕ) : ℤ) := by
      push_cast [Int.ofNat_sub h4t, Int.ofNat_sub h2t]
      exact hZ
    exact_mod_cast hZ'
  have h4 : (2 * t + 1) ^ 2 < 3 * t ^ 2 * (4 * t ^ 2 - 1) := by
    have h4t : 1 ≤ 4 * t ^ 2 := by nlinarith
    have htZ : (2 : ℤ) ≤ t := by exact_mod_cast ht
    have ht2Z : (4 : ℤ) ≤ (t : ℤ) ^ 2 := by nlinarith
    have hZ : ((2 * (t : ℤ) + 1) ^ 2) < 3 * (t : ℤ) ^ 2 * (4 * t ^ 2 - 1) := by
      have hid : 3 * (t : ℤ) ^ 2 * (4 * t ^ 2 - 1) - (2 * t + 1) ^ 2 =
          (t ^ 2) * (12 * t ^ 2 - 7) - (4 * t + 1) := by ring
      have hpos : (0 : ℤ) < (t : ℤ) ^ 2 * (12 * t ^ 2 - 7) - (4 * t + 1) := by nlinarith
      linarith
    have hZ' : (((2 * t + 1) ^ 2 : ℕ) : ℤ) < ((3 * t ^ 2 * (4 * t ^ 2 - 1) : ℕ) : ℤ) := by
      push_cast [Int.ofNat_sub h4t]
      exact hZ
    exact_mod_cast hZ'
  have hdx : t ∣ 3 * t ^ 2 * (4 * t ^ 2 - 1) := by
    rw [hfac]
    exact ⟨3 * t * (2 * t - 1) * (2 * t + 1), by ring⟩
  have hdy : 2 * t - 1 ∣ 3 * t ^ 2 * (4 * t ^ 2 - 1) := by
    rw [hfac]
    exact ⟨3 * t ^ 2 * (2 * t + 1), by ring⟩
  have hdz : 2 * t + 1 ∣ 3 * t ^ 2 * (4 * t ^ 2 - 1) := by
    rw [hfac]
    exact ⟨3 * t ^ 2 * (2 * t - 1), by ring⟩
  have hdivx : 3 * t ^ 2 * (4 * t ^ 2 - 1) / t = 3 * t * (2 * t - 1) * (2 * t + 1) := by
    rw [hfac, show 3 * t ^ 2 * (2 * t - 1) * (2 * t + 1) =
      t * (3 * t * (2 * t - 1) * (2 * t + 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  have hdivy : 3 * t ^ 2 * (4 * t ^ 2 - 1) / (2 * t - 1) = 3 * t ^ 2 * (2 * t + 1) := by
    rw [hfac, show 3 * t ^ 2 * (2 * t - 1) * (2 * t + 1) =
      (2 * t - 1) * (3 * t ^ 2 * (2 * t + 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  have hdivz : 3 * t ^ 2 * (4 * t ^ 2 - 1) / (2 * t + 1) = 3 * t ^ 2 * (2 * t - 1) := by
    rw [hfac, show 3 * t ^ 2 * (2 * t - 1) * (2 * t + 1) =
      (2 * t + 1) * (3 * t ^ 2 * (2 * t - 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  refine ⟨h1, h2, h3, h4, hdx, hdy, hdz, ?_⟩
  rw [hdivx, hdivy, hdivz]
  have hle1 : t ≤ 3 * t * (2 * t - 1) * (2 * t + 1) := by nlinarith
  have hle2 : 2 * t - 1 ≤ 3 * t ^ 2 * (2 * t + 1) := by nlinarith
  have hle3 : 2 * t + 1 ≤ 3 * t ^ 2 * (2 * t - 1) := by nlinarith
  have h2t : 1 ≤ 2 * t := by omega
  have hZ : (((3 * t * (2 * t - 1) * (2 * t + 1) - t : ℕ) : ℤ)) =
      (((3 * t ^ 2 * (2 * t + 1) - (2 * t - 1) : ℕ) : ℤ)) +
        (((3 * t ^ 2 * (2 * t - 1) - (2 * t + 1) : ℕ) : ℤ)) := by
    rw [Int.ofNat_sub hle1, Int.ofNat_sub hle2, Int.ofNat_sub hle3]
    push_cast [Int.ofNat_sub h2t]
    ring
  exact_mod_cast hZ

/-- `thm:F1` (part 2a): Whenever $2t = u_k$ with $k$ odd, $n_1(t) = (3 t v_k)^2$. -/
theorem n1_eq_sq_of_pellU {t k : ℕ} (ht : 2 * t = pellU k) :
    n1 t = (3 * t * pellV k) ^ 2 := by
  have hpell := pellU_sq_sub_three_mul_pellV_sq k
  rw [← ht] at hpell
  have hpell' : 4 * (t : ℤ) ^ 2 - 1 = 3 * (pellV k : ℤ) ^ 2 := by
    push_cast at hpell
    linear_combination hpell
  have h4t : 1 ≤ 4 * t ^ 2 := by
    have : 1 ≤ 4 * (t : ℤ) ^ 2 := by nlinarith
    exact_mod_cast this
  have hN : 4 * t ^ 2 - 1 = 3 * pellV k ^ 2 := by
    have hZ : ((4 * t ^ 2 - 1 : ℕ) : ℤ) = ((3 * pellV k ^ 2 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub h4t]
      push_cast
      exact hpell'
    exact_mod_cast hZ
  rw [n1_apply, hN]
  ring

/-- `thm:F1` (part 2b): For $t \ge 2$, $n_1(t)$ is a perfect square if and only if $2t = u_k$ for
some odd $k$. -/
theorem isSquare_n1_iff {t : ℕ} (ht : 2 ≤ t) :
    IsSquare (n1 t) ↔ ∃ k : ℕ, Odd k ∧ 2 * t = pellU k := by
  constructor
  · rintro ⟨w, hw⟩
    have hn1_sq : n1 t = w ^ 2 := by rw [hw, sq]
    rw [n1_apply] at hn1_sq
    have ht0 : t ≠ 0 := by omega
    have ht_dvd_w : t ∣ w := by
      have : t ^ 2 ∣ w ^ 2 := ⟨3 * (4 * t ^ 2 - 1), by linarith⟩
      exact (Nat.pow_dvd_pow_iff two_ne_zero).mp this
    rcases ht_dvd_w with ⟨m, rfl⟩
    have hm_sq : 3 * (4 * t ^ 2 - 1) = m ^ 2 := by
      have hmul : t ^ 2 * (3 * (4 * t ^ 2 - 1)) = t ^ 2 * m ^ 2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by omega) 2) hmul
    have h3m : 3 ∣ m := Nat.prime_three.dvd_of_dvd_pow ⟨4 * t ^ 2 - 1, hm_sq.symm⟩
    rcases h3m with ⟨v, rfl⟩
    have h4t : 1 ≤ 4 * t ^ 2 := by nlinarith
    have hmZ : 3 * (4 * (t : ℤ) ^ 2 - 1) = (3 * (v : ℤ)) ^ 2 := by
      have hcast : ((3 * (4 * t ^ 2 - 1) : ℕ) : ℤ) = (((3 * v) ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast hm_sq
      push_cast [Int.ofNat_sub h4t] at hcast
      exact hcast
    have hpell : ((2 * t : ℕ) : ℤ) ^ 2 - 3 * (v : ℤ) ^ 2 = 1 := by
      have h3 : 3 * (((2 * t : ℕ) : ℤ) ^ 2 - 3 * (v : ℤ) ^ 2 - 1) = 0 := by
        push_cast
        linear_combination hmZ
      linarith
    have hv1 : 1 ≤ v := by
      by_contra hlt
      have hv0 : v = 0 := by omega
      subst hv0
      have htZ : (2 : ℤ) ≤ t := by exact_mod_cast ht
      push_cast at hpell
      nlinarith
    obtain ⟨k, _, hk_u, _⟩ := (pell_eq_iff_exists (by omega : 1 ≤ 2 * t) hv1).mp hpell
    have heven : Even (pellU k) := ⟨t, by omega⟩
    exact ⟨k, (pellU_even_iff_odd k).mp heven, hk_u⟩
  · rintro ⟨k, _, hk⟩
    exact ⟨3 * t * pellV k, by rw [n1_eq_sq_of_pellU hk, sq]⟩

end Papers.arxiv_2611_11574

