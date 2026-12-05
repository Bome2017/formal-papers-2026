module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hal Simpson, Paul J. Truman, "Bicyclic
   biskew braces", arXiv:2606.23004, https://arxiv.org/abs/2606.23004. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Papers.arxiv_2606_23004.Tools

import Mathlib.Tactic.Ring

/-!
# Bicyclic Braces of $2$-Power Order

This module formalizes Section 4 of Hal Simpson and Paul J. Truman, *Bicyclic biskew braces*
(`arXiv:2606.23004`), classifying bicyclic braces of $2$-power order via cyclic regular subgroups
of the holomorph $\mathrm{Hol}(\mathbb{Z}/2^e\mathbb{Z}) \cong (\mathbb{Z}/2^e\mathbb{Z}) \rtimes
(\mathbb{Z}/2^e\mathbb{Z})^\times$ and realizing every isomorphism class explicitly as a circle
brace $(\mathbb{Z}/2^e\mathbb{Z}, +, \circ_w)$ with $x \circ_w y = x + y + w x y$, proved under
standard Lean axioms.

## Main declarations

- `geom_sum_modEq_two_pow`, `emultiplicity_geom_sum_two`, `geom_sum_ne_zero_two_of_ne_neg_one`,
  `padicValInt_geom_sum_two`: $2$-adic congruences and valuations of $\sum_{k=0}^{j-1} t^k$.
- `subsingleton_bicyclicBraceIsoClass_two`, `natCard_bicyclicBraceIsoClass_two`,
  `subsingleton_bicyclicBraceIsoClass_four`, `natCard_bicyclicBraceIsoClass_four`: uniqueness of
  bicyclic braces of orders $2$ and $4$, realized by `TrivialLeftBrace (ZMod 2)` and
  `TrivialLeftBrace (ZMod 4)`.
- `orderOf_eq_two_pow_iff`, `isRegularSubgroup_zpowers_of_orderOf_eq_two_pow`,
  `isCyclic_and_isRegularSubgroup_two_pow_iff`, `natCard_cyclic_regularSubgroup_two_pow`:
  elements of order $2^e$ and cyclic regular subgroups $\langle (1, 5^s) \rangle$ in
  $\mathrm{Hol}(\mathbb{Z}/2^e\mathbb{Z})$ ($e \ge 3$).
- `exists_units_conj_zpowers_two_pow_iff_gcd_eq`, `exists_units_conj_zpowers_two_pow_iff`,
  `finEquivBicyclicBraceIsoClassTwoPow`, `natCard_bicyclicBraceIsoClass_two_pow`: conjugacy
  criterion $v_2(s) = v_2(s')$ and enumeration of the $e - 1$ isomorphism classes ($e \ge 2$).
- `regularSubgroupBraceTwoPowEquivCircle`, `exists_nat_unitFive_two_pow_sub_one`,
  `zmodCircleBraceTwoEquivTrivial`, `isBicyclicBrace_zmodCircleBrace_two_pow`,
  `nonempty_leftBraceEquiv_zmodCircleBrace_two_pow_iff`,
  `finEquivBicyclicBraceIsoClassTwoPowCircle`: explicit circle brace realizations and
  valuation-parameterized classification for $2$-power orders.

## Source correspondence

- `main.tex`, Section 4:
  - `\label{lemma_geometric_congruences_2}`: `geom_sum_modEq_two_pow`,
    `emultiplicity_geom_sum_two`, `geom_sum_ne_zero_two_of_ne_neg_one`, `padicValInt_geom_sum_two`.
  - Line 285 ($e = 1, 2$): `subsingleton_bicyclicBraceIsoClass_two`,
    `natCard_bicyclicBraceIsoClass_two`, `subsingleton_bicyclicBraceIsoClass_four`,
    `natCard_bicyclicBraceIsoClass_four`, `isBiSkewIsoClass_bicyclicBraceIsoClass_two`,
    `isBiSkewIsoClass_bicyclicBraceIsoClass_four`.
  - `\label{prop_2_e_order}`: `orderOf_eq_two_pow_iff`.
  - `\label{prop_2_e_regular}`: `isRegularSubgroup_zpowers_of_orderOf_eq_two_pow`.
  - Lines 308--310: `isCyclic_and_isRegularSubgroup_two_pow_iff`,
    `natCard_cyclic_regularSubgroup_two_pow`.
  - Lines 314--325: `exists_units_conj_zpowers_two_pow_iff_gcd_eq`,
    `exists_units_conj_zpowers_two_pow_iff`, `finEquivBicyclicBraceIsoClassTwoPow`,
    `natCard_bicyclicBraceIsoClass_two_pow`.
  - `\label{prop_circle_2}`: `isRegularSubgroup_zpowers_unitFive_two_pow`,
    `regularSubgroupBraceTwoPowEquivCircle`, `isBicyclicBrace_zmodCircleBrace_unitFive_two_pow`.
  - `\label{cor_circle_2}`: `exists_nat_unitFive_two_pow_sub_one`,
    `zmodCircleBraceTwoEquivTrivial`, `isBicyclicBrace_zmodCircleBrace_two`,
    `isBicyclicBrace_zmodCircleBrace_two_pow`,
    `nonempty_leftBraceEquiv_zmodCircleBrace_two_pow_iff`,
    `finEquivBicyclicBraceIsoClassTwoPowCircle`.

## Formalization Notes

None (at $t = -1$ and even $j \ge 2$, both $\sum_{k=0}^{j-1} (-1)^k = 0$ and $t + 1 = 0$ have
extended $2$-adic valuation $\top \in \mathbb{N} \cup \{\infty\}$ in `emultiplicity_geom_sum_two`,
whereas `padicValInt_geom_sum_two` makes $t \ne -1$ explicit to guard `padicValInt 2 0 = 0`).
-/

public section

namespace Papers.arxiv_2606_23004

/-! ### 1. Geometric Congruences and $2$-adic Valuations -/

section GeometricCongruences

private lemma two_pow_dvd_iff_le_padicValNat {k w : ℕ} (hw : 0 < w) :
    2 ^ k ∣ w ↔ k ≤ padicValNat 2 w := by
  rw [Nat.padicValNat_def]; exact Nat.pow_dvd_iff_le_multiplicity (by decide) hw.ne'

private lemma padicValNat_le_of_le_two_pow {s k : ℕ} (hs0 : 0 < s) (hs : s ≤ 2 ^ k) :
    padicValNat 2 s ≤ k :=
  (Nat.pow_le_pow_iff_right (by decide)).mp <|
    le_trans (Nat.le_of_dvd hs0 ((two_pow_dvd_iff_le_padicValNat hs0).mpr le_rfl)) hs

private lemma padicValNat_two_pow (k : ℕ) : padicValNat 2 (2 ^ k) = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow]

private lemma emultiplicity_two_int_eq_padicValInt {z : ℤ} (hz : z ≠ 0) :
    emultiplicity (2 : ℤ) z = (padicValInt 2 z : ℕ∞) := by
  have hf : FiniteMultiplicity (2 : ℤ) z := Int.finiteMultiplicity_iff.mpr ⟨by decide, hz⟩
  rw [hf.emultiplicity_eq_multiplicity, padicValInt.of_ne_one_ne_zero (p := 2)]; rfl

private lemma emultiplicity_two_natCast_eq_padicValNat {j : ℕ} (hj : j ≠ 0) :
    emultiplicity (2 : ℤ) (j : ℤ) = (padicValNat 2 j : ℕ∞) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change emultiplicity ((2 : ℕ) : ℤ) (j : ℤ) = _
  rw [Int.natCast_emultiplicity, ← multiplicity_eq_emultiplicity (p := 2) hj, ← Nat.padicValNat_def]

private lemma sub_one_mul_geom_sum_int (t : ℤ) (c : ℕ) :
    (t - 1) * ∑ k ∈ Finset.range c, t ^ k = t ^ c - 1 := by
  induction c with
  | zero => simp
  | succ c ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma geom_sum_mul_int (t : ℤ) (b c : ℕ) :
    ∑ k ∈ Finset.range (b * c), t ^ k =
      (∑ k ∈ Finset.range b, t ^ k) * ∑ q ∈ Finset.range c, (t ^ b) ^ q := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]; congr 1
    rw [← pow_mul, mul_comm b c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add, mul_comm (t ^ (c * b))]

private lemma exists_pow_two_mul_odd_of_padicValInt {z : ℤ} {m : ℕ}
    (hm : padicValInt 2 z = m) (hz : z ≠ 0) :
    ∃ q : ℤ, z = (2 : ℤ) ^ m * (2 * q + 1) := by
  have hfin : FiniteMultiplicity (2 : ℤ) z := Int.finiteMultiplicity_iff.mpr ⟨by decide, hz⟩
  have hmult : multiplicity (2 : ℤ) z = m :=
    (padicValInt.of_ne_one_ne_zero (p := 2) (z := z)).symm.trans hm
  obtain ⟨u, hu, hnotdvd⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  rcases Int.not_even_iff_odd.mp (by rwa [even_iff_two_dvd]) with ⟨q, rfl⟩
  exact ⟨q, hmult ▸ hu⟩

/-- Modulo $2^{m+i}$, if $v_2(t - 1) = m \ge 2$ and $i \ge 1$, the geometric sum
$\sum_{k=0}^{2^i - 1} t^k$ is congruent to $2^i - 2^{i + m - 1}$. -/
theorem geom_sum_modEq_two_pow {t : ℤ} {m : ℕ} (hm : padicValInt 2 (t - 1) = m) (hm2 : 2 ≤ m)
    {i : ℕ} (hi : 0 < i) :
    (∑ k ∈ Finset.range (2 ^ i), t ^ k) ≡
      (2 ^ i - 2 ^ (i + m - 1) : ℤ) [ZMOD (2 ^ (m + i) : ℤ)] := by
  have ht1 : t - 1 ≠ 0 := fun h0 ↦ by rw [h0, padicValInt.zero] at hm; omega
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 1 := ⟨i - 1, (Nat.sub_add_cancel hi).symm⟩
  induction n with
  | zero =>
    obtain ⟨q, hq⟩ := exists_pow_two_mul_odd_of_padicValInt hm ht1
    rw [Int.modEq_iff_dvd, show ∑ k ∈ Finset.range (2 ^ (0 + 1)), t ^ k = 2 + (t - 1) by
      simp [Finset.sum_range_succ]; ring, hq, show (0 + 1 + m - 1 : ℕ) = m by omega]
    exact ⟨-(q + 1), by rw [pow_succ]; ring⟩
  | succ n ih =>
    let j := n + 1
    let S : ℤ := ∑ k ∈ Finset.range (2 ^ j), t ^ k
    have hS_next : ∑ k ∈ Finset.range (2 ^ (j + 1)), t ^ k = 2 * S + (t - 1) * S ^ 2 := by
      rw [show 2 ^ (j + 1) = 2 ^ j * 2 from rfl, geom_sum_mul_int t (2 ^ j) 2,
        show ∑ q ∈ Finset.range 2, (t ^ 2 ^ j) ^ q = 2 + (t ^ 2 ^ j - 1) by
          simp [Finset.sum_range_succ]; ring, ← sub_one_mul_geom_sum_int]
      dsimp only [S]; ring
    rw [hS_next, Int.modEq_iff_dvd]
    obtain ⟨K, hK⟩ := Int.modEq_iff_dvd.mp (ih (Nat.succ_pos n)).symm
    have hS_eq : S = (2 ^ j - 2 ^ (j + m - 1) : ℤ) + (2 : ℤ) ^ (m + j) * K := by
      dsimp only [S] at hK ⊢; linarith
    have h2j_dvd_S : (2 : ℤ) ^ j ∣ S := by
      rw [hS_eq]
      exact dvd_add (dvd_sub dvd_rfl (pow_dvd_pow 2 (by omega)))
        (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) K)
    have hsq_dvd : (2 : ℤ) ^ (m + (j + 1)) ∣ (t - 1) * S ^ 2 := by
      have hprod : (2 : ℤ) ^ (m + 2 * j) ∣ (t - 1) * S ^ 2 := by
        rw [pow_add, two_mul, pow_add, sq]
        exact mul_dvd_mul (hm ▸ padicValInt_dvd (t - 1)) (mul_dvd_mul h2j_dvd_S h2j_dvd_S)
      exact dvd_trans (pow_dvd_pow 2 (by omega)) hprod
    have hlin : (2 : ℤ) ^ (m + (j + 1)) ∣
        (2 ^ (j + 1) - 2 ^ (j + 1 + m - 1) : ℤ) - 2 * S := by
      rw [hS_eq, show (j + 1 + m - 1 : ℕ) = (j + m - 1) + 1 by omega,
        show m + (j + 1) = (m + j) + 1 by omega, pow_succ (2 : ℤ) j,
        pow_succ (2 : ℤ) (j + m - 1), pow_succ (2 : ℤ) (m + j)]
      exact ⟨-K, by ring⟩
    rw [show (2 ^ (j + 1) - 2 ^ (j + 1 + m - 1) : ℤ) - (2 * S + (t - 1) * S ^ 2) =
      ((2 ^ (j + 1) - 2 ^ (j + 1 + m - 1) : ℤ) - 2 * S) - (t - 1) * S ^ 2 by ring]
    exact dvd_sub hlin hsq_dvd

private lemma not_two_dvd_geom_sum_of_odd_len {t : ℤ} (ht : (2 : ℤ) ∣ t - 1) {j : ℕ}
    (hj_odd : ¬ 2 ∣ j) : ¬ (2 : ℤ) ∣ ∑ k ∈ Finset.range j, t ^ k := by
  have ht_mod : t ≡ 1 [ZMOD 2] := Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr ht)
  have hsum_mod : ∀ n : ℕ, (∑ k ∈ Finset.range n, t ^ k) ≡ (n : ℤ) [ZMOD 2] := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      exact ih.add (by simpa using ht_mod.pow n)
  intro hdvd
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp (hsum_mod j)
  have hjdvd : (2 : ℤ) ∣ (j : ℤ) := by
    rw [show (j : ℤ) = ∑ k ∈ Finset.range j, t ^ k + 2 * q by linarith]
    exact dvd_add hdvd (dvd_mul_right 2 q)
  exact hj_odd (Int.ofNat_dvd.mp hjdvd)

private lemma geom_sum_val_of_two_le {t : ℤ} {m : ℕ} (hm : padicValInt 2 (t - 1) = m)
    (hm2 : 2 ≤ m) {j : ℕ} (hj : 0 < j) :
    ∑ k ∈ Finset.range j, t ^ k ≠ 0 ∧
      emultiplicity (2 : ℤ) (∑ k ∈ Finset.range j, t ^ k) = emultiplicity (2 : ℤ) (j : ℤ) := by
  have hp2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  let i := padicValNat 2 j
  let j' := j.divMaxPow 2
  have hj_eq : j = 2 ^ i * j' := by
    dsimp only [i, j']; rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
  have hj'_odd : ¬ 2 ∣ j' := Nat.not_dvd_divMaxPow (by decide) hj.ne'
  have ht_dvd : (2 : ℤ) ∣ t - 1 := by
    have h := padicValInt_dvd (p := 2) (t - 1)
    exact dvd_trans (pow_dvd_pow 2 (by omega : 1 ≤ m)) (hm ▸ h)
  have htpow_dvd : (2 : ℤ) ∣ t ^ 2 ^ i - 1 := by
    rw [← sub_one_mul_geom_sum_int]; exact dvd_mul_of_dvd_left ht_dvd _
  let A : ℤ := ∑ k ∈ Finset.range (2 ^ i), t ^ k
  let B : ℤ := ∑ q ∈ Finset.range j', (t ^ 2 ^ i) ^ q
  have hB_not_dvd : ¬ (2 : ℤ) ∣ B := not_two_dvd_geom_sum_of_odd_len htpow_dvd hj'_odd
  have hB_ne : B ≠ 0 := fun h0 ↦ hB_not_dvd (by rw [h0]; exact dvd_zero _)
  have hA : A ≠ 0 ∧ emultiplicity (2 : ℤ) A = (i : ℕ∞) := by
    rcases Nat.eq_zero_or_pos i with hi0 | hipos
    · rw [show A = 1 by simp [A, hi0], hi0]
      exact ⟨one_ne_zero, emultiplicity_of_one_right hp2.not_isUnit⟩
    · obtain ⟨K, hK⟩ := Int.modEq_iff_dvd.mp (geom_sum_modEq_two_pow hm hm2 hipos).symm
      have hA_eq : A = (2 ^ i - 2 ^ (i + m - 1) : ℤ) + (2 : ℤ) ^ (m + i) * K := by
        dsimp only [A] at hK ⊢; linarith
      let C : ℤ := 1 - (2 : ℤ) ^ (m - 1) + (2 : ℤ) ^ m * K
      have hA_fact : A = (2 : ℤ) ^ i * C := by
        rw [hA_eq, show i + m - 1 = i + (m - 1) by omega, show m + i = i + m by omega,
          pow_add, pow_add]
        dsimp only [C]; ring
      have hC_not_dvd : ¬ (2 : ℤ) ∣ C := fun hdvd ↦ by
        have h1 : (2 : ℤ) ∣ 1 := by
          rw [show (1 : ℤ) = C + (2 : ℤ) ^ (m - 1) - (2 : ℤ) ^ m * K by dsimp only [C]; ring]
          exact dvd_sub (dvd_add hdvd (dvd_pow_self 2 (by omega)))
            (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) K)
        exact absurd h1 (by decide)
      have hnot_succ : ¬ (2 : ℤ) ^ (i + 1) ∣ A := by
        rw [hA_fact, pow_succ]
        exact fun h ↦ hC_not_dvd ((Int.mul_dvd_mul_iff_left (pow_ne_zero i (by decide))).mp h)
      exact ⟨fun h0 ↦ hnot_succ (h0 ▸ dvd_zero _),
        emultiplicity_eq_of_dvd_of_not_dvd ⟨C, hA_fact⟩ hnot_succ⟩
  rw [hj_eq, geom_sum_mul_int t (2 ^ i) j']
  refine ⟨mul_ne_zero hA.1 hB_ne, ?_⟩
  rw [emultiplicity_mul hp2, hA.2, emultiplicity_eq_zero.mpr hB_not_dvd, add_zero,
    ← hj_eq, emultiplicity_two_natCast_eq_padicValNat hj.ne']

/-- Universal $2$-adic valuation formula in `ℕ∞` (`emultiplicity (2 : ℤ)`) for finite geometric
sums $\sum_{k=0}^{j-1} t^k$ when $v_2(t - 1) = m \ge 1$ and $j \ge 1$ (valid for all $t \in
\mathbb{Z}$, including $t = -1$). -/
theorem emultiplicity_geom_sum_two {t : ℤ} {m : ℕ} (hm : padicValInt 2 (t - 1) = m)
    (hm1 : 1 ≤ m) {j : ℕ} (hj : 0 < j) :
    emultiplicity (2 : ℤ) (∑ k ∈ Finset.range j, t ^ k) =
      if m = 1 ∧ Even j then
        emultiplicity (2 : ℤ) (j : ℤ) + emultiplicity (2 : ℤ) (t + 1) - 1
      else emultiplicity (2 : ℤ) (j : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp2 : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
  obtain hm2 | rfl : 2 ≤ m ∨ m = 1 := by omega
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    exact (geom_sum_val_of_two_le hm hm2 hj).2
  · by_cases heven : Even j
    · simp only [true_and, heven, ↓reduceIte]
      obtain ⟨j₀, hj₀_eq⟩ := even_iff_two_dvd.mp heven
      have hj₀_pos : 0 < j₀ := by omega
      have hfact : ∑ k ∈ Finset.range j, t ^ k =
          (t + 1) * ∑ q ∈ Finset.range j₀, (t ^ 2) ^ q := by
        rw [hj₀_eq, geom_sum_mul_int t 2 j₀]
        congr 1; simp [Finset.sum_range_succ, add_comm]
      by_cases ht_neg : t = -1
      · subst ht_neg
        rw [hfact, show (-1 + 1 : ℤ) = 0 by ring, zero_mul, emultiplicity_zero_right,
          ENat.add_eq_top.mpr (Or.inr rfl), ENat.top_sub_one]
      · have ht1_ne : t - 1 ≠ 0 := fun h0 ↦ by rw [h0, padicValInt.zero] at hm; omega
        have htp1_ne : t + 1 ≠ 0 := fun h0 ↦ ht_neg (by linarith)
        obtain ⟨q, hq⟩ := exists_pow_two_mul_odd_of_padicValInt hm ht1_ne
        have htp1_dvd : (2 : ℤ) ^ 2 ∣ t + 1 := ⟨q + 1, by linarith⟩
        have htp1_val : 2 ≤ padicValInt 2 (t + 1) :=
          ((padicValInt_dvd_iff (p := 2) 2 (t + 1)).mp htp1_dvd).resolve_left htp1_ne
        have hsq_val : 2 ≤ padicValInt 2 (t ^ 2 - 1) := by
          rw [show t ^ 2 - 1 = (t - 1) * (t + 1) by ring, padicValInt.mul ht1_ne htp1_ne, hm]
          omega
        have hB := (geom_sum_val_of_two_le rfl hsq_val hj₀_pos).2
        have hj_pv : padicValNat 2 j = padicValNat 2 j₀ + 1 := by
          rw [hj₀_eq, Nat.padicValNat_def, Nat.padicValNat_def,
            multiplicity_base_mul (by decide) hj₀_pos.ne']
        rw [hfact, emultiplicity_mul hp2, hB, emultiplicity_two_natCast_eq_padicValNat hj.ne',
          emultiplicity_two_natCast_eq_padicValNat hj₀_pos.ne',
          emultiplicity_two_int_eq_padicValInt htp1_ne, hj_pv, ← ENat.natCast_one,
          ← ENat.natCast_add, ← ENat.natCast_add, ← ENat.natCast_sub, ENat.natCast_inj]
        omega
    · simp only [true_and, heven, ↓reduceIte]
      have hj_odd : ¬ 2 ∣ j := by rwa [← even_iff_two_dvd]
      have ht_dvd : (2 : ℤ) ∣ t - 1 := by
        have h := padicValInt_dvd (p := 2) (t - 1)
        rwa [hm, pow_one] at h
      have hnot_j : emultiplicity (2 : ℤ) (j : ℤ) = 0 :=
        emultiplicity_eq_zero.mpr fun h ↦ hj_odd (Int.ofNat_dvd.mp h)
      rw [emultiplicity_eq_zero.mpr (not_two_dvd_geom_sum_of_odd_len ht_dvd hj_odd), hnot_j]

/-- When $v_2(t - 1) = m \ge 1$, $t \ne -1$, and $j \ge 1$, the geometric sum
$\sum_{k=0}^{j-1} t^k$ is nonzero. -/
theorem geom_sum_ne_zero_two_of_ne_neg_one {t : ℤ} {m : ℕ} (hm : padicValInt 2 (t - 1) = m)
    (hm1 : 1 ≤ m) (ht_neg : t ≠ -1) {j : ℕ} (hj : 0 < j) :
    ∑ k ∈ Finset.range j, t ^ k ≠ 0 := by
  have htp1_ne : t + 1 ≠ 0 := fun h0 ↦ ht_neg (by linarith)
  intro hsum0
  have hem := emultiplicity_geom_sum_two hm hm1 hj
  rw [hsum0, emultiplicity_zero_right, emultiplicity_two_natCast_eq_padicValNat hj.ne',
    emultiplicity_two_int_eq_padicValInt htp1_ne] at hem
  split_ifs at hem
  · rw [← ENat.natCast_add, ← ENat.natCast_one, ← ENat.natCast_sub] at hem
    exact ENat.top_ne_natCast _ hem
  · exact ENat.top_ne_natCast _ hem

/-- Finite `ℕ`-valued $2$-adic valuation (`padicValInt 2`) of the geometric sum
$\sum_{k=0}^{j-1} t^k$ when $v_2(t - 1) = m \ge 1$, $t \ne -1$, and $j \ge 1$. -/
theorem padicValInt_geom_sum_two {t : ℤ} {m : ℕ} (hm : padicValInt 2 (t - 1) = m)
    (hm1 : 1 ≤ m) (ht_neg : t ≠ -1) {j : ℕ} (hj : 0 < j) :
    padicValInt 2 (∑ k ∈ Finset.range j, t ^ k) =
      if m = 1 ∧ Even j then padicValNat 2 j + padicValInt 2 (t + 1) - 1
      else padicValNat 2 j := by
  have hsum_ne := geom_sum_ne_zero_two_of_ne_neg_one hm hm1 ht_neg hj
  have htp1_ne : t + 1 ≠ 0 := fun h0 ↦ ht_neg (by linarith)
  have hem := emultiplicity_geom_sum_two hm hm1 hj
  rw [emultiplicity_two_int_eq_padicValInt hsum_ne,
    emultiplicity_two_natCast_eq_padicValNat hj.ne',
    emultiplicity_two_int_eq_padicValInt htp1_ne] at hem
  split_ifs at hem ⊢
  · rw [← ENat.natCast_add, ← ENat.natCast_one, ← ENat.natCast_sub] at hem
    exact ENat.natCast_inj.mp hem
  · exact ENat.natCast_inj.mp hem

end GeometricCongruences

/-! ### 2. Small Exponent Cases $e = 1$ ($n = 2$) and $e = 2$ ($n = 4$) -/

section SmallExponents

/-- Cardinality of `TrivialLeftBrace (ZMod n)`. -/
theorem natCard_trivialLeftBrace_zmod (n : ℕ) :
    Nat.card (TrivialLeftBrace (ZMod n)) = n := by
  rw [Nat.card_congr ⟨TrivialLeftBrace.toAdd, TrivialLeftBrace.ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Nat.card_zmod]

private lemma mulAut_zmod2_eq_one (α : MulAut (Multiplicative (ZMod 2))) : α = 1 := by
  have : Subsingleton (ZMod 2)ˣ := ⟨by decide⟩
  exact (unitsMulEquivMulAut 2).symm.injective.subsingleton.elim α 1

/-- Every bicyclic brace isomorphism class of order $2$ coincides with the class of
`TrivialLeftBrace (ZMod 2)`. -/
theorem eq_bicyclicIsoClass_trivial_two (c : BicyclicBraceIsoClass 2) :
    c = bicyclicIsoClassOfCard (TrivialLeftBrace (ZMod 2)) (natCard_trivialLeftBrace_zmod 2) := by
  obtain ⟨q, hq⟩ := c
  obtain ⟨r, rfl⟩ := (LeftBrace.isoClassEquivRegularSubgroupConjClass (ZMod 2)).surjective q
  induction r using Quotient.inductionOn with | h H =>
  apply Subtype.ext
  let e_triv : TrivialLeftBrace (ZMod 2) ≃+ ZMod 2 :=
    ⟨⟨TrivialLeftBrace.toAdd, TrivialLeftBrace.ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have htriv_eq : (bicyclicIsoClassOfCard (TrivialLeftBrace (ZMod 2))
      (natCard_trivialLeftBrace_zmod 2)).1 = LeftBraceIsoClass.ofAddEquiv e_triv :=
    (LeftBraceIsoClass.ofAddEquiv_eq_iff _ e_triv).mpr ⟨LeftBraceEquiv.refl _⟩
  rw [htriv_eq]
  change LeftBraceIsoClass.ofAddEquiv
      (SkewLeftBrace.RegularSubgroupBrace.addEquiv (H := H.1) (hH := H.2)) =
    LeftBraceIsoClass.ofAddEquiv e_triv
  rw [LeftBraceIsoClass.ofAddEquiv_eq_iff]
  exact ⟨{
    toFun := fun x ↦ TrivialLeftBrace.ofAdd x.toAdd
    invFun := fun y ↦ SkewLeftBrace.RegularSubgroupBrace.ofAdd y.toAdd
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl
    map_mul' := fun x y ↦ TrivialLeftBrace.ext <| by
      rw [SkewLeftBrace.RegularSubgroupBrace.toAdd_mul,
        mulAut_zmod2_eq_one (H.2.lambda (Multiplicative.ofAdd x.toAdd))]
      rfl }⟩

/-- Every bicyclic brace of order $2$ is biskew. -/
theorem isBiSkewIsoClass_bicyclicBraceIsoClass_two (c : BicyclicBraceIsoClass 2) :
    isBiSkewIsoClass c.1 := by
  rw [eq_bicyclicIsoClass_trivial_two c, isBiSkewIsoClass_bicyclicIsoClassOfCard_iff]
  exact inferInstance

/-- Up to isomorphism, there is at most one bicyclic brace of order $2$. -/
theorem subsingleton_bicyclicBraceIsoClass_two : Subsingleton (BicyclicBraceIsoClass 2) :=
  ⟨fun a b ↦ (eq_bicyclicIsoClass_trivial_two a).trans (eq_bicyclicIsoClass_trivial_two b).symm⟩

/-- There is a unique isomorphism class of bicyclic braces of order $2$. -/
theorem natCard_bicyclicBraceIsoClass_two : Nat.card (BicyclicBraceIsoClass 2) = 1 := by
  have : Unique (BicyclicBraceIsoClass 2) :=
    { default := bicyclicIsoClassOfCard (TrivialLeftBrace (ZMod 2))
        (natCard_trivialLeftBrace_zmod 2), uniq := eq_bicyclicIsoClass_trivial_two }
  exact Nat.card_unique

/-- Every bicyclic brace isomorphism class of order $4$ coincides with the class of
`TrivialLeftBrace (ZMod 4)`. -/
theorem eq_bicyclicIsoClass_trivial_four (c : BicyclicBraceIsoClass 4) :
    c = bicyclicIsoClassOfCard (TrivialLeftBrace (ZMod 4)) (natCard_trivialLeftBrace_zmod 4) := by
  rcases LeftBrace.eq_trivial_or_zmod4LeftBrace c.1 with htriv | hz4
  · apply Subtype.ext; rw [htriv]
    exact ((LeftBraceIsoClass.ofAddEquiv_eq_iff _ LeftBrace.trivialZMod4AddEquiv).mpr
      ⟨LeftBraceEquiv.refl _⟩).symm
  · exact False.elim <| not_isBicyclicBrace_zmod4LeftBrace <| by
      have h := c.2; rwa [hz4, isBicyclicIsoClass_ofAddEquiv] at h

/-- Every bicyclic brace of order $4$ is biskew. -/
theorem isBiSkewIsoClass_bicyclicBraceIsoClass_four (c : BicyclicBraceIsoClass 4) :
    isBiSkewIsoClass c.1 := by
  rw [eq_bicyclicIsoClass_trivial_four c, isBiSkewIsoClass_bicyclicIsoClassOfCard_iff]
  exact inferInstance

/-- Up to isomorphism, there is at most one bicyclic brace of order $4$. -/
theorem subsingleton_bicyclicBraceIsoClass_four : Subsingleton (BicyclicBraceIsoClass 4) :=
  ⟨fun a b ↦ (eq_bicyclicIsoClass_trivial_four a).trans (eq_bicyclicIsoClass_trivial_four b).symm⟩

/-- There is a unique isomorphism class of bicyclic braces of order $4$. -/
theorem natCard_bicyclicBraceIsoClass_four : Nat.card (BicyclicBraceIsoClass 4) = 1 := by
  have : Unique (BicyclicBraceIsoClass 4) :=
    { default := bicyclicIsoClassOfCard (TrivialLeftBrace (ZMod 4))
        (natCard_trivialLeftBrace_zmod 4), uniq := eq_bicyclicIsoClass_trivial_four }
  exact Nat.card_unique

end SmallExponents

/-! ### 3. Elements of Order $2^e$ in $\mathrm{Hol}(\mathbb{Z}/2^e\mathbb{Z})$ ($e \ge 3$) -/

section OrderTwoPow

private lemma exists_unique_pow_unitFive_range {e : ℕ}
    {t : (ZMod (2 ^ e))ˣ} (ht : t ∈ Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ e))ˣ)) :
    ∃! s : ℕ, 0 < s ∧ s ≤ 2 ^ (e - 2) ∧ t = ZMod.unitFive ^ s := by
  let M : ℕ := 2 ^ (e - 2)
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hord : orderOf (ZMod.unitFive : (ZMod (2 ^ e))ˣ) = M := ZMod.orderOf_unitFive e
  have hpowM : (ZMod.unitFive : (ZMod (2 ^ e))ˣ) ^ M = 1 := hord ▸ pow_orderOf_eq_one _
  have : Finite (ZMod (2 ^ e))ˣ := inferInstance
  obtain ⟨c, hc⟩ := mem_powers_iff_mem_zpowers.mpr ht
  dsimp only at hc
  let r₀ : ℕ := if c % M = 0 then M else c % M
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]; split_ifs with h0
    · exact hM_pos
    · exact Nat.pos_of_ne_zero h0
  have hr₀_le : r₀ ≤ M := by
    dsimp only [r₀]; split_ifs with h0
    · exact le_rfl
    · exact le_of_lt (Nat.mod_lt c hM_pos)
  have hr₀_pow : (ZMod.unitFive : (ZMod (2 ^ e))ˣ) ^ r₀ = t := by
    rw [← hc]
    conv_rhs => rw [(Nat.div_add_mod c M).symm, pow_add, pow_mul, hpowM, one_pow, one_mul]
    dsimp only [r₀]; split_ifs with h0
    · rw [h0, pow_zero, hpowM]
    · rfl
  have huniq_le : ∀ {a b : ℕ}, 0 < a → a ≤ b → b ≤ M →
      (ZMod.unitFive : (ZMod (2 ^ e))ˣ) ^ a = ZMod.unitFive ^ b → a = b :=
    fun {a b} ha0 hab hbM heq ↦ by
      have hsub : (ZMod.unitFive : (ZMod (2 ^ e))ˣ) ^ (b - a) = 1 :=
        mul_left_cancel (a := (ZMod.unitFive : (ZMod (2 ^ e))ˣ) ^ a)
          (by rw [← pow_add, Nat.add_sub_of_le hab, mul_one, heq])
      have hzero : b - a = 0 :=
        Nat.eq_zero_of_dvd_of_lt (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hsub) (by omega)
      omega
  refine ⟨r₀, ⟨hr₀_pos, hr₀_le, hr₀_pow.symm⟩, fun s' ⟨hs'0, hs'le, hs'eq⟩ ↦ ?_⟩
  rcases le_total r₀ s' with hle | hle
  · exact (huniq_le hr₀_pos hle hs'le (hr₀_pow.trans hs'eq)).symm
  · exact huniq_le hs'0 hle hr₀_le (hs'eq.symm.trans hr₀_pow.symm)

private lemma mem_zpowers_unitFive_or_neg {e : ℕ} (t : (ZMod (2 ^ e))ˣ) :
    t ∈ Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ e))ˣ) ∨
      -t ∈ Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ e))ˣ) := by
  have htop : (⊤ : Subgroup (ZMod (2 ^ e))ˣ) =
      Subgroup.zpowers ZMod.unitFive ⊔ Subgroup.zpowers (-1) :=
    ((ZMod.isComplement'_zpowers_unitFive_neg_one e).sup_eq_top).symm
  have hmem : t ∈ Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ e))ˣ) ⊔
      Subgroup.zpowers (-1 : (ZMod (2 ^ e))ˣ) := htop ▸ Subgroup.mem_top t
  rw [Subgroup.mem_sup] at hmem
  rcases hmem with ⟨u, hu, v, ⟨l, hv⟩, rfl⟩
  dsimp only at hv; subst hv
  rcases Int.even_or_odd l with hl | hl
  · left; rw [hl.neg_one_zpow, mul_one]; exact hu
  · right; rw [hl.neg_one_zpow, mul_neg_one, neg_neg]; exact hu

private lemma units_pow_of_dvd_two_pow_sub_two {e : ℕ} (he : 3 ≤ e) (t : (ZMod (2 ^ e))ˣ)
    {m : ℕ} (hdvd : 2 ^ (e - 2) ∣ m) : t ^ m = 1 := by
  obtain ⟨d, rfl⟩ := hdvd
  rw [pow_mul, ← one_pow d]; congr 1
  have h5 : (ZMod.unitFive : (ZMod (2 ^ e))ˣ) ^ (2 ^ (e - 2)) = 1 :=
    ZMod.orderOf_unitFive e ▸ pow_orderOf_eq_one _
  rcases mem_zpowers_unitFive_or_neg t with ⟨k, hk⟩ | ⟨k, hk⟩
  · dsimp only at hk
    rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h5, one_zpow]
  · dsimp only at hk
    have ht : t = -(ZMod.unitFive ^ k) := by rw [← neg_neg t, ← hk]
    have heven : Even (2 ^ (e - 2)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rw [ht, neg_pow, heven.neg_one_pow, one_mul, ← zpow_natCast, ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast, h5, one_zpow]

private lemma mem_zpowers_unitFive_iff_unitsMap_eq_one {e : ℕ} (he : 2 ≤ e)
    (t : (ZMod (2 ^ e))ˣ) :
    t ∈ Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ e))ˣ) ↔
      ZMod.unitsMap (pow_dvd_pow 2 he) t = 1 := by
  let h4 : 2 ^ 2 ∣ 2 ^ e := pow_dvd_pow 2 he
  have hmap5 : ZMod.unitsMap h4 (ZMod.unitFive : (ZMod (2 ^ e))ˣ) = 1 := by
    rw [ZMod.unitsMap_unitFive h4, ZMod.unitFive_eq_one le_rfl]
  constructor
  · rintro ⟨k, rfl⟩; rw [map_zpow, hmap5, one_zpow]
  · intro hmapt
    rcases mem_zpowers_unitFive_or_neg t with hmem | ⟨k, hk⟩
    · exact hmem
    · exfalso; dsimp only at hk
      have hneg1 : (-1 : (ZMod 4)ˣ) = 1 := by
        calc
          (-1 : (ZMod 4)ˣ) = -(ZMod.unitsMap h4 t) := by rw [hmapt]
          _ = ZMod.unitsMap h4 (-t) := by apply Units.ext; simp [ZMod.unitsMap_def]
          _ = ZMod.unitsMap h4 (ZMod.unitFive ^ k) := by rw [hk]
          _ = 1 := by rw [map_zpow, hmap5, one_zpow]
      exact absurd hneg1 (by decide)

private lemma val_mod_four_eq_one_of_mem_zpowers_unitFive {e : ℕ} (he : 2 ≤ e)
    {t : (ZMod (2 ^ e))ˣ} (ht : t ∈ Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ e))ˣ)) :
    (t : ZMod (2 ^ e)).val % 4 = 1 := by
  have hmapt := (mem_zpowers_unitFive_iff_unitsMap_eq_one he t).mp ht
  have hv := congrArg (fun u : (ZMod 4)ˣ ↦ (u : ZMod 4).val) hmapt
  rwa [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass,
    ← ZMod.natCast_zmod_val (t : ZMod (2 ^ e)), map_natCast, ZMod.val_natCast] at hv

private lemma lift_unitFive_pow_padicVal {e : ℕ} (he : 2 ≤ e)
    {t : (ZMod (2 ^ e))ˣ} (ht : t ∈ Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ e))ˣ)) :
    let tL : ℤ := ((t : ZMod (2 ^ e)).val : ℤ) + (2 : ℤ) ^ e
    (tL : ZMod (2 ^ e)) = (t : ZMod (2 ^ e)) ∧ tL ≠ -1 ∧ 2 ≤ padicValInt 2 (tL - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  dsimp only
  set tL : ℤ := ((t : ZMod (2 ^ e)).val : ℤ) + (2 : ℤ) ^ e
  have hcast : (tL : ZMod (2 ^ e)) = (t : ZMod (2 ^ e)) := by
    have h2e0 : ((2 : ZMod (2 ^ e)) ^ e) = 0 := by
      have h := ZMod.natCast_self (2 ^ e); push_cast at h; exact h
    dsimp only [tL]; push_cast; rw [ZMod.natCast_zmod_val, h2e0, add_zero]
  have hpos : 4 ≤ (2 : ℤ) ^ e := by
    have : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ e := pow_le_pow_right₀ (by decide) he
    linarith
  have hval_nonneg : 0 ≤ ((t : ZMod (2 ^ e)).val : ℤ) := Int.natCast_nonneg _
  have htL_ne_neg : tL ≠ -1 := by dsimp only [tL]; linarith
  have htL_sub_ne : tL - 1 ≠ 0 := by dsimp only [tL]; linarith
  have hmod4 := val_mod_four_eq_one_of_mem_zpowers_unitFive he ht
  have h4_sub : (2 : ℤ) ^ 2 ∣ tL - 1 := by
    have hv : ((t : ZMod (2 ^ e)).val : ℤ) - 1 = 4 * ((t : ZMod (2 ^ e)).val / 4 : ℕ) := by
      have hdm := (Nat.div_add_mod (t : ZMod (2 ^ e)).val 4).symm
      rw [hmod4] at hdm; omega
    rw [show tL - 1 = (((t : ZMod (2 ^ e)).val : ℤ) - 1) + (2 : ℤ) ^ e by dsimp only [tL]; ring,
      show (2 : ℤ) ^ 2 = 4 by ring]
    exact dvd_add ⟨((t : ZMod (2 ^ e)).val / 4 : ℕ), hv⟩ (by simpa using pow_dvd_pow (2 : ℤ) he)
  exact ⟨hcast, htL_ne_neg,
    ((padicValInt_dvd_iff (p := 2) 2 (tL - 1)).mp h4_sub).resolve_left htL_sub_ne⟩

private lemma dvd_geom_sum_unitFive_lift {e : ℕ} (he : 2 ≤ e)
    {t : (ZMod (2 ^ e))ˣ} (ht : t ∈ Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ e))ˣ))
    {c d : ℕ} (hc : 0 < c) :
    ((2 : ℤ) ^ d ∣
        ∑ k ∈ Finset.range c, (((t : ZMod (2 ^ e)).val : ℤ) + (2 : ℤ) ^ e) ^ k) ↔
      d ≤ padicValNat 2 c := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨_, htL_ne_neg, hm2⟩ := lift_unitFive_pow_padicVal he ht
  set tL : ℤ := ((t : ZMod (2 ^ e)).val : ℤ) + (2 : ℤ) ^ e
  have hsum_ne := geom_sum_ne_zero_two_of_ne_neg_one (m := padicValInt 2 (tL - 1)) rfl
    (le_trans (by decide) hm2) htL_ne_neg hc
  have hgval := padicValInt_geom_sum_two (m := padicValInt 2 (tL - 1)) rfl
    (le_trans (by decide) hm2) htL_ne_neg hc
  rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hgval
  change ((2 : ℕ) : ℤ) ^ d ∣ _ ↔ _
  rw [padicValInt_dvd_iff (p := 2) d _, hgval]
  exact ⟨fun h ↦ h.resolve_left hsum_ne, fun h ↦ Or.inr h⟩

private lemma geom_sum_unitFive_zmod_eq_zero_iff {e : ℕ} (he : 2 ≤ e)
    {t : (ZMod (2 ^ e))ˣ} (ht : t ∈ Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ e))ˣ))
    {c : ℕ} (hc : 0 < c) :
    (∑ k ∈ Finset.range c, (t : ZMod (2 ^ e)) ^ k = 0) ↔ e ≤ padicValNat 2 c := by
  obtain ⟨hcast, _, _⟩ := lift_unitFive_pow_padicVal he ht
  set tL : ℤ := ((t : ZMod (2 ^ e)).val : ℤ) + (2 : ℤ) ^ e
  have hcast_sum : ((∑ k ∈ Finset.range c, tL ^ k : ℤ) : ZMod (2 ^ e)) =
      ∑ k ∈ Finset.range c, (t : ZMod (2 ^ e)) ^ k := by push_cast; rw [hcast]
  rw [← hcast_sum, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat]
  exact dvd_geom_sum_unitFive_lift he ht hc

private lemma isUnit_of_odd_val_two_pow {e : ℕ} {r : ZMod (2 ^ e)} (hr : Odd r.val) :
    IsUnit r := by
  rw [← ZMod.natCast_zmod_val r, ZMod.isUnit_iff_coprime]
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hr)).symm.pow_right e

/-- For $e \ge 3$, an element $z \in \mathrm{Hol}(\mathbb{Z}/2^e\mathbb{Z})$ has order $2^e$ if and
only if $z = (r, 5^s)$ (`holMk r (ZMod.unitFive ^ s)`) for some $0 < s \le 2^{e-2}$ and odd
canonical representative `r.val`. -/
theorem orderOf_eq_two_pow_iff {e : ℕ} (he : 3 ≤ e)
    (z : Holomorph (Multiplicative (ZMod (2 ^ e)))) :
    orderOf z = 2 ^ e ↔
      ∃ (r : ZMod (2 ^ e)) (s : ℕ),
        0 < s ∧ s ≤ 2 ^ (e - 2) ∧ Odd r.val ∧ z = holMk r (ZMod.unitFive ^ s) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he2 : 2 ≤ e := by omega
  constructor
  · intro hord
    obtain ⟨r, t, rfl⟩ := exists_holMk z
    have hpow_ne_one : (holMk r t) ^ (2 ^ (e - 1)) ≠ 1 := fun hp1 ↦ by
      have hdvd : 2 ^ e ∣ 2 ^ (e - 1) := hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hp1
      have : e ≤ e - 1 := (Nat.pow_le_pow_iff_right (by decide)).mp
        (Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd)
      omega
    have ht_pow_e1 : t ^ (2 ^ (e - 1)) = 1 :=
      units_pow_of_dvd_two_pow_sub_two he t (pow_dvd_pow 2 (by omega))
    have ht_mem : t ∈ Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ e))ˣ) := by
      rcases mem_zpowers_unitFive_or_neg t with hmem | hneg
      · exact hmem
      · exfalso
        let h4 : 2 ^ 2 ∣ 2 ^ e := pow_dvd_pow 2 he2
        have hmap_neg := (mem_zpowers_unitFive_iff_unitsMap_eq_one he2 (-t)).mp hneg
        have hmap_t : ZMod.unitsMap h4 t = -1 := by
          have hneg_map : ZMod.unitsMap h4 (-t) = -(ZMod.unitsMap h4 t) := by
            apply Units.ext; simp [ZMod.unitsMap_def]
          exact neg_eq_iff_eq_neg.mp (hneg_map.symm.trans hmap_neg)
        have hval_t : (t : ZMod (2 ^ e)).val % 4 = 3 := by
          have hv := congrArg (fun u : (ZMod 4)ˣ ↦ (u : ZMod 4).val) hmap_t
          rwa [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass,
            ← ZMod.natCast_zmod_val (t : ZMod (2 ^ e)), map_natCast, ZMod.val_natCast] at hv
        let tL : ℤ := ((t : ZMod (2 ^ e)).val : ℤ)
        have htL_ge3 : 3 ≤ tL := by
          dsimp only [tL]; exact_mod_cast (show 3 ≤ (t : ZMod (2 ^ e)).val by omega)
        have htL_sub_ne : tL - 1 ≠ 0 := by linarith
        have htL_ne_neg : tL ≠ -1 := by linarith
        have htL_add_ne : tL + 1 ≠ 0 := by linarith
        have hm1 : padicValInt 2 (tL - 1) = 1 := by
          have hle1 : 1 ≤ padicValInt 2 (tL - 1) :=
            ((padicValInt_dvd_iff (p := 2) 1 (tL - 1)).mp (by dsimp only [tL]; omega)).resolve_left
              htL_sub_ne
          have hlt2 : ¬ 2 ≤ padicValInt 2 (tL - 1) := fun h2 ↦
            (by dsimp only [tL]; omega : ¬ (2 : ℤ) ^ 2 ∣ tL - 1)
              ((padicValInt_dvd_iff (p := 2) 2 (tL - 1)).mpr (Or.inr h2))
          omega
        have htp1_val : 2 ≤ padicValInt 2 (tL + 1) :=
          ((padicValInt_dvd_iff (p := 2) 2 (tL + 1)).mp (by dsimp only [tL]; omega)).resolve_left
            htL_add_ne
        have heven_j : Even (2 ^ (e - 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
        have hgval := padicValInt_geom_sum_two hm1 le_rfl htL_ne_neg
          (Nat.pow_pos (by decide) : 0 < 2 ^ (e - 1))
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, heven_j⟩),
          padicValNat_two_pow] at hgval
        have hdvd_sum : (2 : ℤ) ^ e ∣ ∑ k ∈ Finset.range (2 ^ (e - 1)), tL ^ k :=
          (padicValInt_dvd_iff (p := 2) e _).mpr (Or.inr (by omega))
        have hsum_zero : ∑ k ∈ Finset.range (2 ^ (e - 1)), (t : ZMod (2 ^ e)) ^ k = 0 := by
          have hcast : ((∑ k ∈ Finset.range (2 ^ (e - 1)), tL ^ k : ℤ) : ZMod (2 ^ e)) =
              ∑ k ∈ Finset.range (2 ^ (e - 1)), (t : ZMod (2 ^ e)) ^ k := by
            push_cast [tL, ZMod.natCast_zmod_val]; rfl
          rw [← hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using hdvd_sum
        exact hpow_ne_one (by rw [holMk_pow, hsum_zero, mul_zero, ht_pow_e1, holMk_one])
    obtain ⟨s, ⟨hs0, hsle, hts⟩, -⟩ := exists_unique_pow_unitFive_range ht_mem
    have hr_odd : Odd r.val := by
      by_contra hnot_odd
      have hr_even : 2 ∣ r.val := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot_odd)
      obtain ⟨hcast, _, _⟩ := lift_unitFive_pow_padicVal he2 ht_mem
      set tL : ℤ := ((t : ZMod (2 ^ e)).val : ℤ) + (2 : ℤ) ^ e
      have hdvd_e1 : (2 : ℤ) ^ (e - 1) ∣ ∑ k ∈ Finset.range (2 ^ (e - 1)), tL ^ k := by
        rw [dvd_geom_sum_unitFive_lift he2 ht_mem (Nat.pow_pos (by decide)), padicValNat_two_pow]
      have hdvd_prod : (2 : ℤ) ^ e ∣
          (r.val : ℤ) * ∑ k ∈ Finset.range (2 ^ (e - 1)), tL ^ k := by
        rw [show (2 : ℤ) ^ e = 2 * (2 : ℤ) ^ (e - 1) by
          conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']]
        exact mul_dvd_mul (Int.ofNat_dvd.mpr hr_even) hdvd_e1
      have hprod_zero : r * ∑ k ∈ Finset.range (2 ^ (e - 1)), (t : ZMod (2 ^ e)) ^ k = 0 := by
        have hcast_prod : (((r.val : ℤ) * ∑ k ∈ Finset.range (2 ^ (e - 1)), tL ^ k : ℤ) :
            ZMod (2 ^ e)) = r * ∑ k ∈ Finset.range (2 ^ (e - 1)), (t : ZMod (2 ^ e)) ^ k := by
          push_cast; rw [ZMod.natCast_zmod_val, hcast]
        rw [← hcast_prod, ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using hdvd_prod
      exact hpow_ne_one (by rw [holMk_pow, hprod_zero, ht_pow_e1, holMk_one])
    exact ⟨r, s, hs0, hsle, hr_odd, by rw [hts]⟩
  · rintro ⟨r, s, _, _, hr_odd, rfl⟩
    let t : (ZMod (2 ^ e))ˣ := ZMod.unitFive ^ s
    have ht_mem : t ∈ Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ e))ˣ) :=
      ⟨s, zpow_natCast ZMod.unitFive s⟩
    have hexp_e : e = (e - 1) + 1 := by omega
    refine (orderOf_eq_prime_pow (p := 2) (n := e - 1) ?_ ?_).trans
      (congrArg (2 ^ ·) hexp_e.symm)
    · rw [holMk_pow]
      intro hp1
      have hl : r * ∑ k ∈ Finset.range (2 ^ (e - 1)), (t : ZMod (2 ^ e)) ^ k = 0 :=
        (holMk_inj.mp (hp1.trans holMk_one.symm)).1
      obtain ⟨ur, hur⟩ := isUnit_of_odd_val_two_pow hr_odd
      rw [← hur, Units.mul_right_eq_zero,
        geom_sum_unitFive_zmod_eq_zero_iff he2 ht_mem (Nat.pow_pos (by decide)),
        padicValNat_two_pow] at hl
      omega
    · rw [← hexp_e, holMk_pow]
      have hsum_zero : ∑ k ∈ Finset.range (2 ^ e), (t : ZMod (2 ^ e)) ^ k = 0 := by
        rw [geom_sum_unitFive_zmod_eq_zero_iff he2 ht_mem (Nat.pow_pos (by decide)),
          padicValNat_two_pow]
      rw [hsum_zero, mul_zero,
        units_pow_of_dvd_two_pow_sub_two he t (pow_dvd_pow 2 (by omega)), holMk_one]

end OrderTwoPow

/-! ### 4. Regularity and Enumeration of Cyclic Regular Subgroups ($e \ge 3$) -/

section RegularSubgroups

/-- For $e \ge 3$, every element of $\mathrm{Hol}(\mathbb{Z}/2^e\mathbb{Z})$ of order $2^e$
generates a regular subgroup. -/
theorem isRegularSubgroup_zpowers_of_orderOf_eq_two_pow {e : ℕ} (he : 3 ≤ e)
    {z : Holomorph (Multiplicative (ZMod (2 ^ e)))} (hz : orderOf z = 2 ^ e) :
    Holomorph.IsRegularSubgroup (Subgroup.zpowers z) := by
  apply Holomorph.isRegularSubgroup_of_natCard_eq_of_inf_autSubgroup_eq_bot
  · rw [Nat.card_zpowers, hz, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  · rw [eq_bot_iff]
    intro w hw
    rw [Subgroup.mem_inf, Holomorph.mem_autSubgroup_iff] at hw
    rcases hw with ⟨hw_mem, hw_left⟩
    have : Finite (Holomorph (Multiplicative (ZMod (2 ^ e)))) := inferInstance
    obtain ⟨c₀, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hw_mem
    dsimp only at hw_left ⊢
    let c := c₀ % 2 ^ e
    have hc_pow : z ^ c = z ^ c₀ := by
      have hz1 : z ^ (2 ^ e) = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hz)
      conv_rhs => rw [(Nat.div_add_mod c₀ (2 ^ e)).symm, pow_add, pow_mul, hz1, one_pow, one_mul]
    rw [← hc_pow] at hw_left ⊢
    rcases Nat.eq_zero_or_pos c with hc0 | hc_pos
    · rw [hc0, pow_zero]; exact Subgroup.mem_bot.mpr rfl
    · exfalso
      obtain ⟨r, s, _, _, hr_odd, hzeq⟩ := (orderOf_eq_two_pow_iff he z).mp hz
      have hleft_zero : r * ∑ k ∈ Finset.range c,
          ((ZMod.unitFive ^ s : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) ^ k = 0 := by
        rw [hzeq, holMk_pow, holMk_left] at hw_left
        exact Multiplicative.ofAdd.injective hw_left
      obtain ⟨ur, hur⟩ := isUnit_of_odd_val_two_pow hr_odd
      rw [← hur, Units.mul_right_eq_zero,
        geom_sum_unitFive_zmod_eq_zero_iff (by omega) ⟨s, zpow_natCast ZMod.unitFive s⟩
          hc_pos] at hleft_zero
      exact not_le_of_gt (Nat.mod_lt c₀ (Nat.pow_pos (by decide)))
        (Nat.le_of_dvd hc_pos ((two_pow_dvd_iff_le_padicValNat hc_pos).mpr hleft_zero))

private lemma odd_val_one_two_pow {e : ℕ} (he : 1 ≤ e) : Odd (1 : ZMod (2 ^ e)).val := by
  have : Fact (1 < 2 ^ e) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
  rw [ZMod.val_one]; exact odd_one

private lemma isUnit_geom_sum_unitFive_pow_iff_odd {e : ℕ} (he : 1 ≤ e) (s c : ℕ) :
    IsUnit (∑ k ∈ Finset.range c,
      ((ZMod.unitFive ^ s : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) ^ k) ↔ Odd c := by
  set S : ZMod (2 ^ e) :=
    ∑ k ∈ Finset.range c, ((ZMod.unitFive ^ s : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) ^ k
  have h2_dvd : 2 ∣ 2 ^ e := dvd_pow_self 2 (by omega)
  have hcast5 : ZMod.castHom h2_dvd (ZMod 2)
      ((ZMod.unitFive ^ s : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) = 1 := by
    have h52 : (5 : ZMod 2) = 1 := by decide
    rw [Units.val_pow_eq_pow_val, map_pow, ZMod.coe_unitFive, map_ofNat, h52, one_pow]
  have hS2 : ZMod.castHom h2_dvd (ZMod 2) S = (c : ZMod 2) := by
    simp only [S, map_sum, map_pow, hcast5, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  constructor
  · intro hunit
    have hu2 : IsUnit (c : ZMod 2) := hS2 ▸ hunit.map _
    have hc1 : (c : ZMod 2) = 1 := by
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c : ZMod 2) with h0 | h1
      · exact False.elim (not_isUnit_zero (h0 ▸ hu2))
      · exact h1
    rw [Nat.odd_iff]
    have hv := congrArg ZMod.val hc1; rwa [ZMod.val_natCast] at hv
  · rintro ⟨q, rfl⟩
    have hc2 : ((2 * q + 1 : ℕ) : ZMod 2) = 1 := by
      push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    have hval_odd : ¬ 2 ∣ S.val := fun h2S ↦ by
      have hv : ZMod.castHom h2_dvd (ZMod 2) S = 0 := by
        rw [← ZMod.natCast_zmod_val S, map_natCast]
        exact (ZMod.natCast_eq_zero_iff S.val 2).mpr h2S
      rw [hS2, hc2] at hv; exact absurd hv (by decide)
    rw [← ZMod.natCast_zmod_val S, ZMod.isUnit_iff_coprime]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hval_odd).symm.pow_right e

/-- For $e \ge 3$, a subgroup $H \le \mathrm{Hol}(\mathbb{Z}/2^e\mathbb{Z})$ is both cyclic and
regular if and only if $H = \langle (1, 5^s) \rangle$ for a unique $0 < s \le 2^{e-2}$. -/
theorem isCyclic_and_isRegularSubgroup_two_pow_iff {e : ℕ} (he : 3 ≤ e)
    (H : Subgroup (Holomorph (Multiplicative (ZMod (2 ^ e))))) :
    IsCyclic H ∧ Holomorph.IsRegularSubgroup H ↔
      ∃! s : ℕ, 0 < s ∧ s ≤ 2 ^ (e - 2) ∧
        H = Subgroup.zpowers (holMk 1 (ZMod.unitFive ^ s)) := by
  constructor
  · rintro ⟨hcyc, hreg⟩
    have : Finite H := inferInstance
    have hcardH : Nat.card H = 2 ^ e := by
      rw [hreg.natCard_eq, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    obtain ⟨g, hg_ord⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
    have hg1_ord : orderOf (g : Holomorph (Multiplicative (ZMod (2 ^ e)))) = 2 ^ e := by
      rw [Subgroup.orderOf_coe, hg_ord, hcardH]
    have hH_eq_g : Subgroup.zpowers (g : Holomorph (Multiplicative (ZMod (2 ^ e)))) = H :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g.2)
        (by rw [Nat.card_zpowers, hg1_ord, hcardH])
    let z₁ : Holomorph (Multiplicative (ZMod (2 ^ e))) :=
      SemidirectProduct.mk (Multiplicative.ofAdd (1 : ZMod (2 ^ e)))
        (hreg.lambda (Multiplicative.ofAdd (1 : ZMod (2 ^ e))))
    have hz₁_mem : z₁ ∈ H := hreg.mk_lambda_mem (Multiplicative.ofAdd 1)
    have : Finite (Holomorph (Multiplicative (ZMod (2 ^ e)))) := inferInstance
    obtain ⟨c, hc⟩ := mem_powers_iff_mem_zpowers.mpr (hH_eq_g.symm ▸ hz₁_mem)
    dsimp only at hc
    obtain ⟨r, s₀, _, _, _, hg_mk⟩ := (orderOf_eq_two_pow_iff he g.1).mp hg1_ord
    have hc_odd : Odd c := by
      have hleft : r * ∑ k ∈ Finset.range c,
          ((ZMod.unitFive ^ s₀ : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) ^ k = 1 := by
        have hl := congrArg SemidirectProduct.left hc
        rw [hg_mk, holMk_pow, holMk_left] at hl
        exact Multiplicative.ofAdd.injective hl
      exact (isUnit_geom_sum_unitFive_pow_iff_odd (by omega) s₀ c).mp
        (isUnit_of_dvd_one ⟨r, by rw [mul_comm, hleft]⟩)
    have hz₁_ord : orderOf z₁ = 2 ^ e := by
      rw [← hc, orderOf_pow, hg1_ord]
      have hcop : Nat.Coprime (2 ^ e) c :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr
          (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hc_odd)).pow_left e
      rw [hcop.gcd_eq_one, Nat.div_one]
    obtain ⟨r', s, hs0, hsle, _, hz₁_mk⟩ := (orderOf_eq_two_pow_iff he z₁).mp hz₁_ord
    have hr'1 : r' = 1 :=
      (Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left hz₁_mk)).symm
    subst hr'1
    have hH_eq_s : H = Subgroup.zpowers (holMk 1 (ZMod.unitFive ^ s)) :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hz₁_mk ▸ hz₁_mem))
        (by rw [Nat.card_zpowers, ← hz₁_mk, hz₁_ord, hcardH])).symm
    refine ⟨s, ⟨hs0, hsle, hH_eq_s⟩, fun s' ⟨hs'0, hs'le, hH_eq_s'⟩ ↦ ?_⟩
    have hm1 : holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ s) ∈ H :=
      hH_eq_s ▸ Subgroup.mem_zpowers _
    have hm2 : holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ s') ∈ H :=
      hH_eq_s' ▸ Subgroup.mem_zpowers _
    have hinj := (Holomorph.injective_projLeft_restrict_iff H).mpr hreg.inf_autSubgroup_eq_bot
    have heq_sub : (⟨holMk 1 (ZMod.unitFive ^ s), hm1⟩ : H) =
        ⟨holMk 1 (ZMod.unitFive ^ s'), hm2⟩ := hinj rfl
    exact (exists_unique_pow_unitFive_range ⟨s, zpow_natCast ZMod.unitFive s⟩).unique
      ⟨hs'0, hs'le, (holMk_inj.mp (congrArg Subtype.val heq_sub)).2⟩ ⟨hs0, hsle, rfl⟩
  · rintro ⟨s, ⟨hs0, hsle, rfl⟩, -⟩
    have hord : orderOf (holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ s)) = 2 ^ e :=
      (orderOf_eq_two_pow_iff he _).mpr ⟨1, s, hs0, hsle, odd_val_one_two_pow (by omega), rfl⟩
    exact ⟨inferInstance, isRegularSubgroup_zpowers_of_orderOf_eq_two_pow he hord⟩

/-- For $e \ge 3$, there are precisely $2^{e-2}$ cyclic regular subgroups of
$\mathrm{Hol}(\mathbb{Z}/2^e\mathbb{Z})$. -/
theorem natCard_cyclic_regularSubgroup_two_pow {e : ℕ} (he : 3 ≤ e) :
    Nat.card { H : Subgroup (Holomorph (Multiplicative (ZMod (2 ^ e)))) //
      IsCyclic H ∧ Holomorph.IsRegularSubgroup H } = 2 ^ (e - 2) := by
  let f : Fin (2 ^ (e - 2)) →
      { H : Subgroup (Holomorph (Multiplicative (ZMod (2 ^ e)))) //
        IsCyclic H ∧ Holomorph.IsRegularSubgroup H } := fun i ↦
    let s := i.1 + 1
    have hord : orderOf (holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ s)) = 2 ^ e :=
      (orderOf_eq_two_pow_iff he _).mpr
        ⟨1, s, Nat.succ_pos i.1, i.2, odd_val_one_two_pow (by omega), rfl⟩
    ⟨Subgroup.zpowers (holMk 1 (ZMod.unitFive ^ s)),
      inferInstance, isRegularSubgroup_zpowers_of_orderOf_eq_two_pow he hord⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨H, hH⟩ ↦ ?_⟩
    · have heqH : (f i).1 = (f j).1 := congrArg Subtype.val hij
      obtain ⟨s, _, huniq⟩ := (isCyclic_and_isRegularSubgroup_two_pow_iff he (f i).1).mp (f i).2
      have hi_eq : i.1 + 1 = s := huniq (i.1 + 1) ⟨Nat.succ_pos i.1, i.2, rfl⟩
      have hj_eq : j.1 + 1 = s := huniq (j.1 + 1) ⟨Nat.succ_pos j.1, j.2, heqH⟩
      exact Fin.ext (by omega)
    · obtain ⟨s, ⟨hs0, hsle, hHs⟩, -⟩ := (isCyclic_and_isRegularSubgroup_two_pow_iff he H).mp hH
      refine ⟨⟨s - 1, by omega⟩, Subtype.ext ?_⟩
      dsimp only [f]; rw [Nat.sub_add_cancel hs0, hHs]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]

end RegularSubgroups

/-! ### 5. Conjugacy of Cyclic Regular Subgroups and Enumeration of Isomorphism Classes -/

section ConjugacyAndCount

private lemma gcd_two_pow_eq_pow_min {s k : ℕ} (hs : s ≠ 0) :
    Nat.gcd s (2 ^ k) = 2 ^ min (padicValNat 2 s) k := by
  let v := padicValNat 2 s
  let u := s.divMaxPow 2
  have hs_eq : s = 2 ^ v * u := by
    dsimp only [v, u]; rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
  have hu_cop : u.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow (by decide) hs)).symm
  rcases le_or_gt v k with hvk | hkv
  · rw [min_eq_left hvk, hs_eq, show k = v + (k - v) by omega, pow_add,
      Nat.gcd_mul_left, (hu_cop.pow_right (k - v)).gcd_eq_one, mul_one]
  · rw [min_eq_right (le_of_lt hkv), hs_eq]
    exact Nat.gcd_eq_right (dvd_mul_of_dvd_left (pow_dvd_pow 2 (le_of_lt hkv)) u)

private lemma exists_odd_mul_modEq_two_pow {k s s' : ℕ}
    (hgcd : Nat.gcd s (2 ^ k) = Nat.gcd s' (2 ^ k)) :
    ∃ c : ℕ, Odd c ∧ c * s ≡ s' [MOD 2 ^ k] := by
  by_cases hdvd : 2 ^ k ∣ s
  · have hdvd' : 2 ^ k ∣ s' := by
      have hg : Nat.gcd s' (2 ^ k) = 2 ^ k := hgcd.symm.trans (Nat.gcd_eq_right hdvd)
      exact hg ▸ Nat.gcd_dvd_left s' (2 ^ k)
    exact ⟨1, odd_one, by
      rw [one_mul, Nat.ModEq, Nat.mod_eq_zero_of_dvd hdvd, Nat.mod_eq_zero_of_dvd hdvd']⟩
  · have hs0 : s ≠ 0 := fun h0 ↦ hdvd (h0 ▸ dvd_zero _)
    have hs'0 : s' ≠ 0 := fun h0 ↦ by
      rw [h0, Nat.gcd_zero_left] at hgcd; exact hdvd (hgcd ▸ Nat.gcd_dvd_left s (2 ^ k))
    let v := padicValNat 2 s
    have hvk : v < k := by
      by_contra hge
      exact hdvd ((two_pow_dvd_iff_le_padicValNat (Nat.pos_of_ne_zero hs0)).mpr (by omega))
    have hmin_eq : min v k = min (padicValNat 2 s') k := by
      apply Nat.pow_right_injective (a := 2) (by decide); dsimp only [v]
      rw [← gcd_two_pow_eq_pow_min hs0, ← gcd_two_pow_eq_pow_min hs'0, hgcd]
    rw [min_eq_left (le_of_lt hvk)] at hmin_eq
    have hv' : padicValNat 2 s' = v := by
      rcases le_or_gt (padicValNat 2 s') k with hle | hgt
      · rw [min_eq_left hle] at hmin_eq; exact hmin_eq.symm
      · rw [min_eq_right (le_of_lt hgt)] at hmin_eq; omega
    let u := s.divMaxPow 2
    let u' := s'.divMaxPow 2
    have hs_eq : s = 2 ^ v * u := by
      dsimp only [v, u]; rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
    have hs'_eq : s' = 2 ^ v * u' := by
      dsimp only [u']; rw [← hv', mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
    let m := k - v
    have hm_pos : 0 < m := by omega
    have hu_cop : u.Coprime (2 ^ m) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_divMaxPow (by decide) hs0)).symm).pow_right m
    have hu'_cop : u'.Coprime (2 ^ m) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_divMaxPow (by decide) hs'0)).symm).pow_right m
    let wc : (ZMod (2 ^ m))ˣ := ZMod.unitOfCoprime u' hu'_cop * (ZMod.unitOfCoprime u hu_cop)⁻¹
    let c : ℕ := (wc : ZMod (2 ^ m)).val
    have hc_odd : Odd c := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact fun h2c ↦ Nat.not_coprime_of_dvd_of_dvd (by decide) h2c (dvd_pow_self 2 hm_pos.ne')
        (ZMod.val_coe_unit_coprime wc)
    have hcu_mod : c * u ≡ u' [MOD 2 ^ m] := by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast; dsimp only [c]; rw [ZMod.natCast_zmod_val]
      change ((ZMod.unitOfCoprime u' hu'_cop * (ZMod.unitOfCoprime u hu_cop)⁻¹ :
          (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) *
        ((ZMod.unitOfCoprime u hu_cop : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)) = _
      rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]; rfl
    refine ⟨c, hc_odd, ?_⟩
    rw [Nat.ModEq] at hcu_mod ⊢
    rw [show 2 ^ k = 2 ^ v * 2 ^ m by rw [← pow_add]; congr 1; omega,
      show c * s = 2 ^ v * (c * u) by rw [hs_eq]; ring, hs'_eq,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hcu_mod]

private lemma orderOf_holMk_one_unitFive_pow {e : ℕ} (he : 3 ≤ e) (s : ℕ) :
    orderOf (holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ s)) = 2 ^ e := by
  obtain ⟨s₀, ⟨hs₀_pos, hs₀_le, hs₀_eq⟩, -⟩ :=
    exists_unique_pow_unitFive_range ⟨s, zpow_natCast (ZMod.unitFive : (ZMod (2 ^ e))ˣ) s⟩
  rw [hs₀_eq]
  exact (orderOf_eq_two_pow_iff he _).mpr
    ⟨1, s₀, hs₀_pos, hs₀_le, odd_val_one_two_pow (by omega), rfl⟩

/-- Unrestricted `gcd` conjugacy criterion: for $e \ge 3$ and any $s, s' \in \mathbb{N}$, the
cyclic subgroups $\langle (1, 5^s) \rangle$ and $\langle (1, 5^{s'}) \rangle$ are conjugate by an
element $(0, h)$ with $h \in (\mathbb{Z}/2^e\mathbb{Z})^\times$ if and only if
$\gcd(s, 2^{e-2}) = \gcd(s', 2^{e-2})$. -/
theorem exists_units_conj_zpowers_two_pow_iff_gcd_eq {e : ℕ} (he : 3 ≤ e) (s s' : ℕ) :
    (∃ h : (ZMod (2 ^ e))ˣ,
      (Subgroup.zpowers (holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ s))).map
        (MulAut.conj (holMk 0 h)).toMonoidHom =
      Subgroup.zpowers (holMk 1 (ZMod.unitFive ^ s'))) ↔
      Nat.gcd s (2 ^ (e - 2)) = Nat.gcd s' (2 ^ (e - 2)) := by
  let M := 2 ^ (e - 2)
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hord5 : orderOf (ZMod.unitFive : (ZMod (2 ^ e))ˣ) = M := ZMod.orderOf_unitFive e
  constructor
  · rintro ⟨h, hh⟩
    rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, conj_holMk_zero, mul_one] at hh
    let projRight : Holomorph (Multiplicative (ZMod (2 ^ e))) →* (ZMod (2 ^ e))ˣ :=
      (unitsMulEquivMulAut (2 ^ e)).symm.toMonoidHom.comp SemidirectProduct.rightHom
    have hmap := congrArg (Subgroup.map projRight) hh
    rw [MonoidHom.map_zpowers, MonoidHom.map_zpowers] at hmap
    have hp_eval : ∀ (r : ZMod (2 ^ e)) (u : (ZMod (2 ^ e))ˣ), projRight (holMk r u) = u := by
      intro r u
      change (unitsMulEquivMulAut (2 ^ e)).symm (holMk r u).right = u
      rw [holMk_right, MulEquiv.symm_apply_apply]
    rw [hp_eval, hp_eval] at hmap
    have hcard := congrArg (fun K : Subgroup (ZMod (2 ^ e))ˣ ↦ Nat.card K) hmap
    simp only [Nat.card_zpowers, orderOf_pow, hord5] at hcard
    have hd1 : M.gcd s ∣ M := Nat.gcd_dvd_left M s
    have hd2 : M.gcd s' ∣ M := Nat.gcd_dvd_left M s'
    have hmul : M = (M / M.gcd s') * M.gcd s := by rw [← hcard, Nat.div_mul_cancel hd1]
    have hdiv_pos : 0 < M / M.gcd s' :=
      Nat.div_pos (Nat.le_of_dvd hM_pos hd2) (Nat.gcd_pos_of_pos_left s' hM_pos)
    have hgcd_eq : M.gcd s = M.gcd s' :=
      Nat.eq_of_mul_eq_mul_left hdiv_pos (hmul.symm.trans (Nat.div_mul_cancel hd2).symm)
    rwa [Nat.gcd_comm M s, Nat.gcd_comm M s'] at hgcd_eq
  · intro hgcd
    obtain ⟨c, hc_odd, hc_mod⟩ := exists_odd_mul_modEq_two_pow hgcd
    let t : (ZMod (2 ^ e))ˣ := ZMod.unitFive ^ s
    let t' : (ZMod (2 ^ e))ˣ := ZMod.unitFive ^ s'
    have htc : t ^ c = t' := by
      dsimp only [t, t']; rw [← pow_mul, mul_comm s c]
      have hpowM : (ZMod.unitFive : (ZMod (2 ^ e))ˣ) ^ M = 1 := hord5 ▸ pow_orderOf_eq_one _
      conv_lhs => rw [(Nat.div_add_mod (c * s) M).symm, pow_add, pow_mul, hpowM, one_pow, one_mul]
      conv_rhs => rw [(Nat.div_add_mod s' M).symm, pow_add, pow_mul, hpowM, one_pow, one_mul]
      rw [hc_mod]
    have hS_unit : IsUnit (∑ k ∈ Finset.range c, (t : ZMod (2 ^ e)) ^ k) :=
      (isUnit_geom_sum_unitFive_pow_iff_odd (by omega) s c).mpr hc_odd
    let h : (ZMod (2 ^ e))ˣ := hS_unit.unit⁻¹
    refine ⟨h, ?_⟩
    rw [MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom, conj_holMk_zero, mul_one]
    let g := holMk (h : ZMod (2 ^ e)) t
    have hgc : g ^ c = holMk 1 t' := by
      dsimp only [g]; rw [holMk_pow, htc]; congr 1
      calc
        ((hS_unit.unit⁻¹ : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) *
            ∑ k ∈ Finset.range c, (t : ZMod (2 ^ e)) ^ k
            = ((hS_unit.unit⁻¹ : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) *
                (hS_unit.unit : ZMod (2 ^ e)) := congrArg (_ * ·) hS_unit.unit_spec.symm
        _ = 1 := Units.inv_mul hS_unit.unit
    rw [← hgc]
    have hg_ord : orderOf g = 2 ^ e := by
      have hg_conj : g = MulAut.conj (holMk (0 : ZMod (2 ^ e)) h) (holMk 1 t) := by
        rw [conj_holMk_zero, mul_one]
      rw [hg_conj, MulEquiv.orderOf_eq, orderOf_holMk_one_unitFive_pow he s]
    symm
    refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers g c)) ?_
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, hg_ord]
    have hcop : Nat.Coprime (2 ^ e) c :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hc_odd)).pow_left e
    rw [hcop.gcd_eq_one, Nat.div_one]

/-- For $e \ge 3$ and $0 < s, s' \le 2^{e-2}$, the cyclic regular subgroups
$\langle (1, 5^s) \rangle$ and $\langle (1, 5^{s'}) \rangle$ are conjugate by an element of
$(\mathbb{Z}/2^e\mathbb{Z})^\times$ if and only if $v_2(s) = v_2(s')$. -/
theorem exists_units_conj_zpowers_two_pow_iff {e : ℕ} (he : 3 ≤ e) {s s' : ℕ}
    (hs0 : 0 < s) (hs : s ≤ 2 ^ (e - 2)) (hs'0 : 0 < s') (hs' : s' ≤ 2 ^ (e - 2)) :
    (∃ h : (ZMod (2 ^ e))ˣ,
      (Subgroup.zpowers (holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ s))).map
        (MulAut.conj (holMk 0 h)).toMonoidHom =
      Subgroup.zpowers (holMk 1 (ZMod.unitFive ^ s'))) ↔
      padicValNat 2 s = padicValNat 2 s' := by
  rw [exists_units_conj_zpowers_two_pow_iff_gcd_eq he s s',
    gcd_two_pow_eq_pow_min hs0.ne', gcd_two_pow_eq_pow_min hs'0.ne',
    min_eq_left (padicValNat_le_of_le_two_pow hs0 hs),
    min_eq_left (padicValNat_le_of_le_two_pow hs'0 hs'), Nat.pow_right_inj (by decide : 1 < 2)]

/-- For $e \ge 2$ and any $s \in \mathbb{N}$, the cyclic subgroup $\langle (1, 5^s) \rangle$ is a
regular subgroup of $\mathrm{Hol}(\mathbb{Z}/2^e\mathbb{Z})$. -/
theorem isRegularSubgroup_zpowers_unitFive_pow {e : ℕ} (he : 2 ≤ e) (s : ℕ) :
    Holomorph.IsRegularSubgroup
      (Subgroup.zpowers (holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ s))) := by
  obtain rfl | he3 : e = 2 ∨ 3 ≤ e := by omega
  · have h5 : (ZMod.unitFive : (ZMod (2 ^ 2))ˣ) ^ s = 1 := by
      rw [ZMod.unitFive_eq_one le_rfl, one_pow]
    rw [h5]
    have htrans : Subgroup.zpowers (holMk (1 : ZMod 4) 1) =
        Holomorph.translationSubgroup (Multiplicative (ZMod 4)) := by
      ext z; rw [Holomorph.mem_translationSubgroup_iff]; constructor
      · intro hz
        have : Finite (Holomorph (Multiplicative (ZMod 4))) := inferInstance
        obtain ⟨c, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hz
        dsimp only; rw [holMk_pow, one_pow, holMk_right, map_one]
      · intro hz
        obtain ⟨r, t, rfl⟩ := exists_holMk z
        rw [holMk_right] at hz
        have ht1 : t = 1 := (unitsMulEquivMulAut 4).injective (hz.trans (map_one _).symm)
        subst ht1
        have hr_eq : holMk r 1 = (holMk (1 : ZMod 4) 1) ^ r.val := by
          rw [holMk_pow, Units.val_one, one_pow]; simp
        rw [hr_eq]; exact Subgroup.npow_mem_zpowers _ r.val
    change Holomorph.IsRegularSubgroup (Subgroup.zpowers (holMk (1 : ZMod 4) 1))
    rw [htrans]; exact Holomorph.isRegularSubgroup_translationSubgroup (Multiplicative (ZMod 4))
  · exact isRegularSubgroup_zpowers_of_orderOf_eq_two_pow he3
      (orderOf_holMk_one_unitFive_pow he3 s)

private noncomputable def finToBicyclicBraceIsoClassTwoPow {e : ℕ} (he : 2 ≤ e)
    (k : Fin (e - 1)) : BicyclicBraceIsoClass (2 ^ e) :=
  (bicyclicIsoClassEquivCyclicRegularConjClass (2 ^ e)).symm
    ⟨Quotient.mk (Holomorph.regularSubgroupConjSetoid (ZMod (2 ^ e)))
      ⟨Subgroup.zpowers (holMk 1 (ZMod.unitFive ^ (2 ^ k.1))),
        isRegularSubgroup_zpowers_unitFive_pow he (2 ^ k.1)⟩,
      (isCyclicRegularConjClass_mk _).mpr inferInstance⟩

/-- Canonical bijection `Fin (e - 1) ≃ BicyclicBraceIsoClass (2 ^ e)` for $e \ge 2$, sending
$k \in \{0, \dots, e - 2\}$ to the isomorphism class corresponding to the cyclic regular subgroup
$\langle (1, 5^{2^k}) \rangle \le \mathrm{Hol}(\mathbb{Z}/2^e\mathbb{Z})$. -/
noncomputable def finEquivBicyclicBraceIsoClassTwoPow {e : ℕ} (he : 2 ≤ e) :
    Fin (e - 1) ≃ BicyclicBraceIsoClass (2 ^ e) :=
  Equiv.ofBijective (finToBicyclicBraceIsoClassTwoPow he) <| by
    obtain rfl | he3 : e = 2 ∨ 3 ≤ e := by omega
    · have hsub1 : Subsingleton (Fin (2 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have hsub : Subsingleton (BicyclicBraceIsoClass (2 ^ 2)) :=
        subsingleton_bicyclicBraceIsoClass_four
      exact ⟨fun i j _ ↦ hsub1.elim i j, fun c ↦ ⟨⟨0, by decide⟩, hsub.elim _ c⟩⟩
    · refine ⟨fun i j hij ↦ ?_, fun c ↦ ?_⟩
      · have hq := congrArg Subtype.val
          ((bicyclicIsoClassEquivCyclicRegularConjClass (2 ^ e)).symm.injective hij)
        have hconj : ∃ z : Holomorph (Multiplicative (ZMod (2 ^ e))),
            (Subgroup.zpowers (holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ (2 ^ i.1)))).map
              (MulAut.conj z).toMonoidHom =
            Subgroup.zpowers (holMk 1 (ZMod.unitFive ^ (2 ^ j.1))) :=
          Quotient.exact (s := Holomorph.regularSubgroupConjSetoid (ZMod (2 ^ e))) hq
        have haut := ((isRegularSubgroup_zpowers_unitFive_pow he (2 ^ i.1)
          ).exists_holomorph_conj_iff_exists_aut_conj).mp hconj
        have hunits := (exists_mulAut_conj_iff_exists_holMk_zero_conj _ _).mp haut
        have hpv := (exists_units_conj_zpowers_two_pow_iff he3 (Nat.pow_pos (by decide))
          (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_pos (by decide))
          (Nat.pow_le_pow_right (by decide) (by omega))).mp hunits
        rw [padicValNat_two_pow, padicValNat_two_pow] at hpv
        exact Fin.ext hpv
      · obtain ⟨⟨q, hq⟩, rfl⟩ :=
          (bicyclicIsoClassEquivCyclicRegularConjClass (2 ^ e)).symm.surjective c
        induction q using Quotient.inductionOn with | h H =>
        obtain ⟨s, ⟨hs0, hsle, hHs⟩, -⟩ := (isCyclic_and_isRegularSubgroup_two_pow_iff he3 H.1).mp
          ⟨(isCyclicRegularConjClass_mk H).mp hq, H.2⟩
        have hv_le := padicValNat_le_of_le_two_pow hs0 hsle
        let k : Fin (e - 1) := ⟨padicValNat 2 s, by omega⟩
        obtain ⟨h, hh⟩ := (exists_units_conj_zpowers_two_pow_iff he3 (Nat.pow_pos (by decide))
          (Nat.pow_le_pow_right (by decide) hv_le) hs0 hsle).mpr (padicValNat_two_pow k.1)
        refine ⟨k, ?_⟩
        dsimp only [finToBicyclicBraceIsoClassTwoPow]
        congr 1; apply Subtype.ext
        exact Quotient.sound ⟨holMk 0 h, hh.trans hHs.symm⟩

@[simp, grind =]
theorem finEquivBicyclicBraceIsoClassTwoPow_apply {e : ℕ} (he : 2 ≤ e) (k : Fin (e - 1)) :
    finEquivBicyclicBraceIsoClassTwoPow he k =
      (bicyclicIsoClassEquivCyclicRegularConjClass (2 ^ e)).symm
        ⟨Quotient.mk (Holomorph.regularSubgroupConjSetoid (ZMod (2 ^ e)))
          ⟨Subgroup.zpowers (holMk 1 (ZMod.unitFive ^ (2 ^ k.1))),
            isRegularSubgroup_zpowers_unitFive_pow he (2 ^ k.1)⟩,
          (isCyclicRegularConjClass_mk _).mpr inferInstance⟩ :=
  Equiv.ofBijective_apply _ _ k

/-- For $e \ge 2$, there are precisely $e - 1$ isomorphism classes of bicyclic braces of order
$2^e$. -/
theorem natCard_bicyclicBraceIsoClass_two_pow {e : ℕ} (he : 2 ≤ e) :
    Nat.card (BicyclicBraceIsoClass (2 ^ e)) = e - 1 := by
  rw [← Nat.card_congr (finEquivBicyclicBraceIsoClassTwoPow he), Nat.card_fin]

end ConjugacyAndCount

/-! ### 6. Explicit Circle Brace Representatives and Valuation-Parameterized Bridge -/

section CircleRepresentatives

/-- For $e \ge 3$ and $k \le e - 2$, the cyclic subgroup $\langle (1, 5^{2^k}) \rangle$ is a
regular subgroup of $\mathrm{Hol}(\mathbb{Z}/2^e\mathbb{Z})$. -/
theorem isRegularSubgroup_zpowers_unitFive_two_pow {e : ℕ} (he : 3 ≤ e) {k : ℕ}
    (hk : k ≤ e - 2) :
    Holomorph.IsRegularSubgroup
      (Subgroup.zpowers (holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ (2 ^ k)))) :=
  isRegularSubgroup_zpowers_of_orderOf_eq_two_pow he <|
    (orderOf_eq_two_pow_iff he _).mpr
      ⟨1, 2 ^ k, Nat.pow_pos (by decide), Nat.pow_le_pow_right (by decide) hk,
        odd_val_one_two_pow (by omega), rfl⟩

/-- Explicit left brace isomorphism from the regular subgroup brace of
$\langle (1, 5^{2^k}) \rangle \le \mathrm{Hol}(\mathbb{Z}/2^e\mathbb{Z})$ ($e \ge 3$,
$0 \le k \le e - 2$) onto the circle brace $(\mathbb{Z}/2^e\mathbb{Z}, +, \circ_{5^{2^k} - 1})$. -/
noncomputable def regularSubgroupBraceTwoPowEquivCircle {e : ℕ} (he : 3 ≤ e) {k : ℕ}
    (hk : k ≤ e - 2) :
    LeftBraceEquiv
      (SkewLeftBrace.RegularSubgroupBrace
        (Subgroup.zpowers (holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ (2 ^ k))))
        (isRegularSubgroup_zpowers_unitFive_two_pow he hk))
      (ZModCircleBrace (2 ^ e)
        (((ZMod.unitFive ^ (2 ^ k) : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) - 1)
        (isUnit_one_add_sub_one_mul_of_isRegularSubgroup_zpowers
          (isRegularSubgroup_zpowers_unitFive_two_pow he hk))) :=
  regularSubgroupBraceZPowersEquivZModCircleBrace
    (isRegularSubgroup_zpowers_unitFive_two_pow he hk)

/-- For $e \ge 3$ and $k \le e - 2$, the circle brace on $\mathbb{Z}/2^e\mathbb{Z}$ with parameter
$5^{2^k} - 1$ is bicyclic. -/
theorem isBicyclicBrace_zmodCircleBrace_unitFive_two_pow {e : ℕ} (he : 3 ≤ e) {k : ℕ}
    (hk : k ≤ e - 2)
    (hw : ∀ x : ZMod (2 ^ e),
      IsUnit (1 + (((ZMod.unitFive ^ (2 ^ k) : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) - 1) * x) :=
      isUnit_one_add_sub_one_mul_of_isRegularSubgroup_zpowers
        (isRegularSubgroup_zpowers_unitFive_two_pow he hk)) :
    IsBicyclicBrace
      (ZModCircleBrace (2 ^ e)
        (((ZMod.unitFive ^ (2 ^ k) : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) - 1) hw) :=
  (isBicyclicBrace_iff_of_leftBraceEquiv (regularSubgroupBraceTwoPowEquivCircle he hk)).mp <|
    (isBicyclicBrace_regularSubgroupBrace_iff _).mpr ⟨ZMod.instIsAddCyclic _, inferInstance⟩

private lemma padicValInt_five_pow_sub_one {s : ℕ} (hs : 0 < s) :
    padicValInt 2 ((5 : ℤ) ^ s - 1) = padicValNat 2 s + 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfact : (5 : ℤ) ^ s - 1 = 4 * ∑ k ∈ Finset.range s, (5 : ℤ) ^ k := by
    simpa [show (5 : ℤ) - 1 = 4 by ring] using (sub_one_mul_geom_sum_int 5 s).symm
  have h4 : padicValInt 2 (4 : ℤ) = 2 := by
    rw [show (4 : ℤ) = ((2 ^ 2 : ℕ) : ℤ) by norm_num, padicValInt.of_nat,
      Nat.multiplicity_prime_pow]
  have hm : padicValInt 2 ((5 : ℤ) - 1) = 2 := by simpa [show (5 : ℤ) - 1 = 4 by ring] using h4
  have hsum_ne := geom_sum_ne_zero_two_of_ne_neg_one hm (by decide) (by decide) hs
  have hgval := padicValInt_geom_sum_two hm (by decide) (by decide) hs
  rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hgval
  rw [hfact, padicValInt.mul (by decide) hsum_ne, h4, hgval, add_comm]

private lemma padicValNat_eq_add_two_of_unitFive_pow {e w s : ℕ} (he : 3 ≤ e)
    (hw_pos : 0 < w) (hv_ub : padicValNat 2 w ≤ e) (hs0 : 0 < s) (hs : s ≤ 2 ^ (e - 2))
    (heq : ((ZMod.unitFive ^ s : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) - 1 = (w : ZMod (2 ^ e))) :
    padicValNat 2 w = padicValNat 2 s + 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcast : (((5 : ℤ) ^ s - 1 : ℤ) : ZMod (2 ^ e)) = (w : ZMod (2 ^ e)) := by
    rw [← heq, Units.val_pow_eq_pow_val, ZMod.coe_unitFive]; push_cast; rfl
  have hdvd_diff : (2 : ℤ) ^ e ∣ ((5 : ℤ) ^ s - 1) - (w : ℤ) := by
    have h0 : ((((5 : ℤ) ^ s - 1) - (w : ℤ) : ℤ) : ZMod (2 ^ e)) = 0 := by
      rw [Int.cast_sub, hcast, Int.cast_natCast, sub_self]
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ e)).mp h0
  obtain ⟨q, hq⟩ := hdvd_diff
  have hpv5 := padicValInt_five_pow_sub_one hs0
  have h5_ne : (5 : ℤ) ^ s - 1 ≠ 0 := by
    have : (1 : ℤ) < (5 : ℤ) ^ s := one_lt_pow₀ (by decide) hs0.ne'
    linarith
  rcases lt_or_eq_of_le hv_ub with hv_lt | hv_eq
  · have hem_w := emultiplicity_two_natCast_eq_padicValNat hw_pos.ne'
    have hgt : emultiplicity (2 : ℤ) (w : ℤ) < emultiplicity (2 : ℤ) ((2 : ℤ) ^ e * q) :=
      lt_of_lt_of_le (by rw [hem_w]; exact mod_cast hv_lt) (le_emultiplicity_of_pow_dvd ⟨q, rfl⟩)
    have hem5 : emultiplicity (2 : ℤ) ((5 : ℤ) ^ s - 1) = (padicValNat 2 w : ℕ∞) := by
      rw [show (5 : ℤ) ^ s - 1 = ((2 : ℤ) ^ e * q) + (w : ℤ) by linarith,
        emultiplicity_add_of_gt hgt, hem_w]
    rw [emultiplicity_two_int_eq_padicValInt h5_ne, hpv5] at hem5
    exact (ENat.natCast_inj.mp hem5).symm
  · have hdvd_w : (2 : ℤ) ^ e ∣ (w : ℤ) :=
      Int.ofNat_dvd.mpr ((two_pow_dvd_iff_le_padicValNat hw_pos).mpr (le_of_eq hv_eq.symm))
    have hdvd_5 : ((2 : ℕ) : ℤ) ^ e ∣ (5 : ℤ) ^ s - 1 := by
      change (2 : ℤ) ^ e ∣ _
      rw [show (5 : ℤ) ^ s - 1 = (2 : ℤ) ^ e * q + (w : ℤ) by linarith]
      exact dvd_add ⟨q, rfl⟩ hdvd_w
    have he_le : e ≤ padicValNat 2 s + 2 := by
      rcases (padicValInt_dvd_iff (p := 2) e _).mp hdvd_5 with h0 | hle
      · exact False.elim (h5_ne h0)
      · rwa [hpv5] at hle
    have hs_pv_le := padicValNat_le_of_le_two_pow hs0 hs
    omega

/-- For $e \ge 3$ and $0 \le k \le e - 2$, the residue $5^{2^k} - 1 \in \mathbb{Z}/2^e\mathbb{Z}$
admits a positive integer representative $w_k \le 2^e$ satisfying $v_2(w_k) = k + 2$. -/
theorem exists_nat_unitFive_two_pow_sub_one {e : ℕ} (he : 3 ≤ e) {k : ℕ} (hk : k ≤ e - 2) :
    ∃ w : ℕ, 0 < w ∧ w ≤ 2 ^ e ∧
      (w : ZMod (2 ^ e)) = ((ZMod.unitFive ^ (2 ^ k) : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) - 1 ∧
      padicValNat 2 w = k + 2 := by
  let u : ZMod (2 ^ e) := ((ZMod.unitFive ^ (2 ^ k) : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) - 1
  let w : ℕ := if u = 0 then 2 ^ e else u.val
  have hw_pos : 0 < w := by
    dsimp only [w]; split_ifs with hu0
    · exact Nat.pow_pos (by decide)
    · exact Nat.pos_of_ne_zero fun hv0 ↦ hu0 ((ZMod.val_eq_zero u).mp hv0)
  have hw_le : w ≤ 2 ^ e := by
    dsimp only [w]; split_ifs
    · exact le_rfl
    · exact le_of_lt u.val_lt
  have hw_cast : (w : ZMod (2 ^ e)) = u := by
    dsimp only [w]; split_ifs with hu0
    · rw [ZMod.natCast_self, hu0]
    · exact ZMod.natCast_zmod_val u
  refine ⟨w, hw_pos, hw_le, hw_cast, ?_⟩
  rw [padicValNat_eq_add_two_of_unitFive_pow he hw_pos (padicValNat_le_of_le_two_pow hw_pos hw_le)
    (Nat.pow_pos (by decide)) (Nat.pow_le_pow_right (by decide) hk) hw_cast.symm,
    padicValNat_two_pow]

/-- Whenever $2 \mid w$, $1 + w x$ is a unit in `ZMod (2 ^ e)` for all $x$. -/
theorem isUnit_one_add_mul_two_pow_of_dvd {e w : ℕ} (hdvd : 2 ∣ w) (x : ZMod (2 ^ e)) :
    IsUnit (1 + (w : ZMod (2 ^ e)) * x) :=
  for_all_isUnit_one_add_mul_of_prime_dvd
    (fun _ hp hpe ↦ (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hpe)).resolve_left
      hp.ne_one) ▸ hdvd) x

/-- Whenever $0 < w$ and $1 \le v_2(w)$, $1 + w x$ is a unit in `ZMod (2 ^ e)` for all $x$. -/
theorem isUnit_one_add_mul_two_pow {e w : ℕ} (hw_pos : 0 < w) (hv : 1 ≤ padicValNat 2 w)
    (x : ZMod (2 ^ e)) : IsUnit (1 + (w : ZMod (2 ^ e)) * x) :=
  isUnit_one_add_mul_two_pow_of_dvd
    (by simpa using (two_pow_dvd_iff_le_padicValNat hw_pos).mpr hv) x

private noncomputable def zmodCircleBraceCongrParam {n : ℕ} {w₁ w₂ : ZMod n}
    (h : w₁ = w₂) (hw₁ : ∀ x : ZMod n, IsUnit (1 + w₁ * x))
    (hw₂ : ∀ x : ZMod n, IsUnit (1 + w₂ * x)) :
    LeftBraceEquiv (ZModCircleBrace n w₁ hw₁) (ZModCircleBrace n w₂ hw₂) where
  toFun x := ZModCircleBrace.mk x.val
  invFun y := ZModCircleBrace.mk y.val
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_mul' x y := ZModCircleBrace.ext <| by
    change circleOp n w₁ x.val y.val = circleOp n w₂ x.val y.val
    simp only [circleOp_apply, h]

private noncomputable def zmodCircleBraceZeroEquivTrivial {n : ℕ} {w : ZMod n} (hw0 : w = 0)
    (hw : ∀ x : ZMod n, IsUnit (1 + w * x)) :
    LeftBraceEquiv (ZModCircleBrace n w hw) (TrivialLeftBrace (ZMod n)) where
  toFun x := TrivialLeftBrace.ofAdd x.val
  invFun y := ZModCircleBrace.mk y.toAdd
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl
  map_mul' x y := TrivialLeftBrace.ext <| by
    change circleOp n w x.val y.val = x.val + y.val
    simp only [circleOp_apply, hw0, zero_mul, add_zero]

/-- For $e = 1$ ($n = 2$), any $w > 0$ with $v_2(w) = 1$ yields a circle brace
`ZModCircleBrace 2 (w : ZMod 2) hw` isomorphic to `TrivialLeftBrace (ZMod 2)`. -/
noncomputable def zmodCircleBraceTwoEquivTrivial {w : ℕ} (hw_pos : 0 < w)
    (hv : padicValNat 2 w = 1)
    (hw : ∀ x : ZMod 2, IsUnit (1 + (w : ZMod 2) * x) :=
      isUnit_one_add_mul_two_pow (e := 1) hw_pos (le_of_eq hv.symm)) :
    LeftBraceEquiv (ZModCircleBrace 2 (w : ZMod 2) hw) (TrivialLeftBrace (ZMod 2)) :=
  zmodCircleBraceZeroEquivTrivial
    ((ZMod.natCast_eq_zero_iff w 2).mpr <|
      by simpa using (two_pow_dvd_iff_le_padicValNat hw_pos).mpr (le_of_eq hv.symm)) hw

/-- For $e = 1$, `ZModCircleBrace 2 (w : ZMod 2) hw` is bicyclic whenever $w > 0$ and
$v_2(w) = 1$. -/
theorem isBicyclicBrace_zmodCircleBrace_two {w : ℕ} (hw_pos : 0 < w) (hv : padicValNat 2 w = 1)
    (hw : ∀ x : ZMod 2, IsUnit (1 + (w : ZMod 2) * x) :=
      isUnit_one_add_mul_two_pow (e := 1) hw_pos (le_of_eq hv.symm)) :
    IsBicyclicBrace (ZModCircleBrace 2 (w : ZMod 2) hw) :=
  (isBicyclicBrace_iff_of_leftBraceEquiv (zmodCircleBraceTwoEquivTrivial hw_pos hv hw)).mpr
    inferInstance

/-- For $e = 1$, `ZModCircleBrace 2 (w : ZMod 2) hw` is biskew whenever $w > 0$ and
$v_2(w) = 1$. -/
theorem isBiSkewBrace_zmodCircleBrace_two {w : ℕ} (hw_pos : 0 < w) (hv : padicValNat 2 w = 1)
    (hw : ∀ x : ZMod 2, IsUnit (1 + (w : ZMod 2) * x) :=
      isUnit_one_add_mul_two_pow (e := 1) hw_pos (le_of_eq hv.symm)) :
    IsBiSkewBrace (ZModCircleBrace 2 (w : ZMod 2) hw) :=
  (isBiSkewBrace_iff_of_leftBraceEquiv (zmodCircleBraceTwoEquivTrivial hw_pos hv hw)).mpr
    inferInstance

/-- For $e = 1$, `ZModCircleBrace 2 (w : ZMod 2) hw` ($w > 0$, $v_2(w) = 1$) represents the unique
isomorphism class in `BicyclicBraceIsoClass 2`. -/
theorem bicyclicIsoClassOfCard_zmodCircleBrace_two_eq {w : ℕ} (hw_pos : 0 < w)
    (hv : padicValNat 2 w = 1)
    (hw : ∀ x : ZMod 2, IsUnit (1 + (w : ZMod 2) * x) :=
      isUnit_one_add_mul_two_pow (e := 1) hw_pos (le_of_eq hv.symm))
    (c : BicyclicBraceIsoClass 2) :
    (let _ : IsBicyclicBrace (ZModCircleBrace 2 (w : ZMod 2) hw) :=
      isBicyclicBrace_zmodCircleBrace_two hw_pos hv hw
     bicyclicIsoClassOfCard (ZModCircleBrace 2 (w : ZMod 2) hw)
      ZModCircleBrace.natCard_zmodCircleBrace) = c :=
  subsingleton_bicyclicBraceIsoClass_two.elim _ c

private lemma exists_unitFive_pow_of_four_dvd {e w : ℕ} (he : 3 ≤ e)
    (h4w : 4 ∣ w) (hw : ∀ x : ZMod (2 ^ e), IsUnit (1 + (w : ZMod (2 ^ e)) * x)) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 2 ^ (e - 2) ∧
      ((ZMod.unitFive ^ s : (ZMod (2 ^ e))ˣ) : ZMod (2 ^ e)) - 1 = (w : ZMod (2 ^ e)) := by
  let t : (ZMod (2 ^ e))ˣ := (hw 1).unit
  have ht_val : (t : ZMod (2 ^ e)) = 1 + (w : ZMod (2 ^ e)) :=
    (hw 1).unit_spec.trans (by ring)
  have hmap_t : ZMod.unitsMap (pow_dvd_pow 2 (by omega : 2 ≤ e)) t = 1 := by
    apply Units.ext
    rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ht_val, map_add, map_one,
      map_natCast, Units.val_one]
    change (1 : ZMod 4) + (w : ZMod 4) = 1
    rw [(ZMod.natCast_eq_zero_iff w 4).mpr h4w, add_zero]
  have ht_mem := (mem_zpowers_unitFive_iff_unitsMap_eq_one (by omega) t).mpr hmap_t
  obtain ⟨s, ⟨hs0, hsle, hts⟩, -⟩ := exists_unique_pow_unitFive_range ht_mem
  exact ⟨s, hs0, hsle, by rw [← hts, ht_val]; ring⟩

/-- For $e \ge 2$ and every $w > 0$ with $2 \le v_2(w)$, the circle brace
`ZModCircleBrace (2 ^ e) (w : ZMod (2 ^ e)) hw` is bicyclic. -/
theorem isBicyclicBrace_zmodCircleBrace_two_pow {e : ℕ} (he : 2 ≤ e) {w : ℕ}
    (hw_pos : 0 < w) (hv_lb : 2 ≤ padicValNat 2 w)
    (hw : ∀ x : ZMod (2 ^ e), IsUnit (1 + (w : ZMod (2 ^ e)) * x) :=
      isUnit_one_add_mul_two_pow hw_pos (le_trans (by decide) hv_lb)) :
    IsBicyclicBrace (ZModCircleBrace (2 ^ e) (w : ZMod (2 ^ e)) hw) := by
  have h4w : 4 ∣ w := by simpa using (two_pow_dvd_iff_le_padicValNat hw_pos).mpr hv_lb
  obtain rfl | he3 : e = 2 ∨ 3 ≤ e := by omega
  · have hw0 : (w : ZMod (2 ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff w 4).mpr h4w
    exact (isBicyclicBrace_iff_of_leftBraceEquiv (zmodCircleBraceZeroEquivTrivial hw0 hw)).mpr
      inferInstance
  · obtain ⟨s, _, _, hs_eq⟩ := exists_unitFive_pow_of_four_dvd he3 h4w hw
    let hreg := isRegularSubgroup_zpowers_unitFive_pow he s
    have hbic_reg : IsBicyclicBrace
        (SkewLeftBrace.RegularSubgroupBrace
          (Subgroup.zpowers (holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ s))) hreg) :=
      (isBicyclicBrace_regularSubgroupBrace_iff hreg).mpr ⟨ZMod.instIsAddCyclic _, inferInstance⟩
    let e₁ := regularSubgroupBraceZPowersEquivZModCircleBrace hreg
    let e₂ := zmodCircleBraceCongrParam hs_eq
      (isUnit_one_add_sub_one_mul_of_isRegularSubgroup_zpowers hreg) hw
    exact (isBicyclicBrace_iff_of_leftBraceEquiv (e₁.trans e₂)).mp hbic_reg

/-- Valuation isomorphism criterion for $2$-power circle braces ($e \ge 2$): for positive integers
$w_1, w_2$ with $2 \le v_2(w_1) \le e$ and $2 \le v_2(w_2) \le e$, the circle braces on
`ZMod (2 ^ e)` with parameters $w_1$ and $w_2$ are isomorphic as left braces if and only if
$v_2(w_1) = v_2(w_2)$. -/
theorem nonempty_leftBraceEquiv_zmodCircleBrace_two_pow_iff {e : ℕ} (he : 2 ≤ e)
    {w₁ w₂ : ℕ} (hw₁_pos : 0 < w₁) (hv₁_lb : 2 ≤ padicValNat 2 w₁)
    (hv₁_ub : padicValNat 2 w₁ ≤ e) (hw₂_pos : 0 < w₂) (hv₂_lb : 2 ≤ padicValNat 2 w₂)
    (hv₂_ub : padicValNat 2 w₂ ≤ e)
    (hw₁ : ∀ x : ZMod (2 ^ e), IsUnit (1 + (w₁ : ZMod (2 ^ e)) * x) :=
      isUnit_one_add_mul_two_pow hw₁_pos (le_trans (by decide) hv₁_lb))
    (hw₂ : ∀ x : ZMod (2 ^ e), IsUnit (1 + (w₂ : ZMod (2 ^ e)) * x) :=
      isUnit_one_add_mul_two_pow hw₂_pos (le_trans (by decide) hv₂_lb)) :
    Nonempty (LeftBraceEquiv (ZModCircleBrace (2 ^ e) (w₁ : ZMod (2 ^ e)) hw₁)
      (ZModCircleBrace (2 ^ e) (w₂ : ZMod (2 ^ e)) hw₂)) ↔
      padicValNat 2 w₁ = padicValNat 2 w₂ := by
  have h4w₁ : 4 ∣ w₁ := by simpa using (two_pow_dvd_iff_le_padicValNat hw₁_pos).mpr hv₁_lb
  have h4w₂ : 4 ∣ w₂ := by simpa using (two_pow_dvd_iff_le_padicValNat hw₂_pos).mpr hv₂_lb
  obtain rfl | he3 : e = 2 ∨ 3 ≤ e := by omega
  · have hw₁_0 : (w₁ : ZMod (2 ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff w₁ 4).mpr h4w₁
    have hw₂_0 : (w₂ : ZMod (2 ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff w₂ 4).mpr h4w₂
    exact ⟨fun _ ↦ by omega,
      fun _ ↦ ⟨zmodCircleBraceCongrParam (hw₁_0.trans hw₂_0.symm) hw₁ hw₂⟩⟩
  · obtain ⟨s₁, hs₁_pos, hs₁_le, hs₁_eq⟩ := exists_unitFive_pow_of_four_dvd he3 h4w₁ hw₁
    obtain ⟨s₂, hs₂_pos, hs₂_le, hs₂_eq⟩ := exists_unitFive_pow_of_four_dvd he3 h4w₂ hw₂
    have hpv₁ := padicValNat_eq_add_two_of_unitFive_pow he3 hw₁_pos hv₁_ub hs₁_pos hs₁_le hs₁_eq
    have hpv₂ := padicValNat_eq_add_two_of_unitFive_pow he3 hw₂_pos hv₂_ub hs₂_pos hs₂_le hs₂_eq
    let hreg₁ := isRegularSubgroup_zpowers_unitFive_pow he s₁
    let hreg₂ := isRegularSubgroup_zpowers_unitFive_pow he s₂
    let eq₁ := (regularSubgroupBraceZPowersEquivZModCircleBrace hreg₁).trans
      (zmodCircleBraceCongrParam hs₁_eq _ hw₁)
    let eq₂ := (regularSubgroupBraceZPowersEquivZModCircleBrace hreg₂).trans
      (zmodCircleBraceCongrParam hs₂_eq _ hw₂)
    have htrans : Nonempty (LeftBraceEquiv (ZModCircleBrace (2 ^ e) (w₁ : ZMod (2 ^ e)) hw₁)
        (ZModCircleBrace (2 ^ e) (w₂ : ZMod (2 ^ e)) hw₂)) ↔
        Nonempty (LeftBraceEquiv
          (SkewLeftBrace.RegularSubgroupBrace
            (Subgroup.zpowers (holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ s₁))) hreg₁)
          (SkewLeftBrace.RegularSubgroupBrace
            (Subgroup.zpowers (holMk (1 : ZMod (2 ^ e)) (ZMod.unitFive ^ s₂))) hreg₂)) :=
      ⟨fun ⟨f⟩ ↦ ⟨eq₁.trans (f.trans eq₂.symm)⟩, fun ⟨f⟩ ↦ ⟨eq₁.symm.trans (f.trans eq₂)⟩⟩
    rw [htrans, LeftBrace.nonempty_leftBraceEquiv_iff_exists_aut_conj,
      exists_mulAut_conj_iff_exists_holMk_zero_conj,
      exists_units_conj_zpowers_two_pow_iff he3 hs₁_pos hs₁_le hs₂_pos hs₂_le, hpv₁, hpv₂]
    omega

private noncomputable def finToBicyclicBraceIsoClassTwoPowCircle {e : ℕ} (he : 2 ≤ e)
    (k : Fin (e - 1)) : BicyclicBraceIsoClass (2 ^ e) :=
  let w := 2 ^ (k.1 + 2)
  have hw_pos : 0 < w := Nat.pow_pos (by decide)
  have hv_lb : 2 ≤ padicValNat 2 w := by rw [padicValNat_two_pow]; omega
  let hw := isUnit_one_add_mul_two_pow (e := e) hw_pos (le_trans (by decide) hv_lb)
  let _ : IsBicyclicBrace (ZModCircleBrace (2 ^ e) (w : ZMod (2 ^ e)) hw) :=
    isBicyclicBrace_zmodCircleBrace_two_pow he hw_pos hv_lb hw
  bicyclicIsoClassOfCard (ZModCircleBrace (2 ^ e) (w : ZMod (2 ^ e)) hw)
    ZModCircleBrace.natCard_zmodCircleBrace

private lemma finToBicyclicBraceIsoClassTwoPowCircle_eq {e : ℕ} (he : 2 ≤ e)
    (k : Fin (e - 1)) :
    finToBicyclicBraceIsoClassTwoPowCircle he k = finEquivBicyclicBraceIsoClassTwoPow he k := by
  obtain rfl | he3 : e = 2 ∨ 3 ≤ e := by omega
  · exact subsingleton_bicyclicBraceIsoClass_four.elim _ _
  · obtain ⟨wk, hwk_pos, hwk_le, hwk_eq, hwk_pv⟩ :=
      exists_nat_unitFive_two_pow_sub_one he3 (by omega : k.1 ≤ e - 2)
    have hwk_lb : 2 ≤ padicValNat 2 wk := by omega
    have hwk_ub := padicValNat_le_of_le_two_pow hwk_pos hwk_le
    let w := 2 ^ (k.1 + 2)
    have hw_pos : 0 < w := Nat.pow_pos (by decide)
    have hv_lb : 2 ≤ padicValNat 2 w := by rw [padicValNat_two_pow]; omega
    have hv_ub : padicValNat 2 w ≤ e := by rw [padicValNat_two_pow]; omega
    let hw := isUnit_one_add_mul_two_pow (e := e) hw_pos (le_trans (by decide) hv_lb)
    let hwk_u := isUnit_one_add_mul_two_pow (e := e) hwk_pos (le_trans (by decide) hwk_lb)
    obtain ⟨e_circle⟩ := (nonempty_leftBraceEquiv_zmodCircleBrace_two_pow_iff he
      hw_pos hv_lb hv_ub hwk_pos hwk_lb hwk_ub hw hwk_u).mpr
      (by rw [padicValNat_two_pow, hwk_pv])
    let hreg := isRegularSubgroup_zpowers_unitFive_pow he (2 ^ k.1)
    let e_reg := (regularSubgroupBraceZPowersEquivZModCircleBrace hreg).trans
      (zmodCircleBraceCongrParam hwk_eq.symm _ hwk_u)
    apply Subtype.ext
    dsimp only [finToBicyclicBraceIsoClassTwoPowCircle]
    rw [finEquivBicyclicBraceIsoClassTwoPow_apply]
    change LeftBraceIsoClass.ofAddEquiv _ =
      LeftBraceIsoClass.ofAddEquiv
        (SkewLeftBrace.RegularSubgroupBrace.addEquiv (H := _) (hH := hreg))
    exact (LeftBraceIsoClass.ofAddEquiv_eq_iff _ _).mpr ⟨e_circle.trans e_reg.symm⟩

/-- Canonical circle-brace bijection `Fin (e - 1) ≃ BicyclicBraceIsoClass (2 ^ e)` for $e \ge 2$,
sending $k \in \{0, \dots, e - 2\}$ to the isomorphism class of the circle brace on `ZMod (2 ^ e)`
with parameter $2^{k + 2}$. -/
noncomputable def finEquivBicyclicBraceIsoClassTwoPowCircle {e : ℕ} (he : 2 ≤ e) :
    Fin (e - 1) ≃ BicyclicBraceIsoClass (2 ^ e) :=
  Equiv.ofBijective (finToBicyclicBraceIsoClassTwoPowCircle he) <| by
    rw [funext (finToBicyclicBraceIsoClassTwoPowCircle_eq he)]
    exact (finEquivBicyclicBraceIsoClassTwoPow he).bijective

@[simp, grind =]
theorem finEquivBicyclicBraceIsoClassTwoPowCircle_apply {e : ℕ} (he : 2 ≤ e) (k : Fin (e - 1)) :
    finEquivBicyclicBraceIsoClassTwoPowCircle he k =
      (let w := 2 ^ (k.1 + 2)
       have hw_pos : 0 < w := Nat.pow_pos (by decide)
       have hv_lb : 2 ≤ padicValNat 2 w := by rw [padicValNat_two_pow]; omega
       let hw := isUnit_one_add_mul_two_pow (e := e) hw_pos (le_trans (by decide) hv_lb)
       let _ : IsBicyclicBrace (ZModCircleBrace (2 ^ e) (w : ZMod (2 ^ e)) hw) :=
         isBicyclicBrace_zmodCircleBrace_two_pow he hw_pos hv_lb hw
       bicyclicIsoClassOfCard (ZModCircleBrace (2 ^ e) (w : ZMod (2 ^ e)) hw)
         ZModCircleBrace.natCard_zmodCircleBrace) :=
  Equiv.ofBijective_apply _ _ k

/-- Pointwise agreement between `finEquivBicyclicBraceIsoClassTwoPowCircle` and
`finEquivBicyclicBraceIsoClassTwoPow`. -/
theorem finEquivBicyclicBraceIsoClassTwoPowCircle_eq_holomorph {e : ℕ} (he : 2 ≤ e)
    (k : Fin (e - 1)) :
    finEquivBicyclicBraceIsoClassTwoPowCircle he k = finEquivBicyclicBraceIsoClassTwoPow he k :=
  (Equiv.ofBijective_apply _ _ k).trans (finToBicyclicBraceIsoClassTwoPowCircle_eq he k)

end CircleRepresentatives

end Papers.arxiv_2606_23004
