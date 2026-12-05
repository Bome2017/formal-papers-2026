module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "A Lean formalisation of the
   disproof of Ramaekers's conjecture", arXiv:2610.16323 (v1), https://arxiv.org/abs/2610.16323v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2610_16323.PrimeChain

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.RingTheory.Int.Basic

/-!
# VW Pairs, Constructive Chinese Remainder Splitting, and Extended Chain Tuples

This module formalizes Section 3.3 of Jeremy Tan, *A Lean formalisation of the
disproof of Ramaekers's conjecture* (`arXiv:2610.16323v1`), developing the
`Papers.arxiv_2610_16323.VWPair` splitting structure, its computable construction via the Chinese
remainder theorem (`Papers.arxiv_2610_16323.VWPair.of`,
`Papers.arxiv_2610_16323.VWPair.of_coprime`), and the extended zero-sum $(n + 3)$-tuples
(`Papers.arxiv_2610_16323.seqVwTup`, `Papers.arxiv_2610_16323.vwTup`) together with their
strong subsum property (`Papers.arxiv_2610_16323.strongSSC_seqVwTup`,
`Papers.arxiv_2610_16323.strongSSC_vwTup`).

## Main declarations

* `Papers.arxiv_2610_16323.VWPair`: bundled pair `(v, w)` splitting `-u = v - w` (`w = u + v`)
  with `m < v`, `Odd w`, and avoidance of all divisors in `[3, m]`, together with positivity,
  ordering, parity, divisibility, and coprimality lemmas
  (`Papers.arxiv_2610_16323.VWPair.coprime`, `Papers.arxiv_2610_16323.VWPair.isCoprime_int`).
* `Papers.arxiv_2610_16323.VWPair.of`, `Papers.arxiv_2610_16323.VWPair.of_coprime`: computable
  Chinese remainder construction of a `VWPair u m` for arbitrary `u, m : ℕ`, coprime whenever
  `0 < u ≤ m`.
* `Papers.arxiv_2610_16323.seqVwTup`, `Papers.arxiv_2610_16323.strongSSC_seqVwTup`,
  `Papers.arxiv_2610_16323.vwTup`, `Papers.arxiv_2610_16323.strongSSC_vwTup`: zero-sum
  $(n + 3)$-tuples `(p_0, ..., p_{n-1}, v, -w, m)` satisfying `DiophantineQuality.StrongSSC` via
  subsum-block contraction onto `Papers.arxiv_2610_16323.seqChainTup` /
  `Papers.arxiv_2610_16323.chainTup`.

## Source correspondence

* Section 3.3 (`\label{vwpair}`, lines 343–404 of `main.tex`,
  `arXiv:2610.16323v1`):
  * Definition of `VWPair` (lines 371–386): `Papers.arxiv_2610_16323.VWPair` and basic field
    consequences.
  * Lemma `VWPair.of` and `VWPair.of_coprime` (lines 346–367):
    `Papers.arxiv_2610_16323.VWPair.coprime`, `Papers.arxiv_2610_16323.VWPair.of`,
    `Papers.arxiv_2610_16323.VWPair.of_coprime`.
  * Lemma `strongSSC_vwTup` (lines 389–401): `Papers.arxiv_2610_16323.seqVwTup`,
    `Papers.arxiv_2610_16323.strongSSC_seqVwTup`, `Papers.arxiv_2610_16323.vwTup`,
    `Papers.arxiv_2610_16323.strongSSC_vwTup`.

## Formalization Notes

None.
-/

public section

open DiophantineQuality
open scoped Function

namespace Papers.arxiv_2610_16323

/-! ### 1. The `VWPair` Splitting Structure and Basic Properties -/

/-- `VWPair u m` packages natural numbers `v` and `w` splitting `-u = v - w` (`w = u + v`) such
that `m < v`, `w` is odd, and no integer in `[3, m]` divides either `v` or `w`. -/
@[ext]
structure VWPair (u m : ℕ) where
  /-- The positive entry `v` in the `(v, -w)` splitting pair. -/
  v : ℕ
  /-- The negated odd entry `w` satisfying `w = u + v`. -/
  w : ℕ
  /-- Splitting identity `w = u + v`. -/
  eq_add : w = u + v
  /-- Strict lower bound `m < v`. -/
  m_lt_v : m < v
  /-- Oddness of `w`. -/
  w_odd : Odd w
  /-- Avoidance of all divisors in `[3, m]` by both `v` and `w`. -/
  not_dvd (k : ℕ) (hk : k ∈ Finset.Icc 3 m) : ¬k ∣ v ∧ ¬k ∣ w

namespace VWPair

section Basic

variable {u m : ℕ}

/-- The coordinate `v` of a `VWPair u m` is strictly positive. -/
theorem v_pos (P : VWPair u m) : 0 < P.v := by
  have h := P.m_lt_v
  omega

/-- The coordinate `w` of a `VWPair u m` is strictly positive. -/
theorem w_pos (P : VWPair u m) : 0 < P.w := by
  have h1 := P.eq_add
  have h2 := P.m_lt_v
  omega

/-- In a `VWPair u m`, `u ≤ w`. -/
theorem u_le_w (P : VWPair u m) : u ≤ P.w := by
  have h := P.eq_add
  omega

/-- In a `VWPair u m`, `v ≤ w`. -/
theorem v_le_w (P : VWPair u m) : P.v ≤ P.w := by
  have h := P.eq_add
  omega

/-- When `0 < u`, `v < w` in any `VWPair u m`. -/
theorem v_lt_w (P : VWPair u m) (hu : 0 < u) : P.v < P.w := by
  have h := P.eq_add
  omega

/-- In a `VWPair u m`, `m < w`. -/
theorem m_lt_w (P : VWPair u m) : m < P.w := by
  have h1 := P.eq_add
  have h2 := P.m_lt_v
  omega

/-- Integer difference identity `(v : ℤ) - w = -u` for `P : VWPair u m`. -/
theorem sub_eq (P : VWPair u m) : (P.v : ℤ) - P.w = -(u : ℤ) := by
  have h := P.eq_add
  omega

/-- No natural number `k` with `3 ≤ k ≤ m` divides `P.v`. -/
theorem not_dvd_v (P : VWPair u m) {k : ℕ} (hk3 : 3 ≤ k) (hkm : k ≤ m) : ¬k ∣ P.v :=
  (P.not_dvd k (Finset.mem_Icc.mpr ⟨hk3, hkm⟩)).1

/-- No natural number `k` with `3 ≤ k ≤ m` divides `P.w`. -/
theorem not_dvd_w (P : VWPair u m) {k : ℕ} (hk3 : 3 ≤ k) (hkm : k ≤ m) : ¬k ∣ P.w :=
  (P.not_dvd k (Finset.mem_Icc.mpr ⟨hk3, hkm⟩)).2

/-- Integer divisibility avoidance for `P.v` over `[3, m]`. -/
theorem not_dvd_int_v (P : VWPair u m) {k : ℕ} (hk3 : 3 ≤ k) (hkm : k ≤ m) :
    ¬(k : ℤ) ∣ (P.v : ℤ) := by
  rw [Int.natCast_dvd_natCast]
  exact P.not_dvd_v hk3 hkm

/-- Integer divisibility avoidance for `-(P.w : ℤ)` over `[3, m]`. -/
theorem not_dvd_int_neg_w (P : VWPair u m) {k : ℕ} (hk3 : 3 ≤ k) (hkm : k ≤ m) :
    ¬(k : ℤ) ∣ -(P.w : ℤ) := by
  rw [dvd_neg, Int.natCast_dvd_natCast]
  exact P.not_dvd_w hk3 hkm

/-- If `u` is even, then `P.v` is odd (since `P.w = u + P.v` is odd). -/
theorem v_odd_of_even (P : VWPair u m) (hu : Even u) : Odd P.v := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, hb⟩ := P.w_odd
  have heq := P.eq_add
  exact ⟨b - a, by omega⟩

/-- Whenever `0 < u ≤ m`, the entries `P.v` and `P.w` of any `VWPair u m` are coprime. -/
theorem coprime (P : VWPair u m) (hu0 : 0 < u) (hum : u ≤ m) : P.v.Coprime P.w := by
  rw [Nat.Coprime]
  by_contra hg1
  have hg0 : P.v.gcd P.w ≠ 0 := Nat.gcd_ne_zero_left P.v_pos.ne'
  let p := (P.v.gcd P.w).minFac
  have hp : p.Prime := Nat.minFac_prime hg1
  have hpv : p ∣ P.v := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
  have hpw : p ∣ P.w := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
  have hp2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hpw
    obtain ⟨c, hc⟩ := P.w_odd
    obtain ⟨d, hd⟩ := hpw
    omega
  have hp3 : 3 ≤ p := by
    have hge2 := hp.two_le
    omega
  have hpu : p ∣ u := (Nat.dvd_add_iff_left hpv).mpr (P.eq_add ▸ hpw)
  have hpm : p ≤ m := (Nat.le_of_dvd hu0 hpu).trans hum
  exact P.not_dvd_v hp3 hpm hpv

/-- Whenever `0 < u ≤ m`, `(P.v : ℤ)` and `-(P.w : ℤ)` are coprime in `ℤ`. -/
theorem isCoprime_int (P : VWPair u m) (hu0 : 0 < u) (hum : u ≤ m) :
    IsCoprime (P.v : ℤ) (-(P.w : ℤ)) :=
  (P.coprime hu0 hum).isCoprime.neg_right

end Basic

/-! ### 2. Constructive Chinese Remainder Existence (`VWPair.of`) -/

private def shiftMod4 (u m : ℕ) : ℕ :=
  if (m + 1 + u) % 2 = 0 then
    if (m + 2) % 4 = 0 then 3 else 1
  else
    if (m + 1) % 4 = 0 then 2 else 0

private lemma shiftMod4_spec (u m : ℕ) :
    ¬4 ∣ m + 1 + shiftMod4 u m ∧ ¬2 ∣ m + 1 + u + shiftMod4 u m := by
  dsimp only [shiftMod4]
  split_ifs <;> omega

private def shiftModPrime (u m p : ℕ) : ℕ :=
  if (m + 1) % p ≠ 0 ∧ (m + 1 + u) % p ≠ 0 then 0
  else if (m + 1 + 1) % p ≠ 0 ∧ (m + 1 + u + 1) % p ≠ 0 then 1
  else 2

private lemma not_both_dvd_add_le_two {p a r₁ r₂ : ℕ} (hp : 3 ≤ p) (hr₁ : r₁ < r₂)
    (hr₂ : r₂ ≤ 2) (h₁ : p ∣ a + r₁) (h₂ : p ∣ a + r₂) : False := by
  have hsub : p ∣ (a + r₂) - (a + r₁) := Nat.dvd_sub h₂ h₁
  have heq : (a + r₂) - (a + r₁) = r₂ - r₁ := by omega
  rw [heq] at hsub
  have hle : p ≤ r₂ - r₁ := Nat.le_of_dvd (by omega) hsub
  omega

private lemma shiftModPrime_spec {p : ℕ} (hp : 3 ≤ p) (u m : ℕ) :
    ¬p ∣ m + 1 + shiftModPrime u m p ∧ ¬p ∣ m + 1 + u + shiftModPrime u m p := by
  dsimp only [shiftModPrime]
  split_ifs with h0 h1
  · simp only [add_zero, Nat.dvd_iff_mod_eq_zero]
    exact h0
  · simp only [Nat.dvd_iff_mod_eq_zero]
    exact h1
  · simp only [not_and_or, Classical.not_not, ← Nat.dvd_iff_mod_eq_zero] at h0 h1
    refine ⟨fun hv2 ↦ ?_, fun hw2 ↦ ?_⟩
    · have hnv0 : ¬p ∣ m + 1 := fun hv0 ↦
        not_both_dvd_add_le_two hp (a := m + 1) (r₁ := 0) (r₂ := 2) (by omega) (by omega)
          (by simpa using hv0) hv2
      have hnv1 : ¬p ∣ m + 1 + 1 := fun hv1 ↦
        not_both_dvd_add_le_two hp (a := m + 1) (r₁ := 1) (r₂ := 2) (by omega) (by omega) hv1 hv2
      have hw0 : p ∣ m + 1 + u := h0.resolve_left hnv0
      have hw1 : p ∣ m + 1 + u + 1 := h1.resolve_left hnv1
      exact not_both_dvd_add_le_two hp (a := m + 1 + u) (r₁ := 0) (r₂ := 1) (by omega) (by omega)
        (by simpa using hw0) hw1
    · have hnw0 : ¬p ∣ m + 1 + u := fun hw0 ↦
        not_both_dvd_add_le_two hp (a := m + 1 + u) (r₁ := 0) (r₂ := 2) (by omega) (by omega)
          (by simpa using hw0) hw2
      have hnw1 : ¬p ∣ m + 1 + u + 1 := fun hw1 ↦
        not_both_dvd_add_le_two hp (a := m + 1 + u) (r₁ := 1) (r₂ := 2) (by omega) (by omega)
          hw1 hw2
      have hv0 : p ∣ m + 1 := h0.resolve_right hnw0
      have hv1 : p ∣ m + 1 + 1 := h1.resolve_right hnw1
      exact not_both_dvd_add_le_two hp (a := m + 1) (r₁ := 0) (r₂ := 1) (by omega) (by omega)
        (by simpa using hv0) hv1

private def crtModuli (m : ℕ) : Finset ℕ :=
  insert 4 ((Finset.Icc 3 m).filter Nat.Prime)

private def crtTarget (u m q : ℕ) : ℕ :=
  if q = 4 then shiftMod4 u m else shiftModPrime u m q

private lemma crtModuli_ne_zero (m : ℕ) : ∀ q ∈ crtModuli m, (id q : ℕ) ≠ 0 := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq'
  · decide
  · have h3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
    simp only [id_eq]
    omega

private lemma coprime_four_of_odd_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Nat.Coprime 4 p := by
  change Nat.Coprime (2 ^ 2) p
  refine Nat.Coprime.pow_left 2 ?_
  rw [Nat.prime_two.coprime_iff_not_dvd]
  intro h2p
  rcases hp.eq_one_or_self_of_dvd 2 h2p with h | h <;> omega

private lemma crtModuli_pairwise_coprime (m : ℕ) :
    Set.Pairwise (crtModuli m : Set ℕ) (Nat.Coprime on id) := by
  intro q₁ hq₁ q₂ hq₂ hne
  simp only [Finset.mem_coe] at hq₁ hq₂
  rcases Finset.mem_insert.mp hq₁ with rfl | h₁
  · rcases Finset.mem_insert.mp hq₂ with rfl | h₂
    · exact (hne rfl).elim
    · obtain ⟨hIcc, hp₂⟩ := Finset.mem_filter.mp h₂
      exact coprime_four_of_odd_prime hp₂ (Finset.mem_Icc.mp hIcc).1
  · rcases Finset.mem_insert.mp hq₂ with rfl | h₂
    · obtain ⟨hIcc, hp₁⟩ := Finset.mem_filter.mp h₁
      exact (coprime_four_of_odd_prime hp₁ (Finset.mem_Icc.mp hIcc).1).symm
    · obtain ⟨-, hp₁⟩ := Finset.mem_filter.mp h₁
      obtain ⟨-, hp₂⟩ := Finset.mem_filter.mp h₂
      exact (Nat.coprime_primes hp₁ hp₂).mpr hne

private lemma dvd_add_iff_of_modEq {q a b : ℕ} (c : ℕ) (h : a ≡ b [MOD q]) :
    q ∣ c + a ↔ q ∣ c + b :=
  ((Nat.ModEq.refl c).add h).dvd_iff (dvd_refl q)

/-- Computable construction of a `VWPair u m` for arbitrary natural numbers `u` and `m` via the
Chinese remainder theorem on `4` and all odd primes in `[3, m]`. -/
def of (u m : ℕ) : VWPair u m :=
  let crt := Nat.chineseRemainderOfFinset (crtTarget u m) id (crtModuli m)
    (crtModuli_ne_zero m) (crtModuli_pairwise_coprime m)
  let s : ℕ := crt.val
  have hs4 : s ≡ shiftMod4 u m [MOD 4] := by
    simpa [crtTarget] using crt.prop 4 (Finset.mem_insert_self 4 _)
  have ⟨h4_v, h4_w⟩ := shiftMod4_spec u m
  have hnot4_v : ¬4 ∣ m + 1 + s := by
    rwa [dvd_add_iff_of_modEq (m + 1) hs4]
  have hnot2_w : ¬2 ∣ m + 1 + u + s := by
    have hs2 : s ≡ shiftMod4 u m [MOD 2] := Nat.ModEq.of_dvd (by decide : 2 ∣ 4) hs4
    rwa [dvd_add_iff_of_modEq (m + 1 + u) hs2]
  have hw_odd : Odd (u + (m + 1 + s)) := by
    rw [show u + (m + 1 + s) = m + 1 + u + s by omega, Nat.odd_iff]
    omega
  have hp_not_dvd : ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ m →
      ¬p ∣ m + 1 + s ∧ ¬p ∣ u + (m + 1 + s) := by
    intro p hp hp3 hpm
    have hp_mem : p ∈ crtModuli m :=
      Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hpm⟩, hp⟩)
    have hp4 : p ≠ 4 := by
      rintro rfl
      exact absurd hp (by decide)
    have hsp : s ≡ shiftModPrime u m p [MOD p] := by
      simpa [crtTarget, hp4] using crt.prop p hp_mem
    obtain ⟨hvp, hwp⟩ := shiftModPrime_spec hp3 u m
    rw [show u + (m + 1 + s) = m + 1 + u + s by omega]
    exact ⟨(dvd_add_iff_of_modEq (m + 1) hsp).not.mpr hvp,
      (dvd_add_iff_of_modEq (m + 1 + u) hsp).not.mpr hwp⟩
  { v := m + 1 + s
    w := u + (m + 1 + s)
    eq_add := rfl
    m_lt_v := by omega
    w_odd := hw_odd
    not_dvd := by
      intro k hk
      obtain ⟨hk3, hkm⟩ := Finset.mem_Icc.mp hk
      let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpk : p ∣ k := Nat.minFac_dvd k
      have hple : p ≤ k := Nat.le_of_dvd (by omega) hpk
      by_cases hp2 : p = 2
      · rw [hp2] at hpk
        have hnw : ¬k ∣ u + (m + 1 + s) := by
          intro hkw
          rw [show u + (m + 1 + s) = m + 1 + u + s by omega] at hkw
          exact hnot2_w (dvd_trans hpk hkw)
        refine ⟨?_, hnw⟩
        obtain ⟨r, rfl⟩ := hpk
        have hr2 : 2 ≤ r := by omega
        let q := r.minFac
        have hq : q.Prime := Nat.minFac_prime (by omega)
        have hqr : q ∣ r := Nat.minFac_dvd r
        by_cases hq2 : q = 2
        · rw [hq2] at hqr
          obtain ⟨t, rfl⟩ := hqr
          exact fun hkv ↦ hnot4_v (dvd_trans ⟨t, by ring⟩ hkv)
        · have hq3 : 3 ≤ q := by
            have hge2 := hq.two_le
            omega
          have hqk : q ∣ 2 * r := dvd_trans hqr (dvd_mul_left r 2)
          have hqm : q ≤ m := (Nat.le_of_dvd (by omega) hqk).trans hkm
          exact fun hkv ↦ (hp_not_dvd q hq hq3 hqm).1 (dvd_trans hqk hkv)
      · have hp3 : 3 ≤ p := by
          have hge2 := hp.two_le
          omega
        obtain ⟨hnv, hnw⟩ := hp_not_dvd p hp hp3 (hple.trans hkm)
        exact ⟨fun hkv ↦ hnv (dvd_trans hpk hkv), fun hkw ↦ hnw (dvd_trans hpk hkw)⟩ }

/-- Whenever `0 < u ≤ m`, the constructed pair `VWPair.of u m` has coprime entries `v` and `w`. -/
theorem of_coprime {u m : ℕ} (hu0 : 0 < u) (hum : u ≤ m) :
    (VWPair.of u m).v.Coprime (VWPair.of u m).w :=
  (VWPair.of u m).coprime hu0 hum

end VWPair

/-! ### 3. Extended $(n + 3)$-Tuples (`seqVwTup`, `vwTup`) and `StrongSSC` -/

/-- General $(n + 3)$-tuple `(p 0, ..., p (n - 1), v, -w, m)` obtained by splitting the final
entry of `seqChainTup p n m` into `v` and `-w`. -/
def seqVwTup (p : ℕ → ℕ) (n m v w : ℕ) (i : Fin (n + 3)) : ℤ :=
  i.addCases (fun j ↦ (p j.1 : ℤ)) ![v, -(w : ℤ), m]

/-- Definitional unfolding of `Papers.arxiv_2610_16323.seqVwTup`. -/
theorem seqVwTup_def (p : ℕ → ℕ) (n m v w : ℕ) (i : Fin (n + 3)) :
    seqVwTup p n m v w i = i.addCases (fun j ↦ (p j.1 : ℤ)) ![v, -(w : ℤ), m] := by
  rfl

@[simp]
theorem seqVwTup_castAdd (p : ℕ → ℕ) (n m v w : ℕ) (j : Fin n) :
    seqVwTup p n m v w (Fin.castAdd 3 j) = (p j.1 : ℤ) := by
  simp [seqVwTup_def]

@[simp]
theorem seqVwTup_natAdd_zero (p : ℕ → ℕ) (n m v w : ℕ) :
    seqVwTup p n m v w (Fin.natAdd n 0) = v := by
  simp [seqVwTup_def]

@[simp]
theorem seqVwTup_natAdd_one (p : ℕ → ℕ) (n m v w : ℕ) :
    seqVwTup p n m v w (Fin.natAdd n 1) = -(w : ℤ) := by
  simp [seqVwTup_def]

@[simp]
theorem seqVwTup_natAdd_two (p : ℕ → ℕ) (n m v w : ℕ) :
    seqVwTup p n m v w (Fin.natAdd n 2) = m := by
  simp [seqVwTup_def]

/-- When `(v, w)` comes from a `VWPair (m + ∑ k < n, p k) B`, the entries of `seqVwTup p n m v w`
sum to `0`. -/
@[simp]
theorem sum_seqVwTup {p : ℕ → ℕ} {n m B : ℕ}
    (P : VWPair (m + ∑ k ∈ Finset.range n, p k) B) :
    ∑ i, seqVwTup p n m P.v P.w i = 0 := by
  rw [Fin.sum_univ_add, Fin.sum_univ_three]
  simp only [seqVwTup_castAdd, seqVwTup_natAdd_zero, seqVwTup_natAdd_one, seqVwTup_natAdd_two]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (p k : ℤ)) n]
  have hsub := P.sub_eq
  push_cast at hsub
  linarith

/-- If `0 < m ≤ s`, `p` satisfies `s < p 0` (when `0 < n`) and `2 * p i < p (i + 1)` for
`i + 1 < n`, `m + ∑ k < n, p k ≤ B`, and `P : VWPair (m + ∑ k < n, p k) B`, then the $(n + 3)$-tuple
`seqVwTup p n m P.v P.w` satisfies the strong subsum condition. -/
theorem strongSSC_seqVwTup {n m s B : ℕ} {p : ℕ → ℕ} (hm : 0 < m) (hms : m ≤ s)
    (hp0 : 0 < n → s < p 0) (hp : ∀ i, i + 1 < n → 2 * p i < p (i + 1))
    (hB : m + ∑ k ∈ Finset.range n, p k ≤ B)
    (P : VWPair (m + ∑ k ∈ Finset.range n, p k) B) :
    StrongSSC (seqVwTup p n m P.v P.w) := by
  let head : Fin (n + 1) → ℤ := Fin.snoc (fun j : Fin n ↦ (p j.1 : ℤ)) (m : ℤ)
  let tail : Fin 2 → ℤ := ![(P.v : ℤ), -(P.w : ℤ)]
  let t0 : Fin (n + 3) := Fin.natAdd n 0
  let t1 : Fin (n + 3) := Fin.natAdd n 1
  let t2 : Fin (n + 3) := Fin.natAdd n 2
  let e : Fin (n + 3) ≃ Fin (n + 3) :=
    (Equiv.swap t0 t1).trans (Equiv.swap t1 t2)
  have h01 : t0 ≠ t1 := (Fin.natAddEmb n).injective.ne (by decide)
  have h02 : t0 ≠ t2 := (Fin.natAddEmb n).injective.ne (by decide)
  have h12 : t1 ≠ t2 := (Fin.natAddEmb n).injective.ne (by decide)
  have hcomp : seqVwTup p n m P.v P.w ∘ e = Fin.addCases (m := n + 1) (n := 2) head tail := by
    ext idx
    refine Fin.addCases (m := n) (n := 3) (fun j ↦ ?_) (fun r ↦ ?_) idx
    · have hj0 : Fin.castAdd 3 j ≠ t0 := by
        intro h
        have hv := congrArg Fin.val h
        simp only [t0, Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      have hj1 : Fin.castAdd 3 j ≠ t1 := by
        intro h
        have hv := congrArg Fin.val h
        simp only [t1, Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      have hj2 : Fin.castAdd 3 j ≠ t2 := by
        intro h
        have hv := congrArg Fin.val h
        simp only [t2, Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      have hej : e (Fin.castAdd 3 j) = Fin.castAdd 3 j := by
        simp [e, Equiv.swap_apply_of_ne_of_ne hj0 hj1, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      have hcast : Fin.castAdd 3 j = Fin.castAdd 2 j.castSucc := by
        ext
        rfl
      rw [Function.comp_apply, hej, seqVwTup_castAdd, hcast, Fin.addCases_left]
      simp [head]
    · obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by
        rcases r with ⟨_ | _ | _ | r, hr⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · omega
      · have het0 : e t0 = t2 := by
          simp [e, Equiv.swap_apply_left]
        have hc0 : t0 = Fin.castAdd 2 (Fin.last n) := by
          ext
          simp [t0]
        change seqVwTup p n m P.v P.w (e t0) =
          Fin.addCases (m := n + 1) (n := 2) head tail t0
        rw [het0, seqVwTup_natAdd_two, hc0, Fin.addCases_left]
        simp [head]
      · have het1 : e t1 = t0 := by
          simp [e, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h01 h02]
        have hc1 : t1 = Fin.natAdd (n + 1) (0 : Fin 2) := by
          ext
          simp [t1]
        change seqVwTup p n m P.v P.w (e t1) =
          Fin.addCases (m := n + 1) (n := 2) head tail t1
        rw [het1, seqVwTup_natAdd_zero, hc1, Fin.addCases_right]
        simp [tail]
      · have het2 : e t2 = t1 := by
          simp [e, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right]
        have hc2 : t2 = Fin.natAdd (n + 1) (1 : Fin 2) := by
          ext
          simp [t2]
        change seqVwTup p n m P.v P.w (e t2) =
          Fin.addCases (m := n + 1) (n := 2) head tail t2
        rw [het2, seqVwTup_natAdd_one, hc2, Fin.addCases_right]
        simp [tail]
  have hhead_sum : ∑ i : Fin (n + 1), (head i).natAbs = m + ∑ k ∈ Finset.range n, p k := by
    rw [Fin.sum_univ_castSucc]
    simp only [head, Fin.snoc_castSucc, Fin.snoc_last, Int.natAbs_natCast]
    rw [Fin.sum_univ_eq_sum_range p n, add_comm]
  have hblock : IsSubsumBlock (Fin.addCases (m := n + 1) (n := 2) head tail)
      (Finset.univ.map (Fin.natAddEmb (n + 1))) := by
    refine IsSubsumBlock.pair_of_sum_natAbs_lt ?_ ?_ ?_
    · rw [hhead_sum, Int.natAbs_natCast]
      exact lt_of_le_of_lt hB P.m_lt_v
    · rw [hhead_sum, Int.natAbs_neg, Int.natAbs_natCast]
      exact lt_of_le_of_lt hB P.m_lt_w
    · have hnonneg : (0 : ℤ) ≤ (P.v : ℤ) * (P.w : ℤ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
  have hsnoc : Fin.snoc head (∑ r : Fin 2, tail r) = seqChainTup p n m := by
    have htail_sum : ∑ r : Fin 2, tail r = -((m : ℤ) + ∑ k ∈ Finset.range n, (p k : ℤ)) := by
      simp only [tail, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hsub := P.sub_eq
      push_cast at hsub
      linarith
    rw [htail_sum]
    ext idx
    refine Fin.addCases (m := n) (n := 2) (fun j ↦ ?_) (fun r ↦ ?_) idx
    · have hj : Fin.castAdd 2 j = j.castSucc.castSucc := by
        ext
        rfl
      rw [seqChainTup_castAdd, hj, Fin.snoc_castSucc]
      simp [head]
    · rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · have h0 : Fin.natAdd n (0 : Fin 2) = (Fin.last n).castSucc := by
          ext
          simp
        rw [seqChainTup_natAdd_zero, h0, Fin.snoc_castSucc]
        simp [head]
      · have h1 : Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) := by
          ext
          simp
        rw [seqChainTup_natAdd_one, h1, Fin.snoc_last]
  rw [← strongSSC_comp_equiv_iff e, hcomp]
  apply strongSSC_addCases_of_isSubsumBlock hblock
  rw [hsnoc]
  exact strongSSC_seqChainTup hm hms hp0 hp

/-- Zero-sum $(n + 3)$-tuple `(primeChain s 0, ..., primeChain s (n - 1), P.v, -P.w, m)` built
from `primeChain s` and `P : VWPair (m + ∑ k < n, primeChain s k) B`. -/
def vwTup (n m s B : ℕ) (P : VWPair (m + ∑ k ∈ Finset.range n, primeChain s k) B)
    (i : Fin (n + 3)) : ℤ :=
  i.addCases (fun j ↦ (primeChain s j.1 : ℤ)) ![P.v, -(P.w : ℤ), m]

/-- Definitional unfolding of `Papers.arxiv_2610_16323.vwTup`. -/
theorem vwTup_def (n m s B : ℕ) (P : VWPair (m + ∑ k ∈ Finset.range n, primeChain s k) B)
    (i : Fin (n + 3)) :
    vwTup n m s B P i = i.addCases (fun j ↦ (primeChain s j.1 : ℤ)) ![P.v, -(P.w : ℤ), m] := by
  rfl

/-- `vwTup` specializes `seqVwTup` to `primeChain s`, `P.v`, and `P.w`. -/
theorem vwTup_eq_seqVwTup (n m s B : ℕ)
    (P : VWPair (m + ∑ k ∈ Finset.range n, primeChain s k) B) :
    vwTup n m s B P = seqVwTup (primeChain s) n m P.v P.w := by
  rfl

@[simp]
theorem vwTup_castAdd (n m s B : ℕ)
    (P : VWPair (m + ∑ k ∈ Finset.range n, primeChain s k) B) (j : Fin n) :
    vwTup n m s B P (Fin.castAdd 3 j) = (primeChain s j.1 : ℤ) := by
  simp [vwTup_eq_seqVwTup]

@[simp]
theorem vwTup_natAdd_zero (n m s B : ℕ)
    (P : VWPair (m + ∑ k ∈ Finset.range n, primeChain s k) B) :
    vwTup n m s B P (Fin.natAdd n 0) = P.v := by
  simp [vwTup_eq_seqVwTup]

@[simp]
theorem vwTup_natAdd_one (n m s B : ℕ)
    (P : VWPair (m + ∑ k ∈ Finset.range n, primeChain s k) B) :
    vwTup n m s B P (Fin.natAdd n 1) = -(P.w : ℤ) := by
  simp [vwTup_eq_seqVwTup]

@[simp]
theorem vwTup_natAdd_two (n m s B : ℕ)
    (P : VWPair (m + ∑ k ∈ Finset.range n, primeChain s k) B) :
    vwTup n m s B P (Fin.natAdd n 2) = m := by
  simp [vwTup_eq_seqVwTup]

/-- The entries of `vwTup n m s B P` sum to `0`. -/
@[simp]
theorem sum_vwTup (n m s B : ℕ)
    (P : VWPair (m + ∑ k ∈ Finset.range n, primeChain s k) B) :
    ∑ i, vwTup n m s B P i = 0 := by
  simp [vwTup_eq_seqVwTup]

/-- Whenever `0 < m ≤ s` and `m + ∑ k < n, primeChain s k ≤ B`, the $(n + 3)$-tuple
`vwTup n m s B P` satisfies the strong subsum condition. -/
theorem strongSSC_vwTup {n m s B : ℕ} (hm : 0 < m) (hms : m ≤ s)
    (hB : m + ∑ k ∈ Finset.range n, primeChain s k ≤ B)
    (P : VWPair (m + ∑ k ∈ Finset.range n, primeChain s k) B) :
    StrongSSC (vwTup n m s B P) := by
  rw [vwTup_eq_seqVwTup]
  exact strongSSC_seqVwTup hm hms (fun _ ↦ lt_primeChain_zero s)
    (fun i _ ↦ two_mul_lt_primeChain_succ s i) hB P

end Papers.arxiv_2610_16323
