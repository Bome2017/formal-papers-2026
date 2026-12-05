module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey D. Dietz, Timothy B. Flowers, and
   Shannon R. Lockard, "A study of m-ary partitions whose conjugates are q-ary",
   J. Algebra Comb. Discrete Appl. 13(3) (2026), 385-407 (DOI: 10.13069/jacodesmath.v13i3.393),
   arXiv:2609.08799, https://arxiv.org/abs/2609.08799. Original paper copyright © 2026
   The Author(s) (published by iPeak Academy Ltd.), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08799.Generation
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.ModEq

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Modular Congruences and Power-Uniqueness for Conjugate `(m, q)`-ary Partitions

This file formalizes Section 4.1–4.6 of Dietz, Flowers, and Lockard (2026), *A study of m-ary
partitions whose conjugates are q-ary* (`arXiv:2609.08799`), covering size formulas for single-block
sequences, the four general modular congruences, the equal-base specialization (with the trivial
partition counterexample), odd-base parity, power-uniqueness theorems, and the even-odd
characterization.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.pow_add_pow_sub_one_modEq`,
  `Papers.arxiv_2609_08799.ConjAryPartition.pow_inj_of_two_le`: modular and power-injectivity
  helpers.
- `Papers.arxiv_2609_08799.ConjAryPartition.applyRM_replicate_R_trivial_size`,
  `Papers.arxiv_2609_08799.ConjAryPartition.applyRM_replicate_M_trivial_size`,
  `Papers.arxiv_2609_08799.ConjAryPartition.applyRM_M_pow_R_pow_size`: exact sizes of `R^k`,
  `M^k`, and `M^s R^t` on `(1)_m`.
- `Papers.arxiv_2609_08799.ConjAryPartition.size_modEq_mul_or_genSeq_replicate`,
  `Papers.arxiv_2609_08799.ConjAryPartition.size_modEq_mul_or_eq_pow_add_pow_sub_one`,
  `Papers.arxiv_2609_08799.ConjAryPartition.size_modEq_pow_count_M`,
  `Papers.arxiv_2609_08799.ConjAryPartition.size_modEq_pow_count_R`,
  `Papers.arxiv_2609_08799.ConjAryPartition.size_modEq_one_gcd_pred`: general modular
  congruences.
- `Papers.arxiv_2609_08799.ConjAryPartition.remark_4_2_mod_pred`,
  `Papers.arxiv_2609_08799.ConjAryPartition.remark_4_2_of_one_lt_size`,
  `Papers.arxiv_2609_08799.ConjAryPartition.remark_4_2_mod_m_of_one_lt_size`,
  `Papers.arxiv_2609_08799.ConjAryPartition.remark_4_2_trivial_counterexample`,
  `Papers.arxiv_2609_08799.ConjAryPartition.odd_size_of_odd_of_odd`: `m = q` specialization and
  odd-base parity.
- `Papers.arxiv_2609_08799.ConjAryPartition.eq_applyRM_replicate_R_of_size_eq_pow`,
  `Papers.arxiv_2609_08799.ConjAryPartition.eq_applyRM_replicate_M_of_size_eq_pow`,
  `Papers.arxiv_2609_08799.ConjAryPartition.existsUnique_size_eq_pow_right`,
  `Papers.arxiv_2609_08799.ConjAryPartition.existsUnique_size_eq_pow_left`,
  `Papers.arxiv_2609_08799.ConjAryPartition.exists_size_eq_iff_exists_pow_of_even_of_odd`,
  `Papers.arxiv_2609_08799.ConjAryPartition.eq_applyRM_replicate_R_of_even_of_odd`,
  `Papers.arxiv_2609_08799.ConjAryPartition.existsUnique_size_eq_pow_of_even_of_odd`:
  power-uniqueness and even-odd theorems.

## Source correspondence

- Lemma 4.1: `size_modEq_mul_or_genSeq_replicate`,
  `size_modEq_mul_or_eq_pow_add_pow_sub_one`, `size_modEq_pow_count_M_of_applyRM`,
  `size_modEq_pow_count_M`, `size_modEq_pow_count_R_of_applyRM`, `size_modEq_pow_count_R`,
  `size_modEq_one_gcd_pred`.
- Remark 4.2 & Proposition 4.3: `remark_4_2_mod_pred`, `remark_4_2_of_one_lt_size`,
  `remark_4_2_mod_m_of_one_lt_size`, `remark_4_2_trivial_counterexample`, `odd_size_of_odd_of_odd`.
- Theorem 4.5: `eq_applyRM_replicate_R_of_size_eq_pow`,
  `existsUnique_size_eq_pow_right`, `eq_applyRM_replicate_M_of_size_eq_pow`,
  `existsUnique_size_eq_pow_left`.
- Corollary 4.6: `exists_size_eq_iff_exists_pow_of_even_of_odd`,
  `eq_applyRM_replicate_R_of_even_of_odd`, `existsUnique_size_eq_pow_of_even_of_odd`.

## Formalization Notes

- Remark 4.2: for `m = q ≥ 2`, the remark omits `1 < n` (`0 < s, t` when
  `n = m ^ s + m ^ t - 1`) in claiming `n ≡ m` or `2 * m - 1 [MOD m * (m - 1)]` and `n ≡ 0` or
  `-1 [MOD m]`. At `n = 1` (`μ = (1)_m`), `1 ≡ 1 [MOD m - 1]` holds, while for `m ≥ 3` the
  congruences modulo `m * (m - 1)` and `m` fail (`remark_4_2_trivial_counterexample`).
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section Helpers

private lemma eq_trivial_of_size_eq_one {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    {μ : ConjAryPartition m q} (hsz : μ.size = 1) : μ = trivial m q := by
  cases hseq : genSeq hm hq μ with
  | nil => rw [← applyRM_genSeq hm hq μ, hseq, applyRM_nil]
  | cons op tail =>
    exfalso; have hlt := one_lt_size_of_applyRM_cons hm hq op tail
    rw [← hseq, applyRM_genSeq, hsz] at hlt; omega

private lemma raise_iterate_size {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (t : ℕ)
    (μ : ConjAryPartition m q) : ((raise hm hq)^[t] μ).size = q ^ t * μ.size := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply', raise_size, ih, pow_succ']; ring

private lemma pow_modEq_self_of_dvd_mul_pred {m d k : ℕ} (hm : 1 ≤ m)
    (hd : d ∣ m * (m - 1)) (hk : 0 < k) : m ^ k ≡ m [MOD d] := by
  have hsq : m * m ≡ m [MOD d] := by
    have hmul : m * m = m * (m - 1) + m := by zify [hm]; ring
    rw [hmul]; simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right m
  induction k with
  | zero => omega
  | succ k ih => cases k with
    | zero => simpa using Nat.ModEq.rfl
    | succ k => rw [pow_succ]; exact ((ih (Nat.succ_pos k)).mul_right m).trans hsq

/-- If `d` divides both `m * (m - 1)` and `q * (q - 1)` with `1 ≤ m`, `1 ≤ q`, and `0 < s, t`,
then `m ^ s + q ^ t - 1 ≡ m + q - 1 [MOD d]`. -/
theorem pow_add_pow_sub_one_modEq {m q d s t : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (hdm : d ∣ m * (m - 1)) (hdq : d ∣ q * (q - 1)) (hs : 0 < s) (ht : 0 < t) :
    m ^ s + q ^ t - 1 ≡ m + q - 1 [MOD d] := by
  have hms : 1 ≤ m ^ s := Nat.one_le_pow _ _ hm
  have hqt : 1 ≤ q ^ t := Nat.one_le_pow _ _ hq
  have hsum : (m ^ s + q ^ t - 1) + 1 ≡ (m + q - 1) + 1 [MOD d] := by
    rw [show (m ^ s + q ^ t - 1) + 1 = m ^ s + q ^ t by omega,
      show (m + q - 1) + 1 = m + q by omega]
    exact (pow_modEq_self_of_dvd_mul_pred hm hdm hs).add (pow_modEq_self_of_dvd_mul_pred hq hdq ht)
  exact hsum.add_right_cancel' 1

private lemma gcd_mul_pred_even {m q : ℕ} : Even (Nat.gcd (m * (m - 1)) (q * (q - 1))) :=
  even_iff_two_dvd.mpr (Nat.dvd_gcd (Nat.two_dvd_mul_sub_one m) (Nat.two_dvd_mul_sub_one q))

private lemma count_M_reverse_map_swap (ops : List RMOp) :
    (ops.reverse.map RMOp.swap).count .M = ops.count .R := by
  rw [List.map_reverse, List.count_reverse]
  induction ops with
  | nil => simp
  | cons op ops ih => cases op <;> simp [ih]

private lemma not_dvd_pow_of_coprime {a b : ℕ} (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (k : ℕ) :
    ¬ (b ∣ a ^ k) := by
  intro hdvd
  have h1 : b ∣ 1 := by rw [← hcop.pow_left k]; exact Nat.dvd_gcd hdvd dvd_rfl
  have hle := Nat.le_of_dvd Nat.one_pos h1; omega

/-- Exponent injectivity for base `a ≥ 2`: `a ^ i = a ^ j` implies `i = j`. -/
theorem pow_inj_of_two_le {a : ℕ} (ha : 2 ≤ a) {i j : ℕ} (h : a ^ i = a ^ j) : i = j :=
  le_antisymm ((Nat.pow_le_pow_iff_right (by omega : 1 < a)).mp h.le)
    ((Nat.pow_le_pow_iff_right (by omega : 1 < a)).mp h.ge)

end Helpers

section SizeFormulasAndFourCongruences

/-- Size of `R^k (1)_m` is `q ^ k`. -/
@[simp]
theorem applyRM_replicate_R_trivial_size {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (k : ℕ) :
    (applyRM hm hq (List.replicate k .R) (trivial m q)).size = q ^ k := by
  rw [applyRM_replicate_R, raise_iterate_trivial_size]

/-- Size of `M^k (1)_m` is `m ^ k`. -/
@[simp]
theorem applyRM_replicate_M_trivial_size {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (k : ℕ) :
    (applyRM hm hq (List.replicate k .M) (trivial m q)).size = m ^ k := by
  rw [← conjugate_size, conjugate_applyRM_trivial, List.reverse_replicate,
    List.map_replicate, RMOp.swap_M, applyRM_replicate_R_trivial_size]

/-- Size of `M^s R^t (1)_m` is `m ^ s + q ^ t - 1`. -/
theorem applyRM_M_pow_R_pow_size {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (s t : ℕ) :
    (applyRM hm hq (List.replicate s .M ++ List.replicate t .R) (trivial m q)).size =
      m ^ s + q ^ t - 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.replicate_succ, List.cons_append, applyRM_cons_M]
    set μ := applyRM hm hq (List.replicate s .M ++ List.replicate t .R) (trivial m q)
    have hadd := migrate_size_add hm μ
    rw [show μ.maxExp = s by
      simp [μ, applyRM_maxExp, maxExp_trivial hm, List.count_append, List.count_replicate],
      ih] at hadd
    have hqt : 1 ≤ q ^ t := Nat.one_le_pow _ _ (by omega)
    omega

private lemma applyRM_size_modEq_or_eq_pow {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (ops : List RMOp) :
    (0 < ops.count .M ∧
        (applyRM hm hq ops (trivial m q)).size ≡ m * q
          [MOD Nat.gcd (m * (m - 1)) (q * (q - 1))]) ∨
      (∃ a b : ℕ, ops = List.replicate a .M ++ List.replicate b .R ∧
        (applyRM hm hq ops (trivial m q)).size = m ^ a + q ^ b - 1) := by
  set d := Nat.gcd (m * (m - 1)) (q * (q - 1))
  have hm_pow : ∀ {k : ℕ}, 0 < k → m ^ k ≡ m [MOD d] :=
    fun hk ↦ pow_modEq_self_of_dvd_mul_pred (by omega) (Nat.gcd_dvd_left _ _) hk
  have hq_pow : ∀ {k : ℕ}, 0 < k → q ^ k ≡ q [MOD d] :=
    fun hk ↦ pow_modEq_self_of_dvd_mul_pred (by omega) (Nat.gcd_dvd_right _ _) hk
  induction ops with
  | nil => exact Or.inr ⟨0, 0, rfl, by simp⟩
  | cons op ops ih => cases op with
    | R =>
      rcases ih with ⟨hcnt, hmod⟩ | ⟨a, b, rfl, hsz⟩
      · refine Or.inl ⟨by simpa using hcnt, ?_⟩
        rw [applyRM_cons_R, raise_size]
        exact (hmod.mul_left q).trans (by rw [show q * (m * q) = m * q ^ 2 by ring]; exact
          (hq_pow (by omega : 0 < 2)).mul_left m)
      · cases a with
        | zero =>
          refine Or.inr ⟨0, b + 1, by simp [List.replicate_succ], ?_⟩
          have hqb : 1 ≤ q ^ b := Nat.one_le_pow _ _ (by omega)
          rw [applyRM_cons_R, raise_size, hsz, pow_zero, show 1 + q ^ b - 1 = q ^ b by omega,
            ← pow_succ']; simp
        | succ a =>
          refine Or.inl ⟨by simp [List.count_append], ?_⟩
          rw [applyRM_cons_R, raise_size, hsz]
          have hqb : 1 ≤ q ^ b := Nat.one_le_pow _ _ (by omega)
          have hma : 1 ≤ m ^ (a + 1) := Nat.one_le_pow _ _ (by omega)
          have hsub : q * (m ^ (a + 1) + q ^ b - 1) + q = q * m ^ (a + 1) + q ^ (b + 1) := by
            rw [show q * (m ^ (a + 1) + q ^ b - 1) + q = q * (m ^ (a + 1) + q ^ b - 1 + 1)
                by ring, show m ^ (a + 1) + q ^ b - 1 + 1 = m ^ (a + 1) + q ^ b by omega,
              mul_add, ← pow_succ']
          have hL : q * m ^ (a + 1) ≡ m * q [MOD d] := by
            rw [mul_comm m q]; exact (hm_pow (Nat.succ_pos a)).mul_left q
          exact (hsub ▸ hL.add (hq_pow (Nat.succ_pos b))).add_right_cancel' q
    | M =>
      rcases ih with ⟨hcnt, hmod⟩ | ⟨a, b, rfl, hsz⟩
      · refine Or.inl ⟨by simp, ?_⟩
        rw [applyRM_cons_M]; set μ := applyRM hm hq ops (trivial m q)
        have hadd := migrate_size_add hm μ
        rw [show μ.maxExp = ops.count .M by simp [μ, applyRM_maxExp, maxExp_trivial hm]] at hadd
        have hsum1 : (migrate hm μ).size + m ^ ops.count .M ≡ m * q + m [MOD d] := by
          rw [hadd]; exact hmod.add (hm_pow (Nat.succ_pos _))
        exact (hsum1.trans ((hm_pow hcnt).add_left (m * q)).symm).add_right_cancel'
          (m ^ ops.count .M)
      · exact Or.inr ⟨a + 1, b, by simp [List.replicate_succ], by
          rw [← List.cons_append, ← List.replicate_succ]; exact applyRM_M_pow_R_pow_size hm hq _ _⟩

/-- Structural congruence-or-power-block dichotomy: either `μ.size ≡ m * q [MOD d]` or
`genSeq hm hq μ` has the single-block form `M^s R^t` with `μ.size = m ^ s + q ^ t - 1`, where
`d = Nat.gcd (m * (m - 1)) (q * (q - 1))`. -/
theorem size_modEq_mul_or_genSeq_replicate {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (μ : ConjAryPartition m q) :
    μ.size ≡ m * q [MOD Nat.gcd (m * (m - 1)) (q * (q - 1))] ∨
      ∃ s t : ℕ, genSeq hm hq μ = List.replicate s .M ++ List.replicate t .R ∧
        μ.size = m ^ s + q ^ t - 1 := by
  rcases applyRM_size_modEq_or_eq_pow hm hq (genSeq hm hq μ) with ⟨_, hmod⟩ | ⟨s, t, hseq, hsz⟩
  · rw [applyRM_genSeq] at hmod; exact Or.inl hmod
  · rw [applyRM_genSeq] at hsz; exact Or.inr ⟨s, t, hseq, hsz⟩

/-- For every conjugate `(m, q)`-ary partition `μ` (`m, q ≥ 2`), either `μ.size ≡ m * q [MOD d]`
or `μ.size = m ^ s + q ^ t - 1` for some `s, t : ℕ`, where
`d = Nat.gcd (m * (m - 1)) (q * (q - 1))`. -/
theorem size_modEq_mul_or_eq_pow_add_pow_sub_one {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (μ : ConjAryPartition m q) :
    μ.size ≡ m * q [MOD Nat.gcd (m * (m - 1)) (q * (q - 1))] ∨
      ∃ s t : ℕ, μ.size = m ^ s + q ^ t - 1 :=
  (size_modEq_mul_or_genSeq_replicate hm hq μ).imp_right fun ⟨s, t, _, h⟩ ↦ ⟨s, t, h⟩

private lemma applyRM_size_modEq_pow_count_M {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (ops : List RMOp) : (applyRM hm hq ops (trivial m q)).size ≡ m ^ ops.count .M [MOD q - 1] := by
  have hq_mod : q ≡ 1 [MOD q - 1] := by rw [show q = 1 + (q - 1) by omega]; simp [Nat.ModEq]
  induction ops with
  | nil => simp [Nat.ModEq.rfl]
  | cons op ops ih => cases op with
    | R =>
      rw [applyRM_cons_R, raise_size, List.count_cons_of_ne (by decide)]
      simpa [one_mul] using hq_mod.mul ih
    | M =>
      set μ := applyRM hm hq ops (trivial m q)
      have hadd := migrate_size_add hm μ
      rw [show μ.maxExp = ops.count .M by simp [μ, applyRM_maxExp, maxExp_trivial hm],
        pow_succ'] at hadd
      rw [applyRM_cons_M, List.count_cons_self, pow_succ']
      have hcong : (migrate hm μ).size + m ^ ops.count .M ≡
          m * m ^ ops.count .M + m ^ ops.count .M [MOD q - 1] := by
        rw [hadd, add_comm (m * m ^ ops.count .M)]; exact ih.add_right (m * m ^ ops.count .M)
      exact hcong.add_right_cancel' (m ^ ops.count .M)

/-- Modular congruence `μ.size ≡ m ^ ops.count .M [MOD q - 1]` for an arbitrary generating
sequence `ops`. -/
theorem size_modEq_pow_count_M_of_applyRM {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) {ops : List RMOp}
    {μ : ConjAryPartition m q} (h : applyRM hm hq ops (trivial m q) = μ) :
    μ.size ≡ m ^ ops.count .M [MOD q - 1] :=
  h ▸ applyRM_size_modEq_pow_count_M hm hq ops

/-- Modular congruence `μ.size ≡ m ^ s [MOD q - 1]`, where `s = (genSeq hm hq μ).count .M`. -/
theorem size_modEq_pow_count_M {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    μ.size ≡ m ^ (genSeq hm hq μ).count .M [MOD q - 1] :=
  size_modEq_pow_count_M_of_applyRM hm hq (applyRM_genSeq hm hq μ)

/-- Modular congruence `μ.size ≡ q ^ t [MOD m - 1]`, where `t = (genSeq hm hq μ).count .R`. -/
theorem size_modEq_pow_count_R {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    μ.size ≡ q ^ (genSeq hm hq μ).count .R [MOD m - 1] := by
  have h := size_modEq_pow_count_M hq hm μ.conjugate
  rwa [conjugate_size, genSeq_conjugate, count_M_reverse_map_swap] at h

/-- Modular congruence `μ.size ≡ q ^ ops.count .R [MOD m - 1]` for an arbitrary generating
sequence `ops`. -/
theorem size_modEq_pow_count_R_of_applyRM {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) {ops : List RMOp}
    {μ : ConjAryPartition m q} (h : applyRM hm hq ops (trivial m q) = μ) :
    μ.size ≡ q ^ ops.count .R [MOD m - 1] := by
  rw [← genSeq_eq_of_applyRM hm hq h]; exact size_modEq_pow_count_R hm hq μ

/-- Common-divisor congruence `μ.size ≡ 1 [MOD Nat.gcd (m - 1) (q - 1)]`. -/
theorem size_modEq_one_gcd_pred {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    μ.size ≡ 1 [MOD Nat.gcd (m - 1) (q - 1)] := by
  set g := Nat.gcd (m - 1) (q - 1)
  have h1 := (size_modEq_pow_count_M hm hq μ).of_dvd (Nat.gcd_dvd_right (m - 1) (q - 1))
  have hm_mod : m ≡ 1 [MOD g] := by
    rw [show m = 1 + (m - 1) by omega]
    exact (by simp [Nat.ModEq] : 1 + (m - 1) ≡ 1 [MOD m - 1]).of_dvd (Nat.gcd_dvd_left _ _)
  exact h1.trans (by simpa using hm_mod.pow ((genSeq hm hq μ).count .M))

end SizeFormulasAndFourCongruences

section RemarkAndParity

/-- Equal-base specialization modulo `m - 1`: when `m = q ≥ 2`, `μ.size ≡ 1 [MOD m - 1]` for
every conjugate `(m, m)`-ary partition `μ`. -/
theorem remark_4_2_mod_pred {m : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m m) :
    μ.size ≡ 1 [MOD m - 1] := by simpa using size_modEq_one_gcd_pred hm hm μ

/-- Equal-base specialization modulo `m * (m - 1)` for `1 < μ.size`: when `m = q ≥ 2` and
`1 < μ.size`, either `μ.size ≡ m [MOD m * (m - 1)]` or `μ.size = m ^ s + m ^ t - 1` with `0 < s`,
`0 < t`, and `μ.size ≡ 2 * m - 1 [MOD m * (m - 1)]`. -/
theorem remark_4_2_of_one_lt_size {m : ℕ} (hm : 2 ≤ m) {μ : ConjAryPartition m m}
    (h1 : 1 < μ.size) :
    μ.size ≡ m [MOD m * (m - 1)] ∨
      ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ μ.size = m ^ s + m ^ t - 1 ∧
        μ.size ≡ 2 * m - 1 [MOD m * (m - 1)] := by
  have hpow : ∀ {k : ℕ}, 0 < k → m ^ k ≡ m [MOD m * (m - 1)] :=
    fun hk ↦ pow_modEq_self_of_dvd_mul_pred (by omega) dvd_rfl hk
  rcases size_modEq_mul_or_eq_pow_add_pow_sub_one hm hm μ with hmod | ⟨s, t, hsz⟩
  · rw [Nat.gcd_self] at hmod
    exact Or.inl (hmod.trans (by simpa [pow_two] using hpow (by omega : 0 < 2)))
  · cases s with
    | zero => cases t with
      | zero => simp at hsz; omega
      | succ t =>
        have hmt : 1 ≤ m ^ (t + 1) := Nat.one_le_pow _ _ (by omega); rw [pow_zero] at hsz
        exact Or.inl ((show μ.size = m ^ (t + 1) by omega) ▸ hpow (Nat.succ_pos t))
    | succ s => cases t with
      | zero =>
        have hms : 1 ≤ m ^ (s + 1) := Nat.one_le_pow _ _ (by omega); rw [pow_zero] at hsz
        exact Or.inl ((show μ.size = m ^ (s + 1) by omega) ▸ hpow (Nat.succ_pos s))
      | succ t =>
        exact Or.inr ⟨s + 1, t + 1, Nat.succ_pos s, Nat.succ_pos t, hsz, by
          rw [hsz, show 2 * m - 1 = m + m - 1 by omega]
          exact pow_add_pow_sub_one_modEq (by omega) (by omega) dvd_rfl dvd_rfl
            (Nat.succ_pos s) (Nat.succ_pos t)⟩

/-- Equal-base specialization modulo `m` for `1 < μ.size`: when `m = q ≥ 2` and `1 < μ.size`,
either `μ.size ≡ 0 [MOD m]` or `μ.size + 1 ≡ 0 [MOD m]`. -/
theorem remark_4_2_mod_m_of_one_lt_size {m : ℕ} (hm : 2 ≤ m) {μ : ConjAryPartition m m}
    (h1 : 1 < μ.size) : μ.size ≡ 0 [MOD m] ∨ μ.size + 1 ≡ 0 [MOD m] := by
  rcases remark_4_2_of_one_lt_size hm h1 with h | ⟨_, _, _, _, _, h⟩
  · exact Or.inl ((h.of_dvd (dvd_mul_right m (m - 1))).trans Nat.modulus_modEq_zero)
  · refine Or.inr ((h.of_dvd (dvd_mul_right m (m - 1)) |>.add_right 1).trans ?_)
    rw [show (2 * m - 1) + 1 = 2 * m by omega]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m 2)

/-- Counterexample showing why `1 < μ.size` is needed in the equal-base congruences: for `3 ≤ m`,
`(1)_m` has size `1`, violating both the congruences modulo `m * (m - 1)` and those modulo `m`. -/
theorem remark_4_2_trivial_counterexample {m : ℕ} (hm : 3 ≤ m) :
    ¬ ((trivial m m).size ≡ m [MOD m * (m - 1)]) ∧
      ¬ ((trivial m m).size ≡ 2 * m - 1 [MOD m * (m - 1)]) ∧
      ¬ ((trivial m m).size ≡ 0 [MOD m]) ∧
      ¬ ((trivial m m).size + 1 ≡ 0 [MOD m]) := by
  rw [size_trivial]
  have hm1 : 2 ≤ m - 1 := by omega
  have hmul : 2 * m ≤ m * (m - 1) := by rw [mul_comm m (m - 1)]; exact Nat.mul_le_mul_right m hm1
  exact ⟨fun h ↦ by have hlt := h.eq_of_lt_of_lt (by omega) (by omega); omega,
    fun h ↦ by have hlt := h.eq_of_lt_of_lt (by omega) (by omega); omega,
    fun h ↦ by have hlt := h.eq_of_lt_of_lt (by omega : 1 < m) (by omega : 0 < m); omega,
    fun h ↦ by have hlt := h.eq_of_lt_of_lt (by omega : 1 + 1 < m) (by omega : 0 < m); omega⟩

/-- If `m, q ≥ 3` are both odd, then every conjugate `(m, q)`-ary partition has odd size. -/
theorem odd_size_of_odd_of_odd {m q : ℕ} (hm : 3 ≤ m) (hq : 3 ≤ q) (hmo : Odd m) (hqo : Odd q)
    (μ : ConjAryPartition m q) : Odd μ.size := by
  obtain ⟨a, ha⟩ := hmo; obtain ⟨b, hb⟩ := hqo
  have hdvd : 2 ∣ Nat.gcd (m - 1) (q - 1) := Nat.dvd_gcd ⟨a, by omega⟩ ⟨b, by omega⟩
  have hmod : μ.size ≡ 1 [MOD 2] := (size_modEq_one_gcd_pred (by omega) (by omega) μ).of_dvd hdvd
  exact Nat.odd_iff.mpr (by simpa [Nat.ModEq] using hmod)

end RemarkAndParity

section PowerUniquenessAndOddEven

/-- If `q ≢ m * q [MOD gcd (m * (m - 1)) (q * (q - 1))]`, then any conjugate `(m, q)`-ary
partition of `q ^ k` equals `R^k (1)_m`. -/
theorem eq_applyRM_replicate_R_of_size_eq_pow {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hmod : ¬ (q ≡ m * q [MOD Nat.gcd (m * (m - 1)) (q * (q - 1))])) {k : ℕ}
    {μ : ConjAryPartition m q} (hsz : μ.size = q ^ k) :
    μ = applyRM hm hq (List.replicate k .R) (trivial m q) := by
  cases k with
  | zero => rw [pow_zero] at hsz; simpa using eq_trivial_of_size_eq_one hm hq hsz
  | succ k =>
    set d := Nat.gcd (m * (m - 1)) (q * (q - 1))
    have hm_pow : ∀ {r : ℕ}, 0 < r → m ^ r ≡ m [MOD d] :=
      fun hr ↦ pow_modEq_self_of_dvd_mul_pred (by omega) (Nat.gcd_dvd_left _ _) hr
    have hq_pow : ∀ {r : ℕ}, 0 < r → q ^ r ≡ q [MOD d] :=
      fun hr ↦ pow_modEq_self_of_dvd_mul_pred (by omega) (Nat.gcd_dvd_right _ _) hr
    have hqk : q ^ (k + 1) ≡ q [MOD d] := hq_pow (Nat.succ_pos k)
    rcases size_modEq_mul_or_genSeq_replicate hm hq μ with hm_mul | ⟨s, t, hseq, hst⟩
    · exfalso; rw [hsz] at hm_mul; exact hmod (hqk.symm.trans hm_mul)
    · cases s with
      | zero =>
        have hqt : 1 ≤ q ^ t := Nat.one_le_pow _ _ (by omega); rw [pow_zero] at hst
        rw [← applyRM_genSeq hm hq μ, hseq, pow_inj_of_two_le hq (by omega : q ^ t = q ^ (k + 1)),
          List.replicate_zero, List.nil_append]
      | succ s =>
        exfalso; cases t with
        | zero =>
          have hms : 1 ≤ m ^ (s + 1) := Nat.one_le_pow _ _ (by omega); rw [pow_zero] at hst
          have hmq := (hm_pow (Nat.succ_pos s)).symm.trans
            ((show m ^ (s + 1) = q ^ (k + 1) by omega) ▸ hqk)
          have hq2 : q * q ≡ q [MOD d] := by simpa [pow_two] using hq_pow (by omega : 0 < 2)
          exact hmod (hq2.symm.trans (hmq.symm.mul_right q))
        | succ t =>
          have hms : 1 ≤ m ^ (s + 1) := Nat.one_le_pow _ _ (by omega)
          have hqt : 1 ≤ q ^ (t + 1) := Nat.one_le_pow _ _ (by omega)
          have hL := (hm_pow (Nat.succ_pos s)).add (hq_pow (Nat.succ_pos t))
          have hR : q ^ (k + 1) + 1 ≡ 1 + q [MOD d] := by
            rw [add_comm (q ^ (k + 1)) 1]; exact hqk.add_left 1
          rw [show m ^ (s + 1) + q ^ (t + 1) = q ^ (k + 1) + 1 by omega] at hL
          have h1 : m ≡ 1 [MOD d] := (hL.symm.trans hR).add_right_cancel' q
          have hmq1 : m * q ≡ q [MOD d] := by simpa [one_mul] using h1.mul_right q
          exact hmod hmq1.symm

/-- Under `q ≢ m * q [MOD Nat.gcd (m * (m - 1)) (q * (q - 1))]`, `q ^ k` has a unique conjugate
`(m, q)`-ary partition. -/
theorem existsUnique_size_eq_pow_right {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hmod : ¬ (q ≡ m * q [MOD Nat.gcd (m * (m - 1)) (q * (q - 1))])) (k : ℕ) :
    ∃! μ : ConjAryPartition m q, μ.size = q ^ k :=
  ⟨applyRM hm hq (List.replicate k .R) (trivial m q), applyRM_replicate_R_trivial_size hm hq k,
    fun _ hsz ↦ eq_applyRM_replicate_R_of_size_eq_pow hm hq hmod hsz⟩

/-- If `m ≢ m * q [MOD gcd (m * (m - 1)) (q * (q - 1))]`, then any conjugate `(m, q)`-ary
partition of `m ^ k` equals `M^k (1)_m`. -/
theorem eq_applyRM_replicate_M_of_size_eq_pow {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hmod : ¬ (m ≡ m * q [MOD Nat.gcd (m * (m - 1)) (q * (q - 1))])) {k : ℕ}
    {μ : ConjAryPartition m q} (hsz : μ.size = m ^ k) :
    μ = applyRM hm hq (List.replicate k .M) (trivial m q) := by
  have hmod' : ¬ (m ≡ q * m [MOD Nat.gcd (q * (q - 1)) (m * (m - 1))]) := by
    simpa [Nat.gcd_comm, mul_comm] using hmod
  have hconj := congrArg conjugate (eq_applyRM_replicate_R_of_size_eq_pow hq hm hmod'
    (by simpa [conjugate_size] using hsz : μ.conjugate.size = m ^ k))
  rwa [conjugate_conjugate, conjugate_applyRM_trivial, List.reverse_replicate,
    List.map_replicate, RMOp.swap_R] at hconj

/-- Under `m ≢ m * q [MOD Nat.gcd (m * (m - 1)) (q * (q - 1))]`, `m ^ k` has a unique conjugate
`(m, q)`-ary partition. -/
theorem existsUnique_size_eq_pow_left {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hmod : ¬ (m ≡ m * q [MOD Nat.gcd (m * (m - 1)) (q * (q - 1))])) (k : ℕ) :
    ∃! μ : ConjAryPartition m q, μ.size = m ^ k :=
  ⟨applyRM hm hq (List.replicate k .M) (trivial m q), applyRM_replicate_M_trivial_size hm hq k,
    fun _ hsz ↦ eq_applyRM_replicate_M_of_size_eq_pow hm hq hmod hsz⟩

private lemma not_modEq_mul_of_even_of_odd {m q : ℕ} (hme : Even m) (hqo : Odd q) :
    ¬ (q ≡ m * q [MOD Nat.gcd (m * (m - 1)) (q * (q - 1))]) := by
  intro hmod
  have hmod2 : q ≡ m * q [MOD 2] := hmod.of_dvd (even_iff_two_dvd.mp gcd_mul_pred_even)
  have hq_even : Even q :=
    even_iff_two_dvd.mpr ((hmod2.dvd_iff (dvd_refl 2)).mpr (even_iff_two_dvd.mp (hme.mul_right q)))
  exact (Nat.not_odd_iff_even.mpr hq_even) hqo

/-- When `m ≥ 2` is even and `q ≥ 2` is odd, an odd natural number `n` has a conjugate
`(m, q)`-ary partition if and only if `n = q ^ k` for some `k`. -/
theorem exists_size_eq_iff_exists_pow_of_even_of_odd {m q n : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hme : Even m) (hqo : Odd q) (hno : Odd n) :
    (∃ μ : ConjAryPartition m q, μ.size = n) ↔ ∃ k : ℕ, n = q ^ k := by
  constructor
  · rintro ⟨μ, rfl⟩
    rcases size_modEq_mul_or_eq_pow_add_pow_sub_one hm hq μ with hmod | ⟨s, t, hsz⟩
    · have hmod2 : μ.size ≡ m * q [MOD 2] := hmod.of_dvd (even_iff_two_dvd.mp gcd_mul_pred_even)
      have hev : Even μ.size := even_iff_two_dvd.mpr
        ((hmod2.dvd_iff (dvd_refl 2)).mpr (even_iff_two_dvd.mp (hme.mul_right q)))
      exact False.elim ((Nat.not_odd_iff_even.mpr hev) hno)
    · cases s with
      | zero =>
        have hqt : 1 ≤ q ^ t := Nat.one_le_pow _ _ (by omega)
        rw [pow_zero] at hsz; exact ⟨t, by omega⟩
      | succ s =>
        have hqt : 1 ≤ q ^ t := Nat.one_le_pow _ _ (by omega)
        obtain ⟨j, hj⟩ := (hme.pow_of_ne_zero (by omega : s + 1 ≠ 0)).add_odd (hqo.pow (n := t))
        exact False.elim ((Nat.not_odd_iff_even.mpr ⟨j, by rw [hsz]; omega⟩) hno)
  · rintro ⟨k, rfl⟩
    exact ⟨applyRM hm hq (List.replicate k .R) (trivial m q),
      applyRM_replicate_R_trivial_size hm hq k⟩

/-- When `m ≥ 2` is even and `q ≥ 2` is odd, every conjugate `(m, q)`-ary partition of `q ^ k`
equals `R^k (1)_m`. -/
theorem eq_applyRM_replicate_R_of_even_of_odd {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hme : Even m) (hqo : Odd q) {k : ℕ} {μ : ConjAryPartition m q} (hsz : μ.size = q ^ k) :
    μ = applyRM hm hq (List.replicate k .R) (trivial m q) :=
  eq_applyRM_replicate_R_of_size_eq_pow hm hq (not_modEq_mul_of_even_of_odd hme hqo) hsz

/-- When `m ≥ 2` is even and `q ≥ 2` is odd, `q ^ k` has a unique conjugate `(m, q)`-ary
partition. -/
theorem existsUnique_size_eq_pow_of_even_of_odd {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hme : Even m) (hqo : Odd q) (k : ℕ) :
    ∃! μ : ConjAryPartition m q, μ.size = q ^ k :=
  existsUnique_size_eq_pow_right hm hq (not_modEq_mul_of_even_of_odd hme hqo) k

end PowerUniquenessAndOddEven

end Papers.arxiv_2609_08799.ConjAryPartition
