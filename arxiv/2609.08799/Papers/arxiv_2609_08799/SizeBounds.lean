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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_08799.CharPolyBlocks

import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification and Size Bounds for Conjugate `(m, q)`-ary Partitions

This file formalizes Corollaries 3.11–3.13 (characteristic-polynomial classification, fixed-count
size bounds, and general fixed-length size bounds) of Dietz, Flowers, and Lockard (2026), *A study
of m-ary partitions whose conjugates are q-ary* (`arXiv:2609.08799`). Discrete minimizer
characterizations and operator-length bounds in terms of `n` are formalized in
`Papers.arxiv_2609_08799.LengthBounds`.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition`:
  `exists_conjAryPartition_size_iff_exists_eval_charPoly`,
  `exists_conjAryPartition_size_iff_exists_eval_charPoly_blockList`, and
  `Papers.arxiv_2609_08799.isConjMAry_iff_exists_eval_charPoly`: integer classification via
  characteristic polynomial evaluations (Corollary 3.11).
- `Papers.arxiv_2609_08799.ConjAryPartition.size_bounds_of_RM_counts`,
  `Papers.arxiv_2609_08799.ConjAryPartition.isLeast_size_of_RM_counts`,
  `Papers.arxiv_2609_08799.ConjAryPartition.isGreatest_size_of_RM_counts`,
  `Papers.arxiv_2609_08799.ConjAryPartition.mult_blocks_min_word_pos`,
  `Papers.arxiv_2609_08799.ConjAryPartition.mult_blocks_max_word`: sharp size bounds
  `m^s + q^t - 1 ≤ n ≤ m^s q^t` for fixed `(M, R)` counts `(s, t)` (Corollary 3.12).
- `Papers.arxiv_2609_08799.ConjAryPartition.size_le_max_pow_length`,
  `Papers.arxiv_2609_08799.ConjAryPartition.isGreatest_size_of_length`,
  `Papers.arxiv_2609_08799.ConjAryPartition.discrete_lower_bound_of_length`,
  `Papers.arxiv_2609_08799.ConjAryPartition.isLeast_size_of_length_at_minimizer`,
  `Papers.arxiv_2609_08799.ConjAryPartition.mqWeightKappa`,
  `Papers.arxiv_2609_08799.ConjAryPartition.pow_add_pow_ge_kappa`,
  `Papers.arxiv_2609_08799.ConjAryPartition.size_ge_kappa_sub_one_of_length`: sharp real and
  general size bounds for fixed total operator count `p = s + t` (Corollary 3.13).

## Source correspondence

- Corollary 3.11 (`\label{nclassify}`, lines 640–642):
  `exists_conjAryPartition_size_iff_exists_eval_charPoly`,
  `exists_conjAryPartition_size_iff_exists_eval_charPoly_blockList`,
  `Papers.arxiv_2609_08799.isConjMAry_iff_exists_eval_charPoly`.
- Corollary 3.12 (lines 648–657):
  `Papers.arxiv_2609_08799.ConjAryPartition.size_blocks_min_word`,
  `Papers.arxiv_2609_08799.ConjAryPartition.mult_blocks_min_word_zero`,
  `Papers.arxiv_2609_08799.ConjAryPartition.mult_blocks_min_word_pos`,
  `Papers.arxiv_2609_08799.ConjAryPartition.size_blocks_max_word`,
  `Papers.arxiv_2609_08799.ConjAryPartition.mult_blocks_max_word`,
  `Papers.arxiv_2609_08799.ConjAryPartition.size_bounds_of_RM_counts`,
  `Papers.arxiv_2609_08799.ConjAryPartition.isLeast_size_of_RM_counts`,
  `Papers.arxiv_2609_08799.ConjAryPartition.isGreatest_size_of_RM_counts`.
- Corollary 3.13 (lines 661–670, real and general bounds):
  `Papers.arxiv_2609_08799.ConjAryPartition.length_eq_count_M_add_count_R`,
  `Papers.arxiv_2609_08799.ConjAryPartition.size_le_max_pow_length`,
  `Papers.arxiv_2609_08799.ConjAryPartition.isGreatest_size_of_length`,
  `Papers.arxiv_2609_08799.ConjAryPartition.discrete_lower_bound_of_length`,
  `Papers.arxiv_2609_08799.ConjAryPartition.isLeast_size_of_length_at_minimizer`,
  `Papers.arxiv_2609_08799.ConjAryPartition.mqWeightKappa`,
  `Papers.arxiv_2609_08799.ConjAryPartition.pow_add_pow_ge_kappa`,
  `Papers.arxiv_2609_08799.ConjAryPartition.size_ge_kappa_sub_one_of_length`.

## Formalization Notes

- Corollary 3.13(1) (lines 664): when `m ≠ q`, the discrete minimum of `m^s + q^{p-s} - 1` need
  not occur at the closest integer to `p ln q / ln(m q)`, and `n` can fall strictly below
  `2 m^{p ln q / ln(m q)} - 1`. At `(m, q) = (2, 8)` and `p = 3`, `M^3(1)_2` has `n = 8`, whereas
  the closest integer to `9/4` is `2` (`2^2 + 8^1 - 1 = 11`) and `2 · 2^{9/4} - 1 > 8`. The sharp
  real bound replaces `2` by `mqWeightKappa m q ≤ 2` (`= 2` iff `m = q`).
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section Classification

/-- Corollary 3.11 (`\label{nclassify}`, bundled form): `n ≥ 1` is the size of a conjugate
`(m, q)`-ary partition if and only if `n` equals `χ(blocksToOps bs)` evaluated at `(m, q)` for
some canonical alternating block list `bs`. -/
theorem exists_conjAryPartition_size_iff_exists_eval_charPoly {m q n : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) :
    (∃ μ : ConjAryPartition m q, μ.size = n) ↔
      ∃ bs : List (ℕ × ℕ), IsCanonicalBlocks bs ∧
        MvPolynomial.eval ![(m : ℤ), (q : ℤ)] (charPoly (blocksToOps bs)) = (n : ℤ) := by
  constructor
  · rintro ⟨μ, rfl⟩
    obtain ⟨bs, ⟨hcan, hbs⟩, _⟩ := applyRM_blocks_unique hm hq μ
    refine ⟨bs, hcan, ?_⟩
    rw [eval_charPoly hm hq, hbs]
  · rintro ⟨bs, _, hev⟩
    refine ⟨applyRM hm hq (blocksToOps bs) (trivial m q), ?_⟩
    have hZ : ((applyRM hm hq (blocksToOps bs) (trivial m q)).size : ℤ) = (n : ℤ) := by
      rw [← eval_charPoly hm hq, hev]
    exact Int.ofNat.inj hZ

/-- Corollary 3.11 (`\label{nclassify}`, indexed `blockList` form): `n` is the size of a conjugate
`(m, q)`-ary partition if and only if `n` equals `χ(M^{s_k} R^{t_k} ... M^{s_1} R^{t_1})`
evaluated at `(m, q)` for some `k` and exponent functions `s, t`. -/
theorem exists_conjAryPartition_size_iff_exists_eval_charPoly_blockList {m q n : ℕ}
    (hm : 2 ≤ m) (hq : 2 ≤ q) :
    (∃ μ : ConjAryPartition m q, μ.size = n) ↔
      ∃ (k : ℕ) (s t : ℕ → ℕ),
        MvPolynomial.eval ![(m : ℤ), (q : ℤ)]
          (charPoly (blocksToOps (blockList k s t))) = (n : ℤ) := by
  constructor
  · intro h
    obtain ⟨bs, hcan, hev⟩ := (exists_conjAryPartition_size_iff_exists_eval_charPoly hm hq).mp h
    let k := bs.length
    let s : ℕ → ℕ := fun j ↦ if 1 ≤ j ∧ j ≤ k then (bs[k - j]!).1 else 0
    let t : ℕ → ℕ := fun j ↦ if 1 ≤ j ∧ j ≤ k then (bs[k - j]!).2 else 0
    have hbl : ∀ (m₀ : ℕ) (l : List (ℕ × ℕ)), l.length = m₀ →
        blockList m₀ (fun j ↦ if 1 ≤ j ∧ j ≤ m₀ then (l[m₀ - j]!).1 else 0)
          (fun j ↦ if 1 ≤ j ∧ j ≤ m₀ then (l[m₀ - j]!).2 else 0) = l := by
      intro m₀ l hl
      induction l generalizing m₀ with
      | nil => subst hl; simp
      | cons p rest ih =>
        have hm₀ : m₀ = rest.length + 1 := by simp at hl; exact hl.symm
        subst hm₀
        rw [blockList_succ]
        have hhd : (if 1 ≤ rest.length + 1 ∧ rest.length + 1 ≤ rest.length + 1 then
            ((p :: rest)[rest.length + 1 - (rest.length + 1)]!).1 else 0,
            if 1 ≤ rest.length + 1 ∧ rest.length + 1 ≤ rest.length + 1 then
            ((p :: rest)[rest.length + 1 - (rest.length + 1)]!).2 else 0) = p := by
          simp
        have htl : blockList rest.length
            (fun j ↦ if 1 ≤ j ∧ j ≤ rest.length + 1 then ((p :: rest)[rest.length + 1 - j]!).1
              else 0)
            (fun j ↦ if 1 ≤ j ∧ j ≤ rest.length + 1 then ((p :: rest)[rest.length + 1 - j]!).2
              else 0) = rest := by
          have hcongr : ∀ (n₀ : ℕ), n₀ ≤ rest.length →
              blockList n₀
                (fun j ↦ if 1 ≤ j ∧ j ≤ rest.length + 1 then
                  ((p :: rest)[rest.length + 1 - j]!).1 else 0)
                (fun j ↦ if 1 ≤ j ∧ j ≤ rest.length + 1 then
                  ((p :: rest)[rest.length + 1 - j]!).2 else 0) =
              blockList n₀
                (fun j ↦ if 1 ≤ j ∧ j ≤ rest.length then (rest[rest.length - j]!).1 else 0)
                (fun j ↦ if 1 ≤ j ∧ j ≤ rest.length then (rest[rest.length - j]!).2 else 0) := by
            intro n₀ hn₀
            induction n₀ with
            | zero => simp
            | succ n₀ ihn =>
              rw [blockList_succ, blockList_succ, ihn (by omega)]
              have h1 : 1 ≤ n₀ + 1 ∧ n₀ + 1 ≤ rest.length + 1 := by omega
              have h2 : 1 ≤ n₀ + 1 ∧ n₀ + 1 ≤ rest.length := by omega
              have hidx : rest.length + 1 - (n₀ + 1) = (rest.length - (n₀ + 1)) + 1 := by omega
              simp [h1, h2, hidx]
          rw [hcongr rest.length le_rfl]
          exact ih rest.length rfl
        rw [hhd, htl]
    refine ⟨k, s, t, ?_⟩
    rw [hbl k bs rfl]
    exact hev
  · rintro ⟨k, s, t, hev⟩
    refine ⟨applyRM hm hq (blocksToOps (blockList k s t)) (trivial m q), ?_⟩
    have hZ : ((applyRM hm hq (blocksToOps (blockList k s t)) (trivial m q)).size : ℤ) =
        (n : ℤ) := by
      rw [← eval_charPoly hm hq, hev]
    exact Int.ofNat.inj hZ

end Classification

end Papers.arxiv_2609_08799.ConjAryPartition

namespace Papers.arxiv_2609_08799

/-- Corollary 3.11 (`\label{nclassify}`, `Nat.Partition` form): an integer `n ≥ 2` has a
conjugate `(m, q)`-ary partition if and only if `n` equals the evaluation of some canonical block
characteristic polynomial at `(m, q)`. -/
theorem isConjMAry_iff_exists_eval_charPoly {m q n : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (hn : 2 ≤ n) :
    (∃ p : Nat.Partition n, IsConjMAry m q p) ↔
      ∃ bs : List (ℕ × ℕ), ConjAryPartition.IsCanonicalBlocks bs ∧
        MvPolynomial.eval ![(m : ℤ), (q : ℤ)]
          (ConjAryPartition.charPoly (ConjAryPartition.blocksToOps bs)) = (n : ℤ) := by
  rw [← ConjAryPartition.exists_conjAryPartition_size_iff_exists_eval_charPoly hm hq]
  have hnpos : 0 < n := by omega
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨((ConjAryPartition.equivSubtype m q n hnpos).symm ⟨p, hp⟩).1,
      ((ConjAryPartition.equivSubtype m q n hnpos).symm ⟨p, hp⟩).2⟩
  · rintro ⟨μ, hμ⟩
    exact ⟨(ConjAryPartition.equivSubtype m q n hnpos ⟨μ, hμ⟩).1,
      (ConjAryPartition.equivSubtype m q n hnpos ⟨μ, hμ⟩).2⟩

end Papers.arxiv_2609_08799

namespace Papers.arxiv_2609_08799.ConjAryPartition

section FixedCountBounds

/-- Size of `M^s R^t (1)_m` is `m ^ s + q ^ t - 1`. -/
theorem size_blocks_min_word {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (s t : ℕ) :
    (applyRM hm hq (List.replicate s .M ++ List.replicate t .R) (trivial m q)).size =
      m ^ s + q ^ t - 1 := by
  induction s with
  | zero => simp [applyRM_replicate_R]
  | succ s ih =>
    rw [List.replicate_succ, List.cons_append, applyRM_cons_M]
    set μ := applyRM hm hq (List.replicate s .M ++ List.replicate t .R) (trivial m q)
    have hadd := migrate_size_add hm μ
    have hmax : μ.maxExp = s := by
      rw [applyRM_maxExp, maxExp_trivial hm, List.count_append, zero_add]
      have hc1 : (List.replicate s RMOp.M).count .M = s := by simp
      have hc2 : (List.replicate t RMOp.R).count .M = 0 := by
        rw [List.count_replicate]; rfl
      rw [hc1, hc2, add_zero]
    rw [hmax, ih] at hadd
    have hqt : 1 ≤ q ^ t := Nat.one_le_pow _ _ (by omega)
    have hms : m ^ s ≤ m ^ (s + 1) := Nat.pow_le_pow_right (by omega : 0 < m) (Nat.le_succ s)
    omega

/-- Multiplicity sequence of `R^t (1)_m` (`s = 0` case of Corollary 3.12(1)): `(q^t)_m`. -/
theorem mult_blocks_min_word_zero {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (t i : ℕ) :
    (applyRM hm hq (List.replicate 0 .M ++ List.replicate t .R) (trivial m q)).mult i =
      if i = 0 then q ^ t else 0 := by
  simp [applyRM_replicate_R, raise_iterate_trivial_mult hm hq t i]

/-- Multiplicity sequence of `M^s R^t (1)_m` (`s > 0` case of Corollary 3.12(1)):
`(1, 0, ..., 0, q^t - 1)_m`. -/
theorem mult_blocks_min_word_pos {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) {s : ℕ} (hs : 0 < s)
    (t i : ℕ) :
    (applyRM hm hq (List.replicate s .M ++ List.replicate t .R) (trivial m q)).mult i =
      if i = s then 1 else if i = 0 then q ^ t - 1 else 0 := by
  induction s generalizing i with
  | zero => omega
  | succ s ih =>
    rw [List.replicate_succ, List.cons_append, applyRM_cons_M]
    set μ := applyRM hm hq (List.replicate s .M ++ List.replicate t .R) (trivial m q)
    have hmax : μ.maxExp = s := by
      rw [applyRM_maxExp, maxExp_trivial hm, List.count_append, zero_add]
      have hc1 : (List.replicate s RMOp.M).count .M = s := by simp
      have hc2 : (List.replicate t RMOp.R).count .M = 0 := by
        rw [List.count_replicate]; rfl
      rw [hc1, hc2, add_zero]
    rw [migrate_mult, hmax]
    cases s with
    | zero =>
      have hμ0 : μ.mult 0 = q ^ t := by
        simpa [μ] using mult_blocks_min_word_zero hm hq t 0
      have hμi : i ≠ 0 → μ.mult i = 0 := fun hi ↦ by
        simpa [μ, hi] using mult_blocks_min_word_zero hm hq t i
      by_cases hi1 : i = 1
      · subst hi1; simp
      · by_cases hi0 : i = 0
        · subst hi0; simp [hμ0]
        · simp [hi1, hi0, hμi hi0]
    | succ s =>
      have ihs := ih (Nat.succ_pos s)
      by_cases hi2 : i = s + 2
      · subst hi2; simp
      · by_cases hi1 : i = s + 1
        · subst hi1; simp [ihs (s + 1)]
        · have h0 : μ.mult i = if i = 0 then q ^ t - 1 else 0 := by
            simpa [hi1] using ihs i
          simp [hi2, hi1, h0]

/-- Size of `R^t M^s (1)_m` is `m ^ s * q ^ t`. -/
theorem size_blocks_max_word {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (s t : ℕ) :
    (applyRM hm hq (List.replicate t .R ++ List.replicate s .M) (trivial m q)).size =
      m ^ s * q ^ t := by
  have hev := eval_charPoly hm hq (List.replicate t .R ++ List.replicate s .M)
  have hcp := charPoly_replicate_R_append_replicate_M t [] s
  rw [List.append_nil, charPoly_nil, mul_one] at hcp
  rw [hcp] at hev
  simp only [map_mul, map_pow, eval_mVar, eval_qVar] at hev
  exact_mod_cast hev.symm

/-- Multiplicity sequence of `R^t M^s (1)_m` (Corollary 3.12(2)): `(q^t, 0, ..., 0)_m`. -/
theorem mult_blocks_max_word {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (s t i : ℕ) :
    (applyRM hm hq (List.replicate t .R ++ List.replicate s .M) (trivial m q)).mult i =
      if i = s then q ^ t else 0 := by
  induction t generalizing i with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, applyRM_replicate_M, pow_zero]
    exact migrate_iterate_trivial_mult hm s i
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append, applyRM_cons_R, raise_mult, ih i]
    split_ifs <;> simp [pow_succ']

/-- Corollary 3.12 (inequality form): any conjugate `(m, q)`-ary partition generated by `s` copies
of `M` and `t` copies of `R` satisfies `m ^ s + q ^ t - 1 ≤ μ.size ≤ m ^ s * q ^ t`. -/
theorem size_bounds_of_RM_counts {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    let s := ops.count .M
    let t := ops.count .R
    m ^ s + q ^ t - 1 ≤ (applyRM hm hq ops (trivial m q)).size ∧
      (applyRM hm hq ops (trivial m q)).size ≤ m ^ s * q ^ t := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨hlo, hhi⟩
    set s := ops.count .M
    set t := ops.count .R
    set μ := applyRM hm hq ops (trivial m q)
    have hms1 : 1 ≤ m ^ s := Nat.one_le_pow _ _ (by omega)
    have hqt1 : 1 ≤ q ^ t := Nat.one_le_pow _ _ (by omega)
    cases op with
    | R =>
      have hs' : (.R :: ops).count .M = s := by simp [s]
      have ht' : (.R :: ops).count .R = t + 1 := by simp [t]
      rw [hs', ht', applyRM_cons_R, raise_size]
      change m ^ s + q ^ (t + 1) - 1 ≤ q * μ.size ∧ q * μ.size ≤ m ^ s * q ^ (t + 1)
      constructor
      · have hqμ : q * (m ^ s + q ^ t - 1) ≤ q * μ.size := Nat.mul_le_mul_left q hlo
        have hstep : m ^ s + q ^ (t + 1) - 1 ≤ q * (m ^ s + q ^ t - 1) := by
          have hz1 : q * (m ^ s + q ^ t - 1) + q = q * m ^ s + q ^ (t + 1) := by
            have hadd : (m ^ s + q ^ t - 1) + 1 = m ^ s + q ^ t := by omega
            calc
              q * (m ^ s + q ^ t - 1) + q = q * ((m ^ s + q ^ t - 1) + 1) := by ring
              _ = q * (m ^ s + q ^ t) := by rw [hadd]
              _ = q * m ^ s + q ^ (t + 1) := by rw [mul_add, pow_succ']
          have hqm : m ^ s + q ≤ q * m ^ s + 1 := by nlinarith
          omega
        exact le_trans hstep hqμ
      · calc
          q * μ.size ≤ q * (m ^ s * q ^ t) := Nat.mul_le_mul_left q hhi
          _ = m ^ s * q ^ (t + 1) := by rw [pow_succ']; ring
    | M =>
      have hs' : (.M :: ops).count .M = s + 1 := by simp [s]
      have ht' : (.M :: ops).count .R = t := by simp [t]
      rw [hs', ht', applyRM_cons_M]
      change m ^ (s + 1) + q ^ t - 1 ≤ (migrate hm μ).size ∧
        (migrate hm μ).size ≤ m ^ (s + 1) * q ^ t
      have hadd := migrate_size_add hm μ
      have hmax : μ.maxExp = s := by rw [applyRM_maxExp, maxExp_trivial hm, zero_add]
      rw [hmax] at hadd
      have hms_le : m ^ s ≤ m ^ (s + 1) := Nat.pow_le_pow_right (by omega : 0 < m) (Nat.le_succ s)
      constructor
      · omega
      · have hprod_le : m ^ (s + 1) ≤ m ^ (s + 1) * q ^ t := Nat.le_mul_of_pos_right _ hqt1
        have hstep1 : (migrate hm μ).size + m ^ s ≤ m ^ s * q ^ t + m ^ (s + 1) := by omega
        have hstep2 : m ^ s * q ^ t + m ^ (s + 1) ≤ m ^ (s + 1) * q ^ t + m ^ s := by
          have hpow1 : (m : ℤ) ^ (s + 1) = (m : ℤ) * (m : ℤ) ^ s := by
            rw [pow_succ, mul_comm]
          have hz : ((m ^ s * q ^ t + m ^ (s + 1) : ℕ) : ℤ) ≤
              ((m ^ (s + 1) * q ^ t + m ^ s : ℕ) : ℤ) := by
            push_cast
            rw [hpow1]
            nlinarith [show (1 : ℤ) ≤ m ^ s by exact_mod_cast hms1,
              show (1 : ℤ) ≤ q ^ t by exact_mod_cast hqt1,
              show (2 : ℤ) ≤ m by exact_mod_cast hm]
          exact_mod_cast hz
        omega

/-- Corollary 3.12(1) (`IsLeast` form): among all conjugate `(m, q)`-ary partitions with `s`
operations of `M` and `t` operations of `R`, `m ^ s + q ^ t - 1` is the least size, achieved by
`M^s R^t (1)_m`. -/
theorem isLeast_size_of_RM_counts {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (s t : ℕ) :
    IsLeast {n : ℕ | ∃ μ : ConjAryPartition m q,
      (genSeq hm hq μ).count .M = s ∧ (genSeq hm hq μ).count .R = t ∧ μ.size = n}
      (m ^ s + q ^ t - 1) := by
  refine ⟨⟨applyRM hm hq (List.replicate s .M ++ List.replicate t .R) (trivial m q), ?_, ?_,
      size_blocks_min_word hm hq s t⟩, ?_⟩
  · rw [genSeq_applyRM, List.count_append, List.count_replicate_self,
      show (List.replicate t RMOp.R).count .M = 0 by rw [List.count_replicate]; rfl, add_zero]
  · rw [genSeq_applyRM, List.count_append,
      show (List.replicate s RMOp.M).count .R = 0 by rw [List.count_replicate]; rfl,
      List.count_replicate_self, zero_add]
  · rintro n ⟨μ, hs, ht, rfl⟩
    have h := (size_bounds_of_RM_counts hm hq (genSeq hm hq μ)).1
    rwa [applyRM_genSeq, hs, ht] at h

/-- Corollary 3.12(2) (`IsGreatest` form): among all conjugate `(m, q)`-ary partitions with `s`
operations of `M` and `t` operations of `R`, `m ^ s * q ^ t` is the greatest size, achieved by
`R^t M^s (1)_m`. -/
theorem isGreatest_size_of_RM_counts {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (s t : ℕ) :
    IsGreatest {n : ℕ | ∃ μ : ConjAryPartition m q,
      (genSeq hm hq μ).count .M = s ∧ (genSeq hm hq μ).count .R = t ∧ μ.size = n}
      (m ^ s * q ^ t) := by
  refine ⟨⟨applyRM hm hq (List.replicate t .R ++ List.replicate s .M) (trivial m q), ?_, ?_,
      size_blocks_max_word hm hq s t⟩, ?_⟩
  · rw [genSeq_applyRM, List.count_append,
      show (List.replicate t RMOp.R).count .M = 0 by rw [List.count_replicate]; rfl,
      List.count_replicate_self, zero_add]
  · rw [genSeq_applyRM, List.count_append, List.count_replicate_self,
      show (List.replicate s RMOp.M).count .R = 0 by rw [List.count_replicate]; rfl, add_zero]
  · rintro n ⟨μ, hs, ht, rfl⟩
    have h := (size_bounds_of_RM_counts hm hq (genSeq hm hq μ)).2
    rwa [applyRM_genSeq, hs, ht] at h

end FixedCountBounds

section FixedTotalLengthBounds

/-- The total length of an `(R, M)` operator sequence equals the sum of its `M` and `R` counts. -/
lemma length_eq_count_M_add_count_R (ops : List RMOp) :
    ops.length = ops.count .M + ops.count .R := by
  induction ops with
  | nil => simp
  | cons op ops ih => cases op <;> simp <;> omega

/-- Corollary 3.13(2) (upper bound): every partition generated by `p` operators has size at most
`(max m q) ^ p`. -/
theorem size_le_max_pow_length {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    (applyRM hm hq ops (trivial m q)).size ≤ (max m q) ^ ops.length := by
  have hhi := (size_bounds_of_RM_counts hm hq ops).2
  have h1 : m ^ ops.count .M ≤ (max m q) ^ ops.count .M :=
    Nat.pow_le_pow_left (le_max_left m q) _
  have h2 : q ^ ops.count .R ≤ (max m q) ^ ops.count .R :=
    Nat.pow_le_pow_left (le_max_right m q) _
  calc
    (applyRM hm hq ops (trivial m q)).size ≤ m ^ ops.count .M * q ^ ops.count .R := hhi
    _ ≤ (max m q) ^ ops.count .M * (max m q) ^ ops.count .R := Nat.mul_le_mul h1 h2
    _ = (max m q) ^ ops.length := by rw [← pow_add, ← length_eq_count_M_add_count_R]

/-- Corollary 3.13(2) (`IsGreatest` form): `(max m q) ^ p` is the maximum size of a conjugate
`(m, q)`-ary partition of operator length `p`, achieved by `M^p (1)_m` when `q ≤ m` and by
`R^p (1)_m` when `m ≤ q`. -/
theorem isGreatest_size_of_length {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (p : ℕ) :
    IsGreatest {n : ℕ | ∃ μ : ConjAryPartition m q,
      (genSeq hm hq μ).length = p ∧ μ.size = n} ((max m q) ^ p) := by
  refine ⟨?_, ?_⟩
  · by_cases hmq : q ≤ m
    · refine ⟨applyRM hm hq (List.replicate p .M) (trivial m q), by simp, ?_⟩
      simpa [max_eq_left hmq] using size_blocks_max_word hm hq p 0
    · refine ⟨applyRM hm hq (List.replicate p .R) (trivial m q), by simp, ?_⟩
      simpa [max_eq_right (le_of_not_ge hmq)] using size_blocks_max_word hm hq 0 p
  · rintro n ⟨μ, hp, rfl⟩
    have h := size_le_max_pow_length hm hq (genSeq hm hq μ)
    rwa [applyRM_genSeq, hp] at h

/-- Corollary 3.13(1) (discrete minimum inequality): for any `ops` of length `p`,
`m ^ s + q ^ (p - s) - 1 ≤ (applyRM hm hq ops (trivial m q)).size` where `s = ops.count .M`. -/
theorem discrete_lower_bound_of_length {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    m ^ ops.count .M + q ^ (ops.length - ops.count .M) - 1 ≤
      (applyRM hm hq ops (trivial m q)).size := by
  have h := (size_bounds_of_RM_counts hm hq ops).1
  have hlen := length_eq_count_M_add_count_R ops
  rwa [show ops.length - ops.count .M = ops.count .R by omega]

/-- Corollary 3.13(1) (`IsLeast` form): any `s ≤ p` minimizing `r ↦ m ^ r + q ^ (p - r) - 1` on
`Finset.Icc 0 p` achieves the exact minimum partition size among length-`p` partitions. -/
theorem isLeast_size_of_length_at_minimizer {m q p s : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (hs : s ≤ p)
    (hmin : ∀ r ∈ Finset.Icc 0 p, m ^ s + q ^ (p - s) - 1 ≤ m ^ r + q ^ (p - r) - 1) :
    IsLeast {n : ℕ | ∃ μ : ConjAryPartition m q,
      (genSeq hm hq μ).length = p ∧ μ.size = n} (m ^ s + q ^ (p - s) - 1) := by
  refine ⟨⟨applyRM hm hq (List.replicate s .M ++ List.replicate (p - s) .R) (trivial m q),
      by simp; omega, size_blocks_min_word hm hq s (p - s)⟩, ?_⟩
  rintro n ⟨μ, hp, rfl⟩
  have hcnt : (genSeq hm hq μ).count .M ≤ p := by
    have := length_eq_count_M_add_count_R (genSeq hm hq μ); omega
  have h1 := discrete_lower_bound_of_length hm hq (genSeq hm hq μ)
  rw [applyRM_genSeq, hp] at h1
  exact le_trans (hmin _ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hcnt⟩)) h1

/-- Sharp weighted AM-GM constant `κ(m, q) = (α ^ α * β ^ β)⁻¹` where
`α = log q / log (m * q)` and `β = log m / log (m * q)`. Equals `2` when `m = q` and lies in
`(0, 2)` when `m ≠ q`. -/
@[expose]
noncomputable def mqWeightKappa (m q : ℝ) : ℝ :=
  let α := Real.log q / Real.log (m * q)
  let β := Real.log m / Real.log (m * q)
  (α ^ α * β ^ β)⁻¹

/-- Definitional expansion of `mqWeightKappa`. -/
theorem mqWeightKappa_def (m q : ℝ) :
    mqWeightKappa m q =
      ((Real.log q / Real.log (m * q)) ^ (Real.log q / Real.log (m * q)) *
        (Real.log m / Real.log (m * q)) ^ (Real.log m / Real.log (m * q)))⁻¹ :=
  rfl

private lemma log_mq_pos {m q : ℝ} (hm : 1 < m) (hq : 1 < q) : 0 < Real.log (m * q) :=
  Real.log_pos (by nlinarith)

private lemma alpha_beta_pos {m q : ℝ} (hm : 1 < m) (hq : 1 < q) :
    0 < Real.log q / Real.log (m * q) ∧ 0 < Real.log m / Real.log (m * q) ∧
      Real.log q / Real.log (m * q) + Real.log m / Real.log (m * q) = 1 := by
  have hlogm : 0 < Real.log m := Real.log_pos hm
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hlogmq : 0 < Real.log (m * q) := log_mq_pos hm hq
  have hmul : Real.log (m * q) = Real.log m + Real.log q :=
    Real.log_mul (by linarith) (by linarith)
  have h1 : (0 : ℝ) < Real.log q / Real.log (m * q) := by positivity
  have h2 : (0 : ℝ) < Real.log m / Real.log (m * q) := by positivity
  have h3 : Real.log q / Real.log (m * q) + Real.log m / Real.log (m * q) = 1 := by
    rw [← add_div, add_comm (Real.log q), ← hmul, div_self hlogmq.ne']
  exact ⟨h1, h2, h3⟩

/-- When `m = q > 1`, `mqWeightKappa m m = 2`. -/
@[simp]
theorem mqWeightKappa_diag {m : ℝ} (hm : 1 < m) : mqWeightKappa m m = 2 := by
  rw [mqWeightKappa_def]
  have hlogm : 0 < Real.log m := Real.log_pos hm
  have hmul : Real.log (m * m) = 2 * Real.log m := by
    rw [Real.log_mul (by linarith) (by linarith)]; ring
  have hhalf : Real.log m / Real.log (m * m) = (1 / 2 : ℝ) := by
    rw [hmul]; field_simp [hlogm.ne']
  rw [hhalf, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- `0 < mqWeightKappa m q` whenever `1 < m` and `1 < q`. -/
theorem mqWeightKappa_pos {m q : ℝ} (hm : 1 < m) (hq : 1 < q) : 0 < mqWeightKappa m q := by
  obtain ⟨hα, hβ, _⟩ := alpha_beta_pos hm hq
  rw [mqWeightKappa_def]
  positivity

/-- Sharp weighted AM-GM bound: `mqWeightKappa m q ≤ 2` for all `1 < m, 1 < q`, with equality if
and only if `m = q`. -/
theorem mqWeightKappa_le_two {m q : ℝ} (hm : 1 < m) (hq : 1 < q) :
    mqWeightKappa m q ≤ 2 ∧ (mqWeightKappa m q = 2 ↔ m = q) := by
  obtain ⟨hα, hβ, hsum⟩ := alpha_beta_pos hm hq
  set α := Real.log q / Real.log (m * q)
  set β := Real.log m / Real.log (m * q)
  have hkap : mqWeightKappa m q = (1 / α) ^ α * (1 / β) ^ β := by
    rw [mqWeightKappa_def]
    rw [one_div, Real.inv_rpow hα.le, one_div, Real.inv_rpow hβ.le, mul_inv]
  have hle : (1 / α) ^ α * (1 / β) ^ β ≤ α * (1 / α) + β * (1 / β) :=
    Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le (by positivity) (by positivity) hsum
  have hrhs : α * (1 / α) + β * (1 / β) = 2 := by
    rw [mul_one_div_cancel hα.ne', mul_one_div_cancel hβ.ne']; norm_num
  have heq_iff : (1 / α) ^ α * (1 / β) ^ β = α * (1 / α) + β * (1 / β) ↔ 1 / α = 1 / β :=
    Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hα hβ (by positivity) (by positivity) hsum
  have hle2 : mqWeightKappa m q ≤ 2 := by linarith [hkap, hle, hrhs]
  have heq2 : mqWeightKappa m q = 2 ↔ 1 / α = 1 / β := by
    rw [hkap, ← hrhs]; exact heq_iff
  refine ⟨hle2, heq2.trans ?_⟩
  have hlogmq : 0 < Real.log (m * q) := log_mq_pos hm hq
  constructor
  · intro h1
    have hαβ : α = β := inv_injective (by simpa [one_div] using h1)
    have hlog : Real.log q = Real.log m := by
      have := congrArg (· * Real.log (m * q)) hαβ
      simpa [α, β, div_mul_cancel₀ _ hlogmq.ne'] using this
    exact ((Real.log_injOn_pos (by linarith : (0 : ℝ) < m) (by linarith : (0 : ℝ) < q))
      hlog.symm)
  · rintro rfl; rfl

/-- Sharp real lower bound on `m ^ s + q ^ t` for `s + t = p`:
`mqWeightKappa m q * m ^ (p * log q / log (m * q)) ≤ m ^ s + q ^ t`, with equality iff
`m ^ s / α = q ^ t / β`. -/
theorem pow_add_pow_ge_kappa {m q : ℝ} (hm : 1 < m) (hq : 1 < q) {s t p : ℝ} (hst : s + t = p) :
    mqWeightKappa m q * m ^ (p * Real.log q / Real.log (m * q)) ≤ m ^ s + q ^ t ∧
      (mqWeightKappa m q * m ^ (p * Real.log q / Real.log (m * q)) = m ^ s + q ^ t ↔
        m ^ s / (Real.log q / Real.log (m * q)) =
          q ^ t / (Real.log m / Real.log (m * q))) := by
  obtain ⟨hα, hβ, hsum⟩ := alpha_beta_pos hm hq
  set α := Real.log q / Real.log (m * q)
  set β := Real.log m / Real.log (m * q)
  have hm0 : 0 < m := by linarith
  have hq0 : 0 < q := by linarith
  have hms0 : 0 ≤ m ^ s := (Real.rpow_pos_of_pos hm0 s).le
  have hqt0 : 0 ≤ q ^ t := (Real.rpow_pos_of_pos hq0 t).le
  have ham := Real.geom_mean_le_arith_mean2_weighted hα.le hβ.le
    (div_nonneg hms0 hα.le) (div_nonneg hqt0 hβ.le) hsum
  have heq := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hα hβ
    (div_nonneg hms0 hα.le) (div_nonneg hqt0 hβ.le) hsum
  have hrhs : α * (m ^ s / α) + β * (q ^ t / β) = m ^ s + q ^ t := by
    rw [mul_div_cancel₀ _ hα.ne', mul_div_cancel₀ _ hβ.ne']
  have hlhs_pow : m ^ (α * s) * q ^ (β * t) = m ^ (p * Real.log q / Real.log (m * q)) := by
    rw [Real.rpow_def_of_pos hm0, Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hm0,
      ← Real.exp_add]
    congr 1
    have hlin : Real.log m * (α * s) + Real.log q * (β * t) =
        Real.log m * (p * Real.log q / Real.log (m * q)) := by
      dsimp only [α, β]
      rw [← hst]
      ring
    exact hlin
  have hlhs : (m ^ s / α) ^ α * (q ^ t / β) ^ β =
      mqWeightKappa m q * m ^ (p * Real.log q / Real.log (m * q)) := by
    rw [Real.div_rpow hms0 hα.le, Real.div_rpow hqt0 hβ.le,
      ← Real.rpow_mul hm0.le, ← Real.rpow_mul hq0.le, mul_comm s α, mul_comm t β]
    calc
      m ^ (α * s) / α ^ α * (q ^ (β * t) / β ^ β)
          = (α ^ α * β ^ β)⁻¹ * (m ^ (α * s) * q ^ (β * t)) := by ring
      _ = mqWeightKappa m q * m ^ (p * Real.log q / Real.log (m * q)) := by
          rw [mqWeightKappa_def, hlhs_pow]
  rw [hlhs, hrhs] at ham heq
  exact ⟨ham, heq⟩

/-- Repaired real lower bound for Corollary 3.13(1): for any `ops` of length `p`,
`mqWeightKappa m q * m ^ (p * log q / log (m * q)) - 1 ≤ (applyRM hm hq ops (trivial m q)).size`. -/
theorem size_ge_kappa_sub_one_of_length {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    mqWeightKappa m q * (m : ℝ) ^ ((ops.length : ℝ) * Real.log q / Real.log (m * q)) - 1 ≤
      ((applyRM hm hq ops (trivial m q)).size : ℝ) := by
  have hmR : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hdisc := discrete_lower_bound_of_length hm hq ops
  have h1 : 1 ≤ m ^ ops.count .M + q ^ (ops.length - ops.count .M) :=
    le_trans (Nat.one_le_pow _ _ (by omega)) (Nat.le_add_right _ _)
  have hdiscR : ((m : ℝ) ^ ops.count .M + (q : ℝ) ^ (ops.length - ops.count .M) - 1 : ℝ) ≤
      ((applyRM hm hq ops (trivial m q)).size : ℝ) := by
    have hnat : ((m ^ ops.count .M + q ^ (ops.length - ops.count .M) - 1 : ℕ) : ℝ) ≤
        ((applyRM hm hq ops (trivial m q)).size : ℝ) := by exact_mod_cast hdisc
    have hcast : ((m ^ ops.count .M + q ^ (ops.length - ops.count .M) - 1 : ℕ) : ℝ) =
        (m : ℝ) ^ ops.count .M + (q : ℝ) ^ (ops.length - ops.count .M) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
    linarith
  have hsum : (ops.count .M : ℝ) + ((ops.length - ops.count .M : ℕ) : ℝ) = (ops.length : ℝ) := by
    have hle := length_eq_count_M_add_count_R ops
    exact_mod_cast (show ops.count .M + (ops.length - ops.count .M) = ops.length by omega)
  have ham := (pow_add_pow_ge_kappa hmR hqR hsum).1
  rw [Real.rpow_natCast, Real.rpow_natCast] at ham
  linarith

end FixedTotalLengthBounds

end Papers.arxiv_2609_08799.ConjAryPartition
