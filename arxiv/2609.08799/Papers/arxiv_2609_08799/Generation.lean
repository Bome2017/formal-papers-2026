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

public import Papers.arxiv_2609_08799.OperatorProperties

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unique Generation and Operator Counts for Conjugate `(m, q)`-ary Partitions

This file formalizes Section 2.6–2.9 of Dietz, Flowers, and Lockard (2026), *A study of m-ary
partitions whose conjugates are q-ary* (`arXiv:2609.08799`), covering divisibility of lower
multiplicities by the leading multiplicity, unique generation via `R`/`M` and `S`/`J` operator
sequences, the `(5, 3)` generating tree example for `n = 27`, and exact `M` and `R` operator
counts.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.mult_maxExp_dvd`: top multiplicity divides every
  multiplicity.
- `Papers.arxiv_2609_08799.ConjAryPartition.applyRM`,
  `Papers.arxiv_2609_08799.ConjAryPartition.applySJ`,
  `Papers.arxiv_2609_08799.ConjAryPartition.genSeq`: word-level operator evaluation and canonical
  generating sequences.
- `Papers.arxiv_2609_08799.ConjAryPartition.one_lt_size_of_applyRM_cons`: every nonempty
  `(R, M)` word applied to `(1)_m` has size strictly greater than `1`.
- `Papers.arxiv_2609_08799.ConjAryPartition.applyRM_trivial_unique`,
  `Papers.arxiv_2609_08799.ConjAryPartition.applySJ_trivial_unique`: unique generation of every
  conjugate `(m, q)`-ary partition from `(1)_m`.
- `Papers.arxiv_2609_08799.ConjAryPartition.example_5_3_tree_27`: `(1, 0, 2)_5 = M^2 R(1)_5` and
  `(27)_5 = R^3(1)_5` are distinct conjugate `(5, 3)`-ary partitions of `27`.
- `Papers.arxiv_2609_08799.ConjAryPartition.count_M_eq_maxExp`,
  `Papers.arxiv_2609_08799.ConjAryPartition.count_R_eq_totalMultExp`: exact `M` and `R`
  operator counts.

## Source correspondence

- Lemma 2.6: `mult_maxExp_dvd`.
- Theorem 2.7: `applyRM_trivial_unique`, `applySJ_trivial_unique`.
- Example 2.8: `example_5_3_tree_27`.
- Corollary 2.9: `count_M_eq_maxExp`, `count_R_eq_totalMultExp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section Divisibility

private lemma partialSum_pow_dvd {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q)
    {r : ℕ} (hr : r ≤ μ.maxExp) : μ.mult μ.maxExp ∣ μ.partialSum r := by
  have htop_pos : 0 < μ.mult μ.maxExp := mult_maxExp_pos hm μ
  obtain ⟨t₀, ht₀⟩ := μ.exists_partialSum_eq_pow hm le_rfl
  rw [partialSum_maxExp] at ht₀
  obtain ⟨t₁, ht₁⟩ := μ.exists_partialSum_eq_pow hm hr
  rw [ht₀, ht₁]
  rcases eq_or_ne q 0 with rfl | hq0
  · rcases eq_or_ne t₀ 0 with rfl | ht0
    · simp
    · rw [zero_pow ht0] at ht₀
      omega
  · rcases eq_or_ne q 1 with rfl | hq1
    · simp
    · have hq2 : 1 < q := by omega
      have hle : q ^ t₀ ≤ q ^ t₁ := by
        rw [← ht₀, ← ht₁, ← partialSum_maxExp]
        exact partialSum_le_partialSum μ hr
      exact Nat.pow_dvd_pow q ((Nat.pow_le_pow_iff_right hq2).mp hle)

/-- The leading multiplicity `μ.mult μ.maxExp` divides `μ.mult j` for every `j`. -/
theorem mult_maxExp_dvd {m q : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m q) (j : ℕ) :
    μ.mult μ.maxExp ∣ μ.mult j := by
  rcases lt_trichotomy j μ.maxExp with hj | rfl | hj
  · have hdvd1 := partialSum_pow_dvd hm μ hj.le
    have hdvd2 := partialSum_pow_dvd hm μ (Nat.succ_le_of_lt hj)
    have hsplit := partialSum_eq_add_partialSum_succ μ hj.le
    rw [hsplit] at hdvd1
    exact (Nat.dvd_add_left hdvd2).mp hdvd1
  · exact dvd_rfl
  · rw [mult_eq_zero_of_gt_maxExp hm μ hj]
    exact dvd_zero _

end Divisibility

section OperatorSequences

/-- Apply a list of `(R, M)` operators right-to-left (the head is applied last). -/
def applyRM {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) :
    List RMOp → ConjAryPartition m q → ConjAryPartition m q
  | [], μ => μ
  | .R :: ops, μ => raise hm hq (applyRM hm hq ops μ)
  | .M :: ops, μ => migrate hm (applyRM hm hq ops μ)

@[simp]
theorem applyRM_nil {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    applyRM hm hq [] μ = μ := by
  rw [applyRM]

@[simp]
theorem applyRM_cons_R {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp)
    (μ : ConjAryPartition m q) :
    applyRM hm hq (.R :: ops) μ = raise hm hq (applyRM hm hq ops μ) := by
  rw [applyRM]

@[simp]
theorem applyRM_cons_M {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp)
    (μ : ConjAryPartition m q) :
    applyRM hm hq (.M :: ops) μ = migrate hm (applyRM hm hq ops μ) := by
  rw [applyRM]

/-- Composition rule for `applyRM` on concatenated operator lists. -/
theorem applyRM_append {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops₁ ops₂ : List RMOp)
    (μ : ConjAryPartition m q) :
    applyRM hm hq (ops₁ ++ ops₂) μ = applyRM hm hq ops₁ (applyRM hm hq ops₂ μ) := by
  induction ops₁ with
  | nil => simp
  | cons op ops₁ ih =>
    cases op with
    | R => simp [ih]
    | M => simp [ih]

/-- Applying `replicate t RMOp.R` equals iterating `raise`. -/
theorem applyRM_replicate_R {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (t : ℕ)
    (μ : ConjAryPartition m q) :
    applyRM hm hq (List.replicate t .R) μ = (raise hm hq)^[t] μ := by
  induction t with
  | zero => simp
  | succ t ih => rw [List.replicate_succ, applyRM_cons_R, ih, Function.iterate_succ_apply']

/-- Applying `replicate s RMOp.M` equals iterating `migrate`. -/
theorem applyRM_replicate_M {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (s : ℕ)
    (μ : ConjAryPartition m q) :
    applyRM hm hq (List.replicate s .M) μ = (migrate hm)^[s] μ := by
  induction s with
  | zero => simp
  | succ s ih => rw [List.replicate_succ, applyRM_cons_M, ih, Function.iterate_succ_apply']

/-- `applyRM hm hq ops` is injective as a map on partitions for every fixed `ops`. -/
theorem applyRM_injective_right {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    Function.Injective (applyRM (m := m) (q := q) hm hq ops) := by
  induction ops with
  | nil => intro _ _ h; simpa using h
  | cons op ops ih =>
    intro μ₁ μ₂ h
    cases op with
    | R => simp only [applyRM_cons_R] at h; exact ih (raise_injective hm hq h)
    | M => simp only [applyRM_cons_M] at h; exact ih (migrate_injective hm h)

/-- Maximum exponent of `applyRM hm hq ops μ` equals `μ.maxExp + ops.count RMOp.M`. -/
theorem applyRM_maxExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp)
    (μ : ConjAryPartition m q) :
    (applyRM hm hq ops μ).maxExp = μ.maxExp + ops.count .M := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    cases op with
    | R => simp [ih]
    | M => simp [ih]; omega

/-- Total-multiplicity exponent of `applyRM hm hq ops μ` equals
`μ.totalMultExp hq + ops.count RMOp.R`. -/
theorem applyRM_totalMultExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp)
    (μ : ConjAryPartition m q) :
    (applyRM hm hq ops μ).totalMultExp hq = μ.totalMultExp hq + ops.count .R := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    cases op with
    | R => simp [ih]; omega
    | M => simp [ih]

/-- `shift` commutes across any `(R, M)` operator sequence. -/
theorem shift_applyRM {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp)
    (μ : ConjAryPartition m q) :
    shift hm (applyRM hm hq ops μ) = applyRM hm hq ops (shift hm μ) := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    cases op with
    | R => rw [applyRM_cons_R, ← raise_shift hm hq, ih, applyRM_cons_R]
    | M => rw [applyRM_cons_M, ← migrate_shift hm, ih, applyRM_cons_M]

/-- Applying `shift` after `ops` on `(1)_m` appends `.M` to the right end of `ops`. -/
theorem shift_applyRM_trivial {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    shift hm (applyRM hm hq ops (trivial m q)) = applyRM hm hq (ops ++ [.M]) (trivial m q) := by
  rw [shift_applyRM, applyRM_append]
  have h1 : shift hm (trivial m q) = migrate hm (trivial m q) := by
    simpa using shift_iterate_trivial_eq_migrate_iterate (q := q) hm 1
  simp [h1]

/-- `jump` commutes across any `(R, M)` operator sequence. -/
theorem jump_applyRM {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp)
    (μ : ConjAryPartition m q) :
    jump hm hq (applyRM hm hq ops μ) = applyRM hm hq ops (jump hm hq μ) := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    cases op with
    | R => rw [applyRM_cons_R, ← raise_jump hm hq, ih, applyRM_cons_R]
    | M => rw [applyRM_cons_M, ← migrate_jump hm hq, ih, applyRM_cons_M]

/-- Applying `jump` after `ops` on `(1)_m` appends `.R` to the right end of `ops`. -/
theorem jump_applyRM_trivial {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    jump hm hq (applyRM hm hq ops (trivial m q)) = applyRM hm hq (ops ++ [.R]) (trivial m q) := by
  rw [jump_applyRM, applyRM_append]
  have h1 : jump hm hq (trivial m q) = raise hm hq (trivial m q) := by
    simpa using jump_iterate_raise_trivial hm hq 1 0
  simp [h1]

/-- Conjugating `applyRM hm hq ops (trivial m q)` reverses `ops` and swaps `R` and `M`. -/
theorem conjugate_applyRM_trivial {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    (applyRM hm hq ops (trivial m q)).conjugate =
      applyRM hq hm (ops.reverse.map RMOp.swap) (trivial q m) := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    cases op with
    | R =>
      rw [applyRM_cons_R, conjugate_raise, ih, RMOp.swap_R, shift_applyRM_trivial]
    | M =>
      rw [applyRM_cons_M, conjugate_migrate, ih, RMOp.swap_M, jump_applyRM_trivial]

/-- Apply a list of `(S, J)` operators right-to-left (the head is applied last). -/
def applySJ {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) :
    List SJOp → ConjAryPartition m q → ConjAryPartition m q
  | [], μ => μ
  | .S :: ops, μ => shift hm (applySJ hm hq ops μ)
  | .J :: ops, μ => jump hm hq (applySJ hm hq ops μ)

@[simp]
theorem applySJ_nil {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    applySJ hm hq [] μ = μ := by
  rw [applySJ]

@[simp]
theorem applySJ_cons_S {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List SJOp)
    (μ : ConjAryPartition m q) :
    applySJ hm hq (.S :: ops) μ = shift hm (applySJ hm hq ops μ) := by
  rw [applySJ]

@[simp]
theorem applySJ_cons_J {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List SJOp)
    (μ : ConjAryPartition m q) :
    applySJ hm hq (.J :: ops) μ = jump hm hq (applySJ hm hq ops μ) := by
  rw [applySJ]

/-- Composition rule for `applySJ` on concatenated operator lists. -/
theorem applySJ_append {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops₁ ops₂ : List SJOp)
    (μ : ConjAryPartition m q) :
    applySJ hm hq (ops₁ ++ ops₂) μ = applySJ hm hq ops₁ (applySJ hm hq ops₂ μ) := by
  induction ops₁ with
  | nil => simp
  | cons op ops₁ ih =>
    cases op with
    | S => simp [ih]
    | J => simp [ih]

/-- Conjugating `applyRM` yields `applySJ` with `R ↦ S` and `M ↦ J`. -/
theorem conjugate_applyRM_eq_applySJ {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp)
    (μ : ConjAryPartition m q) :
    (applyRM hm hq ops μ).conjugate = applySJ hq hm (ops.map rmToSJ) μ.conjugate := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    cases op with
    | R => simp [conjugate_raise, ih]
    | M => rw [applyRM_cons_M, conjugate_migrate, ih, List.map_cons, rmToSJ_M, applySJ_cons_J]

/-- Conjugating `applySJ` yields `applyRM` with `S ↦ R` and `J ↦ M`. -/
theorem conjugate_applySJ_eq_applyRM {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List SJOp)
    (μ : ConjAryPartition m q) :
    (applySJ hm hq ops μ).conjugate = applyRM hq hm (ops.map sjToRM) μ.conjugate := by
  induction ops with
  | nil => simp
  | cons op ops ih =>
    cases op with
    | S => rw [applySJ_cons_S, conjugate_shift, ih, List.map_cons, sjToRM_S, applyRM_cons_R]
    | J => rw [applySJ_cons_J, conjugate_jump, ih, List.map_cons, sjToRM_J, applyRM_cons_M]

end OperatorSequences

section RepresentationTheorem

private lemma exists_ops_of_maxExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) :
    ∀ (k : ℕ) (μ : ConjAryPartition m q), μ.maxExp = k →
      ∃ ops : List RMOp, applyRM hm hq ops (trivial m q) = μ := by
  intro k
  induction k with
  | zero =>
    intro μ hk
    refine ⟨List.replicate (μ.totalMultExp hq) .R, ?_⟩
    rw [applyRM_replicate_R]
    apply ext_mult
    intro i
    rw [raise_iterate_trivial_mult]
    rcases eq_or_ne i 0 with rfl | hi
    · have h0 : μ.mult 0 = q ^ μ.totalMultExp hq := by
        rw [pow_totalMultExp μ hq, totalMult_eq_partialSum_zero hm μ, partialSum_eq_sum, hk,
          Finset.Icc_self, Finset.sum_singleton]
      simp [h0]
    · simp [hi, mult_eq_zero_of_gt_maxExp hm μ (hk ▸ Nat.pos_of_ne_zero hi)]
  | succ k ih =>
    intro μ hk
    have htop := mult_maxExp_pos hm μ
    obtain ⟨t, ht⟩ := μ.exists_partialSum_eq_pow hm le_rfl
    rw [partialSum_maxExp] at ht
    obtain ⟨s, hs⟩ := μ.exists_partialSum_eq_pow hm (by rw [hk]; omega : k ≤ μ.maxExp)
    have hadd := partialSum_eq_add_partialSum_succ μ (by rw [hk]; omega : k ≤ μ.maxExp)
    rw [show k + 1 = μ.maxExp by rw [hk], partialSum_maxExp] at hadd
    have hqt : q ^ t ∣ q ^ s := by
      rw [← ht, ← hs, hadd]
      exact Nat.dvd_add (mult_maxExp_dvd hm μ k) dvd_rfl
    have hts : t ≤ s := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < q)).mp hqt
    have hdvd_all : ∀ i, q ^ t ∣ μ.mult i := fun i ↦ ht ▸ mult_maxExp_dvd hm μ i
    let b : ℕ → ℕ := fun i ↦ if i = k then q ^ (s - t) else μ.mult i / q ^ t
    have hqt_pos : 0 < q ^ t := Nat.pow_pos (by omega : 0 < q)
    have hbk : 0 < b k := by simp only [b, ↓reduceIte]; exact Nat.pow_pos (by omega : 0 < q)
    have hsum_b : ∀ r ≤ k, ∃ u : ℕ, ∑ i ∈ Finset.Icc r k, b i = q ^ u := by
      intro r hr
      obtain ⟨w, hw⟩ := μ.exists_partialSum_eq_pow hm (by rw [hk]; omega : r ≤ μ.maxExp)
      have hqt_w : q ^ t ∣ q ^ w := by
        rw [← ht, ← hw]
        exact partialSum_pow_dvd hm μ (by rw [hk]; omega : r ≤ μ.maxExp)
      have htw : t ≤ w := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < q)).mp hqt_w
      refine ⟨w - t, ?_⟩
      have hmul_sum : q ^ t * ∑ i ∈ Finset.Icc r k, b i = q ^ w := by
        rw [Finset.mul_sum]
        have hsplit : Finset.Icc r k = insert k (Finset.Ico r k) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        have hnot : k ∉ Finset.Ico r k := by simp
        have hcongr : ∑ i ∈ Finset.Ico r k, q ^ t * b i = ∑ i ∈ Finset.Ico r k, μ.mult i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_Ico] at hi
          simp only [b, show i ≠ k by omega, ↓reduceIte]
          exact Nat.mul_div_cancel' (hdvd_all i)
        have hIcc : Finset.Icc r (k + 1) = insert (k + 1) (insert k (Finset.Ico r k)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        have hnot1 : k + 1 ∉ insert k (Finset.Ico r k) := by
          simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert hnot]
        simp only [b, ↓reduceIte, hcongr, ← pow_add, Nat.add_sub_cancel' hts]
        rw [← hw, partialSum_eq_sum, hk, hIcc, Finset.sum_insert hnot1,
          Finset.sum_insert hnot, ← hk, ← hs, hadd]
        ring
      have hpow_eq : q ^ t * q ^ (w - t) = q ^ w := by
        rw [← pow_add, Nat.add_sub_cancel' htw]
      exact Nat.eq_of_mul_eq_mul_left hqt_pos (hmul_sum.trans hpow_eq.symm)
    let ν : ConjAryPartition m q := ofPowMults hm k b hbk hsum_b
    have hν_max : ν.maxExp = k := ofPowMults_maxExp hm k b hbk hsum_b
    obtain ⟨ops, hops⟩ := ih ν hν_max
    refine ⟨List.replicate t .R ++ [.M] ++ ops, ?_⟩
    rw [applyRM_append, applyRM_append, hops, applyRM_cons_M, applyRM_nil, applyRM_replicate_R]
    apply ext_mult
    intro i
    have hraise_mult : ∀ (u : ℕ) (γ : ConjAryPartition m q) (j : ℕ),
        ((raise hm hq)^[u] γ).mult j = q ^ u * γ.mult j := by
      intro u γ j
      induction u with
      | zero => simp
      | succ u ihu => rw [Function.iterate_succ_apply', raise_mult, ihu, pow_succ']; ring
    rw [hraise_mult, migrate_mult, hν_max]
    by_cases hi1 : i = k + 1
    · rw [hi1, ← hk, ht]; simp
    · by_cases hi2 : i = k
      · rw [hi2]
        have hνk : ν.mult k = q ^ (s - t) := by rw [ofPowMults_mult]; simp [b]
        simp only [show k ≠ k + 1 by omega, ↓reduceIte, hνk]
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' hts, ← hs, ← ht]
        omega
      · simp only [hi1, hi2, ↓reduceIte]
        by_cases hile : i ≤ k
        · have hνi : ν.mult i = μ.mult i / q ^ t := by rw [ofPowMults_mult]; simp [b, hile, hi2]
          rw [hνi, Nat.mul_div_cancel' (hdvd_all i)]
        · have hgt : μ.maxExp < i := by omega
          have hgtν : ν.maxExp < i := by omega
          rw [mult_eq_zero_of_gt_maxExp hm ν hgtν, mul_zero,
            mult_eq_zero_of_gt_maxExp hm μ hgt]

/-- Any nonempty `(R, M)` operator sequence applied to `(1)_m` has size strictly greater than
`1`. -/
theorem one_lt_size_of_applyRM_cons {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (op : RMOp)
    (ops : List RMOp) : 1 < (applyRM hm hq (op :: ops) (trivial m q)).size := by
  have hpos := (applyRM hm hq ops (trivial m q)).size_pos
  cases op with
  | R => rw [applyRM_cons_R, raise_size]; nlinarith
  | M =>
    rw [applyRM_cons_M]
    have hadd := migrate_size_add hm (applyRM hm hq ops (trivial m q))
    have hpow : m ^ (applyRM hm hq ops (trivial m q)).maxExp <
        m ^ ((applyRM hm hq ops (trivial m q)).maxExp + 1) :=
      Nat.pow_lt_pow_right (by omega : 1 < m) (Nat.lt_succ_self _)
    omega

/-- Uniqueness of `(R, M)` generating sequences from `(1)_m`. -/
theorem applyRM_trivial_inj {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) {ops₁ ops₂ : List RMOp}
    (h : applyRM hm hq ops₁ (trivial m q) = applyRM hm hq ops₂ (trivial m q)) :
    ops₁ = ops₂ := by
  induction ops₁ generalizing ops₂ with
  | nil =>
    cases ops₂ with
    | nil => rfl
    | cons op ops₂ =>
      exfalso
      have hsz := congrArg size h
      have hlt := one_lt_size_of_applyRM_cons hm hq op ops₂
      rw [applyRM_nil, size_trivial] at hsz
      omega
  | cons op₁ ops₁ ih =>
    cases ops₂ with
    | nil =>
      exfalso
      have hsz := congrArg size h
      have hlt := one_lt_size_of_applyRM_cons hm hq op₁ ops₁
      rw [applyRM_nil, size_trivial] at hsz
      omega
    | cons op₂ ops₂ =>
      cases op₁ <;> cases op₂
      · simp only [applyRM_cons_R] at h
        exact congrArg (.R :: ·) (ih (raise_injective hm hq h))
      · exfalso
        have htop := congrArg (fun ν ↦ ν.mult ν.maxExp) h
        simp only [applyRM_cons_R, applyRM_cons_M, raise_maxExp, raise_mult, migrate_maxExp,
          migrate_mult_succ] at htop
        have hle := Nat.le_of_dvd Nat.one_pos ⟨_, htop.symm⟩
        omega
      · exfalso
        have htop := congrArg (fun ν ↦ ν.mult ν.maxExp) h
        simp only [applyRM_cons_R, applyRM_cons_M, raise_maxExp, raise_mult, migrate_maxExp,
          migrate_mult_succ] at htop
        have hle := Nat.le_of_dvd Nat.one_pos ⟨_, htop⟩
        omega
      · simp only [applyRM_cons_M] at h
        exact congrArg (.M :: ·) (ih (migrate_injective hm h))

/-- Every conjugate `(m, q)`-ary partition is generated by a unique sequence of `R` and `M`
operators applied to `(1)_m`. -/
theorem applyRM_trivial_unique {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    ∃! ops : List RMOp, applyRM hm hq ops (trivial m q) = μ := by
  obtain ⟨ops, hops⟩ := exists_ops_of_maxExp hm hq μ.maxExp μ rfl
  exact ⟨ops, hops, fun ops' hops' ↦ applyRM_trivial_inj hm hq (hops'.trans hops.symm)⟩

/-- Uniqueness of `(S, J)` generating sequences from `(1)_m`. -/
theorem applySJ_trivial_inj {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) {ops₁ ops₂ : List SJOp}
    (h : applySJ hm hq ops₁ (trivial m q) = applySJ hm hq ops₂ (trivial m q)) :
    ops₁ = ops₂ := by
  have hconj := congrArg conjugate h
  rw [conjugate_applySJ_eq_applyRM, conjugate_applySJ_eq_applyRM, conjugate_trivial] at hconj
  exact List.map_injective_iff.mpr (fun _ _ hab ↦ by simpa using congrArg rmToSJ hab)
    (applyRM_trivial_inj hq hm hconj)

/-- Every conjugate `(m, q)`-ary partition is generated by a unique sequence of `S` and `J`
operators applied to `(1)_m`. -/
theorem applySJ_trivial_unique {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    ∃! ops : List SJOp, applySJ hm hq ops (trivial m q) = μ := by
  obtain ⟨ops, hops, _⟩ := applyRM_trivial_unique hq hm μ.conjugate
  have hconj : (applyRM hq hm ops (trivial q m)).conjugate = μ := by rw [hops, conjugate_conjugate]
  rw [conjugate_applyRM_eq_applySJ, conjugate_trivial] at hconj
  exact ⟨ops.map rmToSJ, hconj, fun ops' hops' ↦ applySJ_trivial_inj hm hq (hops'.trans hconj.symm)⟩

/-- The unique `(R, M)` generating sequence of `μ` starting from `(1)_m`. -/
noncomputable def genSeq {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    List RMOp :=
  (applyRM_trivial_unique hm hq μ).choose

/-- Applying `genSeq hm hq μ` to `(1)_m` recovers `μ`. -/
@[simp]
theorem applyRM_genSeq {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    applyRM hm hq (genSeq hm hq μ) (trivial m q) = μ :=
  (applyRM_trivial_unique hm hq μ).choose_spec.1

/-- Any `(R, M)` list generating `μ` from `(1)_m` equals `genSeq hm hq μ`. -/
theorem genSeq_eq_of_applyRM {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) {ops : List RMOp}
    {μ : ConjAryPartition m q} (h : applyRM hm hq ops (trivial m q) = μ) :
    genSeq hm hq μ = ops :=
  ((applyRM_trivial_unique hm hq μ).choose_spec.2 ops h).symm

@[simp]
theorem genSeq_applyRM {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    genSeq hm hq (applyRM hm hq ops (trivial m q)) = ops :=
  genSeq_eq_of_applyRM hm hq rfl

@[simp]
theorem genSeq_trivial {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) :
    genSeq hm hq (trivial m q) = [] :=
  genSeq_eq_of_applyRM hm hq (applyRM_nil hm hq _)

@[simp]
theorem genSeq_raise {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    genSeq hm hq (raise hm hq μ) = .R :: genSeq hm hq μ :=
  genSeq_eq_of_applyRM hm hq (by simp)

@[simp]
theorem genSeq_migrate {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    genSeq hm hq (migrate hm μ) = .M :: genSeq hm hq μ :=
  genSeq_eq_of_applyRM hm hq (by simp)

@[simp]
theorem genSeq_shift {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    genSeq hm hq (shift hm μ) = genSeq hm hq μ ++ [.M] :=
  genSeq_eq_of_applyRM hm hq (by rw [← shift_applyRM_trivial, applyRM_genSeq])

@[simp]
theorem genSeq_jump {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    genSeq hm hq (jump hm hq μ) = genSeq hm hq μ ++ [.R] :=
  genSeq_eq_of_applyRM hm hq (by rw [← jump_applyRM_trivial, applyRM_genSeq])

@[simp]
theorem genSeq_conjugate {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (μ : ConjAryPartition m q) :
    genSeq hq hm μ.conjugate = (genSeq hm hq μ).reverse.map RMOp.swap :=
  genSeq_eq_of_applyRM hq hm (by rw [← conjugate_applyRM_trivial, applyRM_genSeq])

end RepresentationTheorem

section ExamplesAndCounts

/-- For `(m, q) = (5, 3)`, `M^2 R (1)_5 = (1, 0, 2)_5` and `R^3 (1)_5 = (27)_5` are distinct
conjugate `(5, 3)`-ary partitions of `27`. -/
theorem example_5_3_tree_27 :
    let μ₁ := applyRM (m := 5) (q := 3) (by omega) (by omega) [.M, .M, .R] (trivial 5 3)
    let μ₂ := applyRM (m := 5) (q := 3) (by omega) (by omega) [.R, .R, .R] (trivial 5 3)
    μ₁.size = 27 ∧ μ₂.size = 27 ∧ μ₁ ≠ μ₂ ∧
      (∀ i, μ₁.mult i = match i with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 0) ∧
      (∀ i, μ₂.mult i = if i = 0 then 27 else 0) := by
  dsimp only
  let μ₀ := applyRM (m := 5) (q := 3) (by omega) (by omega) [.R] (trivial 5 3)
  let μMR := applyRM (m := 5) (q := 3) (by omega) (by omega) [.M, .R] (trivial 5 3)
  let μ₁ := applyRM (m := 5) (q := 3) (by omega) (by omega) [.M, .M, .R] (trivial 5 3)
  let μ₂ := applyRM (m := 5) (q := 3) (by omega) (by omega) [.R, .R, .R] (trivial 5 3)
  have hmax0 : μ₀.maxExp = 0 := by simp [μ₀, maxExp_trivial]
  have hmaxMR : μMR.maxExp = 1 := by simp [μMR, maxExp_trivial]
  have hmax1 : μ₁.maxExp = 2 := by simp [μ₁, maxExp_trivial]
  have hmult0 : ∀ i, μ₀.mult i = if i = 0 then 3 else 0 := by
    intro i
    change (raise (m := 5) (q := 3) (by omega) (by omega) (trivial 5 3)).mult i = _
    rw [raise_mult, mult_trivial (m := 5) (q := 3) (by omega) i]
    split_ifs <;> rfl
  have hmultMR : ∀ i, μMR.mult i = match i with | 0 => 2 | 1 => 1 | _ => 0 := by
    intro i
    change (migrate (m := 5) (q := 3) (by omega) μ₀).mult i = _
    rw [migrate_mult, hmax0]
    rcases i with _ | _ | i
    · simp [hmult0]
    · simp
    · have h0 : μ₀.mult (i + 2) = 0 := by rw [hmult0]; simp
      simp only [show i + 2 ≠ 0 + 1 by omega, show i + 2 ≠ 0 by omega, ↓reduceIte]
      exact h0
  have hμ₁_mult : ∀ i, μ₁.mult i = match i with | 0 => 2 | 1 => 0 | 2 => 1 | _ => 0 := by
    intro i
    change (migrate (m := 5) (q := 3) (by omega) μMR).mult i = _
    rw [migrate_mult, hmaxMR]
    rcases i with _ | _ | _ | i
    · have h0 : μMR.mult 0 = 2 := hmultMR 0; simp [h0]
    · have h1 : μMR.mult 1 = 1 := hmultMR 1; simp [h1]
    · simp
    · have hi : μMR.mult (i + 3) = 0 := hmultMR (i + 3)
      simp only [show i + 3 ≠ 1 + 1 by omega, show i + 3 ≠ 1 by omega, ↓reduceIte]
      exact hi
  have hμ₂_mult : ∀ i, μ₂.mult i = if i = 0 then 27 else 0 := by
    intro i
    simp [μ₂, mult_trivial (m := 5) (q := 3) (by omega) i]
  have hsz1 : μ₁.size = 27 := by
    rw [← sum_mult_mul_pow (by omega) μ₁, hmax1]
    simp [Finset.sum_range_succ, hμ₁_mult]
  have hsz2 : μ₂.size = 27 := by simp [μ₂]
  have hne : μ₁ ≠ μ₂ := fun heq ↦ by
    have hinj := applyRM_trivial_inj (m := 5) (q := 3) (by omega) (by omega) heq
    simp at hinj
  exact ⟨hsz1, hsz2, hne, hμ₁_mult, hμ₂_mult⟩

/-- The number of `M` operators in the generating sequence of `μ` equals `μ.maxExp`. -/
theorem count_M_eq_maxExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp)
    (μ : ConjAryPartition m q) (h : applyRM hm hq ops (trivial m q) = μ) :
    ops.count .M = μ.maxExp := by
  rw [← h, applyRM_maxExp, maxExp_trivial hm, zero_add]

/-- The number of `R` operators in the generating sequence of `μ` equals
`μ.totalMultExp hq`. -/
theorem count_R_eq_totalMultExp {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp)
    (μ : ConjAryPartition m q) (h : applyRM hm hq ops (trivial m q) = μ) :
    ops.count .R = μ.totalMultExp hq := by
  rw [← h, applyRM_totalMultExp, totalMultExp_trivial hq, zero_add]

end ExamplesAndCounts

end Papers.arxiv_2609_08799.ConjAryPartition
