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

public import Papers.arxiv_2609_08799.CharPolyBlocks

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Self-Conjugate Square CMPs, `(MR)^m`, and the `(MJ, RS)` Calculus Lemma

This file formalizes the opening of Section 5 through Lemma 5.1 of Dietz, Flowers, and Lockard
(2026), *A study of m-ary partitions whose conjugates are q-ary* (`arXiv:2609.08799`), covering
square self-conjugate CMPs `R^k M^k (1)_m`, Family 1 `(MR)^m (1)_m`, and the `(MJ, RS, MJRS)`
characteristic-polynomial calculus lemma.

## Main declarations

- `Papers.arxiv_2609_08799.ConjAryPartition.eq_conjugate_of_reverse_map_swap`,
  `Papers.arxiv_2609_08799.ConjAryPartition.size_of_eval_eq`: shared palindrome self-conjugacy
  and diagonal polynomial-evaluation helpers.
- `Papers.arxiv_2609_08799.ConjAryPartition.IsSquareCMP`,
  `Papers.arxiv_2609_08799.ConjAryPartition.square_selfConj_eq`,
  `Papers.arxiv_2609_08799.ConjAryPartition.selfConjugate_rect_iff`,
  `Papers.arxiv_2609_08799.ConjAryPartition.mr_pow_m_selfConj`: square self-conjugate CMPs
  `R^k M^k (1)_m` and `(MR)^m (1)_m`.
- `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_MJ`,
  `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_RS`,
  `Papers.arxiv_2609_08799.ConjAryPartition.charPoly_MJRS`,
  `Papers.arxiv_2609_08799.ConjAryPartition.calcLemma_MJ`,
  `Papers.arxiv_2609_08799.ConjAryPartition.calcLemma_RS`,
  `Papers.arxiv_2609_08799.ConjAryPartition.calcLemma_MJRS`: operator and polynomial calculus
  rules (Lemma 5.1).

## Source correspondence

- Introductory square & `(MR)^m` remarks (lines 803–804): `IsSquareCMP`,
  `selfConjugate_rect_iff`, `square_selfConj_eq`, `mr_pow_m_selfConj`.
- Lemma 5.1 (`\label{calclemma}`, lines 807–817): `applyRM_MJ`, `applyRM_RS`, `applyRM_MJRS`,
  `charPoly_MJ`, `charPoly_RS`, `charPoly_MJRS`, `calcLemma_MJ`, `calcLemma_RS`, `calcLemma_MJRS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_08799.ConjAryPartition

section Helpers

/-- Any `(R, M)` operator sequence invariant under reversal followed by `RMOp.swap` generates a
self-conjugate CMP from `(1)_m`. -/
theorem eq_conjugate_of_reverse_map_swap {m : ℕ} (hm : 2 ≤ m) {ops : List RMOp}
    (h : ops.reverse.map RMOp.swap = ops) :
    applyRM hm hm ops (trivial m m) = (applyRM hm hm ops (trivial m m)).conjugate := by
  rw [conjugate_applyRM_trivial, h]

private lemma count_M_replicate_R' (t : ℕ) : (List.replicate t RMOp.R).count .M = 0 := by
  rw [List.count_replicate]; rfl

private lemma count_M_replicate_M' (s : ℕ) : (List.replicate s RMOp.M).count .M = s := by
  rw [List.count_replicate]; rfl

/-- If `χ(ops)` evaluates at `(m, m)` to `m ^ e`, then `applyRM hm hm ops (trivial m m)` has size
`m ^ e`. -/
theorem size_of_eval_eq {m : ℕ} (hm : 2 ≤ m) (ops : List RMOp) (e : ℕ)
    (h : MvPolynomial.eval ![(m : ℤ), (m : ℤ)] (charPoly ops) = (m : ℤ) ^ e) :
    (applyRM hm hm ops (trivial m m)).size = m ^ e := by
  have hev := eval_charPoly hm hm ops
  rw [h] at hev
  exact Int.ofNat.inj (by simpa using hev.symm)

end Helpers

section SquaresAndMRPow

/-- A conjugate `(m, m)`-ary partition is **square** if it equals `R^k M^k (1)_m` for some
`k : ℕ`. -/
@[expose]
def IsSquareCMP {m : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m m) : Prop :=
  ∃ k : ℕ, μ = applyRM hm hm (List.replicate k .R ++ List.replicate k .M) (trivial m m)

/-- Definitional characterization of `IsSquareCMP`. -/
@[simp]
theorem isSquareCMP_iff {m : ℕ} (hm : 2 ≤ m) (μ : ConjAryPartition m m) :
    IsSquareCMP hm μ ↔
      ∃ k : ℕ, μ = applyRM hm hm (List.replicate k .R ++ List.replicate k .M) (trivial m m) :=
  Iff.rfl

/-- Size of a rectangular conjugate `(m, m)`-ary partition `R^t M^s (1)_m` is `m ^ (s + t)`. -/
theorem size_applyRM_replicate_R_replicate_M {m : ℕ} (hm : 2 ≤ m) (s t : ℕ) :
    (applyRM hm hm (List.replicate t .R ++ List.replicate s .M) (trivial m m)).size =
      m ^ (s + t) := by
  have hev := eval_charPoly hm hm (List.replicate t .R ++ List.replicate s .M)
  have hcp := charPoly_replicate_R_append_replicate_M t [] s
  rw [List.append_nil, charPoly_nil, mul_one] at hcp
  rw [hcp, map_mul, map_pow, map_pow, eval_mVar, eval_qVar] at hev
  have hZ : ((applyRM hm hm (List.replicate t .R ++ List.replicate s .M)
      (trivial m m)).size : ℤ) = ((m ^ (s + t) : ℕ) : ℤ) := by
    rw [← hev]; push_cast [pow_add]; rfl
  exact Int.ofNat.inj hZ

/-- A rectangular CMP `R^t M^s (1)_m` is self-conjugate if and only if `s = t`. -/
theorem selfConjugate_rect_iff {m : ℕ} (hm : 2 ≤ m) (s t : ℕ) :
    let μ := applyRM hm hm (List.replicate t .R ++ List.replicate s .M) (trivial m m)
    μ = μ.conjugate ↔ s = t := by
  dsimp only
  rw [conjugate_applyRM_trivial, List.reverse_append, List.reverse_replicate,
    List.reverse_replicate, List.map_append, List.map_replicate, List.map_replicate,
    RMOp.swap_M, RMOp.swap_R]
  constructor
  · intro h
    have hcnt := congrArg (List.count RMOp.M) (applyRM_trivial_inj hm hm h)
    simp only [List.count_append, count_M_replicate_R', count_M_replicate_M', zero_add] at hcnt
    exact hcnt
  · rintro rfl; rfl

/-- Every square partition `R^k M^k (1)_m` is a self-conjugate CMP of `m ^ (2 * k)`. -/
theorem square_selfConj_eq {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    let μ := applyRM hm hm (List.replicate k .R ++ List.replicate k .M) (trivial m m)
    μ = μ.conjugate ∧ μ.size = m ^ (2 * k) := by
  refine ⟨(selfConjugate_rect_iff hm k k).mpr rfl, ?_⟩
  rw [size_applyRM_replicate_R_replicate_M, two_mul]

/-- Any partition generated by a word starting with `M` is non-square. -/
theorem not_isSquareCMP_of_head?_eq_M {m : ℕ} (hm : 2 ≤ m) {ops : List RMOp}
    (hhead : ops.head? = some .M) :
    ¬ IsSquareCMP hm (applyRM hm hm ops (trivial m m)) := by
  rintro ⟨k, hk⟩
  have hseq := applyRM_trivial_inj hm hm hk
  cases k with
  | zero => simp [hseq] at hhead
  | succ k => simp [List.replicate_succ, hseq] at hhead

/-- Operator sequence `(M R)^k`. -/
def mrPowOps : ℕ → List RMOp
  | 0 => []
  | k + 1 => [.M, .R] ++ mrPowOps k

@[simp]
theorem mrPowOps_zero : mrPowOps 0 = [] := by rw [mrPowOps]

@[simp]
theorem mrPowOps_succ (k : ℕ) : mrPowOps (k + 1) = [.M, .R] ++ mrPowOps k := by rw [mrPowOps]

/-- Additive concatenation law `(MR)^(a + b) = (MR)^a ++ (MR)^b`. -/
theorem mrPowOps_add (a b : ℕ) : mrPowOps (a + b) = mrPowOps a ++ mrPowOps b := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, mrPowOps_succ, mrPowOps_succ, ih, List.append_assoc]

/-- Right-step expansion `(MR)^(k + 1) = (MR)^k ++ [M, R]`. -/
theorem mrPowOps_succ_right (k : ℕ) : mrPowOps (k + 1) = mrPowOps k ++ [.M, .R] := by
  rw [mrPowOps_add]; simp

@[simp]
theorem mrPowOps_count_M (k : ℕ) : (mrPowOps k).count .M = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [mrPowOps_succ, List.count_append, ih, add_comm]; rfl

@[simp]
theorem mrPowOps_count_R (k : ℕ) : (mrPowOps k).count .R = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [mrPowOps_succ, List.count_append, ih, add_comm]; rfl

theorem mrPowOps_reverse_swap (k : ℕ) : (mrPowOps k).reverse.map RMOp.swap = mrPowOps k := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [mrPowOps_succ]
    rw [List.reverse_append, List.map_append, ih, mrPowOps_succ_right]
    rfl

/-- Equivalence between `mrPowOps k` and `blocksToOps (blockList k (fun _ ↦ 1) (fun _ ↦ 1))`. -/
theorem mrPowOps_eq_blocksToOps (k : ℕ) :
    mrPowOps k = blocksToOps (blockList k (fun _ ↦ 1) (fun _ ↦ 1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [mrPowOps_succ, blockList_succ, blocksToOps_cons, ih]; simp

/-- Family 1 (`[FL21]`): `(MR)^m (1)_m` is a non-square self-conjugate CMP of `m ^ (m + 1)`. -/
theorem mr_pow_m_selfConj {m : ℕ} (hm : 2 ≤ m) :
    let μ := applyRM hm hm (mrPowOps m) (trivial m m)
    μ = μ.conjugate ∧ ¬ IsSquareCMP hm μ ∧ μ.size = m ^ (m + 1) := by
  dsimp only
  have hconj := eq_conjugate_of_reverse_map_swap hm (mrPowOps_reverse_swap m)
  have hns : ¬ IsSquareCMP hm (applyRM hm hm (mrPowOps m) (trivial m m)) := by
    apply not_isSquareCMP_of_head?_eq_M hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp
  have hev := (eval_charPoly_MRk_diag (by omega : 1 ≤ m) (m : ℤ)).2
  rw [← mrPowOps_eq_blocksToOps m] at hev
  have hsz : MvPolynomial.eval ![(m : ℤ), (m : ℤ)] (charPoly (mrPowOps m)) =
      (m : ℤ) ^ (m + 1) := by
    rw [hev, sub_self, zero_mul, add_zero, mul_comm, ← pow_succ]
  exact ⟨hconj, hns, size_of_eval_eq hm _ (m + 1) hsz⟩

end SquaresAndMRPow

section CalcLemma

/-- Operator-level equivalence for Lemma 5.1(1): applying `M` then `J` to `ops (1)_m` equals
`([.M] ++ ops ++ [.R]) (1)_m`. -/
theorem applyRM_MJ {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    migrate hm (jump hm hq (applyRM hm hq ops (trivial m q))) =
      applyRM hm hq ([.M] ++ ops ++ [.R]) (trivial m q) := by
  rw [jump_applyRM_trivial, ← applyRM_cons_M, List.append_assoc]; rfl

/-- Operator-level equivalence for Lemma 5.1(2): applying `R` then `S` to `ops (1)_m` equals
`([.R] ++ ops ++ [.M]) (1)_m`. -/
theorem applyRM_RS {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    raise hm hq (shift hm (applyRM hm hq ops (trivial m q))) =
      applyRM hm hq ([.R] ++ ops ++ [.M]) (trivial m q) := by
  rw [shift_applyRM_trivial, ← applyRM_cons_R, List.append_assoc]; rfl

/-- Operator-level equivalence for Lemma 5.1(3): applying `M J R S` to `ops (1)_m` equals
`([.M, .R] ++ ops ++ [.M, .R]) (1)_m`. -/
theorem applyRM_MJRS {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    migrate hm (jump hm hq (raise hm hq (shift hm (applyRM hm hq ops (trivial m q))))) =
      applyRM hm hq ([.M, .R] ++ ops ++ [.M, .R]) (trivial m q) := by
  rw [applyRM_RS, applyRM_MJ]
  simp [List.append_assoc]

/-- Lemma 5.1(1) (polynomial form):
`χ(M J A) = (m ^ (s + 1) - m ^ s) + (q ^ (t + 1) - q ^ t) + χ(A)` and counts increment by `1`. -/
theorem charPoly_MJ (ops : List RMOp) :
    let s := ops.count .M
    let t := ops.count .R
    charPoly ([RMOp.M] ++ ops ++ [RMOp.R]) =
      (mVar ^ (s + 1) - mVar ^ s) + (qVar ^ (t + 1) - qVar ^ t) + charPoly ops ∧
    ([RMOp.M] ++ ops ++ [RMOp.R]).count .M = s + 1 ∧
    ([RMOp.M] ++ ops ++ [RMOp.R]).count .R = t + 1 := by
  dsimp only
  have hcM : ([RMOp.M] ++ ops ++ [RMOp.R]).count .M = ops.count .M + 1 := by
    rw [List.count_append, List.count_append,
      show ([RMOp.M] : List RMOp).count .M = 1 by rfl,
      show ([RMOp.R] : List RMOp).count .M = 0 by rfl]
    omega
  have hcR : ([RMOp.M] ++ ops ++ [RMOp.R]).count .R = ops.count .R + 1 := by
    rw [List.count_append, List.count_append,
      show ([RMOp.M] : List RMOp).count .R = 0 by rfl,
      show ([RMOp.R] : List RMOp).count .R = 1 by rfl]
    omega
  refine ⟨?_, hcM, hcR⟩
  rw [List.append_assoc, List.singleton_append, charPoly_cons_M, charPoly_append_R]
  have hcM_tail : (ops ++ [RMOp.R]).count .M = ops.count .M := by
    rw [List.count_append, show ([RMOp.R] : List RMOp).count .M = 0 by rfl, add_zero]
  rw [hcM_tail]; ring

/-- Lemma 5.1(2) (polynomial form): `χ(R S A) = m * q * χ(A)` and counts increment by `1`. -/
theorem charPoly_RS (ops : List RMOp) :
    let s := ops.count .M
    let t := ops.count .R
    charPoly ([RMOp.R] ++ ops ++ [RMOp.M]) = mVar * qVar * charPoly ops ∧
    ([RMOp.R] ++ ops ++ [RMOp.M]).count .M = s + 1 ∧
    ([RMOp.R] ++ ops ++ [RMOp.M]).count .R = t + 1 := by
  dsimp only
  have hcM : ([RMOp.R] ++ ops ++ [RMOp.M]).count .M = ops.count .M + 1 := by
    rw [List.count_append, List.count_append,
      show ([RMOp.R] : List RMOp).count .M = 0 by rfl,
      show ([RMOp.M] : List RMOp).count .M = 1 by rfl]
    omega
  have hcR : ([RMOp.R] ++ ops ++ [RMOp.M]).count .R = ops.count .R + 1 := by
    rw [List.count_append, List.count_append,
      show ([RMOp.R] : List RMOp).count .R = 1 by rfl,
      show ([RMOp.M] : List RMOp).count .R = 0 by rfl]
    omega
  refine ⟨?_, hcM, hcR⟩
  simpa [pow_one] using charPoly_replicate_R_append_replicate_M 1 ops 1

/-- Lemma 5.1(3) (polynomial form):
`χ(M J R S A) = (m ^ (s + 2) - m ^ (s + 1)) + (q ^ (t + 2) - q ^ (t + 1)) + m * q * χ(A)`
and counts increment by `2`. -/
theorem charPoly_MJRS (ops : List RMOp) :
    let s := ops.count .M
    let t := ops.count .R
    charPoly ([RMOp.M, RMOp.R] ++ ops ++ [RMOp.M, RMOp.R]) =
      (mVar ^ (s + 2) - mVar ^ (s + 1)) + (qVar ^ (t + 2) - qVar ^ (t + 1)) +
        mVar * qVar * charPoly ops ∧
    ([RMOp.M, RMOp.R] ++ ops ++ [RMOp.M, RMOp.R]).count .M = s + 2 ∧
    ([RMOp.M, RMOp.R] ++ ops ++ [RMOp.M, RMOp.R]).count .R = t + 2 := by
  dsimp only
  have hwrap : ([RMOp.M, RMOp.R] ++ ops ++ [RMOp.M, RMOp.R]) =
      [RMOp.M] ++ ([RMOp.R] ++ ops ++ [RMOp.M]) ++ [RMOp.R] := by
    simp [List.append_assoc]
  obtain ⟨hMJ, hM1, hR1⟩ := charPoly_MJ ([RMOp.R] ++ ops ++ [RMOp.M])
  obtain ⟨hRS, hM2, hR2⟩ := charPoly_RS ops
  rw [hwrap, hMJ, hRS, hM2, hR2]
  refine ⟨by ring_nf, ?_, ?_⟩ <;> [rw [hM1, hM2]; rw [hR1, hR2]]

/-- Lemma 5.1(1) (partition form): characteristic polynomial and operator counts of
`migrate hm (jump hm hq μ)` for `μ = applyRM hm hq ops (trivial m q)`. -/
theorem calcLemma_MJ {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    let s := ops.count .M
    let t := ops.count .R
    let ν := migrate hm (jump hm hq (applyRM hm hq ops (trivial m q)))
    charPoly (genSeq hm hq ν) =
      (mVar ^ (s + 1) - mVar ^ s) + (qVar ^ (t + 1) - qVar ^ t) + charPoly ops ∧
    (genSeq hm hq ν).count .M = s + 1 ∧
    (genSeq hm hq ν).count .R = t + 1 := by
  dsimp only
  rw [applyRM_MJ, genSeq_applyRM]
  exact charPoly_MJ ops

/-- Lemma 5.1(2) (partition form): characteristic polynomial and operator counts of
`raise hm hq (shift hm μ)` for `μ = applyRM hm hq ops (trivial m q)`. -/
theorem calcLemma_RS {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    let s := ops.count .M
    let t := ops.count .R
    let ν := raise hm hq (shift hm (applyRM hm hq ops (trivial m q)))
    charPoly (genSeq hm hq ν) = mVar * qVar * charPoly ops ∧
    (genSeq hm hq ν).count .M = s + 1 ∧
    (genSeq hm hq ν).count .R = t + 1 := by
  dsimp only
  rw [applyRM_RS, genSeq_applyRM]
  exact charPoly_RS ops

/-- Lemma 5.1(3) (partition form): characteristic polynomial and operator counts of
`migrate hm (jump hm hq (raise hm hq (shift hm μ)))` for `μ = applyRM hm hq ops (trivial m q)`. -/
theorem calcLemma_MJRS {m q : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q) (ops : List RMOp) :
    let s := ops.count .M
    let t := ops.count .R
    let ν := migrate hm (jump hm hq (raise hm hq (shift hm (applyRM hm hq ops (trivial m q)))))
    charPoly (genSeq hm hq ν) =
      (mVar ^ (s + 2) - mVar ^ (s + 1)) + (qVar ^ (t + 2) - qVar ^ (t + 1)) +
        mVar * qVar * charPoly ops ∧
    (genSeq hm hq ν).count .M = s + 2 ∧
    (genSeq hm hq ν).count .R = t + 2 := by
  dsimp only
  rw [applyRM_MJRS, genSeq_applyRM]
  exact charPoly_MJRS ops

end CalcLemma

end Papers.arxiv_2609_08799.ConjAryPartition
