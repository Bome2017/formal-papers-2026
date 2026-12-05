module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuang-Shuang Li, Ya-Ting Xu, Xiao-Hui Yan,
   "A problem of Yang and Chen on weighted representation functions", arXiv:2609.20385,
   https://arxiv.org/abs/2609.20385v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuang-Shuang Li, Ya-Ting Xu, and Xiao-Hui Yan,
"A problem of Yang and Chen on weighted representation functions", arXiv:2609.20385 (v1),
https://arxiv.org/abs/2609.20385v1. Original paper copyright (c) 2026 Shuang-Shuang Li, Ya-Ting Xu,
and Xiao-Hui Yan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2609_20385/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary Residue Blocks and Good Core Sign Vectors

This module formalizes the residue-block partition, block cardinality asymptotics, core coefficient
decomposition, parity congruences, and second-moment lower bound on good core sign vectors from
Section 2 and Section 3 of Shuang-Shuang Li, Ya-Ting Xu, and Xiao-Hui Yan,
*"A problem of Yang and Chen on weighted representation functions"* (`arXiv:2609.20385v1`).

Given a weight `k > 1` and threshold `T`, each residue class `0 ≤ s < k` has a unique boundary
representative `n_s ∈ [T, T + k - 1]` with `n_s ≡ s (mod k)`, quotient `q_s = (n_s - s) / k`,
maximum quotient `Q = max_{0 ≤ s < k} q_s`, and disjoint residue block
`P_s = {x : Q < x ≤ n_s, x ≡ s (mod k)}` of cardinality `M_s = |P_s|`. Removing `⋃_{s < k} P_s`
from `[0, T + k - 1]` leaves the core interval `C = [0, Q]`, on which the boundary equations
decompose with coefficients `a_{s, x} ∈ {0, 1, 2}` and at least half of all `±1`-assignments on `C`
satisfy `|∑_{x ∈ C} a_{s, x} ε_x| ≤ 4 √(k T)` simultaneously for all `0 ≤ s < k`.

## Main declarations

- `NumberTheory.boundaryRep`, `NumberTheory.existsUnique_boundaryRep`,
  `NumberTheory.image_boundaryRep_eq_Icc`: unique boundary representatives `n_s ∈ [T, T + k - 1]`
  with `n_s % k = s`.
- `NumberTheory.boundaryQuot`, `NumberTheory.maxBoundaryQuot`,
  `NumberTheory.maxBoundaryQuot_eq_div`: boundary quotients `q_s = (n_s - s) / k` and maximum
  quotient `Q = (T + k - 1) / k`.
- `NumberTheory.residueBlock`, `NumberTheory.pairwiseDisjoint_residueBlock`,
  `NumberTheory.residueBlockCard`: pairwise disjoint residue blocks `P_s` and their cardinalities
  `M_s`.
- `NumberTheory.abs_residueBlockCard_sub_le`, `NumberTheory.isBigO_residueBlockCard_sub`: explicit
  uniform error bound `|M_s - ((k - 1) / k^2) T| ≤ 3` and asymptotic estimate
  `M_s = ((k - 1) / k^2) T + O_k(1)`.
- `NumberTheory.coreSet`, `NumberTheory.coreSet_eq_Icc_maxBoundaryQuot`,
  `NumberTheory.card_coreSet_add_sum_residueBlockCard`: core set
  `C = [0, T + k - 1] \ ⋃_{s < k} P_s` and partition identity `|C| + ∑_{s < k} M_s = T + k`.
- `NumberTheory.coreCoeff`, `NumberTheory.sum_boundaryQuot_eq_coreSet_add_residueBlock`,
  `NumberTheory.sum_coreCoeff_add_residueBlockCard`,
  `NumberTheory.two_mul_sub_sum_coreCoeff_modEq`: core coefficients `a_{s, x}`, boundary sum
  decomposition, coefficient sum identity `∑_{x ∈ C} a_{s, x} + M_s = 2 (q_s + 1)`, and parity
  congruence `2 c - ∑_{x ∈ C} a_{s, x} ε_x ≡ M_s (mod 2)`.
- `NumberTheory.goodCoreSignSet`, `NumberTheory.two_pow_pred_le_ncard_goodCoreSignSet`: set of good
  core sign vectors and the second-moment lower bound `|goodCoreSignSet k T| ≥ 2^{|C| - 1}`.

## Source correspondence

- `\label{lem:blocks}` (`\eqref{eq:Ms}`): `NumberTheory.abs_residueBlockCard_sub_le`,
  `NumberTheory.isBigO_residueBlockCard_sub`.
- `\eqref{eq:C}`: `NumberTheory.coreSet`, `NumberTheory.coreSet_eq_Icc_maxBoundaryQuot`,
  `NumberTheory.card_coreSet_add_sum_residueBlockCard`.
- `\eqref{eq:boundaryeq}`: `NumberTheory.coreCoeff`,
  `NumberTheory.sum_boundaryQuot_eq_coreSet_add_residueBlock`.
- `\label{lem:goodcore}`: `NumberTheory.goodCoreSignSet`,
  `NumberTheory.two_pow_pred_le_ncard_goodCoreSignSet`.
- `\eqref{eq:parity}`: `NumberTheory.sum_coreCoeff_add_residueBlockCard`,
  `NumberTheory.two_mul_sub_sum_coreCoeff_modEq`.

## Formalization Notes

None.
-/

open scoped Asymptotics

@[expose] public section

namespace NumberTheory

/-! ### Boundary representatives, quotients, and residue blocks -/

/-- The unique integer in `[T, T + k - 1]` congruent to `s` modulo `k` (when `1 < k` and `s < k`),
defined explicitly as `T + (s + k - T % k) % k`. -/
def boundaryRep (k T s : ℕ) : ℕ := T + (s + k - T % k) % k

/-- Explicit formula for `boundaryRep`. -/
theorem boundaryRep_def (k T s : ℕ) :
    boundaryRep k T s = T + (s + k - T % k) % k := rfl

/-- For `1 < k`, `boundaryRep k T s` lies in the interval `[T, T + k - 1]`. -/
theorem boundaryRep_mem_Icc {k T s : ℕ} (hk : 1 < k) :
    boundaryRep k T s ∈ Finset.Icc T (T + k - 1) := by
  rw [Finset.mem_Icc, boundaryRep_def]
  have hmod : (s + k - T % k) % k < k := Nat.mod_lt _ (by omega)
  omega

@[simp, grind =]
theorem boundaryRep_mod {k s : ℕ} (T : ℕ) (hs : s < k) :
    boundaryRep k T s % k = s := by
  have hTk : T % k < k := Nat.mod_lt T (by omega)
  have h1 : boundaryRep k T s ≡ s + k [MOD k] := by
    rw [boundaryRep_def]
    calc T + (s + k - T % k) % k
      _ ≡ T % k + (s + k - T % k) [MOD k] :=
          Nat.ModEq.add (Nat.mod_modEq T k).symm (Nat.mod_modEq _ k)
      _ = s + k := by omega
  rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_eq_of_lt hs] at h1
  exact h1

/-- Any integer `n ∈ [T, T + k - 1]` satisfying `n % k = s` (with `s < k`) equals
`boundaryRep k T s`. -/
theorem eq_boundaryRep_of_mem_Icc_mod {k T s n : ℕ} (hs : s < k)
    (hn : n ∈ Finset.Icc T (T + k - 1)) (hmod : n % k = s) :
    n = boundaryRep k T s := by
  rw [Finset.mem_Icc] at hn
  have hb_mod : boundaryRep k T s % k = s := boundaryRep_mod T hs
  have hlt : (s + k - T % k) % k < k := Nat.mod_lt _ (by omega)
  have hb_le : T ≤ boundaryRep k T s ∧ boundaryRep k T s ≤ T + k - 1 := by
    rw [boundaryRep_def]; omega
  set m := boundaryRep k T s
  have hdiv1 := Nat.div_add_mod n k
  have hdiv2 := Nat.div_add_mod m k
  rw [hmod] at hdiv1
  rw [hb_mod] at hdiv2
  rcases lt_trichotomy (n / k) (m / k) with hltq | heqq | hgtq
  · have hmul : k * (n / k) + k ≤ k * (m / k) := by
      have := Nat.mul_le_mul_left k hltq
      linarith
    omega
  · rw [heqq] at hdiv1
    omega
  · have hmul : k * (m / k) + k ≤ k * (n / k) := by
      have := Nat.mul_le_mul_left k hgtq
      linarith
    omega

/-- For `1 < k` and `s < k`, there is a unique integer `n ∈ [T, T + k - 1]` with `n % k = s`. -/
theorem existsUnique_boundaryRep {k T s : ℕ} (hk : 1 < k) (hs : s < k) :
    ∃! n, n ∈ Finset.Icc T (T + k - 1) ∧ n % k = s :=
  ⟨boundaryRep k T s, ⟨boundaryRep_mem_Icc hk, boundaryRep_mod T hs⟩,
    fun _ ⟨hn, hmod⟩ ↦ eq_boundaryRep_of_mem_Icc_mod hs hn hmod⟩

/-- As `s` ranges over `0, …, k - 1`, `boundaryRep k T s` sweeps out `[T, T + k - 1]`. -/
theorem image_boundaryRep_eq_Icc {k T : ℕ} (hk : 1 < k) :
    (Finset.range k).image (boundaryRep k T) = Finset.Icc T (T + k - 1) := by
  ext n
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨s, _, rfl⟩
    exact boundaryRep_mem_Icc hk
  · intro hn
    have hlt : n % k < k := Nat.mod_lt n (by omega)
    exact ⟨n % k, hlt, (eq_boundaryRep_of_mem_Icc_mod hlt hn rfl).symm⟩

/-- The quotient `q_s = (n_s - s) / k` associated with the boundary representative `n_s`. -/
def boundaryQuot (k T s : ℕ) : ℕ := (boundaryRep k T s - s) / k

/-- Explicit formula for `boundaryQuot`. -/
theorem boundaryQuot_def (k T s : ℕ) :
    boundaryQuot k T s = (boundaryRep k T s - s) / k := rfl

/-- For `s < k`, the residue `s` does not exceed its boundary representative `boundaryRep k T s`. -/
theorem le_boundaryRep {k T s : ℕ} (hs : s < k) :
    s ≤ boundaryRep k T s := by
  have h := Nat.mod_le (boundaryRep k T s) k
  rwa [boundaryRep_mod T hs] at h

@[simp, grind =]
theorem boundaryQuot_eq_div {k T s : ℕ} (hs : s < k) :
    boundaryQuot k T s = boundaryRep k T s / k := by
  rw [boundaryQuot_def]
  have hdiv := Nat.div_add_mod (boundaryRep k T s) k
  rw [boundaryRep_mod T hs] at hdiv
  have hsub : boundaryRep k T s - s = k * (boundaryRep k T s / k) := by omega
  rw [hsub, Nat.mul_div_right _ (by omega)]

/-- Euclidean division identity `k * q_s + s = n_s` for `s < k`. -/
theorem mul_boundaryQuot_add {k T s : ℕ} (hs : s < k) :
    k * boundaryQuot k T s + s = boundaryRep k T s := by
  rw [boundaryQuot_eq_div hs]
  have hdiv := Nat.div_add_mod (boundaryRep k T s) k
  rwa [boundaryRep_mod T hs] at hdiv

/-- The maximum boundary quotient `Q = max_{0 ≤ s < k} q_s`. -/
def maxBoundaryQuot (k T : ℕ) : ℕ := (Finset.range k).sup (boundaryQuot k T)

/-- Explicit formula for `maxBoundaryQuot`. -/
theorem maxBoundaryQuot_def (k T : ℕ) :
    maxBoundaryQuot k T = (Finset.range k).sup (boundaryQuot k T) := rfl

/-- Every boundary quotient `q_s` with `s < k` is bounded above by `maxBoundaryQuot k T`. -/
theorem boundaryQuot_le_maxBoundaryQuot {k T s : ℕ} (hs : s < k) :
    boundaryQuot k T s ≤ maxBoundaryQuot k T := by
  rw [maxBoundaryQuot_def]
  exact Finset.le_sup (f := boundaryQuot k T) (Finset.mem_range.mpr hs)

/-- For `1 < k`, some residue `s < k` attains `maxBoundaryQuot k T`. -/
theorem exists_boundaryQuot_eq_maxBoundaryQuot {k : ℕ} (hk : 1 < k) (T : ℕ) :
    ∃ s < k, boundaryQuot k T s = maxBoundaryQuot k T := by
  rw [maxBoundaryQuot_def]
  have hne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range k) hne (boundaryQuot k T)
  exact ⟨s, Finset.mem_range.mp hs, hsup.symm⟩

/-- For `1 < k`, the maximum boundary quotient `Q` equals `(T + k - 1) / k`. -/
theorem maxBoundaryQuot_eq_div {k T : ℕ} (hk : 1 < k) :
    maxBoundaryQuot k T = (T + k - 1) / k := by
  apply le_antisymm
  · rw [maxBoundaryQuot_def, Finset.sup_le_iff]
    intro s hs
    rw [Finset.mem_range] at hs
    rw [boundaryQuot_eq_div hs]
    exact Nat.div_le_div_right (Finset.mem_Icc.mp (boundaryRep_mem_Icc hk)).2
  · have hs0 : (T + k - 1) % k < k := Nat.mod_lt _ (by omega)
    have hmem : T + k - 1 ∈ Finset.Icc T (T + k - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hrep : T + k - 1 = boundaryRep k T ((T + k - 1) % k) :=
      eq_boundaryRep_of_mem_Icc_mod hs0 hmem rfl
    calc (T + k - 1) / k = boundaryRep k T ((T + k - 1) % k) / k := by rw [← hrep]
      _ = boundaryQuot k T ((T + k - 1) % k) := (boundaryQuot_eq_div hs0).symm
      _ ≤ maxBoundaryQuot k T := boundaryQuot_le_maxBoundaryQuot hs0

/-- The residue block `P_s = {x : Q < x ≤ n_s, x % k = s}` above the core threshold `Q`. -/
def residueBlock (k T s : ℕ) : Finset ℕ :=
  (Finset.Ioc (maxBoundaryQuot k T) (boundaryRep k T s)).filter (fun x ↦ x % k = s)

/-- Explicit formula for `residueBlock`. -/
theorem residueBlock_def (k T s : ℕ) :
    residueBlock k T s =
      (Finset.Ioc (maxBoundaryQuot k T) (boundaryRep k T s)).filter (fun x ↦ x % k = s) := rfl

@[simp, grind =]
theorem mem_residueBlock_iff {k T s x : ℕ} :
    x ∈ residueBlock k T s ↔
      maxBoundaryQuot k T < x ∧ x ≤ boundaryRep k T s ∧ x % k = s := by
  rw [residueBlock_def, Finset.mem_filter, Finset.mem_Ioc, and_assoc]

/-- The residue blocks `P_0, …, P_{k - 1}` are pairwise disjoint because their elements lie in
distinct residue classes modulo `k`. -/
theorem pairwiseDisjoint_residueBlock (k T : ℕ) :
    (↑(Finset.range k) : Set ℕ).PairwiseDisjoint (residueBlock k T) := by
  intro s₁ _ s₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_residueBlock_iff] at hx₁ hx₂
  exact hne (hx₁.2.2.symm.trans hx₂.2.2)

/-- The cardinality `M_s = |P_s|` of the `s`-th residue block. -/
def residueBlockCard (k T s : ℕ) : ℕ := (residueBlock k T s).card

/-- Explicit formula for `residueBlockCard`. -/
theorem residueBlockCard_def (k T s : ℕ) :
    residueBlockCard k T s = (residueBlock k T s).card := rfl

/-! ### Asymptotics of residue block cardinalities -/

private lemma residueBlock_eq_image {k T s : ℕ} (hs : s < k) :
    residueBlock k T s =
      ((Finset.Icc 0 (boundaryQuot k T s)).filter
        (fun j ↦ maxBoundaryQuot k T < k * j + s)).image (fun j ↦ k * j + s) := by
  ext x
  simp only [mem_residueBlock_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, zero_le,
    true_and]
  constructor
  · rintro ⟨hgt, hle, hmod⟩
    have hdiv := Nat.div_add_mod x k
    rw [hmod] at hdiv
    refine ⟨x / k, ⟨?_, ?_⟩, hdiv⟩
    · rw [boundaryQuot_eq_div hs]
      exact Nat.div_le_div_right hle
    · omega
  · rintro ⟨j, ⟨hjle, hgt⟩, rfl⟩
    refine ⟨hgt, ?_, ?_⟩
    · calc k * j + s ≤ k * boundaryQuot k T s + s := by
            have := Nat.mul_le_mul_left k hjle; omega
        _ = boundaryRep k T s := mul_boundaryQuot_add hs
    · have h1 : (k * j + s) % k = s % k := Nat.mul_add_mod_self_left k j s
      rwa [Nat.mod_eq_of_lt hs] at h1

private lemma residueBlockCard_eq_sub {k T s : ℕ} (hk : 1 < k) (hs : s < k) :
    residueBlockCard k T s =
      boundaryQuot k T s + 1 - (maxBoundaryQuot k T + k - s) / k := by
  rw [residueBlockCard_def, residueBlock_eq_image hs, Finset.card_image_of_injective]
  · have hfilt : (Finset.Icc 0 (boundaryQuot k T s)).filter
        (fun j ↦ maxBoundaryQuot k T < k * j + s) =
        Finset.Icc ((maxBoundaryQuot k T + k - s) / k) (boundaryQuot k T s) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, zero_le, true_and, and_comm]
      apply and_congr_right
      intro _
      set Q := maxBoundaryQuot k T
      constructor
      · intro hgt
        rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
        omega
      · intro hle
        have hmod := Nat.div_add_mod (Q + k - s) k
        have hrmod : (Q + k - s) % k < k := Nat.mod_lt _ (by omega)
        have hkj : k * ((Q + k - s) / k) ≤ k * j := Nat.mul_le_mul_left k hle
        omega
    rw [hfilt, Nat.card_Icc]
  · intro j₁ j₂ heq
    have hpos : 0 < k := by omega
    nlinarith

/-- Uniform explicit error bound `|M_s - ((k - 1) / k^2) T| ≤ 3` for all `k > 1`, `T ≥ 1`, and
`s < k`. -/
theorem abs_residueBlockCard_sub_le {k T s : ℕ} (hk : 1 < k) (hT : 1 ≤ T) (hs : s < k) :
    |(residueBlockCard k T s : ℝ) - ((k : ℝ) - 1) / (k : ℝ) ^ 2 * (T : ℝ)| ≤ 3 := by
  have hm := residueBlockCard_eq_sub (T := T) hk hs
  set q := boundaryQuot k T s
  set Q := maxBoundaryQuot k T
  set r := (Q + k - s) / k
  have hQ_eq : Q = (T + k - 1) / k := maxBoundaryQuot_eq_div hk
  have hQ_div : k * Q + (T + k - 1) % k = T + k - 1 := by
    rw [hQ_eq]
    exact Nat.div_add_mod (T + k - 1) k
  have hQ_mod : (T + k - 1) % k < k := Nat.mod_lt _ (by omega)
  have hr_div : k * r + (Q + k - s) % k = Q + k - s := Nat.div_add_mod (Q + k - s) k
  have hr_mod : (Q + k - s) % k < k := Nat.mod_lt _ (by omega)
  have hrep := Finset.mem_Icc.mp (boundaryRep_mem_Icc (T := T) (s := s) hk)
  have hq_mul : k * q + s = boundaryRep k T s := mul_boundaryQuot_add hs
  have hq_bounds : T ≤ k * q + s ∧ k * q + s ≤ T + k - 1 := by
    rw [hq_mul]
    exact hrep
  have hr_le : r ≤ q + 1 := by
    have hQ_pos : 1 ≤ Q := by
      rw [hQ_eq]
      exact Nat.div_pos (by omega) (by omega)
    have hQ_le_kQ : Q + 1 ≤ k * Q := by
      have : 2 * Q ≤ k * Q := Nat.mul_le_mul_right Q hk
      omega
    have hkr_lt : k * r < k * (q + 2) := by
      have hk2 : k * (q + 2) = k * q + k + k := by ring
      omega
    exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left (by omega : 0 < k)).mp hkr_lt)
  have hm_cast : (residueBlockCard k T s : ℝ) = (q : ℝ) + 1 - (r : ℝ) := by
    rw [hm, Nat.cast_sub hr_le, Nat.cast_add, Nat.cast_one]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
  have hkq_lo : (T : ℝ) - s ≤ (k : ℝ) * q := by
    have : (T : ℝ) ≤ (k : ℝ) * q + s := by exact_mod_cast hq_bounds.1
    linarith
  have hkq_hi : (k : ℝ) * q ≤ (T : ℝ) + k - 1 - s := by
    have : k * q + s + 1 ≤ T + k := by omega
    have : (k : ℝ) * q + s + 1 ≤ (T : ℝ) + k := by exact_mod_cast this
    linarith
  have hkQ_lo : (T : ℝ) ≤ (k : ℝ) * Q := by
    have : T ≤ k * Q := by omega
    exact_mod_cast this
  have hkQ_hi : (k : ℝ) * Q ≤ (T : ℝ) + k - 1 := by
    have : k * Q + 1 ≤ T + k := by omega
    have : (k : ℝ) * Q + 1 ≤ (T : ℝ) + k := by exact_mod_cast this
    linarith
  have hkr_lo : (Q : ℝ) + 1 - s ≤ (k : ℝ) * r := by
    have : Q + 1 ≤ k * r + s := by omega
    have : (Q : ℝ) + 1 ≤ (k : ℝ) * r + s := by exact_mod_cast this
    linarith
  have hkr_hi : (k : ℝ) * r ≤ (Q : ℝ) + k - s := by
    have : k * r + s ≤ Q + k := by omega
    have : (k : ℝ) * r + s ≤ (Q : ℝ) + k := by exact_mod_cast this
    linarith
  have hs_lo : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hs_hi : (s : ℝ) + 1 ≤ k := by exact_mod_cast hs
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hexp : ((residueBlockCard k T s : ℝ) -
      ((k : ℝ) - 1) / (k : ℝ) ^ 2 * (T : ℝ)) * (k : ℝ) ^ 2 =
      (k : ℝ) * ((k : ℝ) * q) + (k : ℝ) ^ 2 - (k : ℝ) * ((k : ℝ) * r) -
        ((k : ℝ) - 1) * T := by
    rw [hm_cast]
    field_simp [hk_pos.ne']
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_right ?_ hk2_pos
    rw [hexp]
    nlinarith
  · refine le_of_mul_le_mul_right ?_ hk2_pos
    rw [hexp]
    nlinarith

/-- For fixed `k > 1` and `0 ≤ s < k`, the residue block cardinality satisfies
`M_s = ((k - 1) / k^2) T + O_k(1)` as `T → ∞`. -/
theorem isBigO_residueBlockCard_sub {k s : ℕ} (hk : 1 < k) (hs : s < k) :
    (fun T : ℕ ↦ (residueBlockCard k T s : ℝ) -
      ((k : ℝ) - 1) / (k : ℝ) ^ 2 * (T : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨3, Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩⟩
  simp only [Real.norm_eq_abs, norm_one, mul_one]
  exact abs_residueBlockCard_sub_le hk hT hs

/-! ### Core set, core coefficients, and parity congruences -/

/-- The core set `C = {0, …, T + k - 1} \ ⋃_{s = 0}^{k - 1} P_s` of indices below the residue
blocks. -/
def coreSet (k T : ℕ) : Finset ℕ :=
  Finset.Icc 0 (T + k - 1) \ (Finset.range k).biUnion (residueBlock k T)

/-- Explicit formula for `coreSet`. -/
theorem coreSet_def (k T : ℕ) :
    coreSet k T = Finset.Icc 0 (T + k - 1) \ (Finset.range k).biUnion (residueBlock k T) := rfl

private lemma biUnion_residueBlock_eq_Ioc {k T : ℕ} (hk : 1 < k) :
    (Finset.range k).biUnion (residueBlock k T) =
      Finset.Ioc (maxBoundaryQuot k T) (T + k - 1) := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_residueBlock_iff, Finset.mem_Ioc]
  constructor
  · rintro ⟨s, _, hgt, hle, _⟩
    exact ⟨hgt, hle.trans (Finset.mem_Icc.mp (boundaryRep_mem_Icc hk)).2⟩
  · rintro ⟨hgt, hle⟩
    have hs : x % k < k := Nat.mod_lt x (by omega)
    refine ⟨x % k, hs, hgt, ?_, rfl⟩
    rcases lt_or_ge x T with hltT | hgeT
    · exact hltT.le.trans (Finset.mem_Icc.mp (boundaryRep_mem_Icc hk)).1
    · have hmem : x ∈ Finset.Icc T (T + k - 1) := Finset.mem_Icc.mpr ⟨hgeT, hle⟩
      exact (eq_boundaryRep_of_mem_Icc_mod hs hmem rfl).le

/-- For `1 < k`, the core set `C` coincides with the initial interval `[0, Q]`. -/
theorem coreSet_eq_Icc_maxBoundaryQuot {k T : ℕ} (hk : 1 < k) :
    coreSet k T = Finset.Icc 0 (maxBoundaryQuot k T) := by
  rw [coreSet_def, biUnion_residueBlock_eq_Ioc hk]
  have hle : maxBoundaryQuot k T ≤ T + k - 1 := by
    rw [maxBoundaryQuot_eq_div hk]
    exact Nat.div_le_self _ _
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc, zero_le, true_and]
  omega

/-- For `1 < k`, the core set `coreSet k T` is nonempty (`1 ≤ |C|`). -/
theorem one_le_card_coreSet {k : ℕ} (hk : 1 < k) (T : ℕ) :
    1 ≤ (coreSet k T).card := by
  rw [coreSet_eq_Icc_maxBoundaryQuot hk, Nat.card_Icc]
  omega

/-- For `1 < k` and `k ≤ T`, the core cardinality satisfies `|C| ≤ 2 T`. -/
theorem card_coreSet_le_two_mul {k T : ℕ} (hk : 1 < k) (hT : k ≤ T) :
    (coreSet k T).card ≤ 2 * T := by
  rw [coreSet_eq_Icc_maxBoundaryQuot hk, Nat.card_Icc, maxBoundaryQuot_eq_div hk]
  have hdiv : (T + k - 1) / k ≤ (T + k - 1) / 2 := Nat.div_le_div_left hk (by omega)
  omega

/-- `coreSet k T` is disjoint from the union `⋃_{s < k} P_s` of all residue blocks. -/
theorem disjoint_coreSet_biUnion_residueBlock (k T : ℕ) :
    Disjoint (coreSet k T) ((Finset.range k).biUnion (residueBlock k T)) := by
  rw [coreSet_def]
  exact Finset.sdiff_disjoint

/-- For `1 < k`, `coreSet k T` and `⋃_{s < k} P_s` cover `{0, …, T + k - 1}`. -/
theorem coreSet_union_biUnion_residueBlock {k T : ℕ} (hk : 1 < k) :
    coreSet k T ∪ (Finset.range k).biUnion (residueBlock k T) = Finset.Icc 0 (T + k - 1) := by
  rw [coreSet_def, Finset.sdiff_union_of_subset]
  rw [biUnion_residueBlock_eq_Ioc hk]
  intro x hx
  rw [Finset.mem_Ioc] at hx
  rw [Finset.mem_Icc]
  omega

/-- Partition cardinality identity `|C| + ∑_{s = 0}^{k - 1} M_s = T + k` for `1 < k`. -/
theorem card_coreSet_add_sum_residueBlockCard {k T : ℕ} (hk : 1 < k) :
    (coreSet k T).card + ∑ s ∈ Finset.range k, residueBlockCard k T s = T + k := by
  have hunion := congrArg Finset.card (coreSet_union_biUnion_residueBlock (T := T) hk)
  rw [Finset.card_union_of_disjoint (disjoint_coreSet_biUnion_residueBlock k T),
    Finset.card_biUnion (pairwiseDisjoint_residueBlock k T), Nat.card_Icc] at hunion
  simp only [residueBlockCard_def]
  omega

/-- The core coefficient
`a_{s, x} = 1_{x ∈ [0, q_s]} + 1_{x ∈ {k j + s : 0 ≤ j ≤ q_s}}` in the `s`-th boundary equation. -/
def coreCoeff (k T s x : ℕ) : ℤ :=
  (if x ∈ Finset.Icc 0 (boundaryQuot k T s) then 1 else 0) +
    (if x ∈ (Finset.Icc 0 (boundaryQuot k T s)).image (fun j ↦ k * j + s) then 1 else 0)

/-- Explicit formula for `coreCoeff`. -/
theorem coreCoeff_def (k T s x : ℕ) :
    coreCoeff k T s x =
      (if x ∈ Finset.Icc 0 (boundaryQuot k T s) then 1 else 0) +
        (if x ∈ (Finset.Icc 0 (boundaryQuot k T s)).image (fun j ↦ k * j + s) then 1 else 0) :=
  rfl

/-- Every core coefficient `a_{s, x}` is nonnegative. -/
theorem coreCoeff_nonneg (k T s x : ℕ) : 0 ≤ coreCoeff k T s x := by
  rw [coreCoeff_def]
  split_ifs <;> omega

/-- Every core coefficient `a_{s, x}` is at most `2`. -/
theorem coreCoeff_le_two (k T s x : ℕ) : coreCoeff k T s x ≤ 2 := by
  rw [coreCoeff_def]
  split_ifs <;> omega

/-- Every core coefficient satisfies `|a_{s, x}| ≤ 2`. -/
theorem abs_coreCoeff_le_two (k T s x : ℕ) : |coreCoeff k T s x| ≤ 2 :=
  abs_le.mpr ⟨by linarith [coreCoeff_nonneg k T s x], coreCoeff_le_two k T s x⟩

/-- Decomposition of the boundary sum `(∑_{j = 0}^{q_s} ε_j) + (∑_{j = 0}^{q_s} ε_{k j + s})`
into the core linear form `∑_{x ∈ C} a_{s, x} ε_x` plus the residue-block sum `∑_{x ∈ P_s} ε_x`. -/
theorem sum_boundaryQuot_eq_coreSet_add_residueBlock {k T s : ℕ} (hk : 1 < k) (hs : s < k)
    (ε : ℕ → ℤ) :
    (∑ j ∈ Finset.Icc 0 (boundaryQuot k T s), ε j) +
      (∑ j ∈ Finset.Icc 0 (boundaryQuot k T s), ε (k * j + s)) =
    (∑ x ∈ coreSet k T, coreCoeff k T s x * ε x) + ∑ x ∈ residueBlock k T s, ε x := by
  have hsub1 : Finset.Icc 0 (boundaryQuot k T s) ⊆ coreSet k T := by
    rw [coreSet_eq_Icc_maxBoundaryQuot hk]
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, hj.2.trans (boundaryQuot_le_maxBoundaryQuot hs)⟩
  have hsum1 : ∑ j ∈ Finset.Icc 0 (boundaryQuot k T s), ε j =
      ∑ x ∈ coreSet k T, (if x ∈ Finset.Icc 0 (boundaryQuot k T s) then 1 else 0) * ε x := by
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, and_iff_right_of_imp (fun hx ↦ hsub1 hx)]
  set Im := (Finset.Icc 0 (boundaryQuot k T s)).image (fun j ↦ k * j + s)
  have hinj : Function.Injective (fun j ↦ k * j + s) := by
    intro j₁ j₂ heq
    have : 0 < k := by omega
    nlinarith
  have hsum2_im : ∑ j ∈ Finset.Icc 0 (boundaryQuot k T s), ε (k * j + s) = ∑ x ∈ Im, ε x :=
    (Finset.sum_image (fun j₁ _ j₂ _ h ↦ hinj h)).symm
  have hpart : Im = Im ∩ coreSet k T ∪ residueBlock k T s := by
    ext x
    simp only [Im, coreSet_eq_Icc_maxBoundaryQuot hk, residueBlock_eq_image hs,
      Finset.mem_union, Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc,
      zero_le, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rcases le_or_gt (k * j + s) (maxBoundaryQuot k T) with hle | hgt
      · exact Or.inl ⟨⟨j, hj, rfl⟩, hle⟩
      · exact Or.inr ⟨j, ⟨hj, hgt⟩, rfl⟩
    · rintro (⟨⟨j, hj, rfl⟩, _⟩ | ⟨j, ⟨hj, _⟩, rfl⟩) <;> exact ⟨j, hj, rfl⟩
  have hdisj : Disjoint (Im ∩ coreSet k T) (residueBlock k T s) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_inter, coreSet_eq_Icc_maxBoundaryQuot hk, Finset.mem_Icc] at hx₁
    rw [mem_residueBlock_iff] at hx₂
    omega
  have hsum2_core : ∑ x ∈ Im ∩ coreSet k T, ε x =
      ∑ x ∈ coreSet k T, (if x ∈ Im then 1 else 0) * ε x := by
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    congr 1
    ext x
    simp only [Finset.mem_inter, Finset.mem_filter, and_comm]
  rw [hsum1, hsum2_im, hpart, Finset.sum_union hdisj, hsum2_core, ← add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coreCoeff_def, add_mul]

/-- Total coefficient identity `(∑_{x ∈ C} a_{s, x}) + M_s = 2 (q_s + 1)` in the `s`-th boundary
equation. -/
theorem sum_coreCoeff_add_residueBlockCard {k T s : ℕ} (hk : 1 < k) (hs : s < k) :
    (∑ x ∈ coreSet k T, coreCoeff k T s x) + (residueBlockCard k T s : ℤ) =
      2 * ((boundaryQuot k T s : ℤ) + 1) := by
  have h := sum_boundaryQuot_eq_coreSet_add_residueBlock (T := T) hk hs (fun _ ↦ (1 : ℤ))
  simp only [mul_one, Finset.sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← residueBlockCard_def] at h
  linarith

/-- Parity congruence `2 c - ∑_{x ∈ C} a_{s, x} ε_x ≡ M_s (mod 2)` for any integer `c` and any
`±1`-valued sequence `ε` on `C`. -/
theorem two_mul_sub_sum_coreCoeff_modEq {k T s : ℕ} (hk : 1 < k) (hs : s < k) (c : ℤ)
    {ε : ℕ → ℤ} (hε : ∀ x ∈ coreSet k T, ε x = 1 ∨ ε x = -1) :
    2 * c - (∑ x ∈ coreSet k T, coreCoeff k T s x * ε x) ≡
      (residueBlockCard k T s : ℤ) [ZMOD 2] := by
  have hsum_mod : (∑ x ∈ coreSet k T, coreCoeff k T s x * ε x) ≡
      (∑ x ∈ coreSet k T, coreCoeff k T s x) [ZMOD 2] := by
    rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun x hx ↦ ?_
    rcases hε x hx with h1 | hm1
    · rw [h1, mul_one, sub_self]
      exact dvd_zero 2
    · rw [hm1, mul_neg_one, sub_neg_eq_add]
      exact ⟨coreCoeff k T s x, by ring⟩
  have htot := sum_coreCoeff_add_residueBlockCard (T := T) hk hs
  rw [Int.modEq_iff_dvd] at hsum_mod ⊢
  obtain ⟨m, hm⟩ := hsum_mod
  refine ⟨(boundaryQuot k T s + 1) - c - m, ?_⟩
  linarith

/-! ### Good core sign vectors and second-moment lower bound -/

/-- The set of sign assignments `ε : C → {-1, 1}` on the core set `C = coreSet k T` satisfying
`|∑_{x ∈ C} a_{s, x} ε_x| ≤ 4 √(k T)` for every `0 ≤ s < k`. -/
def goodCoreSignSet (k T : ℕ) : Set (coreSet k T → ℤ) :=
  {ε : coreSet k T → ℤ | (∀ x, ε x = 1 ∨ ε x = -1) ∧
    ∀ s < k, |((∑ x : coreSet k T, coreCoeff k T s x.1 * ε x : ℤ) : ℝ)| ≤
      4 * Real.sqrt ((k : ℝ) * T)}

/-- Explicit formula for `goodCoreSignSet`. -/
theorem goodCoreSignSet_def (k T : ℕ) :
    goodCoreSignSet k T =
      {ε : coreSet k T → ℤ | (∀ x, ε x = 1 ∨ ε x = -1) ∧
        ∀ s < k, |((∑ x : coreSet k T, coreCoeff k T s x.1 * ε x : ℤ) : ℝ)| ≤
          4 * Real.sqrt ((k : ℝ) * T)} := rfl

@[simp, grind =]
theorem mem_goodCoreSignSet_iff {k T : ℕ} {ε : coreSet k T → ℤ} :
    ε ∈ goodCoreSignSet k T ↔
      (∀ x, ε x = 1 ∨ ε x = -1) ∧
        ∀ s < k, |((∑ x : coreSet k T, coreCoeff k T s x.1 * ε x : ℤ) : ℝ)| ≤
          4 * Real.sqrt ((k : ℝ) * T) := Iff.rfl

/-- `goodCoreSignSet k T` is finite since every member takes values in `{1, -1}` on the finite
set `coreSet k T`. -/
theorem finite_goodCoreSignSet (k T : ℕ) : (goodCoreSignSet k T).Finite := by
  let S : Finset (coreSet k T → ℤ) :=
    Fintype.piFinset fun _ ↦ ({1, -1} : Finset ℤ)
  refine S.finite_toSet.subset fun ε hε ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact (mem_goodCoreSignSet_iff.mp hε).1 x

private lemma sign_orthogonality {α : Type*} [Fintype α] [DecidableEq α] (x y : α) :
    ∑ b : α → Bool,
      ((if b x then (1 : ℤ) else -1) * (if b y then (1 : ℤ) else -1)) =
    if x = y then (2 : ℤ) ^ Fintype.card α else 0 := by
  split_ifs with hxy
  · subst hxy
    have hsq : ∀ b : α → Bool,
        (if b x then (1 : ℤ) else -1) * (if b x then (1 : ℤ) else -1) = 1 := by
      intro b
      cases b x <;> rfl
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · let flipFun : (α → Bool) → (α → Bool) := fun b ↦ Function.update b x (!b x)
    have hflip_inv : Function.Involutive flipFun := by
      intro b
      ext z
      dsimp [flipFun]
      by_cases hzx : z = x
      · subst hzx; simp
      · simp [hzx]
    let flip : (α → Bool) ≃ (α → Bool) := hflip_inv.toPerm
    set S := ∑ b : α → Bool,
      ((if b x then (1 : ℤ) else -1) * (if b y then (1 : ℤ) else -1))
    have hS : S = -S := by
      calc S = ∑ b : α → Bool,
          ((if flip b x then (1 : ℤ) else -1) * (if flip b y then (1 : ℤ) else -1)) :=
            (Equiv.sum_comp flip _).symm
        _ = ∑ b : α → Bool,
          (-((if b x then (1 : ℤ) else -1) * (if b y then (1 : ℤ) else -1))) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hx : flip b x = !b x := by
              change Function.update b x (!b x) x = !b x
              exact Function.update_self x (!b x) b
            have hy : flip b y = b y := by
              change Function.update b x (!b x) y = b y
              exact Function.update_of_ne (Ne.symm hxy) (!b x) b
            rw [hx, hy]
            cases b x <;> cases b y <;> rfl
        _ = -S := Finset.sum_neg_distrib _
    linarith

private lemma sum_sq_sign_linear_comb {α : Type*} [Fintype α] [DecidableEq α] (a : α → ℤ) :
    ∑ b : α → Bool, (∑ x : α, a x * (if b x then (1 : ℤ) else -1)) ^ 2 =
      (2 : ℤ) ^ Fintype.card α * ∑ x : α, (a x) ^ 2 := by
  have hexp : ∀ b : α → Bool,
      (∑ x : α, a x * (if b x then (1 : ℤ) else -1)) ^ 2 =
        ∑ x : α, ∑ y : α,
          a x * a y * ((if b x then (1 : ℤ) else -1) * (if b y then (1 : ℤ) else -1)) := by
    intro b
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  calc ∑ x : α, ∑ b : α → Bool, ∑ y : α,
        a x * a y * ((if b x then (1 : ℤ) else -1) * (if b y then (1 : ℤ) else -1))
    _ = ∑ x : α, ∑ y : α, a x * a y *
          ∑ b : α → Bool, ((if b x then (1 : ℤ) else -1) * (if b y then (1 : ℤ) else -1)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = ∑ x : α, a x * a x * (2 : ℤ) ^ Fintype.card α := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [sign_orthogonality]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = (2 : ℤ) ^ Fintype.card α * ∑ x : α, (a x) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring

/-- Second-moment lower bound on good core sign vectors: for `1 < k` and `k ≤ T`, at least
`2^{|C| - 1}` sign vectors `ε ∈ {-1, 1}^C` satisfy `|∑_{x ∈ C} a_{s, x} ε_x| ≤ 4 √(k T)` for all
`0 ≤ s < k`. -/
theorem two_pow_pred_le_ncard_goodCoreSignSet {k T : ℕ} (hk : 1 < k) (hT : k ≤ T) :
    2 ^ ((coreSet k T).card - 1) ≤ (goodCoreSignSet k T).ncard := by
  classical
  let toSign : (coreSet k T → Bool) ↪ (coreSet k T → ℤ) :=
    { toFun := fun b x ↦ if b x then 1 else -1
      inj' := fun b₁ b₂ h ↦ by
        ext x
        have hx : (if b₁ x then (1 : ℤ) else -1) = if b₂ x then 1 else -1 := congrFun h x
        cases h₁ : b₁ x <;> cases h₂ : b₂ x
        · rfl
        · rw [h₁, h₂] at hx; norm_num at hx
        · rw [h₁, h₂] at hx; norm_num at hx
        · rfl }
  let bad (s : ℕ) : Finset (coreSet k T → Bool) :=
    Finset.univ.filter fun b ↦
      16 * (k : ℤ) * T < (∑ x : coreSet k T, coreCoeff k T s x.1 * toSign b x) ^ 2
  have hbad_bound : ∀ s < k, 2 * k * (bad s).card ≤ 2 ^ (coreSet k T).card := by
    intro s _
    by_cases hempty : (bad s).card = 0
    · simp [hempty]
    have hpos_card : 0 < (bad s).card := Nat.pos_of_ne_zero hempty
    have hsum_gt : ((bad s).card : ℤ) * (16 * (k : ℤ) * T) <
        ∑ b ∈ bad s, (∑ x : coreSet k T, coreCoeff k T s x.1 * toSign b x) ^ 2 := by
      have hlt : ∀ b ∈ bad s,
          16 * (k : ℤ) * T < (∑ x : coreSet k T, coreCoeff k T s x.1 * toSign b x) ^ 2 :=
        fun b hb ↦ (Finset.mem_filter.mp hb).2
      calc ((bad s).card : ℤ) * (16 * (k : ℤ) * T)
          = ∑ _b ∈ bad s, (16 * (k : ℤ) * T) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ b ∈ bad s, (∑ x : coreSet k T, coreCoeff k T s x.1 * toSign b x) ^ 2 :=
              Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hpos_card) hlt
    have hsum_le_univ :
        ∑ b ∈ bad s, (∑ x : coreSet k T, coreCoeff k T s x.1 * toSign b x) ^ 2 ≤
          ∑ b : coreSet k T → Bool,
            (∑ x : coreSet k T, coreCoeff k T s x.1 * (if b x then (1 : ℤ) else -1)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hmom := sum_sq_sign_linear_comb (fun x : coreSet k T ↦ coreCoeff k T s x.1)
    rw [Fintype.card_coe] at hmom
    have hcoeff_sq :
        ∑ x : coreSet k T, (coreCoeff k T s x.1) ^ 2 ≤ 4 * ((coreSet k T).card : ℤ) := by
      calc ∑ x : coreSet k T, (coreCoeff k T s x.1) ^ 2
          ≤ ∑ _x : coreSet k T, (4 : ℤ) := by
            refine Finset.sum_le_sum fun x _ ↦ ?_
            have h0 := coreCoeff_nonneg k T s x.1
            have h2 := coreCoeff_le_two k T s x.1
            nlinarith
        _ = 4 * ((coreSet k T).card : ℤ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
            ring
    have hC_le : ((coreSet k T).card : ℤ) ≤ 2 * T := by
      exact_mod_cast card_coreSet_le_two_mul hk hT
    have htot_le : (2 : ℤ) ^ (coreSet k T).card * ∑ x : coreSet k T, (coreCoeff k T s x.1) ^ 2 ≤
        8 * (T : ℤ) * (2 : ℤ) ^ (coreSet k T).card := by
      have hpow_pos : (0 : ℤ) ≤ (2 : ℤ) ^ (coreSet k T).card := by positivity
      nlinarith
    have hineq_Z : ((bad s).card : ℤ) * (16 * (k : ℤ) * T) <
        8 * (T : ℤ) * (2 : ℤ) ^ (coreSet k T).card := by
      linarith
    have hT_pos : (0 : ℤ) < T := by exact_mod_cast (by omega : 0 < T)
    have hineq_div : (2 * (k : ℤ) * (bad s).card) * (8 * (T : ℤ)) <
        ((2 : ℤ) ^ (coreSet k T).card) * (8 * (T : ℤ)) := by
      linarith
    have hlt_Z : 2 * (k : ℤ) * (bad s).card < (2 : ℤ) ^ (coreSet k T).card :=
      lt_of_mul_lt_mul_right hineq_div (by positivity)
    exact_mod_cast hlt_Z.le
  let goodBool : Finset (coreSet k T → Bool) :=
    Finset.univ \ (Finset.range k).biUnion bad
  have hgood_sub : (goodBool.map toSign : Set (coreSet k T → ℤ)) ⊆ goodCoreSignSet k T := by
    intro ε hε
    rw [Finset.coe_map, Set.mem_image] at hε
    obtain ⟨b, hb, rfl⟩ := hε
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_biUnion] at hb
    push Not at hb
    rw [mem_goodCoreSignSet_iff]
    refine ⟨fun x ↦ ?_, fun s hs ↦ ?_⟩
    · change (if b x then (1 : ℤ) else -1) = 1 ∨ (if b x then (1 : ℤ) else -1) = -1
      cases b x <;> simp
    · have hbs : b ∉ bad s := hb.2 s (Finset.mem_range.mpr hs)
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hbs
      set S_int : ℤ := ∑ x : coreSet k T, coreCoeff k T s x.1 * toSign b x
      have hbs_sq : S_int ^ 2 ≤ 16 * (k : ℤ) * T := hbs
      have hR : (S_int : ℝ) ^ 2 ≤ (4 * Real.sqrt ((k : ℝ) * T)) ^ 2 := by
        have hkT_nonneg : (0 : ℝ) ≤ (k : ℝ) * T := by positivity
        rw [mul_pow, Real.sq_sqrt hkT_nonneg]
        have hbs_R : ((S_int ^ 2 : ℤ) : ℝ) ≤ ((16 * (k : ℤ) * T : ℤ) : ℝ) := by
          exact_mod_cast hbs_sq
        push_cast at hbs_R
        linarith
      have hsqrt_nonneg : 0 ≤ 4 * Real.sqrt ((k : ℝ) * T) := by positivity
      exact abs_le.mpr (abs_le_of_sq_le_sq' hR hsqrt_nonneg)
  have hcard_good : 2 ^ ((coreSet k T).card - 1) ≤ goodBool.card := by
    have hcard_univ :
        (Finset.univ : Finset (coreSet k T → Bool)).card = 2 ^ (coreSet k T).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hbiUnion_le : 2 * ((Finset.range k).biUnion bad).card ≤ 2 ^ (coreSet k T).card := by
      have hle_sum : ((Finset.range k).biUnion bad).card ≤ ∑ s ∈ Finset.range k, (bad s).card :=
        Finset.card_biUnion_le
      have hmul_sum : 2 * k * ∑ s ∈ Finset.range k, (bad s).card ≤
          k * 2 ^ (coreSet k T).card := by
        rw [Finset.mul_sum]
        calc ∑ s ∈ Finset.range k, 2 * k * (bad s).card
            ≤ ∑ _s ∈ Finset.range k, 2 ^ (coreSet k T).card :=
                Finset.sum_le_sum fun s hs ↦ hbad_bound s (Finset.mem_range.mp hs)
          _ = k * 2 ^ (coreSet k T).card := by
                rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      have h2_sum : 2 * ∑ s ∈ Finset.range k, (bad s).card ≤ 2 ^ (coreSet k T).card := by
        have hk_pos : 0 < k := by omega
        nlinarith
      linarith
    have hsdiff : goodBool.card = 2 ^ (coreSet k T).card - ((Finset.range k).biUnion bad).card := by
      dsimp [goodBool]
      rw [Finset.card_sdiff, Finset.inter_univ, hcard_univ]
    have hC_pos : 1 ≤ (coreSet k T).card := one_le_card_coreSet hk T
    have hpow_split : 2 ^ (coreSet k T).card = 2 * 2 ^ ((coreSet k T).card - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hC_pos, pow_succ']
    omega
  calc 2 ^ ((coreSet k T).card - 1)
      ≤ goodBool.card := hcard_good
    _ = (goodBool.map toSign).card := (Finset.card_map toSign).symm
    _ = ((goodBool.map toSign : Finset (coreSet k T → ℤ)) : Set (coreSet k T → ℤ)).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ (goodCoreSignSet k T).ncard :=
        Set.ncard_le_ncard hgood_sub (finite_goodCoreSignSet k T)

/-! ### Concrete benchmark checks at `k = 2, T = 2` -/

/-- At `k = 2, T = 2`, the core set is `{0, 1}`. -/
theorem coreSet_two_two : coreSet 2 2 = {0, 1} := by
  decide

/-- At `k = 2, T = 2`, there are at least `2` good core sign vectors on `coreSet 2 2 = {0, 1}`. -/
theorem two_le_ncard_goodCoreSignSet_two_two : 2 ≤ (goodCoreSignSet 2 2).ncard := by
  have h := two_pow_pred_le_ncard_goodCoreSignSet (k := 2) (T := 2) (by decide) (by decide)
  have hcard : (coreSet 2 2).card = 2 := by
    rw [coreSet_two_two]
    decide
  rw [hcard] at h
  exact h

end NumberTheory
