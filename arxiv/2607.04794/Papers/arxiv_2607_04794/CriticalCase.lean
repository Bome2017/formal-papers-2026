module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuxian Dong, Jianxi Mao, "Engel's Interval
   Packing Problem in the Boolean Lattice", arXiv:2607.04794, https://arxiv.org/abs/2607.04794.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_04794/README.md.
-/

public import Papers.arxiv_2607_04794.CycleLemma
public import Papers.arxiv_2607_04794.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Critical Case $n = (\ell + 1) r + \ell$

Section 2 of Yuxian Dong and Jianxi Mao, *Engel's Interval Packing Problem in the Boolean Lattice*
(`arXiv:2607.04794`): weight sequences $w_T$, partial sums $s_T$, nice positions of
$(\ell + 1)$-sets, explicit $r$-element extension sets $C_T$, the worked
example $n = 11, \ell = 3, r = 2$, and the critical-case interval packing theorem
$\nu_{n; \ell, \ell + r} = \binom{n}{\ell}$.

## Main declarations

- `weightSeq`, `subsetPartialSum`, `maxSubsetPartialSum`: weight sequence $w_T$, partial sum
  sequence $s_T$, and maximum partial sum $M = \max_{0 \le i \le n} s_T(i)$.
- `subsetPartialSum_self_eq_r_and_neg_one`: total weight sums $s_T(n) = r$ and $s_S(n) = -1$ in
  the critical case $n = (\ell + 1) r + \ell$.
- `IsNicePosition`, `nicePosition`: unique nice position of $S \in \binom{[n]}{\ell + 1}$.
- `childrenSet`, `childrenSet_eq_image_firstPrefixIndex`, `card_childrenSet`: the $r$-set $C_T$,
  its characterization via first-occurrence prefix indices, and
  $|C_T| = r$.
- `example_ps_eleven_three_two`: verification of the worked partial-sum example on
  $T = \{3, 4, 10\} \subseteq [11]$ (represented on `Fin 11` as `{2, 3, 9}`).
- `criticalIntervalFamily`, `isIntervalPacking_criticalIntervalFamily`,
  `intervalPackingNum_critical`: the critical-case family $\{[A, A \cup C_A]\}$ and
  `\label{prop:critical}`.

## Source correspondence

- `Engel_s_interval_packing_problems.tex` (`arXiv:2607.04794`),
  Section 2 (lines 223–559):
  - Weight sequence `\eqref{weightdef}`, partial sums, and total-sum proposition (lines 248–255):
    `weightSeq`, `subsetPartialSum`, `subsetPartialSum_self_eq_r_and_neg_one`.
  - Nice position and `C_T`: `IsNicePosition`, `nicePosition`, `childrenSet`.
  - Lemma `\label{lem:children}` (lines 284–384), including Step 1 (`\eqref{keyle}`) and Step 2
    (`\eqref{chara}`): `mem_childrenSet_iff_cyclicPartialSum_le`, `mem_childrenSet_iff_prefixMax`,
    `childrenSet_eq_image_firstPrefixIndex`, `card_childrenSet`.
  - Worked Example and Figure `\label{ps}` (lines 386–480): `example_ps_eleven_three_two`.
  - Critical-case Proposition `\label{prop:critical}` (lines 483–559):
    `disjoint_critical_intervals`, `isIntervalPacking_criticalIntervalFamily`,
    `intervalPackingNum_critical`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_04794

section WeightsAndNicePositions

/-- Weight function $w_T(i)$ of a subset `T : Finset (Fin n)` with parameter `r : ℕ`, equal to
`-(r : ℤ)` for `i ∈ T` and `1` for `i ∉ T`. -/
def weightSeq {n : ℕ} (r : ℕ) (T : Finset (Fin n)) (i : Fin n) : ℤ :=
  if i ∈ T then -(r : ℤ) else 1

/-- Definitional unfolding of `weightSeq`. -/
theorem weightSeq_def {n : ℕ} (r : ℕ) (T : Finset (Fin n)) (i : Fin n) :
    weightSeq r T i = if i ∈ T then -(r : ℤ) else 1 := by
  rfl

/-- `weightSeq r T i = -(r : ℤ)` when `i ∈ T`. -/
@[simp]
theorem weightSeq_of_mem {n : ℕ} (r : ℕ) {T : Finset (Fin n)} {i : Fin n} (hi : i ∈ T) :
    weightSeq r T i = -(r : ℤ) := by
  simp [weightSeq, hi]

/-- `weightSeq r T i = 1` when `i ∉ T`. -/
@[simp]
theorem weightSeq_of_notMem {n : ℕ} (r : ℕ) {T : Finset (Fin n)} {i : Fin n} (hi : i ∉ T) :
    weightSeq r T i = 1 := by
  simp [weightSeq, hi]

/-- Every entry of `weightSeq r T` is at most `1`. -/
theorem weightSeq_le_one {n : ℕ} (r : ℕ) (T : Finset (Fin n)) (i : Fin n) :
    weightSeq r T i ≤ 1 := by
  rw [weightSeq_def]
  split_ifs <;> omega

/-- Total sum of `weightSeq r T` over `Fin n` is `(n - T.card) - T.card * r`. -/
theorem sum_weightSeq {n : ℕ} (r : ℕ) (T : Finset (Fin n)) :
    ∑ i : Fin n, weightSeq r T i = ((n : ℤ) - (T.card : ℤ)) - (T.card : ℤ) * (r : ℤ) := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun i ↦ i ∈ T) (weightSeq r T)).symm
  rw [hsplit]
  have h1 : (Finset.univ.filter fun i : Fin n ↦ i ∈ T) = T := by
    ext i
    simp
  have h2 : (Finset.univ.filter fun i : Fin n ↦ i ∉ T) = Finset.univ \ T := by
    ext i
    simp [Finset.mem_sdiff]
  rw [h1, h2]
  have hs1 : ∑ i ∈ T, weightSeq r T i = (T.card : ℤ) * (-(r : ℤ)) := by
    calc ∑ i ∈ T, weightSeq r T i
      _ = ∑ _i ∈ T, (-(r : ℤ)) := Finset.sum_congr rfl fun i hi ↦ weightSeq_of_mem r hi
      _ = (T.card : ℤ) * (-(r : ℤ)) := by simp
  have hs2 : ∑ i ∈ Finset.univ \ T, weightSeq r T i = (n : ℤ) - (T.card : ℤ) := by
    calc ∑ i ∈ Finset.univ \ T, weightSeq r T i
      _ = ∑ _i ∈ Finset.univ \ T, (1 : ℤ) := Finset.sum_congr rfl fun i hi ↦
          weightSeq_of_notMem r (Finset.mem_sdiff.mp hi).2
      _ = ((Finset.univ \ T).card : ℤ) := by simp
      _ = (n : ℤ) - (T.card : ℤ) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
            Fintype.card_fin]
          have hle : T.card ≤ n := by
            simpa using Finset.card_le_univ T
          omega
  rw [hs1, hs2]
  ring

/-- Partial sum $s_T(k) = \sum_{j < k} w_T(j)$ of the weight sequence of `T`. -/
def subsetPartialSum {n : ℕ} (r : ℕ) (T : Finset (Fin n)) (k : ℕ) : ℤ :=
  prefixSum (weightSeq r T) k

/-- Definitional unfolding of `subsetPartialSum`. -/
theorem subsetPartialSum_def {n : ℕ} (r : ℕ) (T : Finset (Fin n)) (k : ℕ) :
    subsetPartialSum r T k = prefixSum (weightSeq r T) k := by
  rfl

/-- `subsetPartialSum r T 0 = 0`. -/
@[simp]
theorem subsetPartialSum_zero {n : ℕ} (r : ℕ) (T : Finset (Fin n)) :
    subsetPartialSum r T 0 = 0 := by
  simp [subsetPartialSum, prefixSum_zero]

/-- Maximum $M = \max_{0 \le k \le n} s_T(k)$ of the partial sum sequence of `T`. -/
def maxSubsetPartialSum {n : ℕ} (r : ℕ) (T : Finset (Fin n)) : ℤ :=
  maxPrefixSum (weightSeq r T)

/-- Definitional unfolding of `maxSubsetPartialSum`. -/
theorem maxSubsetPartialSum_def {n : ℕ} (r : ℕ) (T : Finset (Fin n)) :
    maxSubsetPartialSum r T = maxPrefixSum (weightSeq r T) := by
  rfl

/-- Total weight sum of an `ℓ`-subset `T` when `n = (ℓ + 1) * r + ℓ`. -/
theorem subsetPartialSum_self_of_card_eq {n ℓ r : ℕ} (hn : n = (ℓ + 1) * r + ℓ)
    {T : Finset (Fin n)} (hT : T.card = ℓ) :
    subsetPartialSum r T n = (r : ℤ) := by
  rw [subsetPartialSum_def, prefixSum_self, sum_weightSeq, hT, hn]
  push_cast
  ring

/-- Total weight sum of an `(ℓ + 1)`-subset `S` when `n = (ℓ + 1) * r + ℓ`. -/
theorem subsetPartialSum_self_of_card_succ_eq {n ℓ r : ℕ} (hn : n = (ℓ + 1) * r + ℓ)
    {S : Finset (Fin n)} (hS : S.card = ℓ + 1) :
    subsetPartialSum r S n = -1 := by
  rw [subsetPartialSum_def, prefixSum_self, sum_weightSeq, hS, hn]
  push_cast
  ring

/-- When $n = (\ell + 1) r + \ell$, for any $T \in \binom{[n]}{\ell}$ and any
$S \in \binom{[n]}{\ell + 1}$, the total sums of their weight sequences are $s_T(n) = r$ and
$s_S(n) = -1$. -/
theorem subsetPartialSum_self_eq_r_and_neg_one {n ℓ r : ℕ} (hn : n = (ℓ + 1) * r + ℓ)
    {T S : Finset (Fin n)} (hT : T.card = ℓ) (hS : S.card = ℓ + 1) :
    subsetPartialSum r T n = (r : ℤ) ∧ subsetPartialSum r S n = -1 :=
  ⟨subsetPartialSum_self_of_card_eq hn hT, subsetPartialSum_self_of_card_succ_eq hn hS⟩

/-- An index `v : Fin n` is a *nice position* of `S : Finset (Fin n)` (with parameter `r`) if
every cyclic partial sum $\sum_{i=0}^j w_S(v + i) \le -1$ for $0 \le j < n$. -/
def IsNicePosition {n : ℕ} (r : ℕ) (S : Finset (Fin n)) (v : Fin n) : Prop :=
  ∀ j : ℕ, j < n → cyclicPartialSum (weightSeq r S) v j < 0

/-- Definitional characterization of `IsNicePosition`. -/
theorem isNicePosition_def {n : ℕ} (r : ℕ) (S : Finset (Fin n)) (v : Fin n) :
    IsNicePosition r S v ↔ ∀ j : ℕ, j < n → cyclicPartialSum (weightSeq r S) v j < 0 :=
  Iff.rfl

/-- Characterization of `IsNicePosition`. -/
@[simp]
theorem isNicePosition_iff {n : ℕ} {r : ℕ} {S : Finset (Fin n)} {v : Fin n} :
    IsNicePosition r S v ↔ ∀ j : ℕ, j < n → cyclicPartialSum (weightSeq r S) v j < 0 :=
  Iff.rfl

/-- By `existsUnique_cyclicPartialSum_neg`, when `n = (ℓ + 1) * r + ℓ` and `S.card = ℓ + 1`,
`S` has a unique nice position `v : Fin n`. -/
theorem existsUnique_isNicePosition {n ℓ r : ℕ} (hn : n = (ℓ + 1) * r + ℓ)
    {S : Finset (Fin n)} (hS : S.card = ℓ + 1) :
    ∃! v : Fin n, IsNicePosition r S v := by
  apply existsUnique_cyclicPartialSum_neg
  have h := subsetPartialSum_self_of_card_succ_eq hn hS
  rwa [subsetPartialSum_def, prefixSum_self] at h

/-- Every nice position `v` of `S` belongs to `S` (since at `j = 0`, `w_S(v) < 0`). -/
theorem IsNicePosition.mem {n : ℕ} {r : ℕ} {S : Finset (Fin n)} {v : Fin n}
    (hv : IsNicePosition r S v) : v ∈ S := by
  have h0 : cyclicPartialSum (weightSeq r S) v 0 < 0 := hv 0 v.pos
  rw [cyclicPartialSum_zero, weightSeq_def] at h0
  by_contra hnot
  simp [hnot] at h0

/-- The unique nice position of an `(ℓ + 1)`-subset `S` when `n = (ℓ + 1) * r + ℓ`. -/
noncomputable def nicePosition {n ℓ r : ℕ} (hn : n = (ℓ + 1) * r + ℓ)
    (S : Finset (Fin n)) (hS : S.card = ℓ + 1) : Fin n :=
  (existsUnique_isNicePosition hn hS).choose

/-- `nicePosition` satisfies `IsNicePosition` and belongs to `S`. -/
theorem nicePosition_spec {n ℓ r : ℕ} (hn : n = (ℓ + 1) * r + ℓ)
    (S : Finset (Fin n)) (hS : S.card = ℓ + 1) :
    IsNicePosition r S (nicePosition hn S hS) ∧ nicePosition hn S hS ∈ S := by
  have h := (existsUnique_isNicePosition hn hS).choose_spec.1
  exact ⟨h, h.mem⟩

/-- Characterization of `v = nicePosition hn S hS`. -/
theorem eq_nicePosition_iff {n ℓ r : ℕ} (hn : n = (ℓ + 1) * r + ℓ)
    {S : Finset (Fin n)} (hS : S.card = ℓ + 1) {v : Fin n} :
    v = nicePosition hn S hS ↔ IsNicePosition r S v :=
  ⟨fun h ↦ h ▸ (nicePosition_spec hn S hS).1,
    fun hv ↦ (existsUnique_isNicePosition hn hS).choose_spec.2 v hv⟩

end WeightsAndNicePositions

section ChildrenCharacterization

/-- For `T : Finset (Fin n)`, the extension set
$C_T = \{v \in [n] \setminus T : v \text{ is a nice position of } T \cup \{v\}\}$. -/
noncomputable def childrenSet {n : ℕ} (r : ℕ) (T : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact (Finset.univ \ T).filter fun v ↦ IsNicePosition r (insert v T) v

/-- Definitional characterization of membership in `childrenSet`. -/
@[simp]
theorem mem_childrenSet {n : ℕ} {r : ℕ} {T : Finset (Fin n)} {v : Fin n} :
    v ∈ childrenSet r T ↔ v ∉ T ∧ IsNicePosition r (insert v T) v := by
  classical
  simp [childrenSet, Finset.mem_sdiff]

/-- When `n = (ℓ + 1) * r + ℓ` and `T.card = ℓ`, `v ∈ childrenSet r T` iff `v ∉ T` and `v` is
the unique `nicePosition` of `insert v T`. -/
theorem mem_childrenSet_iff_nicePosition {n ℓ r : ℕ} (hn : n = (ℓ + 1) * r + ℓ)
    {T : Finset (Fin n)} (hT : T.card = ℓ) {v : Fin n} :
    v ∈ childrenSet r T ↔
      ∃ hv : v ∉ T,
        v = nicePosition hn (insert v T) (by rw [Finset.card_insert_of_notMem hv, hT]) := by
  rw [mem_childrenSet]
  constructor
  · rintro ⟨hv, hnice⟩
    exact ⟨hv, (eq_nicePosition_iff hn _).mpr hnice⟩
  · rintro ⟨hv, heq⟩
    exact ⟨hv, (eq_nicePosition_iff hn _).mp heq⟩

/-- `childrenSet r T` is disjoint from `T`. -/
theorem disjoint_childrenSet {n : ℕ} (r : ℕ) (T : Finset (Fin n)) :
    Disjoint T (childrenSet r T) :=
  Finset.disjoint_right.mpr fun _ hv ↦ (mem_childrenSet.mp hv).1

/-- Cyclic partial-sum characterization of `childrenSet`: `v ∈ childrenSet r T` if and only if
`v ∉ T` and for every `0 ≤ j < n`, `cyclicPartialSum (weightSeq r T) v j ≤ r`. -/
theorem mem_childrenSet_iff_cyclicPartialSum_le {n : ℕ} {r : ℕ} {T : Finset (Fin n)}
    {v : Fin n} :
    v ∈ childrenSet r T ↔
      v ∉ T ∧ ∀ j : ℕ, j < n → cyclicPartialSum (weightSeq r T) v j ≤ (r : ℤ) := by
  rw [mem_childrenSet, isNicePosition_iff]
  refine and_congr_right fun hv ↦ ?_
  have hdiff : ∀ j < n,
      cyclicPartialSum (weightSeq r T) v j =
        cyclicPartialSum (weightSeq r (insert v T)) v j + ((r : ℤ) + 1) := by
    intro j hj
    rw [cyclicPartialSum_def, cyclicPartialSum_def]
    have h0 : (0 : ℕ) ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ j)
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
    have hvmod : (⟨(v.1 + 0) % n, Nat.mod_lt _ v.pos⟩ : Fin n) = v := by
      ext
      simp [Nat.mod_eq_of_lt v.isLt]
    rw [hvmod, weightSeq_of_notMem r hv, weightSeq_of_mem r (Finset.mem_insert_self v T)]
    have hrest :
        ∑ i ∈ (Finset.range (j + 1)).erase 0,
            weightSeq r T ⟨(v.1 + i) % n, Nat.mod_lt _ v.pos⟩ =
          ∑ i ∈ (Finset.range (j + 1)).erase 0,
            weightSeq r (insert v T) ⟨(v.1 + i) % n, Nat.mod_lt _ v.pos⟩ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_erase, Finset.mem_range] at hi
      have hi_lt_n : i < n := by omega
      have hne_v : (⟨(v.1 + i) % n, Nat.mod_lt _ v.pos⟩ : Fin n) ≠ v := by
        intro heq
        have hdist := cyclicDist_eq_of_add_mod hi_lt_n (congrArg Fin.val heq)
        rw [cyclicDist_eq_zero_iff.mpr rfl] at hdist
        exact hi.1 hdist.symm
      simp [weightSeq_def, Finset.mem_insert, hne_v]
    rw [hrest]
    ring
  exact ⟨fun h j hj ↦ by have := h j hj; have := hdiff j hj; omega,
    fun h j hj ↦ by have := h j hj; have := hdiff j hj; omega⟩

/-- Prefix-maximum characterization of `childrenSet`: when `n = (ℓ + 1) * r + ℓ` and
`T.card = ℓ`, we have `v ∈ childrenSet r T` if and only if `s_T(v)` is a prefix maximum
(`∀ k ≤ v.1, s_T(k) ≤ s_T(v)`), `s_T(v) ≥ M - r`, and `v ∉ T`. -/
theorem mem_childrenSet_iff_prefixMax {n ℓ r : ℕ} (hn : n = (ℓ + 1) * r + ℓ)
    {T : Finset (Fin n)} (hT : T.card = ℓ) {v : Fin n} :
    v ∈ childrenSet r T ↔
      (∀ k : ℕ, k ≤ v.1 → subsetPartialSum r T k ≤ subsetPartialSum r T v.1) ∧
        maxSubsetPartialSum r T - (r : ℤ) ≤ subsetPartialSum r T v.1 ∧
        v ∉ T := by
  rw [mem_childrenSet_iff_cyclicPartialSum_le]
  have hsN : subsetPartialSum r T n = (r : ℤ) := subsetPartialSum_self_of_card_eq hn hT
  rw [subsetPartialSum_def] at hsN
  have hvN : v.1 < n := v.isLt
  constructor
  · rintro ⟨hv_notMem, hcyc⟩
    refine ⟨?_, ?_, hv_notMem⟩
    · intro k hk
      rcases eq_or_lt_of_le hk with rfl | hk_lt
      · exact le_rfl
      · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · obtain ⟨j, hj_def⟩ : ∃ j, j = n - 1 - v.1 := ⟨_, rfl⟩
          have hj_eq : v.1 + j + 1 = n := by omega
          have hj_lt : v.1 + j < n := by omega
          have hj_n : j < n := by omega
          have h1 := hcyc j hj_n
          rw [cyclicPartialSum_eq_sub_of_lt (weightSeq r T) hj_lt, hj_eq, hsN] at h1
          simp only [subsetPartialSum_def, prefixSum_zero]
          omega
        · obtain ⟨j, hj_def⟩ : ∃ j, j = n + k - 1 - v.1 := ⟨_, rfl⟩
          have hj_eq : v.1 + j + 1 = n + k := by omega
          have hj_lt : j < n := by omega
          have hj_ge : n ≤ v.1 + j := by omega
          have h1 := hcyc j hj_lt
          rw [cyclicPartialSum_eq_add_of_ge (weightSeq r T) hj_ge hj_lt] at h1
          have hidx : v.1 + j + 1 - n = k := by omega
          rw [hidx, hsN] at h1
          simp only [subsetPartialSum_def]
          omega
    · obtain ⟨kM, hkMN, hkMeq⟩ := exists_prefixSum_eq_maxPrefixSum (weightSeq r T)
      rw [maxSubsetPartialSum_def, ← hkMeq]
      simp only [subsetPartialSum_def]
      rcases le_or_gt kM v.1 with hle | hgt
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · omega
        · rcases Nat.eq_zero_or_pos kM with rfl | hkM_pos
          · obtain ⟨j, hj_def⟩ : ∃ j, j = n - 1 - v.1 := ⟨_, rfl⟩
            have hj_eq : v.1 + j + 1 = n := by omega
            have hj_lt : v.1 + j < n := by omega
            have hj_n : j < n := by omega
            have h1 := hcyc j hj_n
            rw [cyclicPartialSum_eq_sub_of_lt (weightSeq r T) hj_lt, hj_eq, hsN] at h1
            rw [prefixSum_zero]
            omega
          · obtain ⟨j, hj_def⟩ : ∃ j, j = n + kM - 1 - v.1 := ⟨_, rfl⟩
            have hj_eq : v.1 + j + 1 = n + kM := by omega
            have hj_lt : j < n := by omega
            have hj_ge : n ≤ v.1 + j := by omega
            have h1 := hcyc j hj_lt
            rw [cyclicPartialSum_eq_add_of_ge (weightSeq r T) hj_ge hj_lt] at h1
            have hidx : v.1 + j + 1 - n = kM := by omega
            rw [hidx, hsN] at h1
            omega
      · obtain ⟨j, hj_def⟩ : ∃ j, j = kM - v.1 - 1 := ⟨_, rfl⟩
        have hj_eq : v.1 + j + 1 = kM := by omega
        have hj_lt : v.1 + j < n := by omega
        have hj_n : j < n := by omega
        have h1 := hcyc j hj_n
        rw [cyclicPartialSum_eq_sub_of_lt (weightSeq r T) hj_lt] at h1
        rw [hj_eq] at h1
        omega
  · rintro ⟨hpref, hgeM, hv_notMem⟩
    refine ⟨hv_notMem, fun j hj ↦ ?_⟩
    rcases lt_or_ge (v.1 + j) n with hlt | hge
    · rw [cyclicPartialSum_eq_sub_of_lt (weightSeq r T) hlt]
      have hleM : prefixSum (weightSeq r T) (v.1 + j + 1) ≤ maxSubsetPartialSum r T :=
        prefixSum_le_maxPrefixSum (weightSeq r T) (by omega)
      simp only [subsetPartialSum_def] at hgeM
      omega
    · rw [cyclicPartialSum_eq_add_of_ge (weightSeq r T) hge hj, hsN]
      have hkv : v.1 + j + 1 - n ≤ v.1 := by omega
      have hle := hpref (v.1 + j + 1 - n) hkv
      simp only [subsetPartialSum_def] at hle
      omega

/-- Explicit construction of $C_T$: assume `1 ≤ r` and `n = (ℓ + 1) * r + ℓ`. For every
`T : Finset (Fin n)` with `T.card = ℓ`:
1. `r ≤ maxSubsetPartialSum r T`, so for every `t : Fin r`, `m = M - r + 1 + t` satisfies
   `1 ≤ m ≤ M`;
2. `childrenSet r T` is `{i_{M - r + 1}, …, i_M}`, i.e. the image of `Fin r` under
   `t ↦ firstPrefixIndex` at level `M - r + 1 + t`. -/
theorem childrenSet_eq_image_firstPrefixIndex {n ℓ r : ℕ} (hr : 1 ≤ r)
    (hn : n = (ℓ + 1) * r + ℓ) {T : Finset (Fin n)} (hT : T.card = ℓ) :
    (r : ℤ) ≤ maxSubsetPartialSum r T ∧
      childrenSet r T =
        Finset.univ.image (fun t : Fin r ↦
          firstPrefixIndex (weightSeq r T) (weightSeq_le_one r T)
            (maxSubsetPartialSum r T - (r : ℤ) + 1 + (t.1 : ℤ))
            (by
              have hrM : (r : ℤ) ≤ maxSubsetPartialSum r T := by
                rw [maxSubsetPartialSum_def, ← subsetPartialSum_self_of_card_eq hn hT,
                  subsetPartialSum_def]
                exact prefixSum_le_maxPrefixSum (weightSeq r T) le_rfl
              omega)
            (by
              rw [← maxSubsetPartialSum_def]
              have ht : t.1 < r := t.isLt
              omega)) := by
  have hrM : (r : ℤ) ≤ maxSubsetPartialSum r T := by
    rw [maxSubsetPartialSum_def, ← subsetPartialSum_self_of_card_eq hn hT, subsetPartialSum_def]
    exact prefixSum_le_maxPrefixSum (weightSeq r T) le_rfl
  refine ⟨hrM, ?_⟩
  ext v
  rw [mem_childrenSet_iff_prefixMax hn hT, Finset.mem_image]
  constructor
  · rintro ⟨hpref, hgeM, hv_notMem⟩
    let m : ℤ := subsetPartialSum r T v.1 + 1
    have hsucc : subsetPartialSum r T (v.1 + 1) = m := by
      rw [subsetPartialSum_def, prefixSum_succ (weightSeq r T) v.isLt,
        weightSeq_of_notMem r hv_notMem]
      rfl
    have hm_le_M : m ≤ maxSubsetPartialSum r T := by
      rw [← hsucc, subsetPartialSum_def, maxSubsetPartialSum_def]
      exact prefixSum_le_maxPrefixSum (weightSeq r T) (Nat.succ_le_of_lt v.isLt)
    let k : ℕ := (m - (maxSubsetPartialSum r T - (r : ℤ) + 1)).toNat
    have hk_lt : k < r := by omega
    have hm_eq : maxSubsetPartialSum r T - (r : ℤ) + 1 + (k : ℤ) = m := by omega
    refine ⟨⟨k, hk_lt⟩, Finset.mem_univ _, ?_⟩
    symm
    apply eq_firstPrefixIndex (weightSeq_le_one r T)
    · simpa only [hm_eq, ← subsetPartialSum_def] using hsucc
    · intro j hj
      have hle := hpref j hj
      simp only [hm_eq, ← subsetPartialSum_def]
      omega
  · rintro ⟨t, _, rfl⟩
    have ht : t.1 < r := t.isLt
    have hm₁ : 1 ≤ maxSubsetPartialSum r T - (r : ℤ) + 1 + (t.1 : ℤ) := by omega
    have hmM : maxSubsetPartialSum r T - (r : ℤ) + 1 + (t.1 : ℤ) ≤
        maxPrefixSum (weightSeq r T) := by
      rw [← maxSubsetPartialSum_def]
      omega
    have spec := firstPrefixIndex_spec (weightSeq r T) (weightSeq_le_one r T)
      (maxSubsetPartialSum r T - (r : ℤ) + 1 + (t.1 : ℤ)) hm₁ hmM
    have hprev_eq : subsetPartialSum r T
        (firstPrefixIndex (weightSeq r T) (weightSeq_le_one r T)
          (maxSubsetPartialSum r T - (r : ℤ) + 1 + (t.1 : ℤ)) hm₁ hmM).1 =
        maxSubsetPartialSum r T - (r : ℤ) + 1 + (t.1 : ℤ) - 1 := by
      rw [subsetPartialSum_def]
      exact spec.2.2.1
    have hw_eq : weightSeq r T
        (firstPrefixIndex (weightSeq r T) (weightSeq_le_one r T)
          (maxSubsetPartialSum r T - (r : ℤ) + 1 + (t.1 : ℤ)) hm₁ hmM) = 1 :=
      spec.2.2.2
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have hlt : subsetPartialSum r T k <
          maxSubsetPartialSum r T - (r : ℤ) + 1 + (t.1 : ℤ) := by
        rw [subsetPartialSum_def]
        exact spec.2.1 k hk
      omega
    · omega
    · intro hmem
      rw [weightSeq_of_mem r hmem] at hw_eq
      omega

/-- Cardinality of `childrenSet r T`: for `1 ≤ r`, `n = (ℓ + 1) * r + ℓ`, and `T.card = ℓ`, we
have `(childrenSet r T).card = r`. -/
theorem card_childrenSet {n ℓ r : ℕ} (hr : 1 ≤ r) (hn : n = (ℓ + 1) * r + ℓ)
    {T : Finset (Fin n)} (hT : T.card = ℓ) :
    (childrenSet r T).card = r := by
  obtain ⟨hrM, hEq⟩ := childrenSet_eq_image_firstPrefixIndex hr hn hT
  rw [hEq, Finset.card_image_of_injective]
  · simp
  · intro t₁ t₂ hidx
    have ht₁ : t₁.1 < r := t₁.isLt
    have ht₂ : t₂.1 < r := t₂.isLt
    have s₁ := (firstPrefixIndex_spec (weightSeq r T) (weightSeq_le_one r T)
      (maxSubsetPartialSum r T - (r : ℤ) + 1 + (t₁.1 : ℤ))
      (by omega) (by rw [← maxSubsetPartialSum_def]; omega)).1
    have s₂ := (firstPrefixIndex_spec (weightSeq r T) (weightSeq_le_one r T)
      (maxSubsetPartialSum r T - (r : ℤ) + 1 + (t₂.1 : ℤ))
      (by omega) (by rw [← maxSubsetPartialSum_def]; omega)).1
    have hidx' :
        firstPrefixIndex (weightSeq r T) (weightSeq_le_one r T)
            (maxSubsetPartialSum r T - (r : ℤ) + 1 + (t₁.1 : ℤ))
            (by omega) (by rw [← maxSubsetPartialSum_def]; omega) =
          firstPrefixIndex (weightSeq r T) (weightSeq_le_one r T)
            (maxSubsetPartialSum r T - (r : ℤ) + 1 + (t₂.1 : ℤ))
            (by omega) (by rw [← maxSubsetPartialSum_def]; omega) :=
      hidx
    have hm_eq : maxSubsetPartialSum r T - (r : ℤ) + 1 + (t₁.1 : ℤ) =
        maxSubsetPartialSum r T - (r : ℤ) + 1 + (t₂.1 : ℤ) := by
      rw [← s₁, ← s₂, hidx']
    ext
    omega

end ChildrenCharacterization

section WorkedExample

/-- Worked example for $\ell = 3$, $r = 2$, $n = 11$, and the subset $\{3, 4, 10\} \subseteq
\{1, \dots, 11\}$ (represented 0-indexed on `Fin 11` as `T = {2, 3, 9}`): verifies the weight
sequence, the partial sum sequence `[0, 1, 2, 0, -2, -1, 0, 1, 2, 3, 1, 2]`, the maximum partial
sum `M = 3`, and the extension set `C_T = {1, 8}` (1-indexed `{2, 9}`). -/
theorem example_ps_eleven_three_two :
    let T : Finset (Fin 11) := {2, 3, 9}
    T.card = 3 ∧
      List.ofFn (weightSeq 2 T) = [1, 1, -2, -2, 1, 1, 1, 1, 1, -2, 1] ∧
      List.ofFn (fun k : Fin 12 ↦ subsetPartialSum 2 T k.1) =
        [0, 1, 2, 0, -2, -1, 0, 1, 2, 3, 1, 2] ∧
      maxSubsetPartialSum 2 T = 3 ∧
      childrenSet 2 T = {1, 8} := by
  let T : Finset (Fin 11) := {2, 3, 9}
  have hcard : T.card = 3 := by decide
  have hwlist : List.ofFn (weightSeq 2 T) = [1, 1, -2, -2, 1, 1, 1, 1, 1, -2, 1] := by
    have hw : weightSeq 2 T = fun i ↦ if i ∈ T then (-2 : ℤ) else 1 :=
      funext fun i ↦ weightSeq_def 2 T i
    rw [hw]
    decide
  have hbound : ∀ k : Fin 12, subsetPartialSum 2 T k.1 ≤ 3 := by
    simp only [subsetPartialSum_def, prefixSum_def, weightSeq_def]
    decide
  have hlist :
      List.ofFn (fun k : Fin 12 ↦ subsetPartialSum 2 T k.1) =
        [0, 1, 2, 0, -2, -1, 0, 1, 2, 3, 1, 2] := by
    simp only [subsetPartialSum_def, prefixSum_def, weightSeq_def]
    decide
  have hmax : maxSubsetPartialSum 2 T = 3 := by
    apply le_antisymm
    · obtain ⟨k, hk11, hkeq⟩ := exists_prefixSum_eq_maxPrefixSum (weightSeq 2 T)
      rw [maxSubsetPartialSum_def, ← hkeq, ← subsetPartialSum_def]
      exact hbound ⟨k, by omega⟩
    · have h9 : subsetPartialSum 2 T 9 = 3 := by
        simp only [subsetPartialSum_def, prefixSum_def, weightSeq_def]
        decide
      rw [maxSubsetPartialSum_def, ← h9, subsetPartialSum_def]
      exact prefixSum_le_maxPrefixSum (weightSeq 2 T) (by decide)
  have hchild : childrenSet 2 T = {1, 8} := by
    ext v
    rw [mem_childrenSet_iff_prefixMax (ℓ := 3) rfl hcard, hmax]
    simp only [subsetPartialSum_def, prefixSum_def, weightSeq_def]
    revert v
    decide
  exact ⟨hcard, hwlist, hlist, hmax, hchild⟩

end WorkedExample

section CriticalCasePacking

/-- The critical-case family of intervals $\{[A, A \cup C_A] : A \in \binom{[n]}{\ell}\}$. -/
noncomputable def criticalIntervalFamily (n ℓ r : ℕ) : Finset (Finset (Finset (Fin n))) :=
  ((Finset.univ : Finset (Fin n)).powersetCard ℓ).image
    fun A ↦ Finset.Icc A (A ∪ childrenSet r A)

/-- Definitional unfolding of `criticalIntervalFamily`. -/
theorem criticalIntervalFamily_def (n ℓ r : ℕ) :
    criticalIntervalFamily n ℓ r =
      ((Finset.univ : Finset (Fin n)).powersetCard ℓ).image
        (fun A ↦ Finset.Icc A (A ∪ childrenSet r A)) := by
  rfl

/-- Disjointness of any two distinct constructed intervals $[A_1, A_1 \cup C_{A_1}]$ and
$[A_2, A_2 \cup C_{A_2}]$ in the critical case $n = (\ell + 1) r + \ell$. -/
theorem disjoint_critical_intervals {n ℓ r : ℕ} (hn : n = (ℓ + 1) * r + ℓ)
    {A₁ A₂ : Finset (Fin n)} (hA₁ : A₁.card = ℓ) (hA₂ : A₂.card = ℓ) (hne : A₁ ≠ A₂) :
    Disjoint (Finset.Icc A₁ (A₁ ∪ childrenSet r A₁))
      (Finset.Icc A₂ (A₂ ∪ childrenSet r A₂)) := by
  rw [Finset.disjoint_left]
  intro H hH₁ hH₂
  rw [Finset.mem_Icc] at hH₁ hH₂
  let D : Finset (Fin n) := A₁ \ A₂
  let E : Finset (Fin n) := A₂ \ A₁
  have hDE_disj : Disjoint D E := by
    rw [Finset.disjoint_left]
    intro x hxD hxE
    exact (Finset.mem_sdiff.mp hxD).2 (Finset.mem_sdiff.mp hxE).1
  have hD_ne : D.Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hE_ne : E.Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hne.symm (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hD_sub : D ⊆ childrenSet r A₂ := by
    intro x hxD
    have hxA₁ : x ∈ A₁ := (Finset.mem_sdiff.mp hxD).1
    have hxnotA₂ : x ∉ A₂ := (Finset.mem_sdiff.mp hxD).2
    have hxH : x ∈ H := hH₁.1 hxA₁
    have hxU : x ∈ A₂ ∪ childrenSet r A₂ := hH₂.2 hxH
    rcases Finset.mem_union.mp hxU with hxA₂ | hxC
    · exact False.elim (hxnotA₂ hxA₂)
    · exact hxC
  have hE_sub : E ⊆ childrenSet r A₁ := by
    intro x hxE
    have hxA₂ : x ∈ A₂ := (Finset.mem_sdiff.mp hxE).1
    have hxnotA₁ : x ∉ A₁ := (Finset.mem_sdiff.mp hxE).2
    have hxH : x ∈ H := hH₂.1 hxA₂
    have hxU : x ∈ A₁ ∪ childrenSet r A₁ := hH₁.2 hxH
    rcases Finset.mem_union.mp hxU with hxA₁ | hxC
    · exact False.elim (hxnotA₁ hxA₁)
    · exact hxC
  obtain ⟨d, hdD, e, heE, hadj⟩ := exists_cyclic_adj_of_disjoint_nonempty hDE_disj hD_ne hE_ne
  have hde_ne : d ≠ e := fun h ↦ Finset.disjoint_left.mp hDE_disj hdD (h ▸ heE)
  let I : Finset (Fin n) := cyclicIco d e
  let J : Finset (Fin n) := cyclicIco e d
  have hd_C₂ : d ∈ childrenSet r A₂ := hD_sub hdD
  have he_C₁ : e ∈ childrenSet r A₁ := hE_sub heE
  have hsum_I_A₂ : ∑ i ∈ I, weightSeq r A₂ i ≤ (r : ℤ) := by
    rw [sum_cyclicIco_eq_cyclicPartialSum (weightSeq r A₂) hde_ne]
    exact (mem_childrenSet_iff_cyclicPartialSum_le.mp hd_C₂).2
      (cyclicDist d e - 1) (lt_of_le_of_lt (Nat.sub_le _ _) (cyclicDist_lt d e))
  have hsum_J_A₁ : ∑ i ∈ J, weightSeq r A₁ i ≤ (r : ℤ) := by
    rw [sum_cyclicIco_eq_cyclicPartialSum (weightSeq r A₁) hde_ne.symm]
    exact (mem_childrenSet_iff_cyclicPartialSum_le.mp he_C₁).2
      (cyclicDist e d - 1) (lt_of_le_of_lt (Nat.sub_le _ _) (cyclicDist_lt e d))
  have hd_in_I : d ∈ I := left_mem_cyclicIco_iff.mpr hde_ne
  have hagree : ∀ i ∈ I.erase d, weightSeq r A₁ i = weightSeq r A₂ i := by
    intro i hi
    have hnotDE : i ∉ D ∪ E := Finset.disjoint_left.mp hadj hi
    have hiff : i ∈ A₁ ↔ i ∈ A₂ := by
      constructor
      · intro hi₁
        by_contra hi₂
        exact hnotDE (Finset.mem_union_left E (Finset.mem_sdiff.mpr ⟨hi₁, hi₂⟩))
      · intro hi₂
        by_contra hi₁
        exact hnotDE (Finset.mem_union_right D (Finset.mem_sdiff.mpr ⟨hi₂, hi₁⟩))
    simp [weightSeq_def, hiff]
  have hdA₁ : d ∈ A₁ := (Finset.mem_sdiff.mp hdD).1
  have hdnotA₂ : d ∉ A₂ := (Finset.mem_sdiff.mp hdD).2
  have hI_rel : ∑ i ∈ I, weightSeq r A₁ i = ∑ i ∈ I, weightSeq r A₂ i - ((r : ℤ) + 1) := by
    rw [← Finset.add_sum_erase _ _ hd_in_I,
      ← Finset.add_sum_erase _ (weightSeq r A₂) hd_in_I,
      Finset.sum_congr rfl hagree, weightSeq_of_mem r hdA₁, weightSeq_of_notMem r hdnotA₂]
    ring
  have htot_A₁ : ∑ i : Fin n, weightSeq r A₁ i = (r : ℤ) := by
    have := subsetPartialSum_self_of_card_eq hn hA₁
    rwa [subsetPartialSum_def, prefixSum_self] at this
  have hpart_A₁ :
      ∑ i : Fin n, weightSeq r A₁ i =
        (∑ i ∈ I, weightSeq r A₁ i) + ∑ i ∈ J, weightSeq r A₁ i := by
    rw [← Finset.sum_union (disjoint_cyclicIco hde_ne), cyclicIco_union_cyclicIco hde_ne]
  linarith

/-- The family `criticalIntervalFamily n ℓ r` is an interval packing of size $\binom{n}{\ell}$
when `1 ≤ r` and `n = (ℓ + 1) * r + ℓ`. -/
theorem isIntervalPacking_criticalIntervalFamily {n ℓ r : ℕ} (hr : 1 ≤ r)
    (hn : n = (ℓ + 1) * r + ℓ) :
    IsIntervalPacking ℓ (ℓ + r) (criticalIntervalFamily n ℓ r) ∧
      (criticalIntervalFamily n ℓ r).card = n.choose ℓ := by
  have hinj : Set.InjOn (fun A ↦ Finset.Icc A (A ∪ childrenSet r A))
      ((Finset.univ : Finset (Fin n)).powersetCard ℓ : Set (Finset (Fin n))) := by
    intro A₁ _ A₂ _ hEq
    exact (eq_endpoints_of_Icc_eq Finset.subset_union_left Finset.subset_union_left hEq).1
  refine ⟨isIntervalPacking_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro I hI
    rw [criticalIntervalFamily_def, Finset.mem_image] at hI
    rcases hI with ⟨A, hA, rfl⟩
    have hAcard : A.card = ℓ := (Finset.mem_powersetCard.mp hA).2
    refine isMaximalInterval_iff.mpr
      ⟨A, A ∪ childrenSet r A, Finset.subset_union_left, hAcard, ?_, rfl⟩
    rw [Finset.card_union_of_disjoint (disjoint_childrenSet r A), hAcard,
      card_childrenSet hr hn hAcard]
  · intro I₁ hI₁ I₂ hI₂ hne
    rw [Finset.mem_coe, criticalIntervalFamily_def, Finset.mem_image] at hI₁ hI₂
    rcases hI₁ with ⟨A₁, hA₁, rfl⟩
    rcases hI₂ with ⟨A₂, hA₂, rfl⟩
    have hAne : A₁ ≠ A₂ := fun h ↦ hne (by rw [h])
    exact disjoint_critical_intervals hn
      (Finset.mem_powersetCard.mp hA₁).2 (Finset.mem_powersetCard.mp hA₂).2 hAne
  · rw [criticalIntervalFamily_def, Finset.card_image_of_injOn hinj,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Critical-case interval packing theorem: let $\ell \ge 0$ and $r \ge 1$. If
$n = (\ell + 1) r + \ell$, then $\nu_{n; \ell, \ell + r} = \binom{n}{\ell}$. -/
theorem intervalPackingNum_critical {n ℓ r : ℕ} (hr : 1 ≤ r) (hn : n = (ℓ + 1) * r + ℓ) :
    intervalPackingNum (Fin n) ℓ (ℓ + r) = n.choose ℓ := by
  refine le_antisymm ?_ ?_
  · simpa using intervalPackingNum_le_choose (Fin n) ℓ (ℓ + r)
  · obtain ⟨hpack, hcard⟩ := isIntervalPacking_criticalIntervalFamily hr hn
    exact hcard ▸ card_le_intervalPackingNum hpack

end CriticalCasePacking

end Papers.arxiv_2607_04794
