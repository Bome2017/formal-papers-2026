module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import Papers.arxiv_2608_15257.HammingBalls
public import Papers.arxiv_2608_15257.Threads

import Mathlib.Data.Finset.Max
import Papers.arxiv_2608_15257.PairCover

/-!
# Quota Form of Thread Compatibility and the Constant-Weight Quota Theorem

This module formalizes the set-system translation of thread compatibility (`\eqref{eq:quotaform}`,
`\eqref{eq:distancebound}`, `\eqref{eq:pairoverlap}`) from Section 3 and
the constant-weight quota theorem from Section 4 of Qi
Wu and Yong Lu, *A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`).

## Main declarations

- `threadTarget`: maps a thread length `t` and a far-end color `X : {s : Finset (Fin (2 * k + 1))
  // s.card = k}` to `X.1` when `Even t` and to `Finset.univ \ X.1` when `Odd t`, with unfolding and
  cardinality lemmas `threadTarget_def`, `threadTarget_of_even`, `threadTarget_of_odd`, and
  `card_threadTarget`.
- `isThreadCompatible_iff_le_card_inter_threadTarget`: quota reformulation `\eqref{eq:quotaform}`
  expressing `IsThreadCompatible k t S X` as `k - t / 2 ≤ (S.1 ∩ threadTarget t X).card`.
- `isThreadCompatible_add_iff_hammingDist_threadTarget_le`: Hamming-distance form
  `\eqref{eq:distancebound}` of `(t₁ + t₂)`-compatibility.
- `isThreadCompatible_add_iff_quota_pairOverlap`: pairwise overlap form `\eqref{eq:pairoverlap}`
  for thread lengths `t₁, t₂ ≤ 2 * k`.
- `exists_subset_card_eq_le_card_inter`: the constant-weight quota theorem,
  combining the Hamming-ball common-point lemma (`exists_hammingDist_add_le_of_card_eq`) and the
  weighted pair-cover bound (`pairCover_weighted_card_bound`) to extract a `k`-subset meeting every
  target set `A i` in at least `q i` elements.

## Source correspondence

Corresponds to `A_Proof_of_the_Chen__Raspaud_Conjecture.tex`:
- Section 3 (, lines 368--395): `threadTarget`, `\eqref{eq:quotaform}`
  (`isThreadCompatible_iff_le_card_inter_threadTarget`), `\eqref{eq:distancebound}`
  (`isThreadCompatible_add_iff_hammingDist_threadTarget_le`), and `\eqref{eq:pairoverlap}`
  (`isThreadCompatible_add_iff_quota_pairOverlap`).
- Section 4 (, Theorem 4.1 , lines 592--695):
  `exists_subset_card_eq_le_card_inter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open Finset

/-! ### 1. Thread-Target Sets and Compatibility Bridges -/

section ThreadTargetAndBridges

/-- The target subset `A ⊆ Fin (2 * k + 1)` associated with a far-end color `X` and thread length
`t`: `X.1` when `t` is even (`p = 0`) and `Finset.univ \ X.1` when `t` is odd (`p = 1`). -/
def threadTarget {k : ℕ} (t : ℕ) (X : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    Finset (Fin (2 * k + 1)) :=
  if Even t then X.1 else Finset.univ \ X.1

/-- Definitional expansion of `threadTarget`. -/
theorem threadTarget_def {k : ℕ} (t : ℕ)
    (X : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    threadTarget t X = if Even t then X.1 else Finset.univ \ X.1 := by
  rfl

/-- Evaluation of `threadTarget` for even thread lengths. -/
@[simp]
theorem threadTarget_of_even {k t : ℕ} (ht : Even t)
    (X : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    threadTarget t X = X.1 := by
  simp [threadTarget_def, ht]

/-- Evaluation of `threadTarget` for odd thread lengths. -/
@[simp]
theorem threadTarget_of_odd {k t : ℕ} (ht : Odd t)
    (X : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    threadTarget t X = Finset.univ \ X.1 := by
  simp [threadTarget_def, Nat.not_even_iff_odd.mpr ht]

/-- The cardinality of `threadTarget t X` is `k + t % 2`. -/
theorem card_threadTarget {k t : ℕ} (X : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    (threadTarget t X).card = k + t % 2 := by
  rcases Nat.even_or_odd t with hev | hodd
  · rw [threadTarget_of_even hev, X.2, Nat.even_iff.mp hev, add_zero]
  · rw [threadTarget_of_odd hodd, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, X.2, Nat.odd_iff.mp hodd]
    omega

/-- Complement-intersection identity for two `k`-subsets of `Fin (2 * k + 1)`. -/
private lemma card_inter_sdiff_univ {k : ℕ}
    (S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    (S.1 ∩ (Finset.univ \ X.1)).card + (S.1 ∩ X.1).card = k := by
  have hu : (S.1 ∩ (Finset.univ \ X.1)) ∪ (S.1 ∩ X.1) = S.1 := by
    ext x
    simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
    tauto
  have hd : Disjoint (S.1 ∩ (Finset.univ \ X.1)) (S.1 ∩ X.1) := by
    refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    exact (mem_sdiff.mp (mem_inter.mp hx₁).2).2 (mem_inter.mp hx₂).2
  rw [← card_union_of_disjoint hd, hu, S.2]

/-- Quota characterization `\eqref{eq:quotaform}`: `IsThreadCompatible k t S X` holds if and only
if `S` meets `threadTarget t X` in at least `k - t / 2` elements. -/
theorem isThreadCompatible_iff_le_card_inter_threadTarget {k t : ℕ}
    (S X : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    IsThreadCompatible k t S X ↔ k - t / 2 ≤ (S.1 ∩ threadTarget t X).card := by
  rcases Nat.even_or_odd t with hev | hodd
  · rw [isThreadCompatible_iff_of_even hev, threadTarget_of_even hev]
    omega
  · rw [isThreadCompatible_iff_of_odd hodd, threadTarget_of_odd hodd]
    have hcomp := card_inter_sdiff_univ S X
    obtain ⟨m, rfl⟩ := hodd
    have hdiv₁ : (2 * m + 1 - 1) / 2 = m := by omega
    have hdiv₂ : (2 * m + 1) / 2 = m := by omega
    rw [hdiv₁, hdiv₂]
    omega

/-- Hamming-distance characterization `\eqref{eq:distancebound}`: two far-end colors `X₁, X₂` are
`(t₁ + t₂)`-compatible if and only if the Hamming distance between the characteristic vectors of
`threadTarget t₁ X₁` and `threadTarget t₂ X₂` is at most `t₁ + t₂`. -/
theorem isThreadCompatible_add_iff_hammingDist_threadTarget_le {k t₁ t₂ : ℕ}
    (X₁ X₂ : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    IsThreadCompatible k (t₁ + t₂) X₁ X₂ ↔
      hammingDist (indicatorBool (threadTarget t₁ X₁))
        (indicatorBool (threadTarget t₂ X₂)) ≤ t₁ + t₂ := by
  have h12 := hammingDist_indicatorBool_add_two_mul_inter X₁.1 X₂.1
  have hX₁ : X₁.1.card = k := X₁.2
  have hX₂ : X₂.1.card = k := X₂.2
  rcases Nat.even_or_odd t₁ with h₁ | h₁ <;> rcases Nat.even_or_odd t₂ with h₂ | h₂
  · have hev : Even (t₁ + t₂) := h₁.add h₂
    rw [isThreadCompatible_iff_of_even hev, threadTarget_of_even h₁, threadTarget_of_even h₂]
    omega
  · have hodd : Odd (t₁ + t₂) := h₁.add_odd h₂
    rw [isThreadCompatible_iff_of_odd hodd, threadTarget_of_even h₁, threadTarget_of_odd h₂]
    have hd := hammingDist_indicatorBool_add_two_mul_inter X₁.1 (Finset.univ \ X₂.1)
    have hcomp := card_inter_sdiff_univ X₁ X₂
    have hdiff_card : (Finset.univ \ X₂.1).card = k + 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hX₂]; omega
    rw [hX₁, hdiff_card] at hd
    have hpos : 1 ≤ t₁ + t₂ := by obtain ⟨m, hm⟩ := hodd; omega
    omega
  · have hodd : Odd (t₁ + t₂) := h₁.add_even h₂
    rw [isThreadCompatible_iff_of_odd hodd, threadTarget_of_odd h₁, threadTarget_of_even h₂]
    have hd := hammingDist_indicatorBool_add_two_mul_inter (Finset.univ \ X₁.1) X₂.1
    have hcomp := card_inter_sdiff_univ X₂ X₁
    have hdiff_card : (Finset.univ \ X₁.1).card = k + 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hX₁]; omega
    rw [hdiff_card, hX₂, inter_comm] at hd
    rw [inter_comm X₂.1 X₁.1] at hcomp
    have hpos : 1 ≤ t₁ + t₂ := by obtain ⟨m, hm⟩ := hodd; omega
    omega
  · have hev : Even (t₁ + t₂) := h₁.add_odd h₂
    rw [isThreadCompatible_iff_of_even hev, threadTarget_of_odd h₁, threadTarget_of_odd h₂,
      hammingDist_indicatorBool_compl_left]
    omega

/-- Pairwise overlap characterization `\eqref{eq:pairoverlap}`: for thread lengths `t₁, t₂ ≤ 2 * k`,
`IsThreadCompatible k (t₁ + t₂) X₁ X₂` is equivalent to
`(k - t₁ / 2) + (k - t₂ / 2) ≤ (threadTarget t₁ X₁ ∩ threadTarget t₂ X₂).card + k`. -/
theorem isThreadCompatible_add_iff_quota_pairOverlap {k t₁ t₂ : ℕ}
    (ht₁ : t₁ ≤ 2 * k) (ht₂ : t₂ ≤ 2 * k)
    (X₁ X₂ : {s : Finset (Fin (2 * k + 1)) // s.card = k}) :
    IsThreadCompatible k (t₁ + t₂) X₁ X₂ ↔
      (k - t₁ / 2) + (k - t₂ / 2) ≤ (threadTarget t₁ X₁ ∩ threadTarget t₂ X₂).card + k := by
  rw [isThreadCompatible_add_iff_hammingDist_threadTarget_le]
  have hd := hammingDist_indicatorBool_add_two_mul_inter (threadTarget t₁ X₁) (threadTarget t₂ X₂)
  rw [card_threadTarget, card_threadTarget] at hd
  omega

end ThreadTargetAndBridges

/-! ### 2. The Constant-Weight Quota Theorem -/

section QuotaTheorem

private lemma card_filter_zero_add_sum_eq {ι : Type*} [Fintype ι]
    {p q : ι → ℕ} (hp : ∀ i, p i ≤ 1) :
    (∑ i : ι, (2 * q i + 1 - p i)) =
      2 * (∑ i : ι, q i) + (Finset.univ.filter fun i ↦ p i = 0).card := by
  classical
  rw [Finset.mul_sum, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi := hp i
  by_cases hi : p i = 0 <;> simp [hi]; omega

/-- Slack identity `\eqref{eq:slack}` relating the Hamming-ball slack `t - d_H(Y, A)` to the
weight offset `k - |Y|` and target intersection `|Y ∩ A| - q`. -/
private lemma slack_eq_identity {U : Type*} [Fintype U] [DecidableEq U] {k : ℕ}
    {A Y : Finset U} {p q : ℕ} (hq : q ≤ k) (hA : A.card = k + p) :
    ((2 * (k - q) + p : ℕ) : ℤ) -
        (hammingDist (indicatorBool Y) (indicatorBool A) : ℤ) =
      (k : ℤ) - (Y.card : ℤ) + 2 * (((Y ∩ A).card : ℤ) - (q : ℤ)) := by
  have hd := hammingDist_indicatorBool_add_two_mul_inter Y A
  omega

/-- Step 1 of : existence of a feasible subset `Y : Finset U` via
. -/
private lemma exists_feasible_subset {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι]
    {k : ℕ} (hU : Fintype.card U = 2 * k + 1)
    {A : ι → Finset U} {p q : ι → ℕ}
    (hp : ∀ i, p i ≤ 1) (hA : ∀ i, (A i).card = k + p i) (hq : ∀ i, 1 ≤ q i ∧ q i ≤ k)
    (hpair : ∀ i j, i ≠ j → q i + q j ≤ (A i ∩ A j).card + k)
    (htot : 2 * (∑ i, q i) + (Finset.univ.filter fun i ↦ p i = 0).card ≤ 4 * k + 1) :
    ∃ Y : Finset U, ∀ i,
      hammingDist (indicatorBool Y) (indicatorBool (A i)) ≤ 2 * (k - q i) + p i := by
  let a : ι → ℕ := fun i ↦ 2 * q i + 1 - p i
  have ha_pos : ∀ i, 1 ≤ a i := fun i ↦ by
    have hqi := (hq i).1
    have hpi := hp i
    dsimp only [a]; omega
  have ha_le : ∀ i, a i ≤ 2 * k + 1 := fun i ↦ by
    have hqi := (hq i).2
    have hpi := hp i
    dsimp only [a]; omega
  have ha_pair : ∀ i j, i ≠ j →
      hammingDist (indicatorBool (A i)) (indicatorBool (A j)) + a i + a j ≤
        2 * (2 * k + 1) := by
    intro i j hij
    have hd := hammingDist_indicatorBool_add_two_mul_inter (A i) (A j)
    have hAi := hA i
    have hAj := hA j
    have hpi := hp i
    have hpj := hp j
    have hqi := (hq i).1
    have hqj := (hq j).1
    have hpij := hpair i j hij
    dsimp only [a]
    omega
  have ha_tot : ∑ i, a i ≤ 2 * (2 * k + 1) - 1 := by
    dsimp only [a]
    rw [card_filter_zero_add_sum_eq hp]
    omega
  obtain ⟨y, hy⟩ := exists_hammingDist_add_le_of_card_eq hU ha_pos ha_le ha_pair ha_tot
  obtain ⟨Y, rfl⟩ := indicatorBool_surjective y
  refine ⟨Y, fun i ↦ ?_⟩
  have hyi := hy i
  have hqi := (hq i).2
  have hpi := hp i
  dsimp only [a] at hyi
  omega

/-- Even parity of `(Y.card : ℤ) - k` for a feasible `Y` minimizing `Int.natAbs ((Y.card : ℤ) - k)`.
-/
private lemma even_card_sub_of_min_feasible {U ι : Type*} [Fintype U] [DecidableEq U]
    {k : ℕ} (hU : Fintype.card U = 2 * k + 1)
    {A : ι → Finset U} {p q : ι → ℕ}
    (hA : ∀ i, (A i).card = k + p i) (hq : ∀ i, 1 ≤ q i ∧ q i ≤ k)
    (Y : Finset U)
    (hY_feas : ∀ i, hammingDist (indicatorBool Y) (indicatorBool (A i)) ≤ 2 * (k - q i) + p i)
    (hY_min : ∀ Y' : Finset U,
      (∀ i, hammingDist (indicatorBool Y') (indicatorBool (A i)) ≤ 2 * (k - q i) + p i) →
        Int.natAbs ((Y.card : ℤ) - k) ≤ Int.natAbs ((Y'.card : ℤ) - k)) :
    Even (Int.natAbs ((Y.card : ℤ) - k)) := by
  by_contra hnot_even
  have hodd_dist : ∀ i,
      hammingDist (indicatorBool Y) (indicatorBool (A i)) + 1 ≤ 2 * (k - q i) + p i := by
    intro i
    have hslack := slack_eq_identity (Y := Y) (hq i).2 (hA i)
    have hfeas := hY_feas i
    have hmod : ((Y.card : ℤ) - k) % 2 ≠ 0 := by
      intro hm
      apply hnot_even
      obtain ⟨m, hm'⟩ := Int.dvd_of_emod_eq_zero hm
      refine ⟨m.natAbs, ?_⟩
      omega
    omega
  rcases Nat.lt_trichotomy Y.card k with hlt | heq | hgt
  · have hlt_univ : Y.card < (Finset.univ : Finset U).card := by
      rw [card_univ, hU]; omega
    obtain ⟨x, -, hxY⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    have hfeas' : ∀ i,
        hammingDist (indicatorBool (insert x Y)) (indicatorBool (A i)) ≤ 2 * (k - q i) + p i :=
      fun i ↦ (hammingDist_indicatorBool_insert_le Y (A i) x).trans (hodd_dist i)
    have hcard_ins : (insert x Y).card = Y.card + 1 := card_insert_of_notMem hxY
    have hmin := hY_min (insert x Y) hfeas'
    rw [hcard_ins] at hmin
    omega
  · apply hnot_even
    rw [heq]
    simp
  · have hpos : 0 < Y.card := by omega
    obtain ⟨x, hxY⟩ := Finset.card_pos.mp hpos
    have hfeas' : ∀ i,
        hammingDist (indicatorBool (Y.erase x)) (indicatorBool (A i)) ≤ 2 * (k - q i) + p i :=
      fun i ↦ (hammingDist_indicatorBool_erase_le Y (A i) x).trans (hodd_dist i)
    have hcard_er : (Y.erase x).card = Y.card - 1 := card_erase_of_mem hxY
    have hmin := hY_min (Y.erase x) hfeas'
    rw [hcard_er] at hmin
    omega

/-- Case 1 (`|Y| = k + 2h`, `h ≥ 1`) in the proof of : deleting any pair of
points in `Y` must fail some tight constraint, so the tight intersections `Y ∩ A i` cover all pairs
of `Y`, contradicting `pairCover_weighted_sub_card_bound` and the total demand bound. -/
private lemma quota_case_above {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι]
    {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (hU : Fintype.card U = 2 * k + 1)
    {A : ι → Finset U} {p q : ι → ℕ}
    (hp : ∀ i, p i ≤ 1) (hA : ∀ i, (A i).card = k + p i) (hq : ∀ i, 1 ≤ q i ∧ q i ≤ k)
    (htot : 2 * (∑ i, q i) + (Finset.univ.filter fun i ↦ p i = 0).card ≤ 4 * k + 1)
    (Y : Finset U) (hY_card : Y.card = k + 2 * h)
    (hY_feas : ∀ i, hammingDist (indicatorBool Y) (indicatorBool (A i)) ≤ 2 * (k - q i) + p i)
    (hY_min : ∀ Y' : Finset U,
      (∀ i, hammingDist (indicatorBool Y') (indicatorBool (A i)) ≤ 2 * (k - q i) + p i) →
        Int.natAbs ((Y.card : ℤ) - k) ≤ Int.natAbs ((Y'.card : ℤ) - k)) :
    False := by
  classical
  let t : ι → ℕ := fun i ↦ 2 * (k - q i) + p i
  let I : Finset ι := Finset.univ.filter fun i ↦
    hammingDist (indicatorBool Y) (indicatorBool (A i)) = t i
  have htight_inter : ∀ i ∈ I, (Y ∩ A i).card = q i + h := by
    intro i hi
    have htight : hammingDist (indicatorBool Y) (indicatorBool (A i)) = t i :=
      (Finset.mem_filter.mp hi).2
    have hslack := slack_eq_identity (Y := Y) (hq i).2 (hA i)
    have hqi := (hq i).2
    dsimp only [t] at htight
    omega
  let N : ℕ := Fintype.card I
  let eI : Fin N ≃ I := (Fintype.equivFin I).symm
  let B : Fin N → Finset Y := fun j ↦ Finset.univ.filter fun x : Y ↦ x.1 ∈ A (eI j).1
  have hB_card : ∀ j : Fin N, (B j).card = (Y ∩ A (eI j).1).card := by
    intro j
    have hinj : ∀ a ∈ B j, ∀ b ∈ B j, a.1 = b.1 → a = b := fun a _ b _ hab ↦ Subtype.ext hab
    refine Finset.card_bij (fun a _ ↦ a.1) ?_ (fun a ha b hb ↦ hinj a ha b hb) ?_
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact Finset.mem_inter.mpr ⟨a.2, ha.2⟩
    · intro u hu
      obtain ⟨huY, huA⟩ := Finset.mem_inter.mp hu
      exact ⟨⟨u, huY⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩, rfl⟩
  have hB_eq : ∀ j : Fin N, (B j).card = q (eI j).1 + h :=
    fun j ↦ (hB_card j).trans (htight_inter (eI j).1 (eI j).2)
  have hY_fintype : Fintype.card Y = k + 2 * h := by
    rw [Fintype.card_coe, hY_card]
  have hproper : ∀ j : Fin N, B j ⊂ Finset.univ := by
    intro j
    rw [Finset.ssubset_univ_iff]
    intro htop
    have hcard_eq : (B j).card = Fintype.card Y := by rw [htop, Finset.card_univ]
    have hsub_le : (Y ∩ A (eI j).1).card ≤ (A (eI j).1).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hpi := hp (eI j).1
    have hAi := hA (eI j).1
    have hBj := hB_card j
    have htight_j := htight_inter (eI j).1 (eI j).2
    omega
  have hcov : ∀ x y : Y, x ≠ y → ∃ j : Fin N, x ∈ B j ∧ y ∈ B j := by
    intro x y hxy
    have hxy_val : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    let D : Finset U := {x.1, y.1}
    have hD_sub : D ⊆ Y := by
      intro u hu
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact x.2
      · exact y.2
    have hD_card : D.card = 2 := Finset.card_pair hxy_val
    have hYD_card : (Y \ D).card = k + 2 * h - 2 := by
      have := Finset.card_sdiff_add_card_eq_card hD_sub
      omega
    have hnot_feas : ¬ ∀ i : ι,
        hammingDist (indicatorBool (Y \ D)) (indicatorBool (A i)) ≤ t i := by
      intro hfeas'
      have hmin := hY_min (Y \ D) hfeas'
      omega
    push Not at hnot_feas
    obtain ⟨i, hi_lt⟩ := hnot_feas
    have hdiff := hammingDist_indicatorBool_sdiff_eq hD_sub (A i)
    have hslack := slack_eq_identity (Y := Y) (hq i).2 (hA i)
    have hfeas_i := hY_feas i
    have hqi := (hq i).2
    have hDA_le : (D ∩ A i).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq hD_card
    have htight_i : hammingDist (indicatorBool Y) (indicatorBool (A i)) = t i := by
      dsimp only [t] at hi_lt hfeas_i ⊢
      omega
    have hDA_eq : D.card ≤ (D ∩ A i).card := by omega
    have hDA_sub : D ⊆ A i := by
      have heq : D ∩ A i = D := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hDA_eq
      exact heq ▸ Finset.inter_subset_right
    have hi_mem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, htight_i⟩
    refine ⟨eI.symm ⟨i, hi_mem⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
        simpa [eI] using hDA_sub (Finset.mem_insert_self x.1 {y.1})⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by
        simpa [eI] using hDA_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y.1))⟩
  let ε : Fin N → ℕ := fun j ↦ p (eI j).1
  have hε : ∀ j, ε j ≤ 1 := fun j ↦ hp (eI j).1
  have hsize : ∀ j : Fin N,
      (2 * h - 1) + ε j ≤ (B j).card ∧
        (B j).card + (2 * h - 1) + 1 ≤ Fintype.card Y + ε j := by
    intro j
    have hBj := hB_eq j
    have hsub_le : (Y ∩ A (eI j).1).card ≤ (A (eI j).1).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hAi := hA (eI j).1
    have hsdiff_sub : (A (eI j).1 \ Y).card ≤ (Finset.univ \ Y).card :=
      Finset.card_le_card fun z hz ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩
    have hAY : (A (eI j).1 \ Y).card + (Y ∩ A (eI j).1).card = (A (eI j).1).card := by
      rw [inter_comm]; exact Finset.card_sdiff_add_card_inter (A (eI j).1) Y
    have hUY : (Finset.univ \ Y).card + Y.card = Fintype.card U :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y)
    have htight_j := htight_inter (eI j).1 (eI j).2
    have hpi := hp (eI j).1
    have hqi := (hq (eI j).1).1
    dsimp only [ε]
    omega
  have hpc := pairCover_weighted_sub_card_bound (Ω := Y) (s := 2 * h - 1)
    (by omega) (by omega) hproper hcov hε hsize
  have hsum_I : ∑ j : Fin N, (2 * (B j).card - (2 * h - 1) - ε j) =
      ∑ i ∈ I, (2 * q i + 1 - p i) := by
    have hcongr : ∑ j : Fin N, (2 * (B j).card - (2 * h - 1) - ε j) =
        ∑ j : Fin N, (2 * q (eI j).1 + 1 - p (eI j).1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hBj := hB_eq j
      have hqi := (hq (eI j).1).1
      have hpi := hp (eI j).1
      dsimp only [ε]
      omega
    rw [hcongr]
    exact Fintype.sum_equiv eI _ (fun i : I ↦ 2 * q i.1 + 1 - p i.1) (fun _ ↦ rfl) |>.trans
      (Finset.sum_coe_sort I fun i ↦ 2 * q i + 1 - p i)
  have hsum_le : ∑ i ∈ I, (2 * q i + 1 - p i) ≤ ∑ i : ι, (2 * q i + 1 - p i) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ I)
  have htot' : ∑ i : ι, (2 * q i + 1 - p i) ≤ 4 * k + 1 := by
    rw [card_filter_zero_add_sum_eq hp]
    exact htot
  omega

/-- Case 2 (`|Y| = k - 2h`, `h ≥ 1`) in the proof of : adding any pair of
points in `U \ Y` must fail some tight constraint, so the sets `(U \ Y) ∩ (U \ A i)` cover all
pairs of `U \ Y`, contradicting `pairCover_weighted_sub_card_bound` and the total demand bound. -/
private lemma quota_case_below {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι]
    {k h : ℕ} (hh : 1 ≤ h) (hU : Fintype.card U = 2 * k + 1)
    {A : ι → Finset U} {p q : ι → ℕ}
    (hp : ∀ i, p i ≤ 1) (hA : ∀ i, (A i).card = k + p i) (hq : ∀ i, 1 ≤ q i ∧ q i ≤ k)
    (htot : 2 * (∑ i, q i) + (Finset.univ.filter fun i ↦ p i = 0).card ≤ 4 * k + 1)
    (Y : Finset U) (hY_card : Y.card + 2 * h = k)
    (hY_feas : ∀ i, hammingDist (indicatorBool Y) (indicatorBool (A i)) ≤ 2 * (k - q i) + p i)
    (hY_min : ∀ Y' : Finset U,
      (∀ i, hammingDist (indicatorBool Y') (indicatorBool (A i)) ≤ 2 * (k - q i) + p i) →
        Int.natAbs ((Y.card : ℤ) - k) ≤ Int.natAbs ((Y'.card : ℤ) - k)) :
    False := by
  classical
  let t : ι → ℕ := fun i ↦ 2 * (k - q i) + p i
  let I : Finset ι := Finset.univ.filter fun i ↦
    hammingDist (indicatorBool Y) (indicatorBool (A i)) = t i
  let Z : Finset U := Finset.univ \ Y
  have hZ_card : Z.card = k + 1 + 2 * h := by
    have hUY : Z.card + Y.card = Fintype.card U :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Y)
    omega
  have htight_inter : ∀ i ∈ I, (Y ∩ A i).card + h = q i := by
    intro i hi
    have htight : hammingDist (indicatorBool Y) (indicatorBool (A i)) = t i :=
      (Finset.mem_filter.mp hi).2
    have hslack := slack_eq_identity (Y := Y) (hq i).2 (hA i)
    have hqi := (hq i).2
    dsimp only [t] at htight
    omega
  have htight_compl : ∀ i ∈ I, (Z ∩ (Finset.univ \ A i)).card = q i + h + 1 - p i := by
    intro i hi
    have htight_i := htight_inter i hi
    have hYA_c : (Y ∩ (Finset.univ \ A i)).card + (Y ∩ A i).card = Y.card := by
      have hu : (Y ∩ (Finset.univ \ A i)) ∪ (Y ∩ A i) = Y := by
        ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      have hd : Disjoint (Y ∩ (Finset.univ \ A i)) (Y ∩ A i) := by
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu₁).2).2 (Finset.mem_inter.mp hu₂).2
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hZA_c : (Z ∩ (Finset.univ \ A i)).card + (Y ∩ (Finset.univ \ A i)).card =
        (Finset.univ \ A i).card := by
      have hu : (Z ∩ (Finset.univ \ A i)) ∪ (Y ∩ (Finset.univ \ A i)) = Finset.univ \ A i := by
        ext u; simp only [Z, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      have hd : Disjoint (Z ∩ (Finset.univ \ A i)) (Y ∩ (Finset.univ \ A i)) := by
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
        have huZ := (Finset.mem_inter.mp hu₁).1
        have huY := (Finset.mem_inter.mp hu₂).1
        exact (Finset.mem_sdiff.mp huZ).2 huY
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hAc : (Finset.univ \ A i).card + (A i).card = Fintype.card U :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A i))
    have hAi := hA i
    have hpi := hp i
    omega
  let N : ℕ := Fintype.card I
  let eI : Fin N ≃ I := (Fintype.equivFin I).symm
  let B : Fin N → Finset Z := fun j ↦ Finset.univ.filter fun x : Z ↦ x.1 ∉ A (eI j).1
  have hB_card : ∀ j : Fin N, (B j).card = (Z ∩ (Finset.univ \ A (eI j).1)).card := by
    intro j
    refine Finset.card_bij (fun a _ ↦ a.1) ?_ (fun a _ b _ hab ↦ Subtype.ext hab) ?_
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact Finset.mem_inter.mpr ⟨a.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha.2⟩⟩
    · intro u hu
      obtain ⟨huZ, huAc⟩ := Finset.mem_inter.mp hu
      exact ⟨⟨u, huZ⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp huAc).2⟩, rfl⟩
  have hB_eq : ∀ j : Fin N, (B j).card = q (eI j).1 + h + 1 - p (eI j).1 :=
    fun j ↦ (hB_card j).trans (htight_compl (eI j).1 (eI j).2)
  have hZ_fintype : Fintype.card Z = k + 1 + 2 * h := by
    rw [Fintype.card_coe, hZ_card]
  have hproper : ∀ j : Fin N, B j ⊂ Finset.univ := by
    intro j
    rw [Finset.ssubset_univ_iff]
    intro htop
    have hcard_eq : (B j).card = Fintype.card Z := by rw [htop, Finset.card_univ]
    have hsub_le : (Z ∩ (Finset.univ \ A (eI j).1)).card ≤ (Finset.univ \ A (eI j).1).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hAc : (Finset.univ \ A (eI j).1).card + (A (eI j).1).card = Fintype.card U :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    have hAi := hA (eI j).1
    have hpi := hp (eI j).1
    have hBj := hB_card j
    omega
  have hcov : ∀ x y : Z, x ≠ y → ∃ j : Fin N, x ∈ B j ∧ y ∈ B j := by
    intro x y hxy
    have hxy_val : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    let D : Finset U := {x.1, y.1}
    have hD_sub : D ⊆ Z := by
      intro u hu
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact x.2
      · exact y.2
    have hD_disj : Disjoint Y D := by
      refine Finset.disjoint_left.mpr fun u huY huD ↦ ?_
      exact (Finset.mem_sdiff.mp (hD_sub huD)).2 huY
    have hD_card : D.card = 2 := Finset.card_pair hxy_val
    have hYD_card : (Y ∪ D).card = Y.card + 2 := by
      rw [Finset.card_union_of_disjoint hD_disj, hD_card]
    have hnot_feas : ¬ ∀ i : ι,
        hammingDist (indicatorBool (Y ∪ D)) (indicatorBool (A i)) ≤ t i := by
      intro hfeas'
      have hmin := hY_min (Y ∪ D) hfeas'
      omega
    push Not at hnot_feas
    obtain ⟨i, hi_lt⟩ := hnot_feas
    have hdiff := hammingDist_indicatorBool_union_eq hD_disj (A i)
    have hslack := slack_eq_identity (Y := Y) (hq i).2 (hA i)
    have hfeas_i := hY_feas i
    have hqi := (hq i).2
    have htight_i : hammingDist (indicatorBool Y) (indicatorBool (A i)) = t i := by
      dsimp only [t] at hi_lt hfeas_i ⊢
      omega
    have hDA_zero : (D ∩ A i).card = 0 := by omega
    have hDA_disj : Disjoint D (A i) := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp hDA_zero)
    have hi_mem : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, htight_i⟩
    refine ⟨eI.symm ⟨i, hi_mem⟩, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
        simpa [eI] using Finset.disjoint_left.mp hDA_disj (Finset.mem_insert_self x.1 {y.1})⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by
        simpa [eI] using Finset.disjoint_left.mp hDA_disj
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self y.1))⟩
  let ε : Fin N → ℕ := fun j ↦ 1 - p (eI j).1
  have hε : ∀ j, ε j ≤ 1 := fun j ↦ by dsimp only [ε]; omega
  have hsize : ∀ j : Fin N,
      2 * h + ε j ≤ (B j).card ∧ (B j).card + 2 * h + 1 ≤ Fintype.card Z + ε j := by
    intro j
    have hBj := hB_eq j
    have htight_j := htight_inter (eI j).1 (eI j).2
    have hsub_le : (Z ∩ (Finset.univ \ A (eI j).1)).card ≤ (Finset.univ \ A (eI j).1).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hAc : (Finset.univ \ A (eI j).1).card + (A (eI j).1).card = Fintype.card U :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    have hAi := hA (eI j).1
    have hpi := hp (eI j).1
    have hcompl_j := htight_compl (eI j).1 (eI j).2
    dsimp only [ε]
    omega
  have hpc := pairCover_weighted_sub_card_bound (Ω := Z) (s := 2 * h)
    (by omega) (by omega) hproper hcov hε hsize
  have hsum_I : ∑ j : Fin N, (2 * (B j).card - 2 * h - ε j) =
      ∑ i ∈ I, (2 * q i + 1 - p i) := by
    have hcongr : ∑ j : Fin N, (2 * (B j).card - 2 * h - ε j) =
        ∑ j : Fin N, (2 * q (eI j).1 + 1 - p (eI j).1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hBj := hB_eq j
      have htight_j := htight_inter (eI j).1 (eI j).2
      have hpi := hp (eI j).1
      dsimp only [ε]
      omega
    rw [hcongr]
    exact Fintype.sum_equiv eI _ (fun i : I ↦ 2 * q i.1 + 1 - p i.1) (fun _ ↦ rfl) |>.trans
      (Finset.sum_coe_sort I fun i ↦ 2 * q i + 1 - p i)
  have hsum_le : ∑ i ∈ I, (2 * q i + 1 - p i) ≤ ∑ i : ι, (2 * q i + 1 - p i) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ I)
  have htot' : ∑ i : ι, (2 * q i + 1 - p i) ≤ 4 * k + 1 := by
    rw [card_filter_zero_add_sum_eq hp]
    exact htot
  omega

/-- **Constant-weight quota theorem**: over a ground set `U` of size
`2 * k + 1` (`1 ≤ k`), given target sets `A i` of cardinality `k + p i` (`p i ≤ 1`) and quotas
`1 ≤ q i ≤ k` satisfying pairwise overlap `q i + q j ≤ (A i ∩ A j).card + k` for `i ≠ j` and
total quota `2 * ∑ i, q i + |{i | p i = 0}| ≤ 4 * k + 1`, there exists a `k`-element subset
`S ⊆ U` meeting each `A i` in at least `q i` elements. -/
theorem exists_subset_card_eq_le_card_inter {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι]
    {k : ℕ} (hk : 1 ≤ k) (hU : Fintype.card U = 2 * k + 1)
    {A : ι → Finset U} {p q : ι → ℕ}
    (hp : ∀ i, p i ≤ 1) (hA : ∀ i, (A i).card = k + p i) (hq : ∀ i, 1 ≤ q i ∧ q i ≤ k)
    (hpair : ∀ i j, i ≠ j → q i + q j ≤ (A i ∩ A j).card + k)
    (htot : 2 * (∑ i, q i) + (Finset.univ.filter fun i ↦ p i = 0).card ≤ 4 * k + 1) :
    ∃ S : Finset U, S.card = k ∧ ∀ i, q i ≤ (S ∩ A i).card := by
  classical
  let feasSet : Finset (Finset U) :=
    Finset.univ.filter fun Y : Finset U ↦
      ∀ i : ι, hammingDist (indicatorBool Y) (indicatorBool (A i)) ≤ 2 * (k - q i) + p i
  have hne : feasSet.Nonempty := by
    obtain ⟨Y₀, hY₀⟩ := exists_feasible_subset hU hp hA hq hpair htot
    exact ⟨Y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY₀⟩⟩
  obtain ⟨Y, hY_mem, hY_min⟩ :=
    Finset.exists_min_image feasSet (fun Z ↦ Int.natAbs ((Z.card : ℤ) - k)) hne
  have hY_feas : ∀ i,
      hammingDist (indicatorBool Y) (indicatorBool (A i)) ≤ 2 * (k - q i) + p i :=
    (Finset.mem_filter.mp hY_mem).2
  have hY_min' : ∀ Y' : Finset U,
      (∀ i, hammingDist (indicatorBool Y') (indicatorBool (A i)) ≤ 2 * (k - q i) + p i) →
        Int.natAbs ((Y.card : ℤ) - k) ≤ Int.natAbs ((Y'.card : ℤ) - k) :=
    fun Y' hY' ↦ hY_min Y' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY'⟩)
  obtain ⟨h, hh⟩ := even_card_sub_of_min_feasible hU hA hq Y hY_feas hY_min'
  have hnat_eq : Int.natAbs ((Y.card : ℤ) - k) = 2 * h := by omega
  rcases Nat.eq_zero_or_pos h with rfl | hh_pos
  · have hY_eq : Y.card = k := by omega
    refine ⟨Y, hY_eq, fun i ↦ ?_⟩
    have hslack := slack_eq_identity (Y := Y) (hq i).2 (hA i)
    have hfeas_i := hY_feas i
    omega
  · by_cases hge : k ≤ Y.card
    · exact False.elim (quota_case_above hk hh_pos hU hp hA hq htot Y (by omega) hY_feas hY_min')
    · exact False.elim (quota_case_below hh_pos hU hp hA hq htot Y (by omega) hY_feas hY_min')

end QuotaTheorem

end Papers.arxiv_2608_15257
