module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bence Csajbók, Zoltán Lóránt Nagy,
   "Small complete 3-term progression free sets in cyclic groups and vector spaces",
   arXiv:2606.30186, https://arxiv.org/abs/2606.30186. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Papers.arxiv_2606_30186.Defs
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_30186.SmallModuli

/-!
# Complete 3-AP-Free Sets in Cyclic Groups via R-Complete Binary Subset Sums

This module formalizes `R`-complete integer sets, their modular reduction to complete
`(2, -1)`-avoiding subsets of `ZMod m` for `2 * R < m ≤ 3 * R + 1`, the flexible binary subset-sum
construction filling the entire parameter interval `[(3 ^ n - 1) / 2, (4 ^ n - 1) / 3]`, the
strict `2 * √m` upper bound on complete `(2, -1)`-avoiding and complete `3`-AP-free sets in cyclic
groups of order `m ≥ 81`, and the full cyclic-group theorem (`m ≥ 1`) combining small moduli with
the `m ≥ 81` construction, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_30186.IsRComplete`: integer subsets `A ⊆ [0, R]` that are
  `(2, -1)`-avoiding and satisfy `A ∪ twoSubSet A = [-R, 2 * R]`.
* `Papers.arxiv_2606_30186.IsRComplete.completeTwoMinusOneAvoiding_zmod` and
  `Papers.arxiv_2606_30186.IsRComplete.card_image_zmod`: injective reduction modulo `m` to a
  complete `(2, -1)`-avoiding subset of `ZMod m` when `2 * R < m ≤ 3 * R + 1`.
* `Papers.arxiv_2606_30186.partialDigitSum`, `Papers.arxiv_2606_30186.binarySubsetSums`, and
  `Papers.arxiv_2606_30186.isRComplete_binarySubsetSums`: binary subset-sum `R`-complete sets of
  size `2 ^ n` from admissible digit sequences.
* `Papers.arxiv_2606_30186.partialDigitSum_four_pow` and
  `Papers.arxiv_2606_30186.isRComplete_baseFour`: recovery of the base-`4` construction at the
  right endpoint `R = (4 ^ n - 1) / 3`.
* `Papers.arxiv_2606_30186.exists_isRComplete_of_mem_interval`: existence of an `R`-complete set
  of size `2 ^ n` for every `R ∈ [(3 ^ n - 1) / 2, (4 ^ n - 1) / 3]`.
* `Papers.arxiv_2606_30186.exists_completeTwoMinusOneAvoiding_zmod_lt_two_sqrt_of_ge_81`,
  `Papers.arxiv_2606_30186.minCompleteTwoMinusOneCard_zmod_lt_two_sqrt_of_ge_81`, and
  `Papers.arxiv_2606_30186.minCompleteThreeAPFreeCard_zmod_lt_two_sqrt_of_ge_81`: strict
  `< 2 * √m` upper bounds for all cyclic groups `ZMod m` with `m ≥ 81`.
* `Papers.arxiv_2606_30186.exists_completeThreeAPFree_zmod_lt_two_sqrt`,
  `Papers.arxiv_2606_30186.minCompleteThreeAPFreeCard_zmod_lt_two_sqrt`, and
  `Papers.arxiv_2606_30186.minCompleteThreeAPFreeCard_lt_two_sqrt_of_isAddCyclic`: first main
  theorem (`a(3-AP, ZMod m) < 2 * √m` for every `m ≥ 1`, and `a(3-AP, G) < 2 * √|G|` for every
  finite additive cyclic group `G`).

## Source correspondence

`june_29.tex` (`arXiv:2606.30186`):
* `\label{def:block}` (`june_29.tex:419-428`): `IsRComplete`.
* `\label{lem:modreduction}` (`june_29.tex:432-452`):
  `IsRComplete.completeTwoMinusOneAvoiding_zmod` and `IsRComplete.card_image_zmod`.
* `\label{lem:binaryinterval}` (`june_29.tex:461-519`):
  `partialDigitSum`, `binarySubsetSums`, and `isRComplete_binarySubsetSums`.
* `\label{rem:basefour}` (`june_29.tex:521-538`):
  `partialDigitSum_four_pow` and `isRComplete_baseFour`.
* `\label{cor:manybinaryseeds}` (`june_29.tex:540-631`):
  `exists_isRComplete_of_mem_interval`.
* `\label{thm:threshold81}` (`june_29.tex:633-708`):
  `exists_completeTwoMinusOneAvoiding_zmod_lt_two_sqrt_of_ge_81`,
  `minCompleteTwoMinusOneCard_zmod_lt_two_sqrt_of_ge_81`, and
  `minCompleteThreeAPFreeCard_zmod_lt_two_sqrt_of_ge_81`.
* `\label{thm:main}` (`june_29.tex:102-118`, `710-712`):
  `exists_completeThreeAPFree_zmod_lt_two_sqrt`, `minCompleteThreeAPFreeCard_zmod_lt_two_sqrt`,
  `minCompleteThreeAPFreeCard_lt_two_sqrt_of_isAddCyclic`, and
  `minCompleteTwoMinusOneCard_zmod_lt_two_sqrt_of_ge_81`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_30186

/-! ### `R`-complete integer sets and modular reduction -/

/-- A subset `A ⊆ [0, R]` of `ℤ` is `R`-complete if it is `(2, -1)`-avoiding and
`A ∪ twoSubSet A = [-R, 2 * R]`. -/
def IsRComplete (R : ℕ) (A : Set ℤ) : Prop :=
  A ⊆ Set.Icc (0 : ℤ) R ∧
    IsTwoMinusOneAvoiding A ∧
    A ∪ twoSubSet A = Set.Icc (-(R : ℤ)) (2 * (R : ℤ))

/-- Unfolding characterization of `IsRComplete`. -/
theorem isRComplete_def (R : ℕ) (A : Set ℤ) :
    IsRComplete R A ↔
      A ⊆ Set.Icc (0 : ℤ) R ∧
        IsTwoMinusOneAvoiding A ∧
        A ∪ twoSubSet A = Set.Icc (-(R : ℤ)) (2 * (R : ℤ)) := by
  rfl

/-- Equivalence form of `IsRComplete` with implicit parameters. -/
theorem isRComplete_iff {R : ℕ} {A : Set ℤ} :
    IsRComplete R A ↔
      A ⊆ Set.Icc (0 : ℤ) R ∧
        IsTwoMinusOneAvoiding A ∧
        A ∪ twoSubSet A = Set.Icc (-(R : ℤ)) (2 * (R : ℤ)) := by
  rfl

/-- Every `R`-complete set is contained in the integer interval `[0, R]`. -/
theorem IsRComplete.subset_Icc {R : ℕ} {A : Set ℤ} (hA : IsRComplete R A) :
    A ⊆ Set.Icc (0 : ℤ) R :=
  (isRComplete_iff.mp hA).1

/-- Every `R`-complete set is `(2, -1)`-avoiding in `ℤ`. -/
theorem IsRComplete.isTwoMinusOneAvoiding {R : ℕ} {A : Set ℤ} (hA : IsRComplete R A) :
    IsTwoMinusOneAvoiding A :=
  (isRComplete_iff.mp hA).2.1

/-- Every `R`-complete set saturates the integer interval `[-R, 2 * R]` via `A ∪ twoSubSet A`. -/
theorem IsRComplete.union_eq_Icc {R : ℕ} {A : Set ℤ} (hA : IsRComplete R A) :
    A ∪ twoSubSet A = Set.Icc (-(R : ℤ)) (2 * (R : ℤ)) :=
  (isRComplete_iff.mp hA).2.2

private theorem int_eq_zero_of_dvd_of_lt {m : ℕ} {z : ℤ} (hdvd : (m : ℤ) ∣ z)
    (hlo : -(m : ℤ) < z) (hhi : z < (m : ℤ)) : z = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  have hm_pos : (0 : ℤ) < m := by omega
  have hk_gt : -1 < k := by nlinarith
  have hk_lt : k < 1 := by nlinarith
  have hk0 : k = 0 := by omega
  simp [hk0]

private theorem intCast_injOn_Icc {R m : ℕ} (hm : R < m) :
    Set.InjOn (Int.cast : ℤ → ZMod m) (Set.Icc (0 : ℤ) R) := by
  intro x hx y hy hxy
  rw [Set.mem_Icc] at hx hy
  have hzero : ((x - y : ℤ) : ZMod m) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    exact hxy
  have hdvd : (m : ℤ) ∣ x - y := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) m).mp hzero
  have hdiff : x - y = 0 := int_eq_zero_of_dvd_of_lt hdvd (by omega) (by omega)
  omega

/-- Reduction modulo `m` preserves cardinality on any finite `R`-complete set whenever `R < m`. -/
theorem IsRComplete.card_image_zmod {R m : ℕ} {A : Finset ℤ} (hA : IsRComplete R (A : Set ℤ))
    (hm : R < m) :
    (A.image (Int.cast : ℤ → ZMod m)).card = A.card :=
  Finset.card_image_of_injOn ((intCast_injOn_Icc hm).mono hA.subset_Icc)

/-- If `A` is `R`-complete and `2 * R < m ≤ 3 * R + 1`, then the image of `A` in `ZMod m` is
complete `(2, -1)`-avoiding. -/
theorem IsRComplete.completeTwoMinusOneAvoiding_zmod {R m : ℕ} {A : Set ℤ}
    (hA : IsRComplete R A) (hm1 : 2 * R < m) (hm2 : m ≤ 3 * R + 1) :
    CompleteTwoMinusOneAvoiding ((Int.cast : ℤ → ZMod m) '' A) := by
  rw [completeTwoMinusOneAvoiding_def]
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod m) A :=
    (intCast_injOn_Icc (by omega : R < m)).mono hA.subset_Icc
  refine ⟨?_, ?_⟩
  · rw [isTwoMinusOneAvoiding_iff_forall]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab ⟨c, hc, hcab⟩
    have hab_int : a ≠ b := fun h ↦ hab (congrArg (Int.cast : ℤ → ZMod m) h)
    have hzero : ((2 * a - b - c : ℤ) : ZMod m) = 0 := by
      have hcast : (c : ZMod m) = 2 * (a : ZMod m) - (b : ZMod m) := by
        simpa [two_nsmul, two_mul] using hcab
      rw [Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hcast, sub_self]
    have hdvd : (m : ℤ) ∣ 2 * a - b - c :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a - b - c) m).mp hzero
    have haI := Set.mem_Icc.mp (hA.subset_Icc ha)
    have hbI := Set.mem_Icc.mp (hA.subset_Icc hb)
    have hcI := Set.mem_Icc.mp (hA.subset_Icc hc)
    have heq0 : 2 * a - b - c = 0 :=
      int_eq_zero_of_dvd_of_lt hdvd (by omega) (by omega)
    have hc_eq : c = 2 • a - b := by
      rw [two_nsmul]
      omega
    exact isTwoMinusOneAvoiding_iff_forall.mp hA.isTwoMinusOneAvoiding a ha b hb hab_int
      (hc_eq ▸ hc)
  · ext r
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hr : r ∈ (Int.cast : ℤ → ZMod m) '' A
    · exact Or.inl hr
    · right
      let _ : NeZero m := ⟨by omega⟩
      let v : ℕ := r.val
      have hv_lt : v < m := ZMod.val_lt r
      have hv_cast : (v : ZMod m) = r := ZMod.natCast_zmod_val r
      let y : ℤ := if v ≤ 2 * R then (v : ℤ) else (v : ℤ) - (m : ℤ)
      have hy_cast : (y : ZMod m) = r := by
        dsimp [y]
        split_ifs
        · simpa using hv_cast
        · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self, sub_zero,
            hv_cast]
      have hy_mem : y ∈ Set.Icc (-(R : ℤ)) (2 * (R : ℤ)) := by
        dsimp [y]
        split_ifs <;> rw [Set.mem_Icc] <;> omega
      have hy_notA : y ∉ A := fun hyA ↦ hr ⟨y, hyA, hy_cast⟩
      have hy_two : y ∈ twoSubSet A :=
        (hA.union_eq_Icc.symm ▸ hy_mem).resolve_left hy_notA
      rcases mem_twoSubSet_iff.mp hy_two with ⟨a, ha, b, hb, hab, hy_eq⟩
      refine mem_twoSubSet_iff.mpr ⟨(a : ZMod m), ⟨a, ha, rfl⟩, (b : ZMod m), ⟨b, hb, rfl⟩,
        fun h ↦ hab (hinj ha hb h), ?_⟩
      rw [← hy_cast, hy_eq]
      simp

/-! ### Binary subset-sum `R`-complete sets -/

/-- Partial sum `S_k = ∑_{i < k} d_i` of the first `k` terms of a digit sequence `d : ℕ → ℕ`. -/
def partialDigitSum (d : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, d i

/-- Unfolding lemma for `partialDigitSum`. -/
theorem partialDigitSum_def (d : ℕ → ℕ) (k : ℕ) :
    partialDigitSum d k = ∑ i ∈ Finset.range k, d i := by
  rfl

/-- The empty partial digit sum is `0`. -/
@[simp]
theorem partialDigitSum_zero (d : ℕ → ℕ) : partialDigitSum d 0 = 0 := by
  rw [partialDigitSum_def]
  simp

/-- One-step recurrence `S_{k+1} = S_k + d_k` for `partialDigitSum`. -/
theorem partialDigitSum_succ (d : ℕ → ℕ) (k : ℕ) :
    partialDigitSum d (k + 1) = partialDigitSum d k + d k := by
  rw [partialDigitSum_def, partialDigitSum_def, Finset.sum_range_succ]

/-- The finite set of `{0, 1}`-subset sums `∑_{i ∈ s} d_i` in `ℤ` for `s ⊆ {0, ..., n - 1}`. -/
def binarySubsetSums (d : ℕ → ℕ) (n : ℕ) : Finset ℤ :=
  (Finset.range n).powerset.image fun s ↦ ∑ i ∈ s, (d i : ℤ)

/-- Unfolding lemma for `binarySubsetSums`. -/
theorem binarySubsetSums_def (d : ℕ → ℕ) (n : ℕ) :
    binarySubsetSums d n = (Finset.range n).powerset.image fun s ↦ ∑ i ∈ s, (d i : ℤ) := by
  rfl

@[simp]
private theorem mem_binarySubsetSums_iff {d : ℕ → ℕ} {n : ℕ} {x : ℤ} :
    x ∈ binarySubsetSums d n ↔
      ∃ s ⊆ Finset.range n, ∑ i ∈ s, (d i : ℤ) = x := by
  rw [binarySubsetSums_def, Finset.mem_image]
  simp_rw [Finset.mem_powerset]

private theorem subset_sum_bounds {d : ℕ → ℕ} {k : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range k) :
    0 ≤ ∑ i ∈ s, (d i : ℤ) ∧ ∑ i ∈ s, (d i : ℤ) ≤ (partialDigitSum d k : ℤ) := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _, ?_⟩
  rw [partialDigitSum_def, Nat.cast_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ ↦ Nat.cast_nonneg _

private theorem erase_subset_range_of_subset_range_succ {k : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range (k + 1)) : s.erase k ⊆ Finset.range k := by
  intro i hi
  rcases Finset.mem_erase.mp hi with ⟨hik, his⟩
  have hi_lt : i < k + 1 := Finset.mem_range.mp (hs his)
  exact Finset.mem_range.mpr (by omega)

private theorem sum_eq_sum_erase_add_ite (d : ℕ → ℕ) (k : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, (d i : ℤ) =
      (∑ i ∈ s.erase k, (d i : ℤ)) + if k ∈ s then (d k : ℤ) else 0 := by
  by_cases hk : k ∈ s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), add_comm]
    exact (Finset.add_sum_erase s (fun i ↦ (d i : ℤ)) hk).symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), add_zero, Finset.erase_eq_of_notMem hk]

private theorem eq_of_erase_eq_and_mem_iff {k : ℕ} {s t : Finset ℕ}
    (her : s.erase k = t.erase k) (hmem : k ∈ s ↔ k ∈ t) : s = t := by
  ext x
  by_cases hxk : x = k
  · subst hxk
    exact hmem
  · have h := Finset.ext_iff.mp her x
    simpa [Finset.mem_erase, hxk] using h

private theorem subset_sum_injOn_powerset {d : ℕ → ℕ} :
    ∀ {k : ℕ}, (∀ i < k, 2 * partialDigitSum d i + 1 ≤ d i) →
      Set.InjOn (fun s : Finset ℕ ↦ ∑ i ∈ s, (d i : ℤ)) (Finset.range k).powerset
  | 0, _ => by
      intro s hs t ht _
      have hs0 : s = ∅ := Finset.subset_empty.mp
        (Finset.range_zero ▸ Finset.mem_powerset.mp (Finset.mem_coe.mp hs))
      have ht0 : t = ∅ := Finset.subset_empty.mp
        (Finset.range_zero ▸ Finset.mem_powerset.mp (Finset.mem_coe.mp ht))
      rw [hs0, ht0]
  | k + 1, hlo => by
      intro s hs t ht hsum
      have hs_sub : s ⊆ Finset.range (k + 1) := Finset.mem_powerset.mp hs
      have ht_sub : t ⊆ Finset.range (k + 1) := Finset.mem_powerset.mp ht
      have hs' := erase_subset_range_of_subset_range_succ hs_sub
      have ht' := erase_subset_range_of_subset_range_succ ht_sub
      have hs_bd := subset_sum_bounds (d := d) hs'
      have ht_bd := subset_sum_bounds (d := d) ht'
      have hdk : 2 * partialDigitSum d k + 1 ≤ d k := hlo k (Nat.lt_succ_self k)
      have hsplit := hsum
      dsimp only at hsplit
      rw [sum_eq_sum_erase_add_ite d k s, sum_eq_sum_erase_add_ite d k t] at hsplit
      have hmem : k ∈ s ↔ k ∈ t := by
        by_cases hks : k ∈ s <;> by_cases hkt : k ∈ t <;>
          simp only [hks, hkt, ↓reduceIte] at hsplit ⊢ <;> omega
      have hsum_er : ∑ i ∈ s.erase k, (d i : ℤ) = ∑ i ∈ t.erase k, (d i : ℤ) := by
        by_cases hks : k ∈ s
        · have hkt : k ∈ t := hmem.mp hks
          simp only [hks, hkt, ↓reduceIte] at hsplit
          omega
        · have hkt : k ∉ t := fun h ↦ hks (hmem.mpr h)
          simp only [hks, hkt, ↓reduceIte] at hsplit
          omega
      have her := subset_sum_injOn_powerset (fun i hi ↦ hlo i (Nat.lt_succ_of_lt hi))
        (Finset.mem_powerset.mpr hs') (Finset.mem_powerset.mpr ht') hsum_er
      exact eq_of_erase_eq_and_mem_iff her hmem

private theorem eq_of_two_mul_sub_eq_subset_sum {d : ℕ → ℕ} :
    ∀ {k : ℕ}, (∀ i < k, 2 * partialDigitSum d i + 1 ≤ d i) →
      ∀ {sa sb sc : Finset ℕ},
        sa ⊆ Finset.range k → sb ⊆ Finset.range k → sc ⊆ Finset.range k →
        2 * (∑ i ∈ sa, (d i : ℤ)) - (∑ i ∈ sb, (d i : ℤ)) = ∑ i ∈ sc, (d i : ℤ) →
        sa = sb ∧ sb = sc
  | 0, _, sa, sb, sc, hsa, hsb, hsc, _ => by
      simp only [Finset.range_zero, Finset.subset_empty] at hsa hsb hsc
      exact ⟨hsa.trans hsb.symm, hsb.trans hsc.symm⟩
  | k + 1, hlo, sa, sb, sc, hsa, hsb, hsc, heq => by
      have hsa' := erase_subset_range_of_subset_range_succ hsa
      have hsb' := erase_subset_range_of_subset_range_succ hsb
      have hsc' := erase_subset_range_of_subset_range_succ hsc
      have ha_bd := subset_sum_bounds (d := d) hsa'
      have hb_bd := subset_sum_bounds (d := d) hsb'
      have hc_bd := subset_sum_bounds (d := d) hsc'
      have hdk : 2 * partialDigitSum d k + 1 ≤ d k := hlo k (Nat.lt_succ_self k)
      rw [sum_eq_sum_erase_add_ite d k sa, sum_eq_sum_erase_add_ite d k sb,
        sum_eq_sum_erase_add_ite d k sc] at heq
      have hmem_eq : (k ∈ sa ↔ k ∈ sb) ∧ (k ∈ sb ↔ k ∈ sc) ∧
          2 * (∑ i ∈ sa.erase k, (d i : ℤ)) - (∑ i ∈ sb.erase k, (d i : ℤ)) =
            ∑ i ∈ sc.erase k, (d i : ℤ) := by
        by_cases hka : k ∈ sa <;> by_cases hkb : k ∈ sb <;> by_cases hkc : k ∈ sc <;>
          simp only [hka, hkb, hkc, ↓reduceIte, iff_self, true_and] at heq ⊢ <;> omega
      obtain ⟨her_ab, her_bc⟩ := eq_of_two_mul_sub_eq_subset_sum
        (fun i hi ↦ hlo i (Nat.lt_succ_of_lt hi)) hsa' hsb' hsc' hmem_eq.2.2
      exact ⟨eq_of_erase_eq_and_mem_iff her_ab hmem_eq.1,
        eq_of_erase_eq_and_mem_iff her_bc hmem_eq.2.1⟩

private theorem mem_binarySubsetSums_succ_of_mem {d : ℕ → ℕ} {k : ℕ} {a : ℤ}
    (ha : a ∈ binarySubsetSums d k) : a ∈ binarySubsetSums d (k + 1) := by
  rcases mem_binarySubsetSums_iff.mp ha with ⟨s, hs, rfl⟩
  exact mem_binarySubsetSums_iff.mpr
    ⟨s, hs.trans (Finset.range_mono (Nat.le_succ k)), rfl⟩

private theorem add_mem_binarySubsetSums_succ_of_mem {d : ℕ → ℕ} {k : ℕ} {a : ℤ}
    (ha : a ∈ binarySubsetSums d k) : a + (d k : ℤ) ∈ binarySubsetSums d (k + 1) := by
  rcases mem_binarySubsetSums_iff.mp ha with ⟨s, hs, rfl⟩
  have hkn : k ∉ s := fun hk ↦ (Finset.mem_range.mp (hs hk)).ne rfl
  refine mem_binarySubsetSums_iff.mpr ⟨insert k s, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Finset.mem_range.mpr (Nat.lt_succ_self _)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp (hs his)))
  · rw [Finset.sum_insert hkn, add_comm]

private theorem exists_two_mul_sub_of_mem_Icc {d : ℕ → ℕ} :
    ∀ {k : ℕ}, (∀ i < k, d i ≤ 3 * partialDigitSum d i + 1) →
      ∀ {y : ℤ}, y ∈ Set.Icc (-(partialDigitSum d k : ℤ)) (2 * (partialDigitSum d k : ℤ)) →
        ∃ a ∈ binarySubsetSums d k, ∃ b ∈ binarySubsetSums d k, y = 2 * a - b
  | 0, _, y, hy => by
      rw [partialDigitSum_zero, Nat.cast_zero, neg_zero, mul_zero, Set.mem_Icc] at hy
      have hy0 : y = 0 := by omega
      have h0 : (0 : ℤ) ∈ binarySubsetSums d 0 :=
        mem_binarySubsetSums_iff.mpr ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩
      exact ⟨0, h0, 0, h0, by omega⟩
  | k + 1, hhi, y, hy => by
      rw [partialDigitSum_succ, Nat.cast_add, Set.mem_Icc] at hy
      have hdk : d k ≤ 3 * partialDigitSum d k + 1 := hhi k (Nat.lt_succ_self k)
      have hhi' : ∀ i < k, d i ≤ 3 * partialDigitSum d i + 1 :=
        fun i hi ↦ hhi i (Nat.lt_succ_of_lt hi)
      let S : ℤ := partialDigitSum d k
      let D : ℤ := d k
      by_cases h1 : y < -S
      · have hy' : y + D ∈ Set.Icc (-S) (2 * S) := by rw [Set.mem_Icc]; omega
        obtain ⟨a, ha, b, hb, heq⟩ := exists_two_mul_sub_of_mem_Icc hhi' hy'
        exact ⟨a, mem_binarySubsetSums_succ_of_mem ha,
          b + D, add_mem_binarySubsetSums_succ_of_mem hb, by omega⟩
      · by_cases h2 : y ≤ 2 * S
        · have hy' : y ∈ Set.Icc (-S) (2 * S) := by rw [Set.mem_Icc]; omega
          obtain ⟨a, ha, b, hb, heq⟩ := exists_two_mul_sub_of_mem_Icc hhi' hy'
          exact ⟨a, mem_binarySubsetSums_succ_of_mem ha,
            b, mem_binarySubsetSums_succ_of_mem hb, heq⟩
        · by_cases h3 : y ≤ 2 * S + D
          · have hy' : y - D ∈ Set.Icc (-S) (2 * S) := by rw [Set.mem_Icc]; omega
            obtain ⟨a, ha, b, hb, heq⟩ := exists_two_mul_sub_of_mem_Icc hhi' hy'
            exact ⟨a + D, add_mem_binarySubsetSums_succ_of_mem ha,
              b + D, add_mem_binarySubsetSums_succ_of_mem hb, by omega⟩
          · have hy' : y - 2 * D ∈ Set.Icc (-S) (2 * S) := by rw [Set.mem_Icc]; omega
            obtain ⟨a, ha, b, hb, heq⟩ := exists_two_mul_sub_of_mem_Icc hhi' hy'
            exact ⟨a + D, add_mem_binarySubsetSums_succ_of_mem ha,
              b, mem_binarySubsetSums_succ_of_mem hb, by omega⟩

/-- If `d 0 = 1` and `2 * S_i + 1 ≤ d_i ≤ 3 * S_i + 1` for `1 ≤ i < n`, then the subset-sum set
`binarySubsetSums d n` is `S_n`-complete and has cardinality `2 ^ n`. -/
theorem isRComplete_binarySubsetSums {d : ℕ → ℕ} {n : ℕ} (hd0 : d 0 = 1)
    (hadm : ∀ i, 1 ≤ i → i < n →
      2 * partialDigitSum d i + 1 ≤ d i ∧ d i ≤ 3 * partialDigitSum d i + 1) :
    IsRComplete (partialDigitSum d n) (binarySubsetSums d n : Set ℤ) ∧
      (binarySubsetSums d n).card = 2 ^ n := by
  have hadm_all : ∀ i < n,
      2 * partialDigitSum d i + 1 ≤ d i ∧ d i ≤ 3 * partialDigitSum d i + 1 := by
    intro i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [hd0]
    · exact hadm i (by omega) hi
  have hsub : (binarySubsetSums d n : Set ℤ) ⊆ Set.Icc (0 : ℤ) (partialDigitSum d n) := by
    intro x hx
    rcases mem_binarySubsetSums_iff.mp hx with ⟨s, hs, rfl⟩
    exact Set.mem_Icc.mpr (subset_sum_bounds hs)
  have hinj : Set.InjOn (fun s : Finset ℕ ↦ ∑ i ∈ s, (d i : ℤ)) (Finset.range n).powerset :=
    subset_sum_injOn_powerset fun i hi ↦ (hadm_all i hi).1
  have hcard : (binarySubsetSums d n).card = 2 ^ n := by
    rw [binarySubsetSums_def, Finset.card_image_of_injOn hinj, Finset.card_powerset,
      Finset.card_range]
  have havoid : IsTwoMinusOneAvoiding (binarySubsetSums d n : Set ℤ) := by
    rw [isTwoMinusOneAvoiding_iff_forall]
    intro a ha b hb hab hc
    rcases mem_binarySubsetSums_iff.mp ha with ⟨sa, hsa, rfl⟩
    rcases mem_binarySubsetSums_iff.mp hb with ⟨sb, hsb, rfl⟩
    rcases mem_binarySubsetSums_iff.mp hc with ⟨sc, hsc, hsc_eq⟩
    have heq : 2 * (∑ i ∈ sa, (d i : ℤ)) - (∑ i ∈ sb, (d i : ℤ)) = ∑ i ∈ sc, (d i : ℤ) := by
      rw [hsc_eq, two_nsmul]
      ring
    obtain ⟨rfl, _⟩ := eq_of_two_mul_sub_eq_subset_sum (fun i hi ↦ (hadm_all i hi).1)
      hsa hsb hsc heq
    exact hab rfl
  have hunion :
      (binarySubsetSums d n : Set ℤ) ∪ twoSubSet (binarySubsetSums d n : Set ℤ) =
        Set.Icc (-(partialDigitSum d n : ℤ)) (2 * (partialDigitSum d n : ℤ)) := by
    ext y
    simp only [Set.mem_union, Finset.mem_coe]
    constructor
    · rintro (hy | hy)
      · have hyI := Set.mem_Icc.mp (hsub hy)
        rw [Set.mem_Icc]
        omega
      · rcases mem_twoSubSet_iff.mp hy with ⟨a, ha, b, hb, _, rfl⟩
        have haI := Set.mem_Icc.mp (hsub ha)
        have hbI := Set.mem_Icc.mp (hsub hb)
        rw [Set.mem_Icc, two_nsmul]
        omega
    · intro hy
      obtain ⟨a, ha, b, hb, rfl⟩ :=
        exists_two_mul_sub_of_mem_Icc (fun i hi ↦ (hadm_all i hi).2) hy
      by_cases hab : a = b
      · subst hab
        left
        have hEq : 2 * a - a = a := by ring
        rwa [hEq]
      · right
        refine mem_twoSubSet_iff.mpr ⟨a, ha, b, hb, hab, ?_⟩
        rw [two_nsmul]
        ring
  exact ⟨isRComplete_iff.mpr ⟨hsub, havoid, hunion⟩, hcard⟩

/-! ### Base-`4` specialization and full interval of `R`-complete binary seeds -/

private theorem three_mul_partialDigitSum_four_pow_add_one :
    ∀ n : ℕ, 3 * partialDigitSum (fun i ↦ 4 ^ i) n + 1 = 4 ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := three_mul_partialDigitSum_four_pow_add_one n
      rw [partialDigitSum_succ, pow_succ]
      omega

/-- Closed form `∑_{i < n} 4 ^ i = (4 ^ n - 1) / 3` for the base-`4` digit sequence. -/
theorem partialDigitSum_four_pow (n : ℕ) :
    partialDigitSum (fun i ↦ 4 ^ i) n = (4 ^ n - 1) / 3 := by
  have h := three_mul_partialDigitSum_four_pow_add_one n
  omega

private theorem three_mul_four_pow_sub_one_div_three_add_one (n : ℕ) :
    3 * ((4 ^ n - 1) / 3) + 1 = 4 ^ n := by
  rw [← partialDigitSum_four_pow]
  exact three_mul_partialDigitSum_four_pow_add_one n

/-- Base-`4` specialization: the subset sums of `{1, 4, ..., 4 ^ (n - 1)}` form a
`((4 ^ n - 1) / 3)`-complete set of cardinality `2 ^ n`. -/
theorem isRComplete_baseFour (n : ℕ) :
    IsRComplete ((4 ^ n - 1) / 3) (binarySubsetSums (fun i ↦ 4 ^ i) n : Set ℤ) ∧
      (binarySubsetSums (fun i ↦ 4 ^ i) n).card = 2 ^ n := by
  rw [← partialDigitSum_four_pow]
  refine isRComplete_binarySubsetSums (by simp) fun i _ _ ↦ ?_
  have h := three_mul_partialDigitSum_four_pow_add_one i
  omega

private theorem two_mul_three_pow_sub_one_div_two_add_one :
    ∀ n : ℕ, 2 * ((3 ^ n - 1) / 2) + 1 = 3 ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := two_mul_three_pow_sub_one_div_two_add_one n
      rw [pow_succ]
      omega

private theorem three_mul_three_pow_le_two_mul_four_pow_add_one :
    ∀ n : ℕ, 1 ≤ n → 3 * 3 ^ n ≤ 2 * 4 ^ n + 1
  | 0, hn => by omega
  | 1, _ => by omega
  | n + 2, _ => by
      have ih := three_mul_three_pow_le_two_mul_four_pow_add_one (n + 1) (by omega)
      have hpos : 1 ≤ 4 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ 3 (n + 1), pow_succ 4 (n + 1)]
      omega

private theorem three_pow_div_two_le_four_pow_div_three {n : ℕ} (hn : 1 ≤ n) :
    (3 ^ n - 1) / 2 ≤ (4 ^ n - 1) / 3 := by
  have h3 := two_mul_three_pow_sub_one_div_two_add_one n
  have h4 := three_mul_four_pow_sub_one_div_three_add_one n
  have hle := three_mul_three_pow_le_two_mul_four_pow_add_one n hn
  omega

private theorem exists_admissible_digits_of_mem_interval :
    ∀ {n R : ℕ}, 1 ≤ n → (3 ^ n - 1) / 2 ≤ R → R ≤ (4 ^ n - 1) / 3 →
      ∃ d : ℕ → ℕ, d 0 = 1 ∧
        (∀ i, 1 ≤ i → i < n →
          2 * partialDigitSum d i + 1 ≤ d i ∧ d i ≤ 3 * partialDigitSum d i + 1) ∧
        partialDigitSum d n = R := by
  intro n R hn
  induction n, hn using Nat.le_induction generalizing R with
  | base =>
      intro hlo hhi
      have hR : R = 1 := by omega
      refine ⟨fun _ ↦ 1, rfl, fun i hi1 hi2 ↦ by omega, ?_⟩
      rw [partialDigitSum_succ, partialDigitSum_zero, hR]
  | succ k hk ih =>
      intro hlo hhi
      let L : ℕ := (3 ^ k - 1) / 2
      let U : ℕ := (4 ^ k - 1) / 3
      have hL : 2 * L + 1 = 3 ^ k := two_mul_three_pow_sub_one_div_two_add_one k
      have hU : 3 * U + 1 = 4 ^ k := three_mul_four_pow_sub_one_div_three_add_one k
      have hLk1 : 2 * ((3 ^ (k + 1) - 1) / 2) + 1 = 3 * 3 ^ k := by
        simpa [pow_succ, mul_comm] using two_mul_three_pow_sub_one_div_two_add_one (k + 1)
      have hUk1 : 3 * ((4 ^ (k + 1) - 1) / 3) + 1 = 4 * 4 ^ k := by
        simpa [pow_succ, mul_comm] using three_mul_four_pow_sub_one_div_three_add_one (k + 1)
      have hLU : L ≤ U := three_pow_div_two_le_four_pow_div_three hk
      have hL_cases : (L = 1 ∧ U = 1) ∨ 4 ≤ L := by
        rcases eq_or_lt_of_le hk with rfl | hk2
        · left
          exact ⟨rfl, rfl⟩
        · right
          have h9 : 9 ≤ 3 ^ k :=
            calc 9 = 3 ^ 2 := by decide
              _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk2
          omega
      let S : ℕ := min U ((R - 1) / 3)
      have hS_bounds : L ≤ S ∧ S ≤ U ∧ 3 * S + 1 ≤ R ∧ R ≤ 4 * S + 1 := by
        dsimp [S]
        rcases hL_cases with ⟨hL1, hU1⟩ | hL4 <;> omega
      obtain ⟨d, hd0, hadm, hsum⟩ := ih hS_bounds.1 hS_bounds.2.1
      let d' : ℕ → ℕ := fun i ↦ if i = k then R - S else d i
      have hsum_eq : ∀ m ≤ k, partialDigitSum d' m = partialDigitSum d m := by
        intro m hm
        rw [partialDigitSum_def, partialDigitSum_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≠ k := by
          have := Finset.mem_range.mp hi
          omega
        simp [d', hik]
      refine ⟨d', ?_, ?_, ?_⟩
      · have h0k : (0 : ℕ) ≠ k := by omega
        simp [d', h0k, hd0]
      · intro i hi1 hi2
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi2) with hik | rfl
        · rw [hsum_eq i (Nat.le_of_lt hik)]
          have hne : i ≠ k := ne_of_lt hik
          simpa [d', hne] using hadm i hi1 hik
        · rw [hsum_eq i le_rfl, hsum]
          simp only [d', ↓reduceIte]
          omega
      · rw [partialDigitSum_succ, hsum_eq k le_rfl, hsum]
        simp only [d', ↓reduceIte]
        omega

/-- For every `n ≥ 1` and every integer `R` in `[(3 ^ n - 1) / 2, (4 ^ n - 1) / 3]`, there exists
a finite `R`-complete integer set of cardinality `2 ^ n`. -/
theorem exists_isRComplete_of_mem_interval {n R : ℕ} (hn : 1 ≤ n)
    (hlo : (3 ^ n - 1) / 2 ≤ R) (hhi : R ≤ (4 ^ n - 1) / 3) :
    ∃ P : Finset ℤ, IsRComplete R (P : Set ℤ) ∧ P.card = 2 ^ n := by
  obtain ⟨d, hd0, hadm, rfl⟩ := exists_admissible_digits_of_mem_interval hn hlo hhi
  exact ⟨binarySubsetSums d n, isRComplete_binarySubsetSums hd0 hadm⟩

/-! ### Complete `(2, -1)`-avoiding and `3`-AP-free sets in cyclic groups of order `m ≥ 81` -/

private theorem exists_four_pow_interval_aux :
    ∀ (k m : ℕ), 64 < m → m ≤ 4 ^ (k + 4) → ∃ n : ℕ, 4 ≤ n ∧ 4 ^ (n - 1) < m ∧ m ≤ 4 ^ n
  | 0, m, hm64, hle => ⟨4, le_rfl, hm64, hle⟩
  | k + 1, m, hm64, hle => by
      by_cases hm' : m ≤ 4 ^ (k + 4)
      · exact exists_four_pow_interval_aux k m hm64 hm'
      · exact ⟨k + 5, by omega, Nat.lt_of_not_ge hm', hle⟩

private theorem exists_four_pow_interval_of_ge_81 {m : ℕ} (hm : 81 ≤ m) :
    ∃ n : ℕ, 4 ≤ n ∧ 4 ^ (n - 1) < m ∧ m ≤ 4 ^ n := by
  have hm_le : m ≤ 4 ^ (m + 4) :=
    (Nat.lt_pow_self (by decide : 1 < 4)).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m 4))
  exact exists_four_pow_interval_aux m m (by omega) hm_le

private theorem three_pow_le_four_pow_pred :
    ∀ {n : ℕ}, 5 ≤ n → 3 ^ n ≤ 4 ^ (n - 1) := by
  intro n
  refine Nat.le_induction (by decide) ?_ n
  intro k hk ih
  have hk1 : (k - 1) + 1 = k := by omega
  calc
    3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ, mul_comm]
    _ ≤ 4 * 3 ^ k := Nat.mul_le_mul_right _ (by decide)
    _ ≤ 4 * 4 ^ (k - 1) := Nat.mul_le_mul_left _ ih
    _ = 4 ^ k := by conv_rhs => rw [← hk1, pow_succ, mul_comm]

/-- For every modulus `m ≥ 81`, `ZMod m` contains a complete `(2, -1)`-avoiding subset of
cardinality strictly less than `2 * √m`. -/
theorem exists_completeTwoMinusOneAvoiding_zmod_lt_two_sqrt_of_ge_81 {m : ℕ} (hm : 81 ≤ m) :
    ∃ A : Finset (ZMod m),
      CompleteTwoMinusOneAvoiding (A : Set (ZMod m)) ∧ (A.card : ℝ) < 2 * Real.sqrt m := by
  obtain ⟨n, hn4, hm_gt, hm_le⟩ := exists_four_pow_interval_of_ge_81 hm
  have h3n_le_m : 3 ^ n ≤ m := by
    rcases eq_or_lt_of_le hn4 with rfl | hn5
    · exact hm
    · exact (three_pow_le_four_pow_pred hn5).trans hm_gt.le
  let L : ℕ := (3 ^ n - 1) / 2
  let U : ℕ := (4 ^ n - 1) / 3
  have hL : 2 * L + 1 = 3 ^ n := two_mul_three_pow_sub_one_div_two_add_one n
  have hU : 3 * U + 1 = 4 ^ n := three_mul_four_pow_sub_one_div_three_add_one n
  have hLU : L ≤ U := three_pow_div_two_le_four_pow_div_three (by omega)
  let R : ℕ := min U ((m - 1) / 2)
  have hR_bounds : L ≤ R ∧ R ≤ U ∧ 2 * R < m ∧ m ≤ 3 * R + 1 := by
    dsimp [R]
    omega
  obtain ⟨P, hP, hPcard⟩ :=
    exists_isRComplete_of_mem_interval (n := n) (R := R) (by omega) hR_bounds.1 hR_bounds.2.1
  let A : Finset (ZMod m) := P.image (Int.cast : ℤ → ZMod m)
  have hA_comp : CompleteTwoMinusOneAvoiding (A : Set (ZMod m)) := by
    rw [Finset.coe_image]
    exact hP.completeTwoMinusOneAvoiding_zmod hR_bounds.2.2.1 hR_bounds.2.2.2
  have hA_card : A.card = 2 ^ n :=
    (hP.card_image_zmod (by omega : R < m)).trans hPcard
  refine ⟨A, hA_comp, ?_⟩
  rw [hA_card]
  have hsq_nat : (2 ^ n) ^ 2 < 4 * m := by
    have hn1 : (n - 1) + 1 = n := by omega
    have hpow : (2 ^ n) ^ 2 = 4 * 4 ^ (n - 1) := by
      calc
        (2 ^ n) ^ 2 = (2 ^ 2) ^ n := by rw [← pow_mul, mul_comm, pow_mul]
        _ = 4 ^ n := rfl
        _ = 4 * 4 ^ (n - 1) := by conv_lhs => rw [← hn1, pow_succ, mul_comm]
    omega
  have hsq_real : (((2 ^ n : ℕ) : ℝ)) ^ 2 < (2 * Real.sqrt m) ^ 2 := by
    calc
      (((2 ^ n : ℕ) : ℝ)) ^ 2 = (((2 ^ n) ^ 2 : ℕ) : ℝ) := by norm_cast
      _ < ((4 * m : ℕ) : ℝ) := Nat.cast_lt.mpr hsq_nat
      _ = 4 * (m : ℝ) := by push_cast; ring
      _ = 4 * (Real.sqrt m) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg m)]
      _ = (2 * Real.sqrt m) ^ 2 := by ring
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_real

/-- For every modulus `m ≥ 81`, the minimum complete `(2, -1)`-avoiding cardinality of `ZMod m` is
finite and strictly less than `2 * √m`. -/
theorem minCompleteTwoMinusOneCard_zmod_lt_two_sqrt_of_ge_81 {m : ℕ} (hm : 81 ≤ m) :
    ∃ k : ℕ, minCompleteTwoMinusOneCard (ZMod m) = k ∧ (k : ℝ) < 2 * Real.sqrt m := by
  obtain ⟨A, hA, hlt⟩ := exists_completeTwoMinusOneAvoiding_zmod_lt_two_sqrt_of_ge_81 hm
  have hle : minCompleteTwoMinusOneCard (ZMod m) ≤ (A.card : ℕ∞) :=
    minCompleteTwoMinusOneCard_le_of_complete hA
  have hne_top : minCompleteTwoMinusOneCard (ZMod m) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top A.card) hle
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  rw [← hk] at hle
  have hk_le : k ≤ A.card := Nat.cast_le.mp hle
  exact ⟨k, hk.symm, lt_of_le_of_lt (Nat.cast_le.mpr hk_le) hlt⟩

/-- For every modulus `m ≥ 81`, the minimum complete `3`-AP-free cardinality of `ZMod m` is
strictly less than `2 * √m`. -/
theorem minCompleteThreeAPFreeCard_zmod_lt_two_sqrt_of_ge_81 {m : ℕ} (hm : 81 ≤ m) :
    (minCompleteThreeAPFreeCard (ZMod m) : ℝ) < 2 * Real.sqrt m := by
  obtain ⟨k, hk, hlt⟩ := minCompleteTwoMinusOneCard_zmod_lt_two_sqrt_of_ge_81 hm
  have hle_enat : (minCompleteThreeAPFreeCard (ZMod m) : ℕ∞) ≤ (k : ℕ∞) := by
    simpa [hk] using minCompleteThreeAPFreeCard_le_minCompleteTwoMinusOneCard (G := ZMod m)
  have hle_nat : minCompleteThreeAPFreeCard (ZMod m) ≤ k := Nat.cast_le.mp hle_enat
  exact lt_of_le_of_lt (Nat.cast_le.mpr hle_nat) hlt

/-- **First main theorem (set existence)**: for every integer `m ≥ 1`, there exists a complete
`3`-AP-free subset `A ⊆ ZMod m` with `(A.card : ℝ) < 2 * Real.sqrt m`, and for `m ≥ 81` the set
`A` may be chosen complete `(2, -1)`-avoiding. -/
theorem exists_completeThreeAPFree_zmod_lt_two_sqrt {m : ℕ} (hm : 1 ≤ m) :
    (∃ A : Finset (ZMod m),
      CompleteThreeAPFree (A : Set (ZMod m)) ∧ (A.card : ℝ) < 2 * Real.sqrt m) ∧
    (81 ≤ m → ∃ A : Finset (ZMod m),
      CompleteTwoMinusOneAvoiding (A : Set (ZMod m)) ∧ (A.card : ℝ) < 2 * Real.sqrt m) := by
  refine ⟨?_, fun hm81 ↦ exists_completeTwoMinusOneAvoiding_zmod_lt_two_sqrt_of_ge_81 hm81⟩
  rcases le_or_gt m 80 with hm80 | hm81
  · exact exists_completeThreeAPFree_zmod_lt_two_sqrt_of_le_80 hm hm80
  · obtain ⟨A, hA, hlt⟩ := exists_completeTwoMinusOneAvoiding_zmod_lt_two_sqrt_of_ge_81 hm81
    exact ⟨A, hA.completeThreeAPFree, hlt⟩

/-- **First main theorem (`a(3-AP, Z_m)` bound)**: for every integer `m ≥ 1`,
`a(3-AP, ZMod m) < 2 * √m`. -/
theorem minCompleteThreeAPFreeCard_zmod_lt_two_sqrt {m : ℕ} (hm : 1 ≤ m) :
    (minCompleteThreeAPFreeCard (ZMod m) : ℝ) < 2 * Real.sqrt m := by
  rcases le_or_gt m 80 with hm80 | hm81
  · exact minCompleteThreeAPFreeCard_zmod_lt_two_sqrt_of_le_80 hm hm80
  · exact minCompleteThreeAPFreeCard_zmod_lt_two_sqrt_of_ge_81 hm81

/-- **First main theorem (finite additive cyclic group bound)**: for every finite additive cyclic
group `G`, `a(3-AP, G) < 2 * √|G|`. -/
theorem minCompleteThreeAPFreeCard_lt_two_sqrt_of_isAddCyclic {G : Type*} [AddCommGroup G]
    [IsAddCyclic G] [Finite G] :
    (minCompleteThreeAPFreeCard G : ℝ) < 2 * Real.sqrt (Nat.card G) := by
  have hpos : 1 ≤ Nat.card G := Nat.card_pos
  have : NeZero (Nat.card G) := ⟨by omega⟩
  have e : ZMod (Nat.card G) ≃+ G := zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic G)
  rw [← minCompleteThreeAPFreeCard_congr e]
  exact minCompleteThreeAPFreeCard_zmod_lt_two_sqrt hpos

end Papers.arxiv_2606_30186
