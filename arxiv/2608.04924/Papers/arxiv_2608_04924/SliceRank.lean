module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04924.Basic
public import Papers.arxiv_2608_04924.Subgames
public import Papers.arxiv_2608_04924.Balancing
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Slice Partitions, Rank Function `r(p)`, and `RemarkR` (Items 1–3)

Formalizes the conditional-slice partitions $M^{(i)}_1 \dot{\cup} \dots \dot{\cup} M^{(i)}_{m_i}$,
the rank invariant $r(p)$ (`de:Partition`, `eq:rp`), and items 1–3 of `RemarkR` from Section 3 of
Jan Draisma, Linda Hoyer, and Irem Portakal, *"On the dimensions of correlated equilibrium
polytopes of generic games"* (`arXiv:2608.04924`, CC BY 4.0). (Item 4 of `RemarkR`,
`LemmaSubgameAdd`, and `CorollaryNonZero` appear in `Papers.arxiv_2608_04924.SubgameAdd`.)

## Main declarations

- `Papers.arxiv_2608_04924.sliceRange`, `Papers.arxiv_2608_04924.nonzeroSliceRange`,
  `Papers.arxiv_2608_04924.sliceFiber`, `Papers.arxiv_2608_04924.sliceRank`:
  equivalence classes of conditional slices $\pi_{-i,k}(p)$, blocks $M^{(i)}_a$, and $r(p)$.
- `Papers.arxiv_2608_04924.remarkR_one`, `Papers.arxiv_2608_04924.remarkR_one_sub`,
  `Papers.arxiv_2608_04924.remarkR_two_bounds`,
  `Papers.arxiv_2608_04924.remarkR_two_rank_one_iff`,
  `Papers.arxiv_2608_04924.remarkR_two_nash_iff`,
  `Papers.arxiv_2608_04924.remarkR_three_linearIndependent`,
  `Papers.arxiv_2608_04924.remarkR_three`:
  formalization of `RemarkR` items 1–3.

## Source correspondence

In `arXiv_version.tex`:
- Section 3 (`\label{de:Partition}`, lines 446–460): `sliceRange`,
  `nonzeroSliceRange`, `sliceFiber`, `sliceRank`.
- Section 3 (`\label{RemarkR}`, lines 461–480): `remarkR_one`–`remarkR_three`.

## Formalization Notes

- In `arXiv_version.tex` line 466–468 (`\label{RemarkR}` item 2), the characterization of
  $r(p) = n$ as Nash equilibria of $G$ omits the standing condition $p \in P_G$. We prove
  rank-1 product factorization for arbitrary $p \in \Delta_{D-1}$ (`remarkR_two_rank_one_iff`)
  and Nash equivalence under $p \in P_G$ (`remarkR_two_nash_iff`).
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators

section SlicePartitionAndRank

/-- Finite set of all conditional slices `π_{-i,k}(p)` across `k : S i` (count `m_i`). -/
noncomputable def sliceRange {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (p : (∀ j, S j) → ℝ) (i : ι) :
    Finset (OtherStrategies S i → ℝ) := by
  classical
  exact Finset.univ.image (sliceCond p i)

/-- Finite set of distinct conditional slices `π_{-i,k}(p)` coming from nonzero slices
`p_{-i,k} ≠ 0`. -/
noncomputable def nonzeroSliceRange {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (p : (∀ j, S j) → ℝ) (i : ι) :
    Finset (OtherStrategies S i → ℝ) := by
  classical
  exact (Finset.univ.filter fun k : S i ↦ tensorSlice p i k ≠ 0).image (sliceCond p i)

/-- Equivalence-class block $M^{(i)}_w = \{k \in S_i \mid \pi_{-i,k}(p) = w\}$. -/
noncomputable def sliceFiber {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (p : (∀ j, S j) → ℝ) (i : ι) (w : OtherStrategies S i → ℝ) :
    Finset (S i) := by
  classical
  exact Finset.univ.filter fun k : S i ↦ sliceCond p i k = w

/-- The slice-rank invariant $r(p) = \sum_{i} |\{\pi_{-i,k}(p) \mid p_{-i,k} \ne 0\}|$ from
`de:Partition` (`eq:rp`). -/
noncomputable def sliceRank {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (p : (∀ j, S j) → ℝ) : ℕ :=
  ∑ i : ι, (nonzeroSliceRange p i).card

theorem sliceRank_def {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (p : (∀ j, S j) → ℝ) :
    sliceRank p = ∑ i : ι, (nonzeroSliceRange p i).card := by
  rfl

@[simp]
theorem mem_sliceRange_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} {i : ι} {w : OtherStrategies S i → ℝ} :
    w ∈ sliceRange p i ↔ ∃ k : S i, sliceCond p i k = w := by
  classical
  unfold sliceRange
  simp

@[simp]
theorem mem_nonzeroSliceRange_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} {i : ι} {w : OtherStrategies S i → ℝ} :
    w ∈ nonzeroSliceRange p i ↔ ∃ k : S i, tensorSlice p i k ≠ 0 ∧ sliceCond p i k = w := by
  classical
  unfold nonzeroSliceRange
  simp

@[simp]
theorem mem_sliceFiber_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} {i : ι} {w : OtherStrategies S i → ℝ}
    {k : S i} :
    k ∈ sliceFiber p i w ↔ sliceCond p i k = w := by
  classical
  unfold sliceFiber
  simp

theorem mem_sliceFiber_self {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (p : (∀ j, S j) → ℝ) (i : ι) (k : S i) :
    k ∈ sliceFiber p i (sliceCond p i k) :=
  mem_sliceFiber_iff.mpr rfl

theorem sliceFiber_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} {i : ι} {w : OtherStrategies S i → ℝ}
    (hw : w ∈ sliceRange p i) : (sliceFiber p i w).Nonempty := by
  obtain ⟨k, rfl⟩ := mem_sliceRange_iff.mp hw
  exact ⟨k, mem_sliceFiber_self p i k⟩

theorem sliceFiber_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (p : (∀ j, S j) → ℝ) (i : ι) {w₁ w₂ : OtherStrategies S i → ℝ}
    (hne : w₁ ≠ w₂) : Disjoint (sliceFiber p i w₁) (sliceFiber p i w₂) := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  exact hne ((mem_sliceFiber_iff.mp h1).symm.trans (mem_sliceFiber_iff.mp h2))

theorem biUnion_sliceFiber {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (p : (∀ j, S j) → ℝ) (i : ι) :
    (sliceRange p i).biUnion (sliceFiber p i) = Finset.univ := by
  classical
  ext k
  simp only [Finset.mem_biUnion, mem_sliceRange_iff, mem_sliceFiber_iff, Finset.mem_univ, iff_true]
  exact ⟨sliceCond p i k, ⟨k, rfl⟩, rfl⟩

/-- **Remark (`RemarkR`, item 1)**: `r(p) + #{i | ∃ k, p_{-i,k} = 0} = ∑ i, m_i`. -/
theorem remarkR_one {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a) :
    sliceRank p + Set.ncard {i : ι | ∃ k : S i, tensorSlice p i k = 0} =
      ∑ i : ι, (sliceRange p i).card := by
  classical
  have hnc : Set.ncard {i : ι | ∃ k : S i, tensorSlice p i k = 0} =
      (Finset.univ.filter fun i : ι ↦ ∃ k : S i, tensorSlice p i k = 0).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [hnc]
  have hcoord : ∀ i : ι,
      (nonzeroSliceRange p i).card + (if ∃ k : S i, tensorSlice p i k = 0 then 1 else 0) =
        (sliceRange p i).card := by
    intro i
    by_cases h0 : ∃ k : S i, tensorSlice p i k = 0
    · simp only [h0, ↓reduceIte]
      have h0_not : (0 : OtherStrategies S i → ℝ) ∉ nonzeroSliceRange p i := by
        rw [mem_nonzeroSliceRange_iff]
        rintro ⟨k, hk0, hk_eq⟩
        exact hk0 ((sliceCond_eq_zero_iff hp).mp hk_eq)
      have hins : sliceRange p i = insert 0 (nonzeroSliceRange p i) := by
        ext w
        rw [Finset.mem_insert, mem_sliceRange_iff, mem_nonzeroSliceRange_iff]
        constructor
        · rintro ⟨k, rfl⟩
          by_cases hk : tensorSlice p i k = 0
          · exact Or.inl (sliceCond_of_slice_eq_zero hk)
          · exact Or.inr ⟨k, hk, rfl⟩
        · rintro (rfl | ⟨k, _, rfl⟩)
          · obtain ⟨k₀, hk₀⟩ := h0
            exact ⟨k₀, sliceCond_of_slice_eq_zero hk₀⟩
          · exact ⟨k, rfl⟩
      rw [hins, Finset.card_insert_of_notMem h0_not]
    · simp only [h0, ↓reduceIte, add_zero]
      congr 1
      ext w
      rw [mem_nonzeroSliceRange_iff, mem_sliceRange_iff]
      exact ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, fun hz ↦ h0 ⟨k, hz⟩, hk⟩⟩
  calc sliceRank p + (Finset.univ.filter fun i : ι ↦ ∃ k : S i, tensorSlice p i k = 0).card
      = ∑ i : ι, (nonzeroSliceRange p i).card +
          ∑ i : ι, if ∃ k : S i, tensorSlice p i k = 0 then 1 else 0 := by
        rw [sliceRank_def, Finset.card_filter]
    _ = ∑ i : ι, ((nonzeroSliceRange p i).card +
          if ∃ k : S i, tensorSlice p i k = 0 then 1 else 0) :=
        Finset.sum_add_distrib.symm
    _ = ∑ i : ι, (sliceRange p i).card := Finset.sum_congr rfl fun i _ ↦ hcoord i

theorem remarkR_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : ∀ a, 0 ≤ p a) :
    sliceRank p =
      (∑ i : ι, (sliceRange p i).card) -
        Set.ncard {i : ι | ∃ k : S i, tensorSlice p i k = 0} :=
  Nat.eq_sub_of_add_eq (remarkR_one hp)

private lemma nonzeroSliceRange_nonempty_of_mem_simplexWeights {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ}
    (hp : p ∈ simplexWeights (∀ j, S j)) (i : ι) :
    (nonzeroSliceRange p i).Nonempty := by
  have hsum : ∑ k : S i, ∑ a : OtherStrategies S i, tensorSlice p i k a = 1 := by
    rw [sum_univ_sum_tensorSlice p i]
    exact (mem_simplexWeights_iff.mp hp).2
  have hex : ∃ k : S i, ∑ a : OtherStrategies S i, tensorSlice p i k a ≠ 0 := by
    by_contra hall
    push Not at hall
    have hall' : ∀ k : S i, ∑ a : OtherStrategies S i, tensorSlice p i k a = 0 := hall
    simp only [hall', Finset.sum_const_zero] at hsum
    exact one_ne_zero hsum.symm
  obtain ⟨k, hk⟩ := hex
  have hk0 : tensorSlice p i k ≠ 0 :=
    fun h ↦ hk (by simp only [h, Pi.zero_apply, Finset.sum_const_zero])
  exact ⟨sliceCond p i k, mem_nonzeroSliceRange_iff.mpr ⟨k, hk0, rfl⟩⟩

/-- **Remark (`RemarkR`, item 2, bounds)**: `n ≤ r(p) ≤ ∑ i, d_i` for `p ∈ Δ_{D-1}`. -/
theorem remarkR_two_bounds {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : p ∈ simplexWeights (∀ j, S j)) :
    Fintype.card ι ≤ sliceRank p ∧ sliceRank p ≤ ∑ i : ι, Fintype.card (S i) := by
  classical
  refine ⟨?_, ?_⟩
  · have h1 : ∀ i : ι, 1 ≤ (nonzeroSliceRange p i).card := fun i ↦
      Finset.card_pos.mpr (nonzeroSliceRange_nonempty_of_mem_simplexWeights hp i)
    calc Fintype.card ι = ∑ _i : ι, 1 := by simp
      _ ≤ ∑ i : ι, (nonzeroSliceRange p i).card := Finset.sum_le_sum fun i _ ↦ h1 i
      _ = sliceRank p := rfl
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    unfold nonzeroSliceRange
    exact (Finset.card_image_le).trans (Finset.card_filter_le _ _)

/-- **Remark (`RemarkR`, item 2, rank-1 characterization)**: for `p ∈ Δ_{D-1}`, `r(p) = n` iff `p`
is a rank-one tensor product `productTensor x` of mixed strategies `x i ∈ Δ_{d_i - 1}`. -/
theorem remarkR_two_rank_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p : (∀ j, S j) → ℝ} (hp : p ∈ simplexWeights (∀ j, S j)) :
    sliceRank p = Fintype.card ι ↔
      ∃ x : ∀ i, S i → ℝ, (∀ i, x i ∈ simplexWeights (S i)) ∧ p = productTensor x := by
  classical
  have hp' := mem_simplexWeights_iff.mp hp
  constructor
  · intro hr
    have hcard1 : ∀ i : ι, (nonzeroSliceRange p i).card = 1 := by
      have hge : ∀ i ∈ (Finset.univ : Finset ι), 1 ≤ (nonzeroSliceRange p i).card := fun i _ ↦
        Finset.card_pos.mpr (nonzeroSliceRange_nonempty_of_mem_simplexWeights hp i)
      have hsum : ∑ i ∈ (Finset.univ : Finset ι), (nonzeroSliceRange p i).card =
          ∑ _i ∈ (Finset.univ : Finset ι), 1 := by
        simpa [sliceRank_def] using hr
      intro i
      by_contra hne
      have hgt : 1 < (nonzeroSliceRange p i).card := lt_of_le_of_ne (hge i (Finset.mem_univ i))
        (Ne.symm hne)
      have hlt : ∑ _j ∈ (Finset.univ : Finset ι), 1 <
          ∑ j ∈ (Finset.univ : Finset ι), (nonzeroSliceRange p j).card :=
        Finset.sum_lt_sum hge ⟨i, Finset.mem_univ i, hgt⟩
      linarith
    have hw : ∀ i : ι, ∃ w : OtherStrategies S i → ℝ,
        ∀ k : S i, tensorSlice p i k ≠ 0 → sliceCond p i k = w := by
      intro i
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (hcard1 i)
      refine ⟨w, fun k hk ↦ ?_⟩
      have hmem : sliceCond p i k ∈ nonzeroSliceRange p i :=
        mem_nonzeroSliceRange_iff.mpr ⟨k, hk, rfl⟩
      rw [hw_eq, Finset.mem_singleton] at hmem
      exact hmem
    choose w hw using hw
    let x : ∀ i, S i → ℝ := fun i k ↦ ∑ b : OtherStrategies S i, tensorSlice p i k b
    have hx_mem : ∀ i, x i ∈ simplexWeights (S i) := by
      intro i
      rw [mem_simplexWeights_iff]
      refine ⟨fun k ↦ Finset.sum_nonneg fun b _ ↦ tensorSlice_nonneg hp'.1 i k b, ?_⟩
      simpa [x] using (sum_univ_sum_tensorSlice p i).trans hp'.2
    have hslice_eq : ∀ i (k : S i), tensorSlice p i k = x i k • w i := by
      intro i k
      by_cases hk : tensorSlice p i k = 0
      · have hxk : x i k = 0 := by simp only [x, hk, Pi.zero_apply, Finset.sum_const_zero]
        simp [hk, hxk]
      · have hs := (sum_slice_smul_sliceCond hp'.1 i k).symm
        rwa [hw i k hk] at hs
    have ha0_ex : ∃ a₀ : ∀ j, S j, 0 < p a₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∀ a, p a = 0 := fun a ↦ le_antisymm (hall a) (hp'.1 a)
      have hsum := hp'.2
      simp [h0] at hsum
    obtain ⟨a₀, ha₀_pos⟩ := ha0_ex
    have hrel : ∀ (a : ∀ j, S j) (s : Finset ι),
        let mix : ∀ j, S j := fun j ↦ if j ∈ s then a j else a₀ j
        (∏ i ∈ s, x i (a₀ i)) * p mix = (∏ i ∈ s, x i (a i)) * p a₀ := by
      intro a s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        dsimp only at ih ⊢
        let b : ∀ j, S j := fun j ↦ if j ∈ s then a j else a₀ j
        let b' : ∀ j, S j := fun j ↦ if j ∈ insert i s then a j else a₀ j
        let rest : OtherStrategies S i := fun j ↦ b j.1
        have hcb : combineAction i (a₀ i) rest = b := by
          ext j
          by_cases hji : j = i
          · rcases hji with rfl; simp [b, hi]
          · simp [combineAction_ne, rest, hji]
        have hcb' : combineAction i (a i) rest = b' := by
          ext j
          by_cases hji : j = i
          · rcases hji with rfl; simp [b']
          · simp [combineAction_ne, rest, b, b', hji]
        have hpb : p b = x i (a₀ i) * w i rest := by
          have := congr_fun (hslice_eq i (a₀ i)) rest
          simpa [tensorSlice_apply, hcb, Pi.smul_apply, smul_eq_mul] using this
        have hpb' : p b' = x i (a i) * w i rest := by
          have := congr_fun (hslice_eq i (a i)) rest
          simpa [tensorSlice_apply, hcb', Pi.smul_apply, smul_eq_mul] using this
        have hstep : x i (a₀ i) * p b' = x i (a i) * p b := by
          rw [hpb, hpb']
          ring
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        calc (x i (a₀ i) * ∏ j ∈ s, x j (a₀ j)) * p b'
            = (∏ j ∈ s, x j (a₀ j)) * (x i (a₀ i) * p b') := by ring
          _ = (∏ j ∈ s, x j (a₀ j)) * (x i (a i) * p b) := by rw [hstep]
          _ = x i (a i) * ((∏ j ∈ s, x j (a₀ j)) * p b) := by ring
          _ = x i (a i) * ((∏ j ∈ s, x j (a j)) * p a₀) := by rw [ih]
          _ = (x i (a i) * ∏ j ∈ s, x j (a j)) * p a₀ := by ring
    have hall : ∀ a : ∀ j, S j, (∏ i, x i (a₀ i)) * p a = (∏ i, x i (a i)) * p a₀ := by
      intro a
      simpa using hrel a Finset.univ
    have hsum_eq : (∏ i, x i (a₀ i)) = p a₀ := by
      have hs := congr_arg (Finset.sum Finset.univ) (funext hall)
      simp only [← Finset.mul_sum, ← Finset.sum_mul, hp'.2, mul_one] at hs
      have hprod_sum : (∑ a : ∀ j, S j, ∏ i, x i (a i)) = 1 := by
        rw [← Fintype.prod_sum (fun i (s : S i) ↦ x i s)]
        exact Finset.prod_eq_one fun i _ ↦ (mem_simplexWeights_iff.mp (hx_mem i)).2
      rwa [hprod_sum, one_mul] at hs
    refine ⟨x, hx_mem, funext fun a ↦ ?_⟩
    have ha := hall a
    rw [hsum_eq, mul_comm (p a₀) (p a)] at ha
    rw [productTensor_apply]
    exact mul_right_cancel₀ ha₀_pos.ne' ha
  · rintro ⟨x, hx_mem, rfl⟩
    have hsum1 : ∀ i, ∑ k : S i, x i k = 1 := fun i ↦ (mem_simplexWeights_iff.mp (hx_mem i)).2
    have hnn : ∀ i (k : S i), 0 ≤ x i k := fun i k ↦ (mem_simplexWeights_iff.mp (hx_mem i)).1 k
    have hp_nn : ∀ a, 0 ≤ productTensor x a := (mem_simplexWeights_iff.mp hp).1
    have hcard_i : ∀ i : ι, (nonzeroSliceRange (productTensor x) i).card = 1 := by
      intro i
      let w₀ : OtherStrategies S i → ℝ := fun a ↦ ∏ j : {j : ι // j ≠ i}, x j.1 (a j)
      have hex_k : ∃ k₀ : S i, x i k₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hs := hsum1 i
        simp [hall] at hs
      obtain ⟨k₀, hk₀⟩ := hex_k
      have hprod_sum : ∑ a : OtherStrategies S i, w₀ a = 1 := by
        rw [← Fintype.prod_sum (fun (j : {j : ι // j ≠ i}) (s : S j.1) ↦ x j.1 s)]
        exact Finset.prod_eq_one fun j _ ↦ hsum1 j.1
      have hsc : ∀ k : S i, tensorSlice (productTensor x) i k ≠ 0 →
          sliceCond (productTensor x) i k = w₀ := by
        intro k hk
        have hxk_ne : x i k ≠ 0 := fun h0 ↦ hk (by simp [tensorSlice_productTensor, h0])
        have hxk_pos : 0 < x i k := lt_of_le_of_ne (hnn i k) hxk_ne.symm
        rw [sliceCond_of_slice_ne_zero hp_nn hk, tensorSlice_productTensor]
        have hsum_sl : ∑ b : OtherStrategies S i, (x i k • w₀) b = x i k := by
          simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hprod_sum, mul_one]
        change (∑ b, (x i k • w₀) b)⁻¹ • (x i k • w₀) = w₀
        rw [hsum_sl, smul_smul, inv_mul_cancel₀ hxk_pos.ne', one_smul]
      have hk₀_slice : tensorSlice (productTensor x) i k₀ ≠ 0 := by
        intro h0
        have := congr_arg (Finset.sum Finset.univ) h0
        simp only [Pi.zero_apply, Finset.sum_const_zero] at this
        have hsum_k0 := sum_tensorSlice_productTensor hsum1 i k₀
        exact hk₀ (hsum_k0.symm.trans this)
      have hsingleton : nonzeroSliceRange (productTensor x) i = {w₀} := by
        ext w
        rw [mem_nonzeroSliceRange_iff, Finset.mem_singleton]
        exact ⟨fun ⟨k, hk, heq⟩ ↦ heq.symm.trans (hsc k hk),
          fun heq ↦ ⟨k₀, hk₀_slice, (hsc k₀ hk₀_slice).trans heq.symm⟩⟩
      rw [hsingleton, Finset.card_singleton]
    simp [sliceRank_def, hcard_i]

/-- **Remark (`RemarkR`, item 2, Nash characterization under `p ∈ P_G`)**: for `p ∈ P_G`,
`r(p) = n` iff `p` is the product tensor of a mixed Nash equilibrium of `X`. -/
theorem remarkR_two_nash_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {X : ι → (∀ j, S j) → ℝ} {p : (∀ j, S j) → ℝ}
    (hp : p ∈ correlatedPolytope X) :
    sliceRank p = Fintype.card ι ↔
      ∃ σ : ∀ i, Convexity.StdSimplex ℝ (S i),
        GameTheory.IsMixedNashEquilibrium X σ ∧
          p = productTensor fun i ↦ (⇑(σ i).weights : S i → ℝ) := by
  have hp_mem := (mem_correlatedPolytope_iff.mp hp).1
  rw [remarkR_two_rank_one_iff hp_mem]
  constructor
  · rintro ⟨x, hx, rfl⟩
    choose σ hσ using fun i ↦ (simplexWeights_def (S i) ▸ hx i)
    refine ⟨σ, isMixedNashEquilibrium_iff_productTensor_mem_correlatedPolytope.mpr ?_, ?_⟩
    · have heq : (fun i ↦ (⇑(σ i).weights : S i → ℝ)) = x := funext hσ
      rwa [heq]
    · have heq : (fun i ↦ (⇑(σ i).weights : S i → ℝ)) = x := funext hσ
      rw [heq]
  · rintro ⟨σ, _, rfl⟩
    exact ⟨fun i ↦ (⇑(σ i).weights : S i → ℝ),
      fun i ↦ simplexWeights_def (S i) ▸ ⟨σ i, rfl⟩, rfl⟩

private lemma linearIndependent_pair_iff_det2 {α : Type*} (u v : α → ℝ) :
    LinearIndependent ℝ ![u, v] ↔ ∃ a₁ a₂ : α, u a₁ * v a₂ - u a₂ * v a₁ ≠ 0 := by
  classical
  constructor
  · intro hli
    by_contra hno
    push Not at hno
    have hzero : ∀ a₁ a₂ : α, u a₁ * v a₂ = u a₂ * v a₁ :=
      fun a₁ a₂ ↦ sub_eq_zero.mp (hno a₁ a₂)
    have hu : u ≠ 0 := by
      intro hu0
      have h0 : LinearIndependent ℝ ![u, v] → (0 : Fin 2 → ℝ) 0 = 0 := fun _ ↦ rfl
      have hc : ∑ j : Fin 2, (![(1 : ℝ), 0] j) • ![u, v] j = 0 := by
        simp [Fin.sum_univ_two, hu0]
      have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![1, 0] hc 0
      simp at hcoeff
    have hex : ∃ a₁, u a₁ ≠ 0 := by
      by_contra hall; push Not at hall; exact hu (funext hall)
    obtain ⟨a₁, ha₁⟩ := hex
    let c : ℝ := -(v a₁ / u a₁)
    have hcomb : ∑ j : Fin 2, (![c, 1] j) • ![u, v] j = 0 := by
      ext a₂
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
      have hdet := hzero a₁ a₂
      dsimp [c]
      field_simp [ha₁]
      linarith
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![c, 1] hcomb 1
    simp at hcoeff
  · rintro ⟨a₁, a₂, hdet⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hg1 := congr_fun hg a₁
    have hg2 := congr_fun hg a₂
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at hg1 hg2
    have hg0 : g 0 = 0 := by
      have hmul : (u a₁ * v a₂ - u a₂ * v a₁) * g 0 = 0 := by
        calc (u a₁ * v a₂ - u a₂ * v a₁) * g 0
            = v a₂ * (g 0 * u a₁ + g 1 * v a₁) - v a₁ * (g 0 * u a₂ + g 1 * v a₂) := by ring
          _ = 0 := by rw [hg1, hg2]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    have hg1' : g 1 = 0 := by
      have hmul : (u a₁ * v a₂ - u a₂ * v a₁) * g 1 = 0 := by
        calc (u a₁ * v a₂ - u a₂ * v a₁) * g 1
            = u a₁ * (g 0 * u a₂ + g 1 * v a₂) - u a₂ * (g 0 * u a₁ + g 1 * v a₁) := by ring
          _ = 0 := by rw [hg1, hg2]; ring
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    fin_cases j <;> assumption

private lemma linearIndependent_pair_nonneg_iff {α : Type*} [Fintype α] {u v : α → ℝ}
    (hu_sum : 0 < ∑ a, u a) (hv_sum : 0 < ∑ a, v a) :
    LinearIndependent ℝ ![u, v] ↔ (∑ a, u a)⁻¹ • u ≠ (∑ a, v a)⁻¹ • v := by
  classical
  constructor
  · intro hli heq
    have hcomb : ∑ j : Fin 2, (![-(∑ a, u a)⁻¹, (∑ a, v a)⁻¹] j) • ![u, v] j = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, neg_smul]
      rw [heq, neg_add_cancel]
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) _ hcomb 1
    simp [hv_sum.ne'] at hcoeff
  · intro hneq
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hg_sum : g 0 * ∑ a, u a + g 1 * ∑ a, v a = 0 := by
      have hs := congr_arg (Finset.sum Finset.univ) hg
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Pi.zero_apply, Finset.sum_const_zero] at hs
      exact hs
    by_contra hgj
    have hg0 : g 0 ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at hg_sum
      have hg1 : g 1 = 0 := (mul_eq_zero.mp hg_sum).resolve_right hv_sum.ne'
      fin_cases j
      · exact hgj h0
      · exact hgj hg1
    have hg1 : g 1 ≠ 0 := by
      intro h1
      rw [h1, zero_mul, add_zero] at hg_sum
      exact hg0 ((mul_eq_zero.mp hg_sum).resolve_right hu_sum.ne')
    have hscale : (∑ a, u a)⁻¹ • u = (∑ a, v a)⁻¹ • v := by
      ext a
      have ha := congr_fun hg a
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.zero_apply] at ha
      simp only [Pi.smul_apply, smul_eq_mul]
      have hu_eq : u a = -(g 1 / g 0) * v a := by
        field_simp [hg0]
        linarith
      have hsum_eq : ∑ b, u b = -(g 1 / g 0) * ∑ b, v b := by
        field_simp [hg0]
        linarith
      rw [hu_eq, hsum_eq]
      field_simp [hg0, hv_sum.ne', hu_sum.ne']
    exact hneq hscale

/-- **Remark (`RemarkR`, item 3)**: linear independence of slices and `r(p)` are preserved under
sufficiently small convex perturbations `(1 - ε) • p + ε • q`. -/
theorem remarkR_three_linearIndependent {ι : Type*} [DecidableEq ι] {S : ι → Type*}
    (p q : (∀ j, S j) → ℝ) (i : ι) (k l : S i)
    (hli : LinearIndependent ℝ ![tensorSlice p i k, tensorSlice p i l]) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      LinearIndependent ℝ
        ![tensorSlice ((1 - ε) • p + ε • q) i k, tensorSlice ((1 - ε) • p + ε • q) i l] := by
  obtain ⟨a₁, a₂, hdet0⟩ := (linearIndependent_pair_iff_det2 _ _).mp hli
  let f (ε : ℝ) : ℝ :=
    tensorSlice ((1 - ε) • p + ε • q) i k a₁ * tensorSlice ((1 - ε) • p + ε • q) i l a₂ -
      tensorSlice ((1 - ε) • p + ε • q) i k a₂ * tensorSlice ((1 - ε) • p + ε • q) i l a₁
  have hf_cont : Continuous f := by
    dsimp [f]
    simp only [tensorSlice_add, tensorSlice_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hf0 : f 0 ≠ 0 := by
    simpa [f] using hdet0
  have hev : ∀ᶠ ε in nhds (0 : ℝ), f ε ≠ 0 :=
    hf_cont.continuousAt.eventually (isOpen_ne.mem_nhds hf0)
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ (linearIndependent_pair_iff_det2 _ _).mpr ⟨a₁, a₂, ?_⟩⟩
  refine hε₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2)

theorem remarkR_three {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] {p q : (∀ j, S j) → ℝ} (hp : p ∈ simplexWeights (∀ j, S j))
    (hq : q ∈ simplexWeights (∀ j, S j)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      (∀ i (k l : S i), LinearIndependent ℝ ![tensorSlice p i k, tensorSlice p i l] →
        LinearIndependent ℝ
          ![tensorSlice ((1 - ε) • p + ε • q) i k, tensorSlice ((1 - ε) • p + ε • q) i l]) ∧
      sliceRank p ≤ sliceRank ((1 - ε) • p + ε • q) := by
  classical
  have hp_nn : ∀ a, 0 ≤ p a := (mem_simplexWeights_iff.mp hp).1
  have hq_nn : ∀ a, 0 ≤ q a := (mem_simplexWeights_iff.mp hq).1
  have hpair : ∀ (c : Σ i : ι, S i × S i), ∃ δ : ℝ, 0 < δ ∧
      (LinearIndependent ℝ ![tensorSlice p c.1 c.2.1, tensorSlice p c.1 c.2.2] →
        ∀ ε ∈ Set.Ioo (0 : ℝ) δ,
          LinearIndependent ℝ ![tensorSlice ((1 - ε) • p + ε • q) c.1 c.2.1,
            tensorSlice ((1 - ε) • p + ε • q) c.1 c.2.2]) := by
    intro ⟨i, k, l⟩
    by_cases hli : LinearIndependent ℝ ![tensorSlice p i k, tensorSlice p i l]
    · obtain ⟨δ, hδ_pos, hδ⟩ := remarkR_three_linearIndependent p q i k l hli
      exact ⟨δ, hδ_pos, fun _ ε hε ↦ hδ ε hε⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hli⟩
  choose δ hδ_pos hδ_prop using hpair
  let ε₀ : ℝ :=
    if h : (Finset.univ : Finset (Σ i : ι, S i × S i)).Nonempty then
      min 1 ((Finset.univ : Finset (Σ i : ι, S i × S i)).inf' h δ)
    else 1
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    split_ifs with hne
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro c _; exact hδ_pos c
    · exact zero_lt_one
  have hε₀_le : ε₀ ≤ 1 := by
    dsimp [ε₀]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨ε₀, hε₀_pos, hε₀_le, fun ε hε ↦ ?_⟩
  have hε1 : ε < 1 := lt_of_lt_of_le hε.2 hε₀_le
  have hlin : ∀ i (k l : S i), LinearIndependent ℝ ![tensorSlice p i k, tensorSlice p i l] →
      LinearIndependent ℝ ![tensorSlice ((1 - ε) • p + ε • q) i k,
        tensorSlice ((1 - ε) • p + ε • q) i l] := by
    intro i k l hli
    let c : Σ i : ι, S i × S i := ⟨i, k, l⟩
    have hc_le : ε₀ ≤ δ c := by
      dsimp [ε₀]
      split_ifs with hne
      · exact (min_le_right _ _).trans (Finset.inf'_le δ (Finset.mem_univ c))
      · exact absurd ⟨c, Finset.mem_univ c⟩ hne
    exact hδ_prop c hli ε ⟨hε.1, lt_of_lt_of_le hε.2 hc_le⟩
  refine ⟨hlin, Finset.sum_le_sum fun i _ ↦ ?_⟩
  let p' : (∀ j, S j) → ℝ := (1 - ε) • p + ε • q
  have hp'_nn : ∀ a, 0 ≤ p' a := fun a ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr hε1.le) (hp_nn a)) (mul_nonneg hε.1.le (hq_nn a))
  have hex_rep : ∀ w ∈ nonzeroSliceRange p i,
      ∃ k : S i, tensorSlice p i k ≠ 0 ∧ sliceCond p i k = w :=
    fun w hw ↦ mem_nonzeroSliceRange_iff.mp hw
  choose rep hrep_ne hrep_eq using fun w : {w // w ∈ nonzeroSliceRange p i} ↦ hex_rep w.1 w.2
  let f (w : OtherStrategies S i → ℝ) : OtherStrategies S i → ℝ :=
    if hw : w ∈ nonzeroSliceRange p i then sliceCond p' i (rep ⟨w, hw⟩) else 0
  refine Finset.card_le_card_of_injOn f (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
  · have hw' : w ∈ nonzeroSliceRange p i := Finset.mem_coe.mp hw
    have hfw : f w = sliceCond p' i (rep ⟨w, hw'⟩) := by simp only [f, hw', ↓reduceDIte]
    rw [hfw, Finset.mem_coe, mem_nonzeroSliceRange_iff]
    have hk_ne : tensorSlice p i (rep ⟨w, hw'⟩) ≠ 0 := hrep_ne ⟨w, hw'⟩
    have hsk : 0 < ∑ a, tensorSlice p i (rep ⟨w, hw'⟩) a :=
      (sum_tensorSlice_pos_iff hp_nn i (rep ⟨w, hw'⟩)).mpr hk_ne
    have hsq : 0 ≤ ∑ a, tensorSlice q i (rep ⟨w, hw'⟩) a :=
      Finset.sum_nonneg fun a _ ↦ tensorSlice_nonneg hq_nn i _ a
    have hsp' : 0 < ∑ a, tensorSlice p' i (rep ⟨w, hw'⟩) a := by
      simp only [p', tensorSlice_add, tensorSlice_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      nlinarith [hε.1, sub_pos.mpr hε1]
    exact ⟨rep ⟨w, hw'⟩, (sum_tensorSlice_pos_iff hp'_nn i _).mp hsp', rfl⟩
  · by_contra hne
    have hw₁' : w₁ ∈ nonzeroSliceRange p i := Finset.mem_coe.mp hw₁
    have hw₂' : w₂ ∈ nonzeroSliceRange p i := Finset.mem_coe.mp hw₂
    have hf₁ : f w₁ = sliceCond p' i (rep ⟨w₁, hw₁'⟩) := by simp only [f, hw₁', ↓reduceDIte]
    have hf₂ : f w₂ = sliceCond p' i (rep ⟨w₂, hw₂'⟩) := by simp only [f, hw₂', ↓reduceDIte]
    rw [hf₁, hf₂] at heq
    let k := rep ⟨w₁, hw₁'⟩
    let l := rep ⟨w₂, hw₂'⟩
    have hk0 : tensorSlice p i k ≠ 0 := hrep_ne ⟨w₁, hw₁'⟩
    have hl0 : tensorSlice p i l ≠ 0 := hrep_ne ⟨w₂, hw₂'⟩
    have hsk : 0 < ∑ a, tensorSlice p i k a := (sum_tensorSlice_pos_iff hp_nn i k).mpr hk0
    have hsl : 0 < ∑ a, tensorSlice p i l a := (sum_tensorSlice_pos_iff hp_nn i l).mpr hl0
    have hcond_neq : sliceCond p i k ≠ sliceCond p i l := by
      rw [hrep_eq ⟨w₁, hw₁'⟩, hrep_eq ⟨w₂, hw₂'⟩]; exact hne
    have hli_p : LinearIndependent ℝ ![tensorSlice p i k, tensorSlice p i l] := by
      rw [linearIndependent_pair_nonneg_iff hsk hsl]
      rwa [← sliceCond_of_slice_ne_zero hp_nn hk0, ← sliceCond_of_slice_ne_zero hp_nn hl0]
    have hli_p' := hlin i k l hli_p
    have hsk' : 0 < ∑ a, tensorSlice p' i k a := by
      simp only [p', tensorSlice_add, tensorSlice_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsq : 0 ≤ ∑ a, tensorSlice q i k a :=
        Finset.sum_nonneg fun a _ ↦ tensorSlice_nonneg hq_nn i k a
      nlinarith [hε.1, sub_pos.mpr hε1]
    have hsl' : 0 < ∑ a, tensorSlice p' i l a := by
      simp only [p', tensorSlice_add, tensorSlice_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsq : 0 ≤ ∑ a, tensorSlice q i l a :=
        Finset.sum_nonneg fun a _ ↦ tensorSlice_nonneg hq_nn i l a
      nlinarith [hε.1, sub_pos.mpr hε1]
    have hk0' : tensorSlice p' i k ≠ 0 := (sum_tensorSlice_pos_iff hp'_nn i k).mp hsk'
    have hl0' : tensorSlice p' i l ≠ 0 := (sum_tensorSlice_pos_iff hp'_nn i l).mp hsl'
    rw [linearIndependent_pair_nonneg_iff hsk' hsl'] at hli_p'
    rw [← sliceCond_of_slice_ne_zero hp'_nn hk0',
      ← sliceCond_of_slice_ne_zero hp'_nn hl0'] at hli_p'
    exact hli_p' heq

end SlicePartitionAndRank

end Papers.arxiv_2608_04924

end
