module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Dylan King, Clayton Mizgerd,
   "The online monotone array completion problem", arXiv:2606.32015 (v1),
   https://arxiv.org/abs/2606.32015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_32015.Defs

import Mathlib.Data.List.OfFn

/-!
# Online Monotone Array Completion: Balanced Block Partition and Strategy $S_b$

Formalization of the balanced block partition, the deterministic without-replacement block
strategy $S_b$, its admissibility and global monotonicity invariant, and its feasible-interval
length and acceptance-probability lower bounds:

- `upperBlockCount`, `upperBlockSize`, `upperBlockOffset`, `upperBlockLeft`, `upperBlockRight`,
  `upperBlockInterval`, `upperBlockCoord`: balanced partition of $\{0, \dots, n - 1\}$ into
  $m = \lfloor n / b \rfloor$ contiguous blocks $B_j$ of size $s_j \in \{b, b + 1\}$ and of
  $[0, 1]$ into subintervals $J_j$ of length $s_j / n$ for $1 \le b$ and $b^2 \le n$.
- `blockRemCap`, `blockFeasLeft`, `blockFeasRight`, `blockAcceptSet`, `blockStep`,
  `blockStateOfHist`, `blockStrategy`: construction of $S_b$ as a `DetStrategy n`, Borel
  measurability, and state recursion.
- `IsBlockState`, `isBlockState_empty`, `isBlockState_stateSeq`, `blockStep_isLegalMove`,
  `blockStrategy_isLegalMove`, `blockStrategy_monotone`: admissibility and global monotonicity
  invariant for $S_b$.
- `feasible_length_ge`, `unif01_real_accept_ge`, `isComplete_iff_forall_blockRemCap_eq_zero`,
  `blockRemCap_applyMove_blockStep_of_mem`, `blockRemCap_applyMove_blockStep_le`:
  feasible-interval length bound $\ell \ge \frac{k + 1}{s_j + 1} \cdot \frac{s_j}{n}$, uniform
  acceptance lower bound $\mathbb{P}(X \in J_j \cap (E_j^- \cup E_j^+)) \ge \frac{2 b}{(b + 1) n}$,
  and single-step block capacity transition identities.

## Main declarations

- `Papers.arxiv_2606_32015.upperBlockCount`, `Papers.arxiv_2606_32015.upperBlockSize`,
  `Papers.arxiv_2606_32015.upperBlockOffset`, `Papers.arxiv_2606_32015.upperBlockInterval`,
  `Papers.arxiv_2606_32015.upperBlockCoord`: balanced block partition of coordinates and $[0, 1]$.
- `Papers.arxiv_2606_32015.blockRemCap`, `Papers.arxiv_2606_32015.blockFeasLeft`,
  `Papers.arxiv_2606_32015.blockFeasRight`, `Papers.arxiv_2606_32015.blockAcceptSet`,
  `Papers.arxiv_2606_32015.blockStep`, `Papers.arxiv_2606_32015.blockStrategy`: block
  strategy $S_b$ and its state recursion.
- `Papers.arxiv_2606_32015.IsBlockState`, `Papers.arxiv_2606_32015.blockStep_isLegalMove`,
  `Papers.arxiv_2606_32015.blockStrategy_isLegalMove`,
  `Papers.arxiv_2606_32015.blockStrategy_monotone`: admissibility and monotonicity invariant.
- `Papers.arxiv_2606_32015.feasible_length_ge`,
  `Papers.arxiv_2606_32015.unif01_real_accept_ge`: feasible-interval length and acceptance
  probability lower bounds.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.32015v1`, Section 3,
lines 954–1168):

- Balanced block partition and Algorithm: `upperBlockCount`,
  `upperBlockSize`, `upperBlockOffset`, `upperBlockLeft`, `upperBlockRight`,
  `upperBlockInterval`, `upperBlockCoord`, `blockRemCap`, `blockFeasLeft`, `blockFeasRight`,
  `blockAcceptSet`, `blockStep`, `blockStrategy`.
- Admissibility Lemma: `IsBlockState`,
  `blockStep_isLegalMove`, `blockStrategy_isLegalMove`, `blockStrategy_monotone`.
- Feasible-Interval Length Lemma: `feasible_length_ge`,
  `unif01_real_accept_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Papers.arxiv_2606_32015

/-! ### Balanced Block Partition -/

section BalancedBlockPartition

/-- Number of blocks $m = \lfloor n / b \rfloor$ in the balanced block partition. -/
def upperBlockCount (n b : ℕ) : ℕ := n / b
lemma upperBlockCount_def (n b : ℕ) : upperBlockCount n b = n / b := rfl

/-- Size $s_j \in \{b, b + 1\}$ of block $B_j$ for $j \in \mathrm{Fin}\,(\lfloor n / b \rfloor)$. -/
def upperBlockSize (n b : ℕ) (j : Fin (upperBlockCount n b)) : ℕ :=
  if j.val < n % b then b + 1 else b

lemma upperBlockSize_def (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    upperBlockSize n b j = if j.val < n % b then b + 1 else b := rfl

lemma upperBlockSize_ge (n b : ℕ) (j : Fin (upperBlockCount n b)) : b ≤ upperBlockSize n b j := by
  dsimp only [upperBlockSize]; split_ifs <;> omega

lemma upperBlockSize_le (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    upperBlockSize n b j ≤ b + 1 := by dsimp only [upperBlockSize]; split_ifs <;> omega

lemma upperBlockSize_pos {n b : ℕ} (hb : 1 ≤ b) (j : Fin (upperBlockCount n b)) :
    0 < upperBlockSize n b j := lt_of_lt_of_le (Nat.zero_lt_of_lt hb) (upperBlockSize_ge n b j)

lemma mod_lt_upperBlockCount {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) :
    n % b < upperBlockCount n b :=
  (Nat.mod_lt n hb).trans_le ((Nat.le_div_iff_mul_le hb).mpr (by simpa [sq] using hbn))

lemma upperBlockCount_pos {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) :
    0 < upperBlockCount n b := lt_of_le_of_lt (Nat.zero_le _) (mod_lt_upperBlockCount hb hbn)

private lemma n_pos_of_sq_le {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) : 0 < n :=
  lt_of_lt_of_le (one_le_pow₀ hb) hbn

lemma sum_upperBlockSize_eq {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) :
    ∑ j : Fin (upperBlockCount n b), upperBlockSize n b j = n := by
  have hq := mod_lt_upperBlockCount hb hbn
  have hsum : (∑ j : Fin (upperBlockCount n b), upperBlockSize n b j) =
      (∑ _j : Fin (upperBlockCount n b), b) +
        ∑ j : Fin (upperBlockCount n b), if j.val < n % b then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [upperBlockSize]; split_ifs <;> omega
  have hcard : (Finset.univ.filter fun j : Fin (upperBlockCount n b) ↦ j.val < n % b).card =
      n % b := (Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    fun k _ ↦ ⟨⟨k.val, k.isLt.trans hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
    ).trans (Finset.card_fin _)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_boole,
    hcard, upperBlockCount_def, mul_comm]; exact Nat.div_add_mod n b

/-- Left coordinate offset $\sum_{i < j} s_i$ of block $B_j$. -/
def upperBlockOffset (n b : ℕ) (j : Fin (upperBlockCount n b)) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < j), upperBlockSize n b i

lemma upperBlockOffset_def (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    upperBlockOffset n b j = ∑ i ∈ Finset.univ.filter (· < j), upperBlockSize n b i := rfl

lemma upperBlockOffset_zero (n b : ℕ) (h0 : 0 < upperBlockCount n b) :
    upperBlockOffset n b ⟨0, h0⟩ = 0 := by simp [upperBlockOffset_def, Fin.lt_def]

lemma upperBlockOffset_succ (n b : ℕ) {j : Fin (upperBlockCount n b)}
    (hj : j.val + 1 < upperBlockCount n b) :
    upperBlockOffset n b ⟨j.val + 1, hj⟩ = upperBlockOffset n b j + upperBlockSize n b j := by
  rw [upperBlockOffset_def, upperBlockOffset_def, show (Finset.univ.filter fun i : Fin
      (upperBlockCount n b) ↦ i < ⟨j.val + 1, hj⟩) = insert j (Finset.univ.filter (· < j)) by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.lt_def, Fin.lt_def, Fin.ext_iff]; dsimp only; omega, Finset.sum_insert (by simp),
    add_comm]

lemma upperBlockOffset_add_upperBlockSize_le_of_lt {n b : ℕ} {i j : Fin (upperBlockCount n b)}
    (hij : i < j) : upperBlockOffset n b i + upperBlockSize n b i ≤ upperBlockOffset n b j := by
  rw [upperBlockOffset_def, upperBlockOffset_def, add_comm, ← Finset.sum_insert (by simp)]
  refine Finset.sum_le_sum_of_subset fun k hk ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rcases hk with rfl | hki <;> [exact hij; exact hki.trans hij]

lemma upperBlockOffset_add_upperBlockSize_le_nat (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    upperBlockOffset n b j + upperBlockSize n b j ≤ n := by
  by_cases hb : b = 0
  · subst hb; have hj := j.isLt; simp [upperBlockCount] at hj
  · have hsum : upperBlockOffset n b j + upperBlockSize n b j =
        ∑ i ∈ Finset.univ.filter (· ≤ j), upperBlockSize n b i := by
      rw [upperBlockOffset_def, add_comm, ← Finset.sum_insert (by simp)]
      congr 1; ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Fin.lt_def, Fin.le_def, Fin.ext_iff]; omega
    have hsplit : (∑ i ∈ Finset.univ.filter (· ≤ j), upperBlockSize n b i) =
        (∑ _i ∈ Finset.univ.filter (· ≤ j), b) +
          ∑ i ∈ Finset.univ.filter (· ≤ j), if i.val < n % b then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [upperBlockSize]; split_ifs <;> omega
    have hcard_le : (Finset.univ.filter (· ≤ j)).card ≤ n / b := by
      have h := Finset.card_le_univ (Finset.univ.filter (· ≤ j)); rwa [Fintype.card_fin] at h
    have hcard_mod : ((Finset.univ.filter (· ≤ j)).filter
        fun i : Fin (upperBlockCount n b) ↦ i.val < n % b).card ≤ n % b := by
      simpa using Finset.card_le_card_of_injOn Fin.val
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) Fin.val_injective.injOn
    rw [hsum, hsplit, Finset.sum_const, smul_eq_mul, Finset.sum_boole]
    exact (Nat.add_le_add (Nat.mul_le_mul_right b hcard_le) hcard_mod).trans_eq
      (Nat.div_add_mod' n b)

/-- Unconditional array coordinate inside block $B_j$ at local offset $\ell < s_j$. -/
def upperBlockSlot (n b : ℕ) (j : Fin (upperBlockCount n b)) (ℓ : ℕ)
    (hℓ : ℓ < upperBlockSize n b j) : Fin n :=
  ⟨upperBlockOffset n b j + ℓ,
    lt_of_lt_of_le (Nat.add_lt_add_left hℓ _) (upperBlockOffset_add_upperBlockSize_le_nat n b j)⟩
@[simp] lemma upperBlockSlot_val (n b : ℕ) (j : Fin (upperBlockCount n b)) (ℓ : ℕ)
    (hℓ : ℓ < upperBlockSize n b j) :
    (upperBlockSlot n b j ℓ hℓ).val = upperBlockOffset n b j + ℓ := rfl
lemma upperBlockOffset_add_upperBlockSize_le {n b : ℕ} (_hb : 1 ≤ b) (_hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) : upperBlockOffset n b j + upperBlockSize n b j ≤ n :=
  upperBlockOffset_add_upperBlockSize_le_nat n b j
lemma upperBlockOffset_add_upperBlockSize_eq_of_last {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {j : Fin (upperBlockCount n b)} (hj : j.val + 1 = upperBlockCount n b) :
    upperBlockOffset n b j + upperBlockSize n b j = n := by
  rw [upperBlockOffset_def, add_comm, ← Finset.sum_insert (by simp),
    show insert j (Finset.univ.filter (· < j)) = Finset.univ by
      ext i; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [Fin.lt_def, Fin.ext_iff]; omega, sum_upperBlockSize_eq hb hbn]

private lemma upperBlock_mem_of_lt_n {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) {y : ℝ}
    (hy0 : 0 ≤ y) (hyn : y < n) : ∃ j : Fin (upperBlockCount n b),
      (upperBlockOffset n b j : ℝ) ≤ y ∧
        y < ((upperBlockOffset n b j + upperBlockSize n b j : ℕ) : ℝ) := by
  classical
  have hm := upperBlockCount_pos hb hbn
  let last : Fin (upperBlockCount n b) := ⟨upperBlockCount n b - 1, Nat.sub_lt hm zero_lt_one⟩
  have hlast : ((upperBlockOffset n b last + upperBlockSize n b last : ℕ) : ℝ) = n := by
    exact_mod_cast upperBlockOffset_add_upperBlockSize_eq_of_last hb hbn (Nat.sub_add_cancel hm)
  let S : Finset (Fin (upperBlockCount n b)) := Finset.univ.filter fun j ↦
    y < ((upperBlockOffset n b j + upperBlockSize n b j : ℕ) : ℝ)
  have hlast_mem : last ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ last, hlast.symm ▸ hyn⟩
  let j := S.min' ⟨last, hlast_mem⟩
  refine ⟨j, ?_, (Finset.mem_filter.mp (Finset.min'_mem S ⟨last, hlast_mem⟩)).2⟩
  cases hj0 : j.val with
  | zero => rw [show j = ⟨0, hm⟩ from Fin.ext hj0, upperBlockOffset_zero n b hm]; simpa using hy0
  | succ k =>
    let j0 : Fin (upperBlockCount n b) := ⟨k, by omega⟩
    have hj0_le : ((upperBlockOffset n b j0 + upperBlockSize n b j0 : ℕ) : ℝ) ≤ y :=
      not_lt.mp fun h ↦ absurd (Finset.min'_le S j0
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j0, h⟩))
        (not_le_of_gt (show j0 < j by rw [Fin.lt_def, hj0]; exact Nat.lt_succ_self k))
    have hsucc := upperBlockOffset_succ n b (j := j0) (by rw [← hj0]; exact j.isLt)
    rw [show (⟨j0.val + 1, by rw [← hj0]; exact j.isLt⟩ : Fin _) = j from
      Fin.ext (by simp [j0, hj0])] at hsucc
    simpa [hsucc] using hj0_le

/-- Left endpoint of value interval $J_j$ assigned to block $B_j$. -/
noncomputable def upperBlockLeft (n b : ℕ) (j : Fin (upperBlockCount n b)) : ℝ :=
  (upperBlockOffset n b j : ℝ) / n
/-- Right endpoint of value interval $J_j$ assigned to block $B_j$. -/
noncomputable def upperBlockRight (n b : ℕ) (j : Fin (upperBlockCount n b)) : ℝ :=
  ((upperBlockOffset n b j + upperBlockSize n b j : ℕ) : ℝ) / n
lemma upperBlockLeft_nonneg (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    0 ≤ upperBlockLeft n b j := by dsimp only [upperBlockLeft]; positivity
lemma upperBlockLeft_le_right (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    upperBlockLeft n b j ≤ upperBlockRight n b j := by
  dsimp only [upperBlockLeft, upperBlockRight]; gcongr; exact Nat.le_add_right _ _
lemma upperBlockRight_le_one {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) : upperBlockRight n b j ≤ 1 := by
  rw [upperBlockRight, div_le_one (Nat.cast_pos.mpr (n_pos_of_sq_le hb hbn))]
  exact_mod_cast upperBlockOffset_add_upperBlockSize_le hb hbn j
lemma upperBlockRight_sub_left (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    upperBlockRight n b j - upperBlockLeft n b j = (upperBlockSize n b j : ℝ) / n := by
  dsimp only [upperBlockLeft, upperBlockRight]; push_cast; ring

lemma upperBlockRight_le_left_of_lt {n b : ℕ} {i j : Fin (upperBlockCount n b)} (hij : i < j) :
    upperBlockRight n b i ≤ upperBlockLeft n b j := by
  dsimp only [upperBlockLeft, upperBlockRight]; gcongr
  exact upperBlockOffset_add_upperBlockSize_le_of_lt hij

/-- The subinterval $J_j \subseteq [0, 1]$ of length $s_j / n$ assigned to block $B_j$. -/
noncomputable def upperBlockInterval (n b : ℕ) (j : Fin (upperBlockCount n b)) : Set ℝ :=
  if j.val + 1 < upperBlockCount n b then Ico (upperBlockLeft n b j) (upperBlockRight n b j)
  else Icc (upperBlockLeft n b j) (upperBlockRight n b j)

lemma upperBlockInterval_def (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    upperBlockInterval n b j =
      if j.val + 1 < upperBlockCount n b then Ico (upperBlockLeft n b j) (upperBlockRight n b j)
      else Icc (upperBlockLeft n b j) (upperBlockRight n b j) := rfl

lemma measurableSet_upperBlockInterval (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    MeasurableSet (upperBlockInterval n b j) := by
  dsimp only [upperBlockInterval]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Icc]

lemma upperBlockInterval_subset_Icc_endpoints (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    upperBlockInterval n b j ⊆ Icc (upperBlockLeft n b j) (upperBlockRight n b j) := by
  dsimp only [upperBlockInterval]; split_ifs <;> [exact Ico_subset_Icc_self; exact Subset.rfl]

lemma upperBlockInterval_subset_Icc {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) : upperBlockInterval n b j ⊆ Icc (0 : ℝ) 1 :=
  (upperBlockInterval_subset_Icc_endpoints n b j).trans fun _ hx ↦
    ⟨(upperBlockLeft_nonneg n b j).trans hx.1, hx.2.trans (upperBlockRight_le_one hb hbn j)⟩

lemma lt_of_mem_upperBlockInterval {n b : ℕ} {i j : Fin (upperBlockCount n b)} (hij : i < j)
    {x y : ℝ} (hx : x ∈ upperBlockInterval n b i) (hy : y ∈ upperBlockInterval n b j) : x < y := by
  have hi_lt : i.val + 1 < upperBlockCount n b := Nat.lt_of_le_of_lt hij j.isLt
  dsimp only [upperBlockInterval] at hx hy; split_ifs at hx
  exact hx.2.trans_le ((upperBlockRight_le_left_of_lt hij).trans
    (by split_ifs at hy <;> exact hy.1))

lemma pairwise_disjoint_upperBlockInterval (n b : ℕ) :
    Pairwise fun i j ↦ Disjoint (upperBlockInterval n b i) (upperBlockInterval n b j) := by
  intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hlt <;>
    [exact (lt_of_mem_upperBlockInterval hlt hxi hxj).false;
     exact (lt_of_mem_upperBlockInterval hlt hxj hxi).false]

lemma iUnion_upperBlockInterval_eq_Icc {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) :
    ⋃ j : Fin (upperBlockCount n b), upperBlockInterval n b j = Icc (0 : ℝ) 1 := by
  refine subset_antisymm (Set.iUnion_subset fun j ↦ upperBlockInterval_subset_Icc hb hbn j) ?_
  intro x hx; have hm := upperBlockCount_pos hb hbn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (n_pos_of_sq_le hb hbn)
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · let last : Fin (upperBlockCount n b) := ⟨upperBlockCount n b - 1, Nat.sub_lt hm zero_lt_one⟩
    have hlast : upperBlockRight n b last = 1 := by
      rw [upperBlockRight,
        upperBlockOffset_add_upperBlockSize_eq_of_last hb hbn (Nat.sub_add_cancel hm),
        div_self hn_pos.ne']
    refine Set.mem_iUnion.mpr ⟨last, ?_⟩; dsimp only [upperBlockInterval]; split_ifs with hlt
    · exact absurd hlt (by simp [last]; omega)
    · rw [hlast]; refine ⟨(div_le_one hn_pos).mpr ?_, le_rfl⟩
      exact_mod_cast Nat.le_trans (Nat.le_add_right _ _)
        (upperBlockOffset_add_upperBlockSize_le hb hbn last)
  · obtain ⟨j, hj1, hj2⟩ := upperBlock_mem_of_lt_n hb hbn (mul_nonneg hx.1 hn_pos.le)
      ((lt_div_iff₀ hn_pos).mp (by simpa [div_self hn_pos.ne'] using hx_lt))
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩; dsimp only [upperBlockInterval]
    have h1 : upperBlockLeft n b j ≤ x := (div_le_iff₀ hn_pos).mpr hj1
    have h2 : x < upperBlockRight n b j := (lt_div_iff₀ hn_pos).mpr hj2
    split_ifs <;> [exact ⟨h1, h2⟩; exact ⟨h1, h2.le⟩]

lemma unif01_upperBlockInterval {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) :
    unif01 (upperBlockInterval n b j) = ENNReal.ofReal ((upperBlockSize n b j : ℝ) / n) := by
  have ha := upperBlockLeft_nonneg n b j; have hb' := upperBlockRight_le_one hb hbn j
  have hab := upperBlockLeft_le_right n b j; have hdiff := upperBlockRight_sub_left n b j
  dsimp only [upperBlockInterval]; split_ifs <;> [rw [unif01_Ico ha hb' hab, hdiff];
    rw [unif01_Icc ha hb' hab, hdiff]]

lemma unif01_real_upperBlockInterval {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) :
    unif01.real (upperBlockInterval n b j) = (upperBlockSize n b j : ℝ) / n := by
  rw [measureReal_def, unif01_upperBlockInterval hb hbn j, ENNReal.toReal_ofReal (by positivity)]

/-- Canonical array coordinate inside block $B_j$ at local offset $\ell < s_j$. -/
def upperBlockCoord {n b : ℕ} (_hb : 1 ≤ b) (_hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j) : Fin n :=
  ⟨upperBlockOffset n b j + ℓ,
    lt_of_lt_of_le (Nat.add_lt_add_left hℓ _) (upperBlockOffset_add_upperBlockSize_le_nat n b j)⟩
@[simp] lemma upperBlockCoord_val {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (j : Fin (upperBlockCount n b)) (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j) :
    (upperBlockCoord hb hbn j ℓ hℓ).val = upperBlockOffset n b j + ℓ := rfl

end BalancedBlockPartition

/-! ### Without-Replacement Block Strategy $S_b$ -/

section BlockStrategyDef

/-- Number of empty coordinates remaining in block $B_j$ of partial array `a`. -/
def blockRemCap (n b : ℕ) (j : Fin (upperBlockCount n b)) (a : PartialArray n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ upperBlockOffset n b j ≤ i.val ∧
    i.val < upperBlockOffset n b j + upperBlockSize n b j ∧ (a.entries i).isNone).card
lemma blockRemCap_def (n b : ℕ) (j : Fin (upperBlockCount n b)) (a : PartialArray n) :
    blockRemCap n b j a = (Finset.univ.filter fun i : Fin n ↦ upperBlockOffset n b j ≤ i.val ∧
      i.val < upperBlockOffset n b j + upperBlockSize n b j ∧ (a.entries i).isNone).card := rfl

/-- Leftmost block index `j` whose interval `upperBlockInterval n b j` contains `x`, if any. -/
noncomputable def upperFindBlock (n b : ℕ) (x : ℝ) : Option (Fin (upperBlockCount n b)) := by
  classical
  exact (List.finRange (upperBlockCount n b)).find? fun j ↦ decide (x ∈ upperBlockInterval n b j)

/-- Leftmost empty coordinate in block $B_j$ of partial array `a`, if any. -/
def blockFindLeftEmpty (n b : ℕ) (j : Fin (upperBlockCount n b))
    (a : PartialArray n) : Option (Fin n) :=
  (List.finRange n).find? fun i ↦ decide (upperBlockOffset n b j ≤ i.val ∧
    i.val < upperBlockOffset n b j + upperBlockSize n b j) && (a.entries i).isNone

/-- Rightmost empty coordinate in block $B_j$ of partial array `a`, if any. -/
def blockFindRightEmpty (n b : ℕ) (j : Fin (upperBlockCount n b))
    (a : PartialArray n) : Option (Fin n) :=
  (List.ofFn (Fin.rev : Fin n → Fin n)).find? fun i ↦ decide (upperBlockOffset n b j ≤ i.val ∧
    i.val < upperBlockOffset n b j + upperBlockSize n b j) && (a.entries i).isNone

/-- Current left feasible endpoint $L_j$ of block $B_j$ in partial array `a`. -/
noncomputable def blockFeasLeft (n b : ℕ) (j : Fin (upperBlockCount n b))
    (a : PartialArray n) : ℝ :=
  match blockFindLeftEmpty n b j a with
  | none => upperBlockLeft n b j
  | some i => if h : upperBlockOffset n b j < i.val then
      (a.entries ⟨i.val - 1, by omega⟩).getD 0 else upperBlockLeft n b j
lemma blockFeasLeft_def (n b : ℕ) (j : Fin (upperBlockCount n b)) (a : PartialArray n) :
    blockFeasLeft n b j a = match blockFindLeftEmpty n b j a with
      | none => upperBlockLeft n b j
      | some i => if h : upperBlockOffset n b j < i.val then
          (a.entries ⟨i.val - 1, by omega⟩).getD 0 else upperBlockLeft n b j := rfl

/-- Current right feasible endpoint $R_j$ of block $B_j$ in partial array `a`. -/
noncomputable def blockFeasRight (n b : ℕ) (j : Fin (upperBlockCount n b))
    (a : PartialArray n) : ℝ :=
  match blockFindRightEmpty n b j a with
  | none => upperBlockRight n b j
  | some i => if h : i.val + 1 < upperBlockOffset n b j + upperBlockSize n b j ∧ i.val + 1 < n then
      (a.entries ⟨i.val + 1, h.2⟩).getD 0 else upperBlockRight n b j
lemma blockFeasRight_def (n b : ℕ) (j : Fin (upperBlockCount n b)) (a : PartialArray n) :
    blockFeasRight n b j a = match blockFindRightEmpty n b j a with
      | none => upperBlockRight n b j
      | some i => if h : i.val + 1 < upperBlockOffset n b j + upperBlockSize n b j ∧ i.val + 1 < n
          then (a.entries ⟨i.val + 1, h.2⟩).getD 0 else upperBlockRight n b j := rfl

/-- Acceptance region $E_j^- \cup E_j^+$ for block $B_j$ in partial array `a`. -/
noncomputable def blockAcceptSet (n b : ℕ) (j : Fin (upperBlockCount n b))
    (a : PartialArray n) : Set ℝ :=
  let L := blockFeasLeft n b j a; let R := blockFeasRight n b j a
  let k := blockRemCap n b j a
  Icc L (L + (R - L) / ((k : ℝ) + 1)) ∪ Icc (R - (R - L) / ((k : ℝ) + 1)) R
lemma blockAcceptSet_def (n b : ℕ) (j : Fin (upperBlockCount n b)) (a : PartialArray n) :
    blockAcceptSet n b j a =
      Icc (blockFeasLeft n b j a) (blockFeasLeft n b j a +
        (blockFeasRight n b j a - blockFeasLeft n b j a) / ((blockRemCap n b j a : ℝ) + 1)) ∪
      Icc (blockFeasRight n b j a -
        (blockFeasRight n b j a - blockFeasLeft n b j a) / ((blockRemCap n b j a : ℝ) + 1))
        (blockFeasRight n b j a) := rfl

/-- Single-step move rule of the deterministic without-replacement block strategy $S_b$. -/
noncomputable def blockStep (n b : ℕ) (a : PartialArray n) (x : ℝ) : Move n := by
  classical
  exact match upperFindBlock n b x with
  | none => .discard
  | some j =>
    let k := blockRemCap n b j a
    if k = 0 then .discard
    else
      let L := blockFeasLeft n b j a; let R := blockFeasRight n b j a
      let w := (R - L) / ((k : ℝ) + 1)
      if x ∈ Icc L (L + w) then
        match blockFindLeftEmpty n b j a with | some i => .place i | none => .discard
      else if x ∈ Icc (R - w) R then
        match blockFindRightEmpty n b j a with | some i => .place i | none => .discard
      else .discard

private lemma measurableSet_list_find?_eq {α β : Type*} [MeasurableSpace α]
    {p : β → α → Bool} (hp : ∀ u, MeasurableSet {z | p u z = true}) :
    ∀ (L : List β) (r : Option β), MeasurableSet {z | L.find? (p · z) = r}
  | [], _ => by simp only [List.find?_nil]; exact MeasurableSet.const _
  | u :: us, r => by
    rw [show {z | (u :: us).find? (p · z) = r} = ({z | p u z = true} ∩ {z | some u = r}) ∪
        ({z | p u z = true}ᶜ ∩ {z | us.find? (p · z) = r}) by
      ext z; simp only [mem_ofPred_eq, List.find?_cons, mem_union, mem_inter_iff, mem_compl_iff]
      cases p u z <;> simp]
    exact ((hp u).inter (MeasurableSet.const _)).union
      ((hp u).compl.inter (measurableSet_list_find?_eq hp us r))

private lemma measurable_option_fin_dite {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f : α → Option (Fin n)} (hf : ∀ r, MeasurableSet {z | f z = r})
    {P : Fin n → Prop} [DecidablePred P] {gT : ∀ i, P i → α → ℝ} {gF : Fin n → α → ℝ}
    (hgT : ∀ i (h : P i), Measurable (gT i h)) (hgF : ∀ i, Measurable (gF i)) (c : ℝ) :
    Measurable (fun z ↦ match f z with
      | none => c | some i => if h : P i then gT i h z else gF i z) := fun s hs ↦ by
  have hg : ∀ i : Fin n, Measurable (fun z ↦ if h : P i then gT i h z else gF i z) := fun i ↦ by
    by_cases h : P i
    · rw [show (fun z ↦ if h' : P i then gT i h' z else gF i z) = gT i h from
        funext fun _ ↦ dite_eq_left h]; exact hgT i h
    · rw [show (fun z ↦ if h' : P i then gT i h' z else gF i z) = gF i from
        funext fun _ ↦ dite_eq_right h]; exact hgF i
  rw [show (fun z ↦ match f z with
        | none => c | some i => if h : P i then gT i h z else gF i z) ⁻¹' s =
      ({z | f z = none} ∩ (fun _ ↦ c) ⁻¹' s) ∪
        ⋃ i : Fin n, ({z | f z = some i} ∩ (fun z ↦ if h : P i then gT i h z else gF i z) ⁻¹' s) by
    ext z; simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    rcases hfz : f z with _ | i <;> simp]
  exact ((hf none).inter (measurable_const hs)).union
    (MeasurableSet.iUnion fun i ↦ (hf (some i)).inter (hg i hs))

private lemma measurable_nat_add {α : Type*} [MeasurableSpace α] {f g : α → ℕ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun z ↦ f z + g z) := fun s _ ↦ by
  rw [show (fun z ↦ f z + g z) ⁻¹' s =
      ⋃ a : ℕ, ⋃ b : ℕ, ⋃ (_ : a + b ∈ s), (f ⁻¹' {a} ∩ g ⁻¹' {b}) by
    ext z; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hz ↦ ⟨f z, g z, hz, rfl, rfl⟩, fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ hab⟩]
  exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦
    MeasurableSet.iUnion fun _ ↦ (hf (measurableSet_singleton a)).inter
      (hg (measurableSet_singleton b))

private lemma measurable_finset_sum_nat {α β : Type*} [MeasurableSpace α] (S : Finset β)
    {f : β → α → ℕ} (hf : ∀ u ∈ S, Measurable (f u)) :
    Measurable (fun z ↦ ∑ u ∈ S, f u z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact measurable_const
  | @insert u S hu ih =>
    rw [show (fun z ↦ ∑ v ∈ insert u S, f v z) = fun z ↦ f u z + ∑ v ∈ S, f v z from
      funext fun z ↦ Finset.sum_insert hu]
    exact measurable_nat_add (hf u (Finset.mem_insert_self u S))
      (ih fun v hv ↦ hf v (Finset.mem_insert_of_mem hv))

private lemma blockStep_eq_place_iff {n b : ℕ} {a : PartialArray n} {x : ℝ} {i : Fin n} :
    blockStep n b a x = Move.place i ↔
      ∃ j : Fin (upperBlockCount n b), upperFindBlock n b x = some j ∧
        blockRemCap n b j a ≠ 0 ∧
        let L := blockFeasLeft n b j a; let R := blockFeasRight n b j a
        let w := (R - L) / ((blockRemCap n b j a : ℝ) + 1)
        ((x ∈ Icc L (L + w) ∧ blockFindLeftEmpty n b j a = some i) ∨
         (x ∉ Icc L (L + w) ∧ x ∈ Icc (R - w) R ∧ blockFindRightEmpty n b j a = some i)) := by
  constructor
  · intro h; dsimp only [blockStep] at h
    cases hb : upperFindBlock n b x with
    | none => rw [hb] at h; cases h
    | some j =>
      rw [hb] at h; dsimp only at h
      by_cases hk : blockRemCap n b j a = 0
      · rw [ite_eq_left hk] at h; cases h
      · rw [ite_eq_right hk] at h; refine ⟨j, rfl, hk, ?_⟩
        by_cases hl : x ∈ Icc (blockFeasLeft n b j a)
            (blockFeasLeft n b j a + (blockFeasRight n b j a - blockFeasLeft n b j a) /
              ((blockRemCap n b j a : ℝ) + 1))
        · rw [ite_eq_left hl] at h
          cases hle : blockFindLeftEmpty n b j a with
          | none => rw [hle] at h; cases h
          | some _ => rw [hle] at h; cases h; exact Or.inl ⟨hl, rfl⟩
        · rw [ite_eq_right hl] at h
          by_cases hr : x ∈ Icc (blockFeasRight n b j a -
              (blockFeasRight n b j a - blockFeasLeft n b j a) /
                ((blockRemCap n b j a : ℝ) + 1)) (blockFeasRight n b j a)
          · rw [ite_eq_left hr] at h
            cases hre : blockFindRightEmpty n b j a with
            | none => rw [hre] at h; cases h
            | some _ => rw [hre] at h; cases h; exact Or.inr ⟨hl, hr, rfl⟩
          · rw [ite_eq_right hr] at h; cases h
  · rintro ⟨j, hb, hk, ⟨hl, hle⟩ | ⟨hl, hr, hre⟩⟩ <;>
      (dsimp only [blockStep]; rw [hb]; dsimp only)
    · rw [ite_eq_right hk, ite_eq_left hl, hle]
    · rw [ite_eq_right hk, ite_eq_right hl, ite_eq_left hr, hre]

lemma measurable_blockStep_comp {α : Type*} [MeasurableSpace α] {n b : ℕ}
    {a : α → PartialArray n} {x : α → ℝ} (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun z ↦ blockStep n b (a z) (x z)) := by
  have ha' := PartialArray.measurable_iff_toBoolReal.mp ha
  have hm_blk : ∀ r₀, MeasurableSet {z | upperFindBlock n b (x z) = r₀} := fun r₀ ↦ by
    classical
    refine measurableSet_list_find?_eq (fun j ↦ ?_) _ r₀
    simpa [Set.preimage] using (measurableSet_upperBlockInterval n b j).preimage hx
  have hm_emp_list : ∀ (L : List (Fin n)) (j : Fin (upperBlockCount n b)) (r₀ : Option (Fin n)),
      MeasurableSet {z | L.find? (fun i ↦ decide (upperBlockOffset n b j ≤ i.val ∧
        i.val < upperBlockOffset n b j + upperBlockSize n b j) &&
        ((a z).entries i).isNone) = r₀} := fun L j r₀ ↦ by
    classical
    refine measurableSet_list_find?_eq (fun i ↦ ?_) L r₀
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
    rw [show {z | (upperBlockOffset n b j ≤ i.val ∧
        i.val < upperBlockOffset n b j + upperBlockSize n b j) ∧ (a z).entries i = none} =
        {z | upperBlockOffset n b j ≤ i.val ∧
          i.val < upperBlockOffset n b j + upperBlockSize n b j} ∩
          ((fun z ↦ ((a z).entries i).isSome) ⁻¹' {false}) by
      ext z; simp [Option.isSome_eq_false_iff]]
    exact (MeasurableSet.const _).inter ((ha' i).1 (measurableSet_singleton false))
  have hm_cap : ∀ j, Measurable (fun z ↦ blockRemCap n b j (a z)) := fun j ↦ by
    rw [show (fun z ↦ blockRemCap n b j (a z)) = fun z ↦ ∑ i : Fin n,
        if upperBlockOffset n b j ≤ i.val ∧ i.val < upperBlockOffset n b j + upperBlockSize n b j ∧
          ((a z).entries i).isSome = false then 1 else 0 by
      funext z; rw [blockRemCap_def, Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Option.isNone_iff_eq_none, Option.isSome_eq_false_iff]]
    refine measurable_finset_sum_nat Finset.univ fun i _ ↦
      Measurable.ite ?_ measurable_const measurable_const
    rw [show {z | upperBlockOffset n b j ≤ i.val ∧
        i.val < upperBlockOffset n b j + upperBlockSize n b j ∧ ((a z).entries i).isSome = false} =
        {z | upperBlockOffset n b j ≤ i.val ∧
          i.val < upperBlockOffset n b j + upperBlockSize n b j} ∩
          ((fun z ↦ ((a z).entries i).isSome) ⁻¹' {false}) by ext z; simp [and_assoc]]
    exact (MeasurableSet.const _).inter ((ha' i).1 (measurableSet_singleton false))
  have hm_L : ∀ j, Measurable (fun z ↦ blockFeasLeft n b j (a z)) := fun j ↦
    measurable_option_fin_dite (hm_emp_list _ j) (fun i _ ↦ (ha' ⟨i.val - 1, by omega⟩).2)
      (fun _ ↦ measurable_const) _
  have hm_R : ∀ j, Measurable (fun z ↦ blockFeasRight n b j (a z)) := fun j ↦
    measurable_option_fin_dite (hm_emp_list _ j) (fun i h ↦ (ha' ⟨i.val + 1, h.2⟩).2)
      (fun _ ↦ measurable_const) _
  let wFn : Fin (upperBlockCount n b) → α → ℝ := fun j z ↦
    (blockFeasRight n b j (a z) - blockFeasLeft n b j (a z)) / ((blockRemCap n b j (a z) : ℝ) + 1)
  have hm_w : ∀ j, Measurable (wFn j) := fun j ↦
    ((hm_R j).sub (hm_L j)).div ((measurable_from_top.comp (hm_cap j)).add measurable_const)
  have hm_place : ∀ i : Fin n, MeasurableSet {z | blockStep n b (a z) (x z) = Move.place i} := by
    intro i
    let lSet : Fin (upperBlockCount n b) → Set α := fun j ↦
      {z | x z ∈ Icc (blockFeasLeft n b j (a z)) (blockFeasLeft n b j (a z) + wFn j z)}
    let rSet : Fin (upperBlockCount n b) → Set α := fun j ↦
      {z | x z ∈ Icc (blockFeasRight n b j (a z) - wFn j z) (blockFeasRight n b j (a z))}
    rw [show {z | blockStep n b (a z) (x z) = Move.place i} =
        ⋃ j : Fin (upperBlockCount n b), {z | upperFindBlock n b (x z) = some j} ∩
          {z | blockRemCap n b j (a z) ≠ 0} ∩
          ((lSet j ∩ {z | blockFindLeftEmpty n b j (a z) = some i}) ∪
           ((lSet j)ᶜ ∩ rSet j ∩ {z | blockFindRightEmpty n b j (a z) = some i})) by
      ext z; simp only [mem_ofPred_eq, blockStep_eq_place_iff, mem_iUnion, mem_inter_iff,
        mem_union, mem_compl_iff, lSet, rSet, wFn, and_assoc]]
    refine MeasurableSet.iUnion fun j ↦ ?_
    have hm_l := (measurableSet_le (hm_L j) hx).inter (measurableSet_le hx ((hm_L j).add (hm_w j)))
    have hm_r := (measurableSet_le ((hm_R j).sub (hm_w j)) hx).inter (measurableSet_le hx (hm_R j))
    exact ((hm_blk (some j)).inter ((hm_cap j) (measurableSet_singleton 0)).compl).inter
      ((hm_l.inter (hm_emp_list _ j (some i))).union
        ((hm_l.compl.inter hm_r).inter (hm_emp_list _ j (some i))))
  have hm_discard : MeasurableSet {z | blockStep n b (a z) (x z) = Move.discard} := by
    rw [show {z | blockStep n b (a z) (x z) = Move.discard} =
        (⋃ i : Fin n, {z | blockStep n b (a z) (x z) = Move.place i})ᶜ by
      ext z; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion]
      cases blockStep n b (a z) (x z) <;> simp]
    exact (MeasurableSet.iUnion hm_place).compl
  intro s _; rw [← biUnion_of_singleton s, preimage_iUnion₂]
  refine MeasurableSet.biUnion (to_countable s) fun mv _ ↦ ?_
  cases mv with | discard => exact hm_discard | place i => exact hm_place i

private lemma measurableSet_canPlaceAt_comp_aux {α : Type*} [MeasurableSpace α] {n : ℕ}
    {a : α → PartialArray n} {x : α → ℝ} (ha : Measurable a) (hx : Measurable x) (j : Fin n) :
    MeasurableSet {z | (a z).CanPlaceAt (x z) j} := by
  rw [PartialArray.measurable_iff_toBoolReal] at ha
  rw [show {z | (a z).CanPlaceAt (x z) j} = ({z | 0 ≤ x z} ∩ {z | x z ≤ 1}) ∩
      ((⋂ k : Fin n, ⋂ (_ : k < j),
        ({z | ((a z).entries k).isSome = false} ∪ {z | ((a z).entries k).getD 0 ≤ x z})) ∩
      (⋂ k : Fin n, ⋂ (_ : j < k),
        ({z | ((a z).entries k).isSome = false} ∪ {z | x z ≤ ((a z).entries k).getD 0}))) by
    ext z; simp only [mem_ofPred_eq, PartialArray.canPlaceAt_iff, mem_inter_iff, mem_iInter,
      mem_union, Bool.eq_false_iff, imp_iff_not_or]]
  exact ((measurableSet_le measurable_const hx).inter (measurableSet_le hx measurable_const)).inter
    ((MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      ((ha k).1 (measurableSet_singleton false)).union (measurableSet_le (ha k).2 hx)).inter
     (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      ((ha k).1 (measurableSet_singleton false)).union (measurableSet_le hx (ha k).2)))

private lemma applyMove_entries_eq_ite {n : ℕ} (a : PartialArray n) (x : ℝ) (mv : Move n)
    (i : Fin n) :
    (a.applyMove x mv).entries i =
      if mv = Move.place i ∧ a.entries i = none ∧ a.CanPlaceAt x i then some x
      else a.entries i := by
  cases mv with
  | discard => rw [PartialArray.applyMove_discard]; simp
  | place j =>
    by_cases hleg : a.entries j = none ∧ a.CanPlaceAt x j
    · rw [PartialArray.applyMove_of_legal hleg.1 hleg.2, PartialArray.place_entries]
      by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, Ne.symm]
    · have heq : a.applyMove x (Move.place j) = a := dite_eq_right hleg
      rw [heq]; split_ifs with h
      · exact (hleg ⟨Move.place.inj h.1 ▸ h.2.1, Move.place.inj h.1 ▸ h.2.2⟩).elim
      · rfl

private lemma measurable_applyMove_comp_aux {α : Type*} [MeasurableSpace α] {n : ℕ}
    {a : α → PartialArray n} {x : α → ℝ} {mv : α → Move n}
    (ha : Measurable a) (hx : Measurable x) (hmv : Measurable mv) :
    Measurable (fun z ↦ (a z).applyMove (x z) (mv z)) := by
  have ha' := PartialArray.measurable_iff_toBoolReal.mp ha
  rw [PartialArray.measurable_iff_toBoolReal]; intro i
  have hnone : MeasurableSet {z | (a z).entries i = none} := by
    rw [show {z | (a z).entries i = none} = (fun z ↦ ((a z).entries i).isSome) ⁻¹' {false} by
      ext z; simp [Option.isSome_eq_false_iff]]
    exact (ha' i).1 (measurableSet_singleton false)
  have hm_hit := (hmv (measurableSet_singleton (Move.place i))).inter
    (hnone.inter (measurableSet_canPlaceAt_comp_aux ha hx i))
  refine ⟨?_, ?_⟩
  · rw [show (fun z ↦ (((a z).applyMove (x z) (mv z)).entries i).isSome) =
        fun z ↦ if mv z = Move.place i ∧ (a z).entries i = none ∧ (a z).CanPlaceAt (x z) i
          then true else ((a z).entries i).isSome by
      funext z; rw [applyMove_entries_eq_ite]; split_ifs <;> simp]
    exact Measurable.ite hm_hit measurable_const (ha' i).1
  · rw [show (fun z ↦ (((a z).applyMove (x z) (mv z)).entries i).getD 0) =
        fun z ↦ if mv z = Move.place i ∧ (a z).entries i = none ∧ (a z).CanPlaceAt (x z) i
          then x z else ((a z).entries i).getD 0 by
      funext z; rw [applyMove_entries_eq_ite]; split_ifs <;> simp]
    exact Measurable.ite hm_hit hx (ha' i).2

/-- History-based Markov recursion computing the array state of $S_b$ after $t$ samples. -/
noncomputable def blockStateOfHist (n b : ℕ) : ∀ t : ℕ, (Fin t → ℝ) → PartialArray n
  | 0, _ => PartialArray.empty n
  | t + 1, hist =>
    let prev := blockStateOfHist n b t (Fin.init hist)
    let x := hist (Fin.last t)
    prev.applyMove x (blockStep n b prev x)

lemma measurable_blockStateOfHist (n b t : ℕ) : Measurable (blockStateOfHist n b t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hinit : Measurable (Fin.init : (Fin (t + 1) → ℝ) → (Fin t → ℝ)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (X := fun _ : Fin (t + 1) ↦ ℝ) i.castSucc
    have hprev := ih.comp hinit
    have hlast := measurable_pi_apply (X := fun _ : Fin (t + 1) ↦ ℝ) (Fin.last t)
    exact measurable_applyMove_comp_aux hprev hlast (measurable_blockStep_comp hprev hlast)

/-- The deterministic without-replacement block strategy $S_b$. -/
noncomputable def blockStrategy (n b : ℕ) : DetStrategy n where
  decide t hist x := blockStep n b (blockStateOfHist n b t hist) x
  measurable_decide t :=
    measurable_blockStep_comp ((measurable_blockStateOfHist n b t).comp measurable_fst)
      measurable_snd

lemma blockStrategy_stateSeq (n b t : ℕ) (seq : ℕ → ℝ) :
    stateSeq (blockStrategy n b).toStrategy t () seq =
      blockStateOfHist n b t (prefixHist t seq) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [stateSeq_succ (blockStrategy n b).toStrategy t () seq, ih]; rfl

end BlockStrategyDef

/-! ### Admissibility Invariant, Feasible-Interval Length, and Acceptance Bounds -/

section BlockInvariantAndBounds

private lemma upperFindBlock_eq_some_iff {n b : ℕ} {x : ℝ} {j : Fin (upperBlockCount n b)} :
    upperFindBlock n b x = some j ↔ x ∈ upperBlockInterval n b j := by
  classical
  dsimp only [upperFindBlock]
  rw [show List.finRange (upperBlockCount n b) = List.ofFn id from rfl, List.find?_ofFn_eq_some]
  simp only [decide_eq_true_eq, id_eq]
  exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, j, rfl, fun j' hj' hmem ↦
    (lt_of_mem_upperBlockInterval hj' hmem hx).false⟩⟩

private lemma upperFindBlock_eq_none_iff {n b : ℕ} {x : ℝ} :
    upperFindBlock n b x = none ↔
      ∀ j : Fin (upperBlockCount n b), x ∉ upperBlockInterval n b j := by
  classical
  dsimp only [upperFindBlock]; rw [List.find?_eq_none]
  simp only [List.mem_finRange, true_implies, decide_eq_true_eq]

private lemma blockFindLeftEmpty_eq_some_iff {n b : ℕ} {j : Fin (upperBlockCount n b)}
    {a : PartialArray n} {i : Fin n} :
    blockFindLeftEmpty n b j a = some i ↔
      (upperBlockOffset n b j ≤ i.val ∧ i.val < upperBlockOffset n b j + upperBlockSize n b j) ∧
      a.entries i = none ∧
      ∀ k : Fin n, upperBlockOffset n b j ≤ k.val → k < i → (a.entries k).isSome := by
  classical
  dsimp only [blockFindLeftEmpty]
  rw [show List.finRange n = List.ofFn id from rfl, List.find?_ofFn_eq_some]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, id_eq]
  refine ⟨fun ⟨⟨hblk, hnone⟩, i', hi', hmin⟩ ↦ ?_, fun ⟨hblk, hnone, hleft⟩ ↦ ?_⟩
  · subst hi'; refine ⟨hblk, hnone, fun k hk_low hk_lt ↦ by_contra fun hnot ↦ ?_⟩
    exact hmin k hk_lt ⟨⟨hk_low, (show k.val < i'.val from hk_lt).trans hblk.2⟩,
      Option.not_isSome_iff_eq_none.mp hnot⟩
  · refine ⟨⟨hblk, hnone⟩, i, rfl, fun k hki hcond ↦ ?_⟩
    have hks := hleft k hcond.1.1 hki; simp [hcond.2] at hks

private lemma blockFindLeftEmpty_eq_none_iff {n b : ℕ} {j : Fin (upperBlockCount n b)}
    {a : PartialArray n} :
    blockFindLeftEmpty n b j a = none ↔
      ∀ k : Fin n, upperBlockOffset n b j ≤ k.val →
        k.val < upperBlockOffset n b j + upperBlockSize n b j → (a.entries k).isSome := by
  classical
  dsimp only [blockFindLeftEmpty]; rw [List.find?_eq_none]
  simp only [List.mem_finRange, true_implies, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none, not_and]
  exact ⟨fun h k hk1 hk2 ↦ Option.ne_none_iff_isSome.mp (h k ⟨hk1, hk2⟩),
    fun h k hblk hnone ↦ Option.ne_none_iff_isSome.mpr (h k hblk.1 hblk.2) hnone⟩

private lemma blockFindRightEmpty_eq_some_iff {n b : ℕ} {j : Fin (upperBlockCount n b)}
    {a : PartialArray n} {i : Fin n} :
    blockFindRightEmpty n b j a = some i ↔
      (upperBlockOffset n b j ≤ i.val ∧ i.val < upperBlockOffset n b j + upperBlockSize n b j) ∧
      a.entries i = none ∧
      ∀ k : Fin n, i < k → k.val < upperBlockOffset n b j + upperBlockSize n b j →
        (a.entries k).isSome := by
  classical
  dsimp only [blockFindRightEmpty]; rw [List.find?_ofFn_eq_some]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
  refine ⟨fun ⟨⟨hblk, hnone⟩, m, hm_eq, hmin⟩ ↦ ?_, fun ⟨hblk, hnone, hright⟩ ↦ ?_⟩
  · subst hm_eq; refine ⟨hblk, hnone, fun k hik hk_hi ↦ by_contra fun hnot ↦ ?_⟩
    have hik' : m.rev.val < k.val := hik; rw [Fin.val_rev] at hik'
    exact hmin k.rev (by rw [Fin.lt_def, Fin.val_rev]; omega)
      ⟨⟨by rw [Fin.rev_rev]; exact le_trans hblk.1 (le_of_lt hik),
        by rw [Fin.rev_rev]; exact hk_hi⟩,
       by rw [Fin.rev_rev]; exact Option.not_isSome_iff_eq_none.mp hnot⟩
  · refine ⟨⟨hblk, hnone⟩, i.rev, Fin.rev_rev i, fun m hm hcond ↦ ?_⟩
    have hm' : m.val < i.rev.val := hm; rw [Fin.val_rev] at hm'
    have hks := hright (Fin.rev m) (by rw [Fin.lt_def, Fin.val_rev]; omega) hcond.1.2
    simp [hcond.2] at hks

private lemma blockFindRightEmpty_eq_none_iff {n b : ℕ} {j : Fin (upperBlockCount n b)}
    {a : PartialArray n} :
    blockFindRightEmpty n b j a = none ↔
      ∀ k : Fin n, upperBlockOffset n b j ≤ k.val →
        k.val < upperBlockOffset n b j + upperBlockSize n b j → (a.entries k).isSome := by
  classical
  dsimp only [blockFindRightEmpty]; rw [List.find?_eq_none]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, not_and]
  exact ⟨fun h k hk1 hk2 ↦ Option.ne_none_iff_isSome.mp
      (by have h' := h k.rev; rw [Fin.rev_rev] at h'; exact h' ⟨hk1, hk2⟩),
    fun h m hblk hnone ↦ Option.ne_none_iff_isSome.mpr (h (Fin.rev m) hblk.1 hblk.2) hnone⟩

private lemma coord_unique_upperBlock {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) (i : Fin n) :
    ∃! j : Fin (upperBlockCount n b),
      upperBlockOffset n b j ≤ i.val ∧ i.val < upperBlockOffset n b j + upperBlockSize n b j := by
  obtain ⟨j, hj1, hj2⟩ :=
    upperBlock_mem_of_lt_n hb hbn (Nat.cast_nonneg i.val) (Nat.cast_lt.mpr i.isLt)
  have hj1' : upperBlockOffset n b j ≤ i.val := by exact_mod_cast hj1
  have hj2' : i.val < upperBlockOffset n b j + upperBlockSize n b j := by exact_mod_cast hj2
  refine ⟨j, ⟨hj1', hj2'⟩, fun j' ⟨hj'1, hj'2⟩ ↦ by_contra fun hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt <;>
    (have hle := upperBlockOffset_add_upperBlockSize_le_of_lt hlt; omega)

private lemma upperBlock_lt_of_coord_lt {n b : ℕ} {i₁ i₂ : Fin n}
    {j₁ j₂ : Fin (upperBlockCount n b)}
    (h1 : upperBlockOffset n b j₁ ≤ i₁.val ∧
      i₁.val < upperBlockOffset n b j₁ + upperBlockSize n b j₁)
    (h2 : upperBlockOffset n b j₂ ≤ i₂.val ∧
      i₂.val < upperBlockOffset n b j₂ + upperBlockSize n b j₂)
    (hne : j₁ ≠ j₂) (hlt : i₁ < i₂) : j₁ < j₂ := by
  by_contra hnot; have hj : j₂ < j₁ := lt_of_le_of_ne (le_of_not_gt hnot) (Ne.symm hne)
  have hle := upperBlockOffset_add_upperBlockSize_le_of_lt hj
  have hlt' : i₁.val < i₂.val := hlt; omega

private lemma coord_eq_upperBlockSlot {n b : ℕ} {j : Fin (upperBlockCount n b)} {i : Fin n}
    (h1 : upperBlockOffset n b j ≤ i.val)
    (h2 : i.val < upperBlockOffset n b j + upperBlockSize n b j) :
    i = upperBlockSlot n b j (i.val - upperBlockOffset n b j) (by omega) :=
  Fin.ext (by simp [upperBlockSlot]; omega)
private lemma slot_ne_of_val_ne {n b : ℕ} {j : Fin (upperBlockCount n b)}
    {ℓ₁ ℓ₂ : ℕ} {h₁ : ℓ₁ < upperBlockSize n b j} {h₂ : ℓ₂ < upperBlockSize n b j} (hne : ℓ₁ ≠ ℓ₂) :
    upperBlockSlot n b j ℓ₁ h₁ ≠ upperBlockSlot n b j ℓ₂ h₂ := fun h ↦ hne (by
  have hv := congrArg Fin.val h; simp [upperBlockSlot] at hv; omega)
lemma blockRemCap_le_upperBlockSize (n b : ℕ) (j : Fin (upperBlockCount n b))
    (a : PartialArray n) : blockRemCap n b j a ≤ upperBlockSize n b j := by
  rw [blockRemCap_def]
  exact (Finset.card_le_card_of_injOn (fun i : Fin n ↦ i.val - upperBlockOffset n b j)
    (fun i hi ↦ Finset.mem_range.mpr
      (by have h := (Finset.mem_filter.mp hi).2; exact Nat.sub_lt_left_of_lt_add h.1 h.2.1))
    (fun i₁ hi₁ i₂ hi₂ heq ↦ Fin.ext (by
      have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
      dsimp only at heq; omega))).trans_eq (Finset.card_range _)
lemma blockRemCap_empty (n b : ℕ) (j : Fin (upperBlockCount n b)) :
    blockRemCap n b j (PartialArray.empty n) = upperBlockSize n b j := by
  rw [blockRemCap_def]
  exact (Finset.card_bij (fun i _ ↦ i.val - upperBlockOffset n b j)
    (fun i hi ↦ Finset.mem_range.mpr (by have h := (Finset.mem_filter.mp hi).2; omega))
    (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
      have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2; omega))
    fun ℓ hℓ ↦ ⟨upperBlockSlot n b j ℓ (Finset.mem_range.mp hℓ),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _,
        Nat.add_lt_add_left (Finset.mem_range.mp hℓ) _, by simp⟩,
      by simp [upperBlockSlot]⟩).trans (Finset.card_range _)
lemma blockRemCap_eq_zero_iff (n b : ℕ) (j : Fin (upperBlockCount n b)) (a : PartialArray n) :
    blockRemCap n b j a = 0 ↔
      ∀ i : Fin n, upperBlockOffset n b j ≤ i.val →
        i.val < upperBlockOffset n b j + upperBlockSize n b j → (a.entries i).isSome := by
  rw [blockRemCap_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h i hi1 hi2 ↦ Option.ne_none_iff_isSome.mp fun hnone ↦
      h (Finset.mem_univ i) ⟨hi1, hi2, Option.isNone_iff_eq_none.mpr hnone⟩,
    fun h i _ ⟨hi1, hi2, hnone⟩ ↦
      Option.ne_none_iff_isSome.mpr (h i hi1 hi2) (Option.isNone_iff_eq_none.mp hnone)⟩
theorem isComplete_iff_forall_blockRemCap_eq_zero {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (a : PartialArray n) :
    a.isComplete ↔ ∀ j : Fin (upperBlockCount n b), blockRemCap n b j a = 0 := by
  rw [PartialArray.isComplete_iff]
  refine ⟨fun hcomp j ↦ (blockRemCap_eq_zero_iff n b j a).mpr fun i _ _ ↦ hcomp i, fun hall i ↦ ?_⟩
  obtain ⟨j, ⟨hj1, hj2⟩, _⟩ := coord_unique_upperBlock hb hbn i
  exact (blockRemCap_eq_zero_iff n b j a).mp (hall j) i hj1 hj2
lemma blockRemCap_applyMove_le (n b : ℕ) (j : Fin (upperBlockCount n b))
    (a : PartialArray n) (x : ℝ) (mv : Move n) :
    blockRemCap n b j (a.applyMove x mv) ≤ blockRemCap n b j a := by
  rw [blockRemCap_def, blockRemCap_def]; refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isNone_iff_eq_none] at hi ⊢
  refine ⟨hi.1, hi.2.1, ?_⟩
  rw [applyMove_entries_eq_ite] at hi; split_ifs at hi with h
  · cases hi.2.2
  · exact hi.2.2
theorem blockRemCap_applyMove_blockStep_le (n b : ℕ) (j : Fin (upperBlockCount n b))
    (a : PartialArray n) (x : ℝ) :
    blockRemCap n b j (a.applyMove x (blockStep n b a x)) ≤ blockRemCap n b j a :=
  blockRemCap_applyMove_le n b j a x (blockStep n b a x)
private lemma blockRemCap_place_of_in_block {n b : ℕ} {j : Fin (upperBlockCount n b)}
    {a : PartialArray n} {x : ℝ} {i : Fin n}
    (hi_blk : upperBlockOffset n b j ≤ i.val ∧
      i.val < upperBlockOffset n b j + upperBlockSize n b j)
    (hi_none : a.entries i = none) (hcan : a.CanPlaceAt x i) :
    blockRemCap n b j (a.place x i hcan) = blockRemCap n b j a - 1 := by
  let S := Finset.univ.filter fun k : Fin n ↦ upperBlockOffset n b j ≤ k.val ∧
    k.val < upperBlockOffset n b j + upperBlockSize n b j ∧ (a.entries k).isNone
  have hiS : i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_blk.1, hi_blk.2, by simp [hi_none]⟩
  rw [blockRemCap_def, show (Finset.univ.filter fun k : Fin n ↦ upperBlockOffset n b j ≤ k.val ∧
      k.val < upperBlockOffset n b j + upperBlockSize n b j ∧
      ((a.place x i hcan).entries k).isNone) = S.erase i by
    refine Finset.ext fun k ↦ ?_; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, PartialArray.place_entries]
    by_cases hki : k = i <;> [subst hki; skip] <;> simp [*],
    Finset.card_erase_of_mem hiS, blockRemCap_def]
private lemma blockRemCap_place_of_not_in_block {n b : ℕ} {j : Fin (upperBlockCount n b)}
    {a : PartialArray n} {x : ℝ} {i : Fin n}
    (hi_out : ¬ (upperBlockOffset n b j ≤ i.val ∧
      i.val < upperBlockOffset n b j + upperBlockSize n b j))
    (hcan : a.CanPlaceAt x i) :
    blockRemCap n b j (a.place x i hcan) = blockRemCap n b j a := by
  rw [blockRemCap_def, blockRemCap_def]; refine congrArg Finset.card (Finset.ext fun k ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hki : k = i
  · subst hki; simp only [PartialArray.place_entries, Function.update_self, Option.isNone_some,
      Bool.false_eq_true, and_false, false_iff, not_and]; exact fun h1 h2 _ ↦ hi_out ⟨h1, h2⟩
  · simp [PartialArray.place_entries, Function.update_of_ne hki]

/-- Per-block structural and quantitative invariant maintained by strategy $S_b$ at block $B_j$. -/
def IsBlockStateAt (n b : ℕ) (a : PartialArray n) (j : Fin (upperBlockCount n b)) : Prop :=
  let s := upperBlockSize n b j; let L₀ := upperBlockLeft n b j
  let R₀ := upperBlockRight n b j; let L := blockFeasLeft n b j a
  let R := blockFeasRight n b j a; let k := blockRemCap n b j a
  (∃ p q : ℕ, p + q ≤ s ∧
    (∀ (ℓ : ℕ) (hℓ : ℓ < s), (a.entries (upperBlockSlot n b j ℓ hℓ)).isSome ↔ ℓ < p ∨ s - q ≤ ℓ) ∧
    (p + q < s →
      ((∀ (ℓ : ℕ) (hℓ : ℓ < s), ℓ + 1 = p → a.entries (upperBlockSlot n b j ℓ hℓ) = some L) ∧
        (p = 0 → L = L₀)) ∧
      ((∀ (ℓ : ℕ) (hℓ : ℓ < s), ℓ + q = s → 0 < q →
        a.entries (upperBlockSlot n b j ℓ hℓ) = some R) ∧ (q = 0 → R = R₀)))) ∧
  (∀ (ℓ : ℕ) (hℓ : ℓ < s) (y : ℝ),
    a.entries (upperBlockSlot n b j ℓ hℓ) = some y → y ∈ Icc L₀ R₀) ∧
  (L₀ ≤ L ∧ L ≤ R ∧ R ≤ R₀) ∧
  (1 ≤ k → ((k : ℝ) + 1) / ((s : ℝ) + 1) * ((s : ℝ) / n) ≤ R - L)

/-- Structural and quantitative invariant maintained by the block strategy $S_b$ on `a`. -/
def IsBlockState (n b : ℕ) (a : PartialArray n) : Prop :=
  ∀ j : Fin (upperBlockCount n b), IsBlockStateAt n b a j
lemma isBlockState_def (n b : ℕ) (a : PartialArray n) :
    IsBlockState n b a ↔ ∀ j : Fin (upperBlockCount n b), IsBlockStateAt n b a j := Iff.rfl

private lemma blockRemCap_eq_sub_of_prefix_suffix {n b : ℕ} {j : Fin (upperBlockCount n b)}
    {a : PartialArray n} {p q : ℕ} (hpq : p + q ≤ upperBlockSize n b j)
    (hslot : ∀ (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j),
      (a.entries (upperBlockSlot n b j ℓ hℓ)).isSome ↔ ℓ < p ∨ upperBlockSize n b j - q ≤ ℓ) :
    blockRemCap n b j a = upperBlockSize n b j - (p + q) := by
  let s := upperBlockSize n b j; let off := upperBlockOffset n b j
  have h1 : blockRemCap n b j a = ((Finset.range (s - q)).filter fun ℓ : ℕ ↦ p ≤ ℓ).card := by
    rw [blockRemCap_def]
    refine Finset.card_bij (fun i _ ↦ i.val - off) (fun i hi ↦ ?_)
      (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
        have h1' := (Finset.mem_filter.mp hi₁).2; have h2' := (Finset.mem_filter.mp hi₂).2; omega))
      fun ℓ hℓ ↦ ?_
    · have hi' := (Finset.mem_filter.mp hi).2; simp only [Finset.mem_filter, Finset.mem_range]
      have hnone : (a.entries (upperBlockSlot n b j (i.val - off) (by omega))).isSome = false := by
        rw [← coord_eq_upperBlockSlot hi'.1 hi'.2.1]; exact Option.isSome_eq_false_iff.mpr hi'.2.2
      have hnot : ¬ (i.val - off < p ∨ s - q ≤ i.val - off) := by
        rw [← hslot (i.val - off) (by omega), hnone]; exact Bool.false_ne_true
      omega
    · have hℓ' := Finset.mem_filter.mp hℓ; have hℓ_lt : ℓ < s - q := Finset.mem_range.mp hℓ'.1
      have hℓ_ge : p ≤ ℓ := hℓ'.2
      refine ⟨upperBlockSlot n b j ℓ (by omega), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _, ?_⟩,
        by simp [upperBlockSlot, off]⟩
      rw [Option.isNone_iff_eq_none, ← Option.not_isSome_iff_eq_none, hslot ℓ (by omega)]; omega
  rw [h1, show ((Finset.range (s - q)).filter fun ℓ : ℕ ↦ p ≤ ℓ).card =
      (Finset.range (s - (p + q))).card from Finset.card_bij (fun ℓ _ ↦ ℓ - p)
    (fun ℓ hℓ ↦ Finset.mem_range.mpr (by
      have hℓ' := Finset.mem_filter.mp hℓ; have := Finset.mem_range.mp hℓ'.1; omega))
    (fun _ h₁ _ h₂ h ↦ by
      have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega)
    (fun m hm ↦ ⟨p + m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by have := Finset.mem_range.mp hm; omega), Nat.le_add_right p m⟩,
      Nat.add_sub_cancel_left p m⟩), Finset.card_range]

theorem isBlockState_empty (n b : ℕ) : IsBlockState n b (PartialArray.empty n) := by
  intro j; dsimp only [IsBlockStateAt]
  have hb_ne : b ≠ 0 := by intro hb0; subst hb0; have hj := j.isLt; simp [upperBlockCount] at hj
  have hs_pos : 1 ≤ upperBlockSize n b j :=
    (Nat.one_le_iff_ne_zero.mpr hb_ne).trans (upperBlockSize_ge n b j)
  have hle_n := upperBlockOffset_add_upperBlockSize_le_nat n b j
  let iL : Fin n := ⟨upperBlockOffset n b j, by omega⟩
  let iR : Fin n := ⟨upperBlockOffset n b j + upperBlockSize n b j - 1, by omega⟩
  have hL_find : blockFindLeftEmpty n b j (PartialArray.empty n) = some iL :=
    blockFindLeftEmpty_eq_some_iff.mpr ⟨⟨Nat.le_refl _, by dsimp [iL]; omega⟩, rfl,
      fun k _ hk2 ↦ by change k.val < iL.val at hk2; dsimp [iL] at hk2; omega⟩
  have hR_find : blockFindRightEmpty n b j (PartialArray.empty n) = some iR :=
    blockFindRightEmpty_eq_some_iff.mpr ⟨⟨by dsimp [iR]; omega, by dsimp [iR]; omega⟩, rfl,
      fun k hik _ ↦ by change iR.val < k.val at hik; dsimp [iR] at hik; omega⟩
  have hL : blockFeasLeft n b j (PartialArray.empty n) = upperBlockLeft n b j := by
    rw [blockFeasLeft_def, hL_find]; dsimp only; rw [dite_eq_right]; dsimp [iL]; omega
  have hR : blockFeasRight n b j (PartialArray.empty n) = upperBlockRight n b j := by
    rw [blockFeasRight_def, hR_find]; dsimp only; rw [dite_eq_right]; dsimp [iR]; omega
  refine ⟨⟨0, 0, by omega, fun ℓ hℓ ↦ by simp; omega,
      fun _ ↦ ⟨⟨fun _ _ h ↦ by omega, fun _ ↦ hL⟩, ⟨fun _ _ _ h ↦ by omega, fun _ ↦ hR⟩⟩⟩,
    fun ℓ hℓ y hy ↦ by simp at hy,
    ⟨by rw [hL], by rw [hL, hR]; exact upperBlockLeft_le_right n b j, by rw [hR]⟩, fun _ ↦ ?_⟩
  rw [blockRemCap_empty, hL, hR, upperBlockRight_sub_left, div_self (by positivity), one_mul]

private lemma blockInv_of_entries_eq {n b : ℕ} {a₁ a₂ : PartialArray n}
    (j : Fin (upperBlockCount n b))
    (heq : ∀ (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j),
      a₁.entries (upperBlockSlot n b j ℓ hℓ) = a₂.entries (upperBlockSlot n b j ℓ hℓ))
    (h1 : IsBlockState n b a₁) : IsBlockStateAt n b a₂ j := by
  have heq_i : ∀ i : Fin n, upperBlockOffset n b j ≤ i.val →
      i.val < upperBlockOffset n b j + upperBlockSize n b j → a₁.entries i = a₂.entries i :=
    fun i hi1 hi2 ↦ by rw [coord_eq_upperBlockSlot hi1 hi2]; exact heq _ _
  have hcap : blockRemCap n b j a₂ = blockRemCap n b j a₁ := by
    rw [blockRemCap_def, blockRemCap_def]; refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hi1 ↦ and_congr_right fun hi2 ↦ by rw [heq_i i hi1 hi2]
  have hlemp : blockFindLeftEmpty n b j a₂ = blockFindLeftEmpty n b j a₁ := by
    cases h2 : blockFindLeftEmpty n b j a₂ with
    | none => symm; rw [blockFindLeftEmpty_eq_none_iff]; intro k hk1 hk2
              rw [heq_i k hk1 hk2]; exact (blockFindLeftEmpty_eq_none_iff.mp h2) k hk1 hk2
    | some i =>
      obtain ⟨hblk, hnone, hleft⟩ := blockFindLeftEmpty_eq_some_iff.mp h2
      symm; refine blockFindLeftEmpty_eq_some_iff.mpr
        ⟨hblk, by rw [heq_i i hblk.1 hblk.2]; exact hnone, fun k hk1 hk2 ↦ ?_⟩
      have hki : k.val < i.val := hk2; rw [heq_i k hk1 (hki.trans hblk.2)]; exact hleft k hk1 hk2
  have hremp : blockFindRightEmpty n b j a₂ = blockFindRightEmpty n b j a₁ := by
    cases h2 : blockFindRightEmpty n b j a₂ with
    | none => symm; rw [blockFindRightEmpty_eq_none_iff]; intro k hk1 hk2
              rw [heq_i k hk1 hk2]; exact (blockFindRightEmpty_eq_none_iff.mp h2) k hk1 hk2
    | some i =>
      obtain ⟨hblk, hnone, hright⟩ := blockFindRightEmpty_eq_some_iff.mp h2
      symm; refine blockFindRightEmpty_eq_some_iff.mpr
        ⟨hblk, by rw [heq_i i hblk.1 hblk.2]; exact hnone, fun k hk1 hk2 ↦ ?_⟩
      have hik : i.val < k.val := hk1
      rw [heq_i k (hblk.1.trans hik.le) hk2]; exact hright k hk1 hk2
  have hL : blockFeasLeft n b j a₂ = blockFeasLeft n b j a₁ := by
    rw [blockFeasLeft_def, blockFeasLeft_def, hlemp]
    cases h1' : blockFindLeftEmpty n b j a₁ with
    | none => rfl
    | some i => dsimp only; split_ifs with hlt
                · have hblk := (blockFindLeftEmpty_eq_some_iff.mp h1').1
                  exact congrArg (·.getD 0)
                    (heq_i ⟨i.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)).symm
                · rfl
  have hR : blockFeasRight n b j a₂ = blockFeasRight n b j a₁ := by
    rw [blockFeasRight_def, blockFeasRight_def, hremp]
    cases h1' : blockFindRightEmpty n b j a₁ with
    | none => rfl
    | some i => dsimp only; split_ifs with hlt
                · have hblk := (blockFindRightEmpty_eq_some_iff.mp h1').1
                  exact congrArg (·.getD 0)
                    (heq_i ⟨i.val + 1, hlt.2⟩ (by dsimp only; omega) (by dsimp only; omega)).symm
                · rfl
  obtain ⟨⟨p, q, hpq, hslot, hfeas⟩, hmem, hord, hlen⟩ := h1 j
  dsimp only [IsBlockStateAt]; rw [hcap, hL, hR]
  refine ⟨⟨p, q, hpq, fun ℓ hℓ ↦ by rw [← heq ℓ hℓ]; exact hslot ℓ hℓ, fun hpq' ↦ ?_⟩,
    fun ℓ hℓ y hy ↦ by rw [← heq ℓ hℓ] at hy; exact hmem ℓ hℓ y hy, hord, hlen⟩
  obtain ⟨⟨hL1, hL0⟩, ⟨hR1, hR0⟩⟩ := hfeas hpq'
  exact ⟨⟨fun ℓ hℓ h ↦ by rw [← heq ℓ hℓ]; exact hL1 ℓ hℓ h, hL0⟩,
    ⟨fun ℓ hℓ h1' h2' ↦ by rw [← heq ℓ hℓ]; exact hR1 ℓ hℓ h1' h2', hR0⟩⟩

private lemma isBlockStateAt_place_other {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {a : PartialArray n} (ha : IsBlockState n b a) {j₀ j : Fin (upperBlockCount n b)}
    (hjj₀ : j ≠ j₀) {x : ℝ} {ℓ₀ : ℕ} {hℓ₀ : ℓ₀ < upperBlockSize n b j₀}
    (hcan : a.CanPlaceAt x (upperBlockSlot n b j₀ ℓ₀ hℓ₀)) :
    IsBlockStateAt n b (a.place x (upperBlockSlot n b j₀ ℓ₀ hℓ₀) hcan) j := by
  refine blockInv_of_entries_eq j (fun ℓ hℓ ↦ ?_) ha
  have hne : upperBlockSlot n b j ℓ hℓ ≠ upperBlockSlot n b j₀ ℓ₀ hℓ₀ := fun h ↦ hjj₀
    ((coord_unique_upperBlock hb hbn (upperBlockSlot n b j₀ ℓ₀ hℓ₀)).unique
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hℓ₀ _⟩
      (h ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hℓ _⟩)).symm
  rw [PartialArray.place_entries, Function.update_of_ne hne]

private lemma blockFindLeftEmpty_of_lt {n b : ℕ} {j : Fin (upperBlockCount n b)}
    {a : PartialArray n} {p q : ℕ} (hpq : p + q < upperBlockSize n b j)
    (hslot : ∀ (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j),
      (a.entries (upperBlockSlot n b j ℓ hℓ)).isSome ↔ ℓ < p ∨ upperBlockSize n b j - q ≤ ℓ) :
    blockFindLeftEmpty n b j a = some (upperBlockSlot n b j p (by omega)) := by
  refine blockFindLeftEmpty_eq_some_iff.mpr
    ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _⟩,
      by rw [← Option.not_isSome_iff_eq_none, hslot p (by omega)]; omega, fun k hk1 hk2 ↦ ?_⟩
  have hk_lt : k.val < upperBlockOffset n b j + p := hk2
  rw [coord_eq_upperBlockSlot hk1 (by omega), hslot (k.val - upperBlockOffset n b j) (by omega)]
  omega

private lemma blockFindRightEmpty_of_lt {n b : ℕ} {j : Fin (upperBlockCount n b)}
    {a : PartialArray n} {p q : ℕ} (hpq : p + q < upperBlockSize n b j)
    (hslot : ∀ (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j),
      (a.entries (upperBlockSlot n b j ℓ hℓ)).isSome ↔ ℓ < p ∨ upperBlockSize n b j - q ≤ ℓ) :
    blockFindRightEmpty n b j a =
      some (upperBlockSlot n b j (upperBlockSize n b j - q - 1) (by omega)) := by
  refine blockFindRightEmpty_eq_some_iff.mpr
    ⟨⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _⟩,
      by rw [← Option.not_isSome_iff_eq_none,
        hslot (upperBlockSize n b j - q - 1) (by omega)]; omega, fun k hk1 hk2 ↦ ?_⟩
  have hk_gt : upperBlockOffset n b j + (upperBlockSize n b j - q - 1) < k.val := hk1
  rw [coord_eq_upperBlockSlot (by omega) hk2, hslot (k.val - upperBlockOffset n b j) (by omega)]
  omega

private lemma canPlaceAt_of_mem_feas {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {a : PartialArray n} (ha : IsBlockState n b a) {j₀ : Fin (upperBlockCount n b)}
    {x : ℝ} (hxj₀ : x ∈ upperBlockInterval n b j₀) {p q ℓ₀ : ℕ}
    (hpℓ : p ≤ ℓ₀) (hℓq : ℓ₀ < upperBlockSize n b j₀ - q)
    (hslot : ∀ (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j₀),
      (a.entries (upperBlockSlot n b j₀ ℓ hℓ)).isSome ↔ ℓ < p ∨ upperBlockSize n b j₀ - q ≤ ℓ)
    (hfeas : ((∀ (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j₀), ℓ + 1 = p →
        a.entries (upperBlockSlot n b j₀ ℓ hℓ) = some (blockFeasLeft n b j₀ a)) ∧
        (p = 0 → blockFeasLeft n b j₀ a = upperBlockLeft n b j₀)) ∧
      ((∀ (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j₀), ℓ + q = upperBlockSize n b j₀ → 0 < q →
        a.entries (upperBlockSlot n b j₀ ℓ hℓ) = some (blockFeasRight n b j₀ a)) ∧
        (q = 0 → blockFeasRight n b j₀ a = upperBlockRight n b j₀)))
    (hx_feas : x ∈ Icc (blockFeasLeft n b j₀ a) (blockFeasRight n b j₀ a)) :
    a.CanPlaceAt x (upperBlockSlot n b j₀ ℓ₀ (by omega)) := by
  let s₀ := upperBlockSize n b j₀; let off₀ := upperBlockOffset n b j₀
  let L := blockFeasLeft n b j₀ a; let R := blockFeasRight n b j₀ a
  have hord := (ha j₀).2.2.1
  refine ⟨upperBlockInterval_subset_Icc hb hbn j₀ hxj₀, fun i hi y hy ↦ ?_, fun i hi z hz ↦ ?_⟩
  · obtain ⟨j', hj'_blk, _⟩ := coord_unique_upperBlock hb hbn i
    by_cases hjj' : j' = j₀
    · subst j'; have hi_lt : i.val < off₀ + ℓ₀ := hi; let ℓ := i.val - off₀
      have hℓ_s : ℓ < s₀ := by omega
      have hy' : a.entries (upperBlockSlot n b j₀ ℓ hℓ_s) = some y := by
        dsimp only [ℓ, off₀]; rw [← coord_eq_upperBlockSlot hj'_blk.1 hj'_blk.2]; exact hy
      have := (hslot ℓ hℓ_s).mp (by simp [hy']); have hℓ_lt : ℓ < p := by omega
      have hL_ent := hfeas.1.1 (p - 1) (by omega) (by omega)
      rcases lt_or_eq_of_le (show ℓ ≤ p - 1 by omega) with hlt' | heq'
      · exact (a.monotone (by rw [Fin.lt_def]; simp only [upperBlockSlot_val]; omega)
          y L hy' hL_ent).trans hx_feas.1
      · rw [show upperBlockSlot n b j₀ (p - 1) (by omega) = upperBlockSlot n b j₀ ℓ hℓ_s from
          Fin.ext (by simp [upperBlockSlot]; omega), hy'] at hL_ent
        exact (Option.some.inj hL_ent).symm ▸ hx_feas.1
    · have hj_lt := upperBlock_lt_of_coord_lt hj'_blk
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _⟩ hjj' hi
      exact ((ha j').2.1 (i.val - upperBlockOffset n b j') (by omega) y
        (by rw [← coord_eq_upperBlockSlot hj'_blk.1 hj'_blk.2]; exact hy)).2.trans
        ((upperBlockRight_le_left_of_lt hj_lt).trans (hord.1.trans hx_feas.1))
  · obtain ⟨j', hj'_blk, _⟩ := coord_unique_upperBlock hb hbn i
    by_cases hjj' : j' = j₀
    · subst j'; have hi_gt : off₀ + ℓ₀ < i.val := hi; let ℓ := i.val - off₀
      have hℓ_s : ℓ < s₀ := by omega
      have hz' : a.entries (upperBlockSlot n b j₀ ℓ hℓ_s) = some z := by
        dsimp only [ℓ, off₀]; rw [← coord_eq_upperBlockSlot hj'_blk.1 hj'_blk.2]; exact hz
      have := (hslot ℓ hℓ_s).mp (by simp [hz']); have hℓ_ge : s₀ - q ≤ ℓ := by omega
      have hR_ent := hfeas.2.1 (s₀ - q) (by omega) (by omega) (by omega)
      rcases lt_or_eq_of_le hℓ_ge with hgt' | heq'
      · exact hx_feas.2.trans (a.monotone
          (by rw [Fin.lt_def]; simp only [upperBlockSlot_val]; omega) R z hR_ent hz')
      · rw [show upperBlockSlot n b j₀ (s₀ - q) (by omega) = upperBlockSlot n b j₀ ℓ hℓ_s from
          Fin.ext (by simp [upperBlockSlot]; omega), hz'] at hR_ent
        exact hx_feas.2.trans (Option.some.inj hR_ent).ge
    · have hj_gt := upperBlock_lt_of_coord_lt
        ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _⟩ hj'_blk (Ne.symm hjj') hi
      exact hx_feas.2.trans (hord.2.2.trans ((upperBlockRight_le_left_of_lt hj_gt).trans
        ((ha j').2.1 (i.val - upperBlockOffset n b j') (by omega) z
          (by rw [← coord_eq_upperBlockSlot hj'_blk.1 hj'_blk.2]; exact hz)).1))

private lemma isBlockStateAt_of_full {n b : ℕ} {a : PartialArray n} {j₀ : Fin (upperBlockCount n b)}
    {p q : ℕ} (hpq : p + q = upperBlockSize n b j₀)
    (hslot : ∀ (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j₀),
      (a.entries (upperBlockSlot n b j₀ ℓ hℓ)).isSome ↔ ℓ < p ∨ upperBlockSize n b j₀ - q ≤ ℓ)
    (hmem : ∀ (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j₀) (y : ℝ),
      a.entries (upperBlockSlot n b j₀ ℓ hℓ) = some y →
        y ∈ Icc (upperBlockLeft n b j₀) (upperBlockRight n b j₀)) :
    IsBlockStateAt n b a j₀ := by
  have hall : ∀ k : Fin n, upperBlockOffset n b j₀ ≤ k.val →
      k.val < upperBlockOffset n b j₀ + upperBlockSize n b j₀ → (a.entries k).isSome := by
    intro k hk1 hk2; rw [coord_eq_upperBlockSlot hk1 hk2, hslot]
    have hk_sub : k.val - upperBlockOffset n b j₀ < upperBlockSize n b j₀ := by omega
    omega
  dsimp only [IsBlockStateAt]
  rw [blockFeasLeft_def, blockFindLeftEmpty_eq_none_iff.mpr hall,
    blockFeasRight_def, blockFindRightEmpty_eq_none_iff.mpr hall,
    show blockRemCap n b j₀ a = 0 by rw [blockRemCap_eq_sub_of_prefix_suffix hpq.le hslot]; omega]
  exact ⟨⟨p, q, hpq.le, hslot, fun hlt ↦ by omega⟩, hmem,
    ⟨le_rfl, upperBlockLeft_le_right n b j₀, le_rfl⟩, fun hk ↦ by omega⟩

private lemma isBlockStateAt_place_end {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {a : PartialArray n} (ha : IsBlockState n b a) {j₀ : Fin (upperBlockCount n b)}
    {x L' R' : ℝ} {p q p' q' ℓ₀ : ℕ} (hℓ₀ : ℓ₀ < upperBlockSize n b j₀)
    (hpq' : p' + q' ≤ upperBlockSize n b j₀) (hpq_add : p' + q' = p + q + 1)
    (hcap : blockRemCap n b j₀ a = upperBlockSize n b j₀ - (p + q))
    (hcan : a.CanPlaceAt x (upperBlockSlot n b j₀ ℓ₀ hℓ₀))
    (hx_mem : x ∈ Icc (upperBlockLeft n b j₀) (upperBlockRight n b j₀))
    (hslot' : ∀ (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j₀),
      ((a.place x (upperBlockSlot n b j₀ ℓ₀ hℓ₀) hcan).entries
        (upperBlockSlot n b j₀ ℓ hℓ)).isSome ↔ ℓ < p' ∨ upperBlockSize n b j₀ - q' ≤ ℓ)
    (hpos : p' + q' < upperBlockSize n b j₀ →
      blockFeasLeft n b j₀ (a.place x (upperBlockSlot n b j₀ ℓ₀ hℓ₀) hcan) = L' ∧
      blockFeasRight n b j₀ (a.place x (upperBlockSlot n b j₀ ℓ₀ hℓ₀) hcan) = R' ∧
      (((∀ (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j₀), ℓ + 1 = p' →
          (a.place x (upperBlockSlot n b j₀ ℓ₀ hℓ₀) hcan).entries
            (upperBlockSlot n b j₀ ℓ hℓ) = some L') ∧ (p' = 0 → L' = upperBlockLeft n b j₀)) ∧
        ((∀ (ℓ : ℕ) (hℓ : ℓ < upperBlockSize n b j₀), ℓ + q' = upperBlockSize n b j₀ → 0 < q' →
          (a.place x (upperBlockSlot n b j₀ ℓ₀ hℓ₀) hcan).entries
            (upperBlockSlot n b j₀ ℓ hℓ) = some R') ∧ (q' = 0 → R' = upperBlockRight n b j₀))) ∧
      (upperBlockLeft n b j₀ ≤ L' ∧ L' ≤ R' ∧ R' ≤ upperBlockRight n b j₀) ∧
      (blockFeasRight n b j₀ a - blockFeasLeft n b j₀ a) -
        (blockFeasRight n b j₀ a - blockFeasLeft n b j₀ a) / ((blockRemCap n b j₀ a : ℝ) + 1) ≤
        R' - L') :
    IsBlockState n b (a.place x (upperBlockSlot n b j₀ ℓ₀ hℓ₀) hcan) := by
  let a' := a.place x (upperBlockSlot n b j₀ ℓ₀ hℓ₀) hcan
  obtain ⟨_, hmem₀, _, hlen₀⟩ := ha j₀
  intro j; by_cases hjj₀ : j = j₀
  · subst j
    have hmem' : ∀ ℓ hℓ y, a'.entries (upperBlockSlot n b j₀ ℓ hℓ) = some y →
        y ∈ Icc (upperBlockLeft n b j₀) (upperBlockRight n b j₀) := by
      intro ℓ hℓ y hy; by_cases hℓ_eq : ℓ = ℓ₀
      · subst ℓ; simp only [a', PartialArray.place_entries, Function.update_self,
          Option.some.injEq] at hy; exact hy ▸ hx_mem
      · dsimp only [a'] at hy
        rw [PartialArray.place_entries, Function.update_of_ne (slot_ne_of_val_ne hℓ_eq)] at hy
        exact hmem₀ ℓ hℓ y hy
    by_cases hpq_lt : p' + q' < upperBlockSize n b j₀
    · obtain ⟨hL', hR', hfeas', hord', hdec⟩ := hpos hpq_lt
      dsimp only [IsBlockStateAt]; rw [hL', hR', blockRemCap_eq_sub_of_prefix_suffix hpq' hslot']
      refine ⟨⟨p', q', hpq', hslot', fun _ ↦ hfeas'⟩, hmem', hord', fun _ ↦ ?_⟩
      set k := upperBlockSize n b j₀ - (p' + q'); set s := upperBlockSize n b j₀
      set L := blockFeasLeft n b j₀ a; set R := blockFeasRight n b j₀ a
      have hk1 : (k : ℝ) + 1 = (blockRemCap n b j₀ a : ℝ) := by
        exact_mod_cast (by omega : k + 1 = blockRemCap n b j₀ a)
      have hlen1 := hlen₀ (by omega)
      have hdecay : ((k : ℝ) + 1) / ((s : ℝ) + 1) * ((s : ℝ) / n) ≤
          (R - L) - (R - L) / ((blockRemCap n b j₀ a : ℝ) + 1) := by
        rw [hk1]
        calc (blockRemCap n b j₀ a : ℝ) / ((s : ℝ) + 1) * ((s : ℝ) / n)
            = (((blockRemCap n b j₀ a : ℝ) + 1) / ((s : ℝ) + 1) * ((s : ℝ) / n)) *
                ((blockRemCap n b j₀ a : ℝ) / ((blockRemCap n b j₀ a : ℝ) + 1)) := by field_simp
          _ ≤ (R - L) * ((blockRemCap n b j₀ a : ℝ) / ((blockRemCap n b j₀ a : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hlen1 (by positivity)
          _ = (R - L) - (R - L) / ((blockRemCap n b j₀ a : ℝ) + 1) := by field_simp; ring
      exact hdecay.trans hdec
    · exact isBlockStateAt_of_full (by omega) hslot' hmem'
  · exact isBlockStateAt_place_other hb hbn ha hjj₀ hcan

private lemma blockStep_spec {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {a : PartialArray n} (ha : IsBlockState n b a) (x : ℝ) :
    (blockStep n b a x = .discard ∧ a.applyMove x (blockStep n b a x) = a ∧
      (upperFindBlock n b x = none ∨ ∃ j₀, upperFindBlock n b x = some j₀ ∧
        (blockRemCap n b j₀ a = 0 ∨ x ∉ blockAcceptSet n b j₀ a))) ∨
    (∃ (j₀ : Fin (upperBlockCount n b)) (i : Fin n) (hcan : a.CanPlaceAt x i),
      upperFindBlock n b x = some j₀ ∧ upperBlockOffset n b j₀ ≤ i.val ∧
      i.val < upperBlockOffset n b j₀ + upperBlockSize n b j₀ ∧ a.entries i = none ∧
      blockStep n b a x = .place i ∧ a.applyMove x (blockStep n b a x) = a.place x i hcan ∧
      IsBlockState n b (a.place x i hcan)) := by
  cases hb_find : upperFindBlock n b x with
  | none =>
    have hst : blockStep n b a x = .discard := by dsimp only [blockStep]; rw [hb_find]
    exact Or.inl ⟨hst, by rw [hst, PartialArray.applyMove_discard], Or.inl rfl⟩
  | some j₀ =>
    have hxj₀ := upperFindBlock_eq_some_iff.mp hb_find
    by_cases hk : blockRemCap n b j₀ a = 0
    · have hst : blockStep n b a x = .discard := by
        dsimp only [blockStep]; rw [hb_find]; dsimp only; rw [ite_eq_left hk]
      exact Or.inl ⟨hst, by rw [hst, PartialArray.applyMove_discard], Or.inr ⟨j₀, rfl, Or.inl hk⟩⟩
    · obtain ⟨⟨p, q, hpq, hslot, hfeas⟩, _, hord, _⟩ := ha j₀
      have hcap := blockRemCap_eq_sub_of_prefix_suffix hpq hslot
      have hpq_lt : p + q < upperBlockSize n b j₀ := by omega
      let L := blockFeasLeft n b j₀ a; let R := blockFeasRight n b j₀ a
      let w := (R - L) / ((blockRemCap n b j₀ a : ℝ) + 1)
      have hw_le : w ≤ R - L := div_le_self (sub_nonneg.mpr hord.2.1)
        (by linarith [Nat.cast_nonneg (α := ℝ) (blockRemCap n b j₀ a)])
      by_cases hl : x ∈ Icc L (L + w)
      · let i_L := upperBlockSlot n b j₀ p (by omega); let a' := a.place x i_L
        have hcan := canPlaceAt_of_mem_feas hb hbn ha hxj₀ (ℓ₀ := p) le_rfl (by omega) hslot
          (hfeas hpq_lt) ⟨hl.1, hl.2.trans (by linarith)⟩
        have hi_none : a.entries i_L = none := by
          rw [← Option.not_isSome_iff_eq_none, hslot p (by omega)]; omega
        have hst : blockStep n b a x = .place i_L := by
          dsimp only [blockStep]; rw [hb_find]; dsimp only
          rw [ite_eq_right hk, ite_eq_left hl, blockFindLeftEmpty_of_lt hpq_lt hslot]
        have hslot' : ∀ ℓ hℓ, ((a' hcan).entries (upperBlockSlot n b j₀ ℓ hℓ)).isSome ↔
            ℓ < p + 1 ∨ upperBlockSize n b j₀ - q ≤ ℓ := fun ℓ hℓ ↦ by
          by_cases hℓp : ℓ = p
          · subst ℓ; simp [a', i_L, PartialArray.place_entries]
          · rw [PartialArray.place_entries, Function.update_of_ne (slot_ne_of_val_ne hℓp),
              hslot ℓ hℓ]; omega
        refine Or.inr ⟨j₀, i_L, hcan, rfl, Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _,
          hi_none, hst, by rw [hst, PartialArray.applyMove_of_legal hi_none hcan],
          isBlockStateAt_place_end hb hbn ha (p' := p + 1) (q' := q) (L' := x) (R' := R)
            (by omega) (by omega) (by omega) hcap hcan
            ⟨hord.1.trans hl.1, hl.2.trans ((by linarith : L + w ≤ R).trans hord.2.2)⟩
            hslot' fun hpq' ↦ ?_⟩
        have hL' : blockFeasLeft n b j₀ (a' hcan) = x := by
          rw [blockFeasLeft_def, blockFindLeftEmpty_of_lt hpq' hslot']; dsimp only
          rw [dite_eq_left (by simp [upperBlockSlot] : upperBlockOffset n b j₀ <
              (upperBlockSlot n b j₀ (p + 1) (by omega)).val),
            show (⟨(upperBlockSlot n b j₀ (p + 1) (by omega)).val - 1, by omega⟩ : Fin n) = i_L
              from Fin.ext (by simp [upperBlockSlot, i_L])]
          simp [a', i_L, PartialArray.place_entries]
        have hR' : blockFeasRight n b j₀ (a' hcan) = R := by
          dsimp only [R]; rw [blockFeasRight_def, blockFindRightEmpty_of_lt hpq' hslot',
            blockFeasRight_def, blockFindRightEmpty_of_lt hpq_lt hslot]; dsimp only
          split_ifs with hlt'
          · rw [PartialArray.place_entries, Function.update_of_ne (fun h ↦ by
              have hv := congrArg Fin.val h; simp [upperBlockSlot, i_L] at hv; omega)]
          · rfl
        refine ⟨hL', hR', ⟨⟨fun ℓ hℓ h ↦ ?_, fun h ↦ by omega⟩,
            ⟨fun ℓ hℓ h1 h2 ↦ ?_, (hfeas hpq_lt).2.2⟩⟩,
          ⟨hord.1.trans hl.1, hl.2.trans (by linarith), hord.2.2⟩, by linarith [hl.2]⟩
        · rw [show upperBlockSlot n b j₀ ℓ hℓ = i_L from Fin.ext (by simp [i_L]; omega),
            PartialArray.place_entries, Function.update_self]
        · rw [PartialArray.place_entries, Function.update_of_ne (slot_ne_of_val_ne (by omega))]
          exact (hfeas hpq_lt).2.1 ℓ hℓ h1 h2
      · by_cases hr : x ∈ Icc (R - w) R
        · let i_R := upperBlockSlot n b j₀ (upperBlockSize n b j₀ - q - 1) (by omega)
          let a' := a.place x i_R
          have hcan := canPlaceAt_of_mem_feas hb hbn ha hxj₀
            (ℓ₀ := upperBlockSize n b j₀ - q - 1) (by omega) (by omega) hslot
            (hfeas hpq_lt) ⟨(by linarith : L ≤ R - w).trans hr.1, hr.2⟩
          have hi_none : a.entries i_R = none := by
            rw [← Option.not_isSome_iff_eq_none,
              hslot (upperBlockSize n b j₀ - q - 1) (by omega)]; omega
          have hst : blockStep n b a x = .place i_R := by
            dsimp only [blockStep]; rw [hb_find]; dsimp only
            rw [ite_eq_right hk, ite_eq_right hl, ite_eq_left hr,
              blockFindRightEmpty_of_lt hpq_lt hslot]
          have hslot' : ∀ ℓ hℓ, ((a' hcan).entries (upperBlockSlot n b j₀ ℓ hℓ)).isSome ↔
              ℓ < p ∨ upperBlockSize n b j₀ - (q + 1) ≤ ℓ := fun ℓ hℓ ↦ by
            by_cases hℓr : ℓ = upperBlockSize n b j₀ - q - 1
            · subst ℓ; simp only [a', i_R, PartialArray.place_entries, Function.update_self,
                Option.isSome_some, true_iff]; right; omega
            · rw [PartialArray.place_entries, Function.update_of_ne (slot_ne_of_val_ne hℓr),
                hslot ℓ hℓ]; omega
          refine Or.inr ⟨j₀, i_R, hcan, rfl, Nat.le_add_right _ _, Nat.add_lt_add_left (by omega) _,
            hi_none, hst, by rw [hst, PartialArray.applyMove_of_legal hi_none hcan],
            isBlockStateAt_place_end hb hbn ha (p' := p) (q' := q + 1) (L' := L) (R' := x)
              (by omega) (by omega) (by omega) hcap hcan
              ⟨hord.1.trans ((by linarith : L ≤ R - w).trans hr.1), hr.2.trans hord.2.2⟩
              hslot' fun hpq' ↦ ?_⟩
          have hL' : blockFeasLeft n b j₀ (a' hcan) = L := by
            dsimp only [L]; rw [blockFeasLeft_def, blockFindLeftEmpty_of_lt hpq' hslot',
              blockFeasLeft_def, blockFindLeftEmpty_of_lt hpq_lt hslot]; dsimp only
            split_ifs with hlt'
            · rw [PartialArray.place_entries, Function.update_of_ne (fun h ↦ by
                have hv := congrArg Fin.val h; simp [upperBlockSlot, i_R] at hv; omega)]
            · rfl
          have hR' : blockFeasRight n b j₀ (a' hcan) = x := by
            rw [blockFeasRight_def, blockFindRightEmpty_of_lt hpq' hslot']; dsimp only
            have hcond : (upperBlockSlot n b j₀ (upperBlockSize n b j₀ - (q + 1) - 1)
                (by omega)).val + 1 < upperBlockOffset n b j₀ + upperBlockSize n b j₀ ∧
                (upperBlockSlot n b j₀ (upperBlockSize n b j₀ - (q + 1) - 1)
                  (by omega)).val + 1 < n := by
              have hle_n := upperBlockOffset_add_upperBlockSize_le_nat n b j₀
              simp only [upperBlockSlot_val]; omega
            rw [dite_eq_left hcond, show (⟨(upperBlockSlot n b j₀
                (upperBlockSize n b j₀ - (q + 1) - 1) (by omega)).val + 1, hcond.2⟩ : Fin n) =
                i_R from Fin.ext (by simp [upperBlockSlot, i_R]; omega)]
            simp [a', i_R, PartialArray.place_entries]
          refine ⟨hL', hR', ⟨⟨fun ℓ hℓ h ↦ ?_, (hfeas hpq_lt).1.2⟩,
              ⟨fun ℓ hℓ h1 _ ↦ ?_, fun h ↦ by omega⟩⟩,
            ⟨hord.1, (by linarith : L ≤ R - w).trans hr.1, hr.2.trans hord.2.2⟩,
            by linarith [hr.1]⟩
          · rw [PartialArray.place_entries, Function.update_of_ne (slot_ne_of_val_ne (by omega))]
            exact (hfeas hpq_lt).1.1 ℓ hℓ h
          · rw [show upperBlockSlot n b j₀ ℓ hℓ = i_R from Fin.ext (by simp [i_R]; omega),
              PartialArray.place_entries, Function.update_self]
        · have hst : blockStep n b a x = .discard := by
            dsimp only [blockStep]; rw [hb_find]; dsimp only
            rw [ite_eq_right hk, ite_eq_right hl, ite_eq_right hr]
          exact Or.inl ⟨hst, by rw [hst, PartialArray.applyMove_discard],
            Or.inr ⟨j₀, rfl, Or.inr fun hacc ↦ hacc.elim hl hr⟩⟩

theorem blockStep_isLegalMove {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {a : PartialArray n} (ha : IsBlockState n b a) (x : ℝ) :
    a.IsLegalMove x (blockStep n b a x) := by
  rcases blockStep_spec hb hbn ha x with ⟨hst, _⟩ | ⟨_, _, hcan, _, _, _, hi, hst, _⟩ <;>
    [rw [hst]; rw [hst]] <;> simp [*]

theorem isBlockState_stateSeq {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n) (seq : ℕ → ℝ) (t : ℕ) :
    IsBlockState n b (stateSeq (blockStrategy n b).toStrategy t () seq) := by
  induction t with
  | zero => rw [stateSeq_zero (blockStrategy n b).toStrategy () seq]; exact isBlockState_empty n b
  | succ t ih =>
    rw [stateSeq_succ (blockStrategy n b).toStrategy t () seq]
    change IsBlockState n b ((stateSeq (blockStrategy n b).toStrategy t () seq).applyMove (seq t)
      (blockStep n b (blockStateOfHist n b t (prefixHist t seq)) (seq t)))
    rw [← blockStrategy_stateSeq]
    rcases blockStep_spec hb hbn ih (seq t) with ⟨_, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, ha'⟩ <;>
      rwa [h]

theorem blockStrategy_isLegalMove {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (seq : ℕ → ℝ) (t : ℕ) :
    (stateSeq (blockStrategy n b).toStrategy t () seq).IsLegalMove (seq t)
      ((blockStrategy n b).decide t (prefixHist t seq) (seq t)) := by
  have ha := isBlockState_stateSeq hb hbn seq t
  change (stateSeq (blockStrategy n b).toStrategy t () seq).IsLegalMove (seq t)
    (blockStep n b (blockStateOfHist n b t (prefixHist t seq)) (seq t))
  rw [← blockStrategy_stateSeq]; exact blockStep_isLegalMove hb hbn ha (seq t)

theorem blockStrategy_monotone (n b t : ℕ) (seq : ℕ → ℝ) :
    ∀ ⦃i k : Fin n⦄, i < k → ∀ x y,
      (stateSeq (blockStrategy n b).toStrategy t () seq).entries i = some x →
      (stateSeq (blockStrategy n b).toStrategy t () seq).entries k = some y →
      x ≤ y := (stateSeq (blockStrategy n b).toStrategy t () seq).monotone

theorem feasible_length_ge {n b : ℕ} {a : PartialArray n} (ha : IsBlockState n b a)
    {j : Fin (upperBlockCount n b)} (hk : 1 ≤ blockRemCap n b j a) :
    ((blockRemCap n b j a : ℝ) + 1) / ((upperBlockSize n b j : ℝ) + 1) *
      ((upperBlockSize n b j : ℝ) / n) ≤
      blockFeasRight n b j a - blockFeasLeft n b j a := (ha j).2.2.2 hk

lemma measurableSet_blockAcceptSet (n b : ℕ) (j : Fin (upperBlockCount n b)) (a : PartialArray n) :
    MeasurableSet (blockAcceptSet n b j a) := measurableSet_Icc.union measurableSet_Icc

lemma measurableSet_upperBlockInterval_inter_blockAcceptSet (n b : ℕ)
    (j : Fin (upperBlockCount n b)) (a : PartialArray n) :
    MeasurableSet (upperBlockInterval n b j ∩ blockAcceptSet n b j a) :=
  (measurableSet_upperBlockInterval n b j).inter (measurableSet_blockAcceptSet n b j a)

theorem unif01_accept_eq {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {a : PartialArray n} (ha : IsBlockState n b a)
    {j : Fin (upperBlockCount n b)} (hk : 1 ≤ blockRemCap n b j a) :
    unif01 (upperBlockInterval n b j ∩ blockAcceptSet n b j a) =
      ENNReal.ofReal (2 * (blockFeasRight n b j a - blockFeasLeft n b j a) /
        ((blockRemCap n b j a : ℝ) + 1)) := by
  let L₀ := upperBlockLeft n b j; let R₀ := upperBlockRight n b j
  let L := blockFeasLeft n b j a; let R := blockFeasRight n b j a
  let k := blockRemCap n b j a; let w := (R - L) / ((k : ℝ) + 1)
  have hord := (ha j).2.2.1; have h0L : 0 ≤ L := (upperBlockLeft_nonneg n b j).trans hord.1
  have hR1 : R ≤ 1 := hord.2.2.trans (upperBlockRight_le_one hb hbn j)
  have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr hord.2.1) (by positivity)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
  have hmid : L + w ≤ R - w := by
    have h2w : 2 * w ≤ R - L := by
      dsimp only [w]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hk2 (sub_nonneg.mpr hord.2.1)]
    linarith
  have hinter_null : unif01 (Icc L (L + w) ∩ Icc (R - w) R) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (L + w))
    simp only [mem_inter_iff, mem_Icc, mem_singleton_iff] at hx ⊢; linarith
  have hacc_meas : unif01 (blockAcceptSet n b j a) = ENNReal.ofReal (2 * w) := by
    have hu := measure_union_add_inter (μ := unif01) (Icc L (L + w)) (t := Icc (R - w) R)
      measurableSet_Icc
    rw [← blockAcceptSet_def, hinter_null, add_zero,
      unif01_Icc h0L ((hmid.trans (sub_le_self R hw0)).trans hR1) (le_add_of_nonneg_right hw0),
      unif01_Icc (h0L.trans ((le_add_of_nonneg_right hw0).trans hmid)) hR1 (sub_le_self R hw0),
      show (L + w) - L = w by ring, show R - (R - w) = w by ring,
      ← ENNReal.ofReal_add hw0 hw0, ← two_mul] at hu; exact hu
  have hsub2 :
      blockAcceptSet n b j a ⊆ (upperBlockInterval n b j ∩ blockAcceptSet n b j a) ∪ {R₀} := by
    intro x hx
    have hx_icc : x ∈ Icc L₀ R₀ := by
      rcases hx with hx | hx
      · exact ⟨hord.1.trans hx.1, hx.2.trans (hmid.trans ((sub_le_self R hw0).trans hord.2.2))⟩
      · exact ⟨hord.1.trans ((le_add_of_nonneg_right hw0).trans (hmid.trans hx.1)),
          hx.2.trans hord.2.2⟩
    rcases hx_icc.2.eq_or_lt with rfl | hx_lt
    · exact Or.inr rfl
    · refine Or.inl ⟨?_, hx⟩; dsimp only [upperBlockInterval]; split_ifs
      · exact ⟨hx_icc.1, hx_lt⟩
      · exact hx_icc
  have hle1 := measure_mono (μ := unif01) (inter_subset_right (s := upperBlockInterval n b j)
    (t := blockAcceptSet n b j a))
  have hle2 := (measure_mono (μ := unif01) hsub2).trans (measure_union_le _ _)
  rw [measure_singleton, add_zero] at hle2; rw [le_antisymm hle1 hle2, hacc_meas]
  dsimp only [w]; rw [mul_div_assoc']

theorem unif01_real_accept_eq {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {a : PartialArray n} (ha : IsBlockState n b a)
    {j : Fin (upperBlockCount n b)} (hk : 1 ≤ blockRemCap n b j a) :
    unif01.real (upperBlockInterval n b j ∩ blockAcceptSet n b j a) =
      2 * (blockFeasRight n b j a - blockFeasLeft n b j a) / ((blockRemCap n b j a : ℝ) + 1) := by
  have hnonneg : 0 ≤ 2 * (blockFeasRight n b j a - blockFeasLeft n b j a) /
      ((blockRemCap n b j a : ℝ) + 1) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (ha j).2.2.1.2.1)) (by positivity)
  rw [measureReal_def, unif01_accept_eq hb hbn ha hk, ENNReal.toReal_ofReal hnonneg]

theorem unif01_real_accept_ge {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {a : PartialArray n} (ha : IsBlockState n b a)
    {j : Fin (upperBlockCount n b)} (hk : 1 ≤ blockRemCap n b j a) :
    2 * (b : ℝ) / (((b : ℝ) + 1) * n) ≤
      unif01.real (upperBlockInterval n b j ∩ blockAcceptSet n b j a) := by
  rw [unif01_real_accept_eq hb hbn ha hk]
  have hflen := feasible_length_ge ha hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (n_pos_of_sq_le hb hbn)
  have hk_pos : (0 : ℝ) < (blockRemCap n b j a : ℝ) + 1 := by positivity
  have hs_ge : (b : ℝ) ≤ (upperBlockSize n b j : ℝ) := Nat.cast_le.mpr (upperBlockSize_ge n b j)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hb)
  have hstep1 : 2 * (upperBlockSize n b j : ℝ) / (((upperBlockSize n b j : ℝ) + 1) * n) ≤
      2 * (blockFeasRight n b j a - blockFeasLeft n b j a) / ((blockRemCap n b j a : ℝ) + 1) := by
    calc 2 * (upperBlockSize n b j : ℝ) / (((upperBlockSize n b j : ℝ) + 1) * n)
        = 2 * (((blockRemCap n b j a : ℝ) + 1) / ((upperBlockSize n b j : ℝ) + 1) *
            ((upperBlockSize n b j : ℝ) / n)) / ((blockRemCap n b j a : ℝ) + 1) := by field_simp
      _ ≤ 2 * (blockFeasRight n b j a - blockFeasLeft n b j a) /
            ((blockRemCap n b j a : ℝ) + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hflen (by positivity)) hk_pos.le
  exact (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith :
    2 * (b : ℝ) / (((b : ℝ) + 1) * n) ≤
      2 * (upperBlockSize n b j : ℝ) / (((upperBlockSize n b j : ℝ) + 1) * n)).trans hstep1

theorem blockRemCap_applyMove_blockStep_of_mem {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    {a : PartialArray n} (ha : IsBlockState n b a) (j : Fin (upperBlockCount n b))
    {x : ℝ} (hx : x ∈ upperBlockInterval n b j ∩ blockAcceptSet n b j a) :
    blockRemCap n b j (a.applyMove x (blockStep n b a x)) = blockRemCap n b j a - 1 := by
  have hb_find : upperFindBlock n b x = some j := upperFindBlock_eq_some_iff.mpr hx.1
  rcases blockStep_spec hb hbn ha x with
    ⟨_, hst_eq, hnone | ⟨j₀, hj₀, hk0 | hnot_acc⟩⟩ | ⟨j₀, i, hcan, hj₀, h1, h2, hi, _, hst_eq, _⟩
  · rw [hb_find] at hnone; cases hnone
  · rw [hb_find, Option.some.injEq] at hj₀; subst j₀; rw [hst_eq, hk0]
  · rw [hb_find, Option.some.injEq] at hj₀; subst j₀; exact absurd hx.2 hnot_acc
  · rw [hb_find, Option.some.injEq] at hj₀; subst j₀
    rw [hst_eq]; exact blockRemCap_place_of_in_block ⟨h1, h2⟩ hi hcan

theorem blockRemCap_applyMove_blockStep_of_ne {n b : ℕ} (hb : 1 ≤ b) (hbn : b ^ 2 ≤ n)
    (a : PartialArray n) {j j' : Fin (upperBlockCount n b)} (hne : j' ≠ j)
    {x : ℝ} (hx : x ∈ upperBlockInterval n b j) :
    blockRemCap n b j' (a.applyMove x (blockStep n b a x)) = blockRemCap n b j' a := by
  have hb_find : upperFindBlock n b x = some j := upperFindBlock_eq_some_iff.mpr hx
  have hplace : ∀ i : Fin n,
      (upperBlockOffset n b j ≤ i.val ∧ i.val < upperBlockOffset n b j + upperBlockSize n b j) →
      blockRemCap n b j' (a.applyMove x (.place i)) = blockRemCap n b j' a := fun i hi_blk ↦ by
    by_cases hleg : a.entries i = none ∧ a.CanPlaceAt x i
    · rw [PartialArray.applyMove_of_legal hleg.1 hleg.2]
      exact blockRemCap_place_of_not_in_block (fun hi_blk' ↦
        hne ((coord_unique_upperBlock hb hbn i).unique hi_blk' hi_blk)) hleg.2
    · rw [show a.applyMove x (.place i) = a from dite_eq_right hleg]
  dsimp only [blockStep]; rw [hb_find]; dsimp only
  split_ifs with hk hl hr
  · rw [PartialArray.applyMove_discard]
  · cases hle : blockFindLeftEmpty n b j a with
    | none => rw [PartialArray.applyMove_discard]
    | some i => exact hplace i (blockFindLeftEmpty_eq_some_iff.mp hle).1
  · cases hre : blockFindRightEmpty n b j a with
    | none => rw [PartialArray.applyMove_discard]
    | some i => exact hplace i (blockFindRightEmpty_eq_some_iff.mp hre).1
  · rw [PartialArray.applyMove_discard]

end BlockInvariantAndBounds
end Papers.arxiv_2606_32015
