module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "Restricted partition
   functions and additive complements", arXiv:2606.18027, https://arxiv.org/abs/2606.18027.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18027.PartitionComplement
public import Papers.arxiv_2606_18027.RuzsaComplement

/-!
# Affirmative Resolution of the Dai–Chen Question on Restricted Partition Functions

This module formalizes, under standard Lean axioms, the lacunary dyadic part set construction,
the strong everywhere-positive restricted partition existence theorems, and the affirmative
resolution of Dai and Chen's 2016 question from `arXiv:2606.18027`:

1. **Ding's lacunary part set (`dingPartSet`)**: the power-of-two part set
   $\mathcal{A} = \{2^b : b \in \mathcal{B}\}$ over $\mathcal{B} = \{0\} \cup \{2^k : k \in
   \mathbb{N}\}$, its explicit membership structure $\{1\} \cup \{2^{2^k} : k \in \mathbb{N}\}$,
   positivity, infinitude, increasing enumeration $a_1 = 1$, $a_n = 2^{2^{n-2}}$ ($n \ge 2$),
   consecutive logarithmic difference identity, and super-logarithmic consecutive ratio divergence
   $(\log a_{n+1} - \log a_n) / \log n \to +\infty$.
2. **Concrete multiplier construction and strong existence theorem
   (`exists_complete_complement_for_dingPartSet`, `exists_multiplierSet_for_dingPartSet`,
   `exists_lacunary_restrictedPartitionCount_pos_all_and_polynomialGrowth`)**: combining Ruzsa's
   complete additive complement $\mathcal{S}$ to $\mathcal{B}$ ($\mathcal{B}(x)\mathcal{S}(x) =
   O(x)$) with the dyadic subset-sum multiplicity set $\mathcal{M}$ yields infinite subsets
   $\mathcal{A}, \mathcal{M} \subseteq \mathbb{N}_{\ge 1}$ with
   $(\log a_{n+1} - \log a_n) / \log n \to +\infty$, $p(n, \mathcal{A}, \mathcal{M}) > 0$ for
   every $n \ge 1$, and polynomial growth of $p(\cdot, \mathcal{A}, \mathcal{M})$.
3. **Affirmative answer to the Dai–Chen question and sequence formulations
   (`daiChenQuestion_affirmative`,
   `exists_strictMono_seq_restrictedPartitionCount_pos_all_and_polynomialGrowth`,
   `exists_strictMono_seq_pos_all_and_polynomialGrowth_log_nat`,
   `exists_oneIndexed_seq_pos_all_and_polynomialGrowth`)**: deduction of `DaiChenQuestion` and its
   `0`-indexed and `1`-indexed strictly increasing sequence counterparts.

## Main declarations

- `Papers.arxiv_2606_18027.dingPartSet`,
  `Papers.arxiv_2606_18027.dingPartSet_def`,
  `Papers.arxiv_2606_18027.dingPartSet_eq_image`,
  `Papers.arxiv_2606_18027.mem_dingPartSet`,
  `Papers.arxiv_2606_18027.dingPartSet_subset_Ici_one`,
  `Papers.arxiv_2606_18027.infinite_dingPartSet`: Ding's lacunary part set
  $\mathcal{A} = \{2^b : b \in \{0\} \cup \{2^k : k \in \mathbb{N}\}\}$.
- `Papers.arxiv_2606_18027.nth_dingPartSet_zero`,
  `Papers.arxiv_2606_18027.nth_dingPartSet_succ`,
  `Papers.arxiv_2606_18027.nth_dingPartSet_sub_one`,
  `Papers.arxiv_2606_18027.log_nth_dingPartSet_sub_eq`,
  `Papers.arxiv_2606_18027.tendsto_log_nth_dingPartSet_one_indexed`,
  `Papers.arxiv_2606_18027.tendsto_log_nth_dingPartSet_zero_indexed`: order enumeration and
  consecutive logarithmic gap divergence of `dingPartSet`.
- `Papers.arxiv_2606_18027.exists_complete_complement_for_dingPartSet`,
  `Papers.arxiv_2606_18027.exists_multiplierSet_for_dingPartSet`,
  `Papers.arxiv_2606_18027.exists_lacunary_restrictedPartitionCount_pos_all_and_polynomialGrowth`:
  concrete multiplier witness for `dingPartSet` and strong all-$n \ge 1$ existence theorem.
- `Papers.arxiv_2606_18027.daiChenQuestion_affirmative`,
  `exists_strictMono_seq_restrictedPartitionCount_pos_all_and_polynomialGrowth`,
  `Papers.arxiv_2606_18027.exists_strictMono_seq_pos_all_and_polynomialGrowth_log_nat`,
  `Papers.arxiv_2606_18027.exists_oneIndexed_seq_pos_all_and_polynomialGrowth`: affirmative
  resolution of the Dai–Chen question and strictly increasing sequence formulations.

## Source correspondence

Source file: `partition_additive_revised.tex` (`arXiv:2606.18027`):

- Abstract (lines 87–91):
  `exists_lacunary_restrictedPartitionCount_pos_all_and_polynomialGrowth`,
  `exists_strictMono_seq_restrictedPartitionCount_pos_all_and_polynomialGrowth`,
  `exists_strictMono_seq_pos_all_and_polynomialGrowth_log_nat`,
  `exists_oneIndexed_seq_pos_all_and_polynomialGrowth`.
- Question 1 (lines 111–117) and Corollary 1 (lines 198–226): `dingPartSet`, `dingPartSet_eq_image`,
  `nth_dingPartSet_zero`, `nth_dingPartSet_succ`, `nth_dingPartSet_sub_one`,
  `log_nth_dingPartSet_sub_eq`, `tendsto_log_nth_dingPartSet_one_indexed`,
  `exists_complete_complement_for_dingPartSet`, `exists_multiplierSet_for_dingPartSet`,
  `daiChenQuestion_affirmative`.
-/

@[expose] public section

open Asymptotics
open scoped Pointwise

namespace Papers.arxiv_2606_18027

/-! ### 1. Ding's lacunary part set `dingPartSet` and its increasing enumeration -/

/-- Ding's lacunary part set $\mathcal{A} = \{2^b : b \in \mathcal{B}\}$ associated with
$\mathcal{B} = \{0\} \cup \{2^k : k \in \mathbb{N}\}$. -/
def dingPartSet : Set ℕ :=
  twoPowSet zeroUnionTwoPow

/-- Definitional unfolding of `dingPartSet`. -/
theorem dingPartSet_def :
    dingPartSet = twoPowSet zeroUnionTwoPow :=
  rfl

/-- `dingPartSet` coincides with the image `(fun b ↦ 2 ^ b) '' zeroUnionTwoPow`. -/
theorem dingPartSet_eq_image :
    dingPartSet = (fun b ↦ 2 ^ b) '' zeroUnionTwoPow := by
  ext a
  rw [dingPartSet_def, mem_twoPowSet, Set.mem_image]

/-- Explicit membership characterization: an integer belongs to `dingPartSet` if and only if it is
`1` or has the form `2 ^ (2 ^ k)` for some `k : ℕ`. -/
theorem mem_dingPartSet {a : ℕ} :
    a ∈ dingPartSet ↔ a = 1 ∨ ∃ k : ℕ, 2 ^ (2 ^ k) = a := by
  rw [dingPartSet_def, mem_twoPowSet]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases mem_zeroUnionTwoPow.mp hb with rfl | ⟨k, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k, rfl⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨0, zero_mem_zeroUnionTwoPow, rfl⟩
    · exact ⟨2 ^ k, two_pow_mem_zeroUnionTwoPow k, rfl⟩

/-- `1` belongs to `dingPartSet`. -/
@[simp]
theorem one_mem_dingPartSet : 1 ∈ dingPartSet :=
  mem_dingPartSet.mpr (Or.inl rfl)

/-- Every double-exponential power `2 ^ (2 ^ k)` belongs to `dingPartSet`. -/
@[simp]
theorem two_pow_two_pow_mem_dingPartSet (k : ℕ) : 2 ^ (2 ^ k) ∈ dingPartSet :=
  mem_dingPartSet.mpr (Or.inr ⟨k, rfl⟩)

/-- `0` does not belong to `dingPartSet`. -/
@[simp]
theorem zero_notMem_dingPartSet : 0 ∉ dingPartSet := by
  rw [dingPartSet_def]
  exact zero_notMem_twoPowSet zeroUnionTwoPow

/-- `dingPartSet` consists entirely of positive integers (`1 ≤ n`). -/
theorem dingPartSet_subset_Ici_one : dingPartSet ⊆ {n : ℕ | 1 ≤ n} := by
  rw [dingPartSet_def]
  exact twoPowSet_subset_Ici_one zeroUnionTwoPow

/-- Every element of `dingPartSet` is at least `1`. -/
theorem pos_of_mem_dingPartSet {a : ℕ} (ha : a ∈ dingPartSet) : 1 ≤ a :=
  dingPartSet_subset_Ici_one ha

/-- `dingPartSet` is infinite. -/
theorem infinite_dingPartSet : dingPartSet.Infinite := by
  rw [dingPartSet_def, twoPowSet_infinite_iff]
  exact infinite_zeroUnionTwoPow

/-- The initial (`0`-indexed) element of `dingPartSet` in increasing order is `1`. -/
theorem nth_dingPartSet_zero :
    Nat.nth (· ∈ dingPartSet) 0 = 1 := by
  rw [dingPartSet_eq_image]
  exact nth_image_two_pow_zeroUnionTwoPow_zero

/-- For every `m : ℕ`, the `(m + 1)`-th (`0`-indexed) element of `dingPartSet` in increasing order
is `2 ^ (2 ^ m)`. -/
theorem nth_dingPartSet_succ (m : ℕ) :
    Nat.nth (· ∈ dingPartSet) (m + 1) = 2 ^ (2 ^ m) := by
  rw [dingPartSet_eq_image]
  exact nth_image_two_pow_zeroUnionTwoPow_succ m

/-- In `1`-indexed order enumeration `a_n = Nat.nth (· ∈ dingPartSet) (n - 1)`, one has
`a_n = 2 ^ (2 ^ (n - 2))` for every `n ≥ 2`. -/
theorem nth_dingPartSet_sub_one {n : ℕ} (hn : 2 ≤ n) :
    Nat.nth (· ∈ dingPartSet) (n - 1) = 2 ^ (2 ^ (n - 2)) := by
  rw [dingPartSet_eq_image]
  exact nth_image_two_pow_zeroUnionTwoPow_sub_one hn

/-- For every `n ≥ 2`, the `1`-indexed consecutive logarithmic gap of `dingPartSet` equals
`(2 ^ (n - 1) - 2 ^ (n - 2)) * log 2`. -/
theorem log_nth_dingPartSet_sub_eq {n : ℕ} (hn : 2 ≤ n) :
    Real.log (Nat.nth (· ∈ dingPartSet) n : ℝ) -
      Real.log (Nat.nth (· ∈ dingPartSet) (n - 1) : ℝ) =
      ((2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (n - 2)) * Real.log 2 := by
  have hn_eq : Nat.nth (· ∈ dingPartSet) n = 2 ^ (2 ^ (n - 1)) := by
    have hns : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hns]
    exact nth_dingPartSet_succ (n - 1)
  rw [hn_eq, nth_dingPartSet_sub_one hn]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  ring

/-- `1`-indexed super-logarithmic consecutive gap divergence
`(log a_{n + 1} - log a_n) / log n → +∞` (with `a_n = Nat.nth (· ∈ dingPartSet) (n - 1)`) for
`dingPartSet`. -/
theorem tendsto_log_nth_dingPartSet_one_indexed :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Real.log (Nat.nth (· ∈ dingPartSet) n : ℝ) -
          Real.log (Nat.nth (· ∈ dingPartSet) (n - 1) : ℝ)) /
          Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
  rw [dingPartSet_eq_image]
  exact tendsto_log_nth_image_two_pow_zeroUnionTwoPow_one_indexed

/-- `0`-indexed super-logarithmic consecutive gap divergence
`(log a_{n + 1} - log a_n) / log (n + 1) → +∞` (with `a_n = Nat.nth (· ∈ dingPartSet) n`) for
`dingPartSet`. -/
theorem tendsto_log_nth_dingPartSet_zero_indexed :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Real.log (Nat.nth (· ∈ dingPartSet) (n + 1) : ℝ) -
          Real.log (Nat.nth (· ∈ dingPartSet) n : ℝ)) /
          Real.log ((n + 1 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  rw [dingPartSet_eq_image]
  simpa only [Nat.cast_add, Nat.cast_one] using
    tendsto_log_nth_image_two_pow_zeroUnionTwoPow_zero_indexed

/-! ### 2. Concrete multiplier construction and strong existence theorem -/

/-- There exists an infinite subset `S ⊆ ℕ` forming a complete additive complement to
`zeroUnionTwoPow` with `S(x) = O(x / log x)` and `B(x) S(x) = O(x)` whose dyadic subset-sum
multiplicity set `M = dyadicSubsetSumSet S` is an infinite subset of `ℕ_{≥ 1}` satisfying
`restrictedPartitionCount n dingPartSet M > 0` for all `n ≥ 1` and polynomial growth. -/
theorem exists_complete_complement_for_dingPartSet :
    ∃ S : Set ℕ,
      IsCompleteAdditiveComplement zeroUnionTwoPow S ∧
      ((fun x : ℝ ↦ (S.realCount x : ℝ)) =O[Filter.atTop] fun x : ℝ ↦ x / Real.log x) ∧
      ((fun x : ℝ ↦ (zeroUnionTwoPow.realCount x : ℝ) * (S.realCount x : ℝ)) =O[Filter.atTop]
        fun x : ℝ ↦ x) ∧
      S.Infinite ∧
      dyadicSubsetSumSet S ⊆ {n : ℕ | 1 ≤ n} ∧
      (dyadicSubsetSumSet S).Infinite ∧
      (∀ n : ℕ, 1 ≤ n →
        0 < restrictedPartitionCount n dingPartSet (dyadicSubsetSumSet S)) ∧
      HasPolynomialGrowth dingPartSet (dyadicSubsetSumSet S) := by
  obtain ⟨S, hsum, hS_bigO, hprod_bigO, hS_inf⟩ := exists_complete_complement_zeroUnionTwoPow
  have hcomp : IsCompleteAdditiveComplement zeroUnionTwoPow S := by
    rw [isCompleteAdditiveComplement_def]
    exact hsum
  have hmain :=
    restrictedPartitionCount_pos_and_hasPolynomialGrowth_of_completeAdditiveComplement
      hcomp hprod_bigO
  rw [← dingPartSet_def] at hmain
  exact ⟨S, hcomp, hS_bigO, hprod_bigO, hS_inf, dyadicSubsetSumSet_subset_Ici_one S,
    dyadicSubsetSumSet_infinite_iff.mpr hS_inf, hmain.1, hmain.2⟩

/-- For Ding's explicit lacunary part set `dingPartSet`, there exists an infinite multiplicity set
`M ⊆ {n : ℕ | 1 ≤ n}` such that `restrictedPartitionCount n dingPartSet M > 0` for every `n ≥ 1`
and `restrictedPartitionCount · dingPartSet M` has polynomial growth. -/
theorem exists_multiplierSet_for_dingPartSet :
    ∃ M : Set ℕ,
      M ⊆ {n : ℕ | 1 ≤ n} ∧
      M.Infinite ∧
      (∀ n : ℕ, 1 ≤ n → 0 < restrictedPartitionCount n dingPartSet M) ∧
      HasPolynomialGrowth dingPartSet M := by
  obtain ⟨S, _, _, _, _, hM1, hMinf, hpos, hpoly⟩ := exists_complete_complement_for_dingPartSet
  exact ⟨dyadicSubsetSumSet S, hM1, hMinf, hpos, hpoly⟩

/-- There exist two infinite sets `A` and `M` of positive integers whose `1`-indexed enumeration
`a_n = Nat.nth (· ∈ A) (n - 1)` satisfies `(log a_{n+1} - log a_n) / log n → +∞`,
`restrictedPartitionCount n A M > 0` for every positive integer `n ≥ 1`, and
`HasPolynomialGrowth A M`. -/
theorem exists_lacunary_restrictedPartitionCount_pos_all_and_polynomialGrowth :
    ∃ A M : Set ℕ,
      A ⊆ {n : ℕ | 1 ≤ n} ∧ M ⊆ {n : ℕ | 1 ≤ n} ∧
      A.Infinite ∧ M.Infinite ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (Real.log (Nat.nth (· ∈ A) n : ℝ) - Real.log (Nat.nth (· ∈ A) (n - 1) : ℝ)) /
            Real.log (n : ℝ))
        Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, 1 ≤ n → 0 < restrictedPartitionCount n A M) ∧
      HasPolynomialGrowth A M := by
  obtain ⟨M, hM1, hMinf, hpos, hpoly⟩ := exists_multiplierSet_for_dingPartSet
  exact ⟨dingPartSet, M, dingPartSet_subset_Ici_one, hM1, infinite_dingPartSet, hMinf,
    tendsto_log_nth_dingPartSet_one_indexed, hpos, hpoly⟩

/-! ### 3. Affirmative answer to the Dai–Chen question and sequence formulations -/

/-- Strictly increasing `0`-indexed sequence form of the strong existence result: there exist a
strictly monotone sequence `a : ℕ → ℕ` of positive integers and an infinite set `M ⊆ ℕ_{≥ 1}`
such that `(log a_{n+1} - log a_n) / log (n + 1) → +∞`, `p(n, Set.range a, M) > 0` for all
`n ≥ 1`, and `p(·, Set.range a, M)` has polynomial growth. -/
theorem exists_strictMono_seq_restrictedPartitionCount_pos_all_and_polynomialGrowth :
    ∃ (a : ℕ → ℕ) (M : Set ℕ),
      StrictMono a ∧ (∀ k, 1 ≤ a k) ∧
      M ⊆ {n : ℕ | 1 ≤ n} ∧ M.Infinite ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (Real.log (a (n + 1) : ℝ) - Real.log (a n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ))
        Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, 1 ≤ n → 0 < restrictedPartitionCount n (Set.range a) M) ∧
      HasPolynomialGrowth (Set.range a) M := by
  obtain ⟨A, M, hA1, hM1, hAinf, hMinf, hlim, hpos, hpoly⟩ :=
    exists_lacunary_restrictedPartitionCount_pos_all_and_polynomialGrowth
  have hrange : Set.range (Nat.nth (· ∈ A)) = A := Nat.range_nth_of_infinite hAinf
  refine ⟨Nat.nth (· ∈ A), M, Nat.nth_strictMono hAinf,
    fun k ↦ hA1 (Nat.nth_mem_of_infinite hAinf k), hM1, hMinf, ?_, ?_, ?_⟩
  · exact (Filter.tendsto_add_atTop_iff_nat 1).mpr hlim
  · simpa only [hrange] using hpos
  · rwa [hrange]

/-- Strictly increasing `0`-indexed sequence form with `log n` in the denominator: there exist a
strictly monotone sequence `a : ℕ → ℕ` of positive integers and an infinite set `M ⊆ ℕ_{≥ 1}`
such that `(log a_{n+1} - log a_n) / log n → +∞`, `p(n, Set.range a, M) > 0` for all `n ≥ 1`, and
`p(·, Set.range a, M)` has polynomial growth. -/
theorem exists_strictMono_seq_pos_all_and_polynomialGrowth_log_nat :
    ∃ (a : ℕ → ℕ) (M : Set ℕ),
      StrictMono a ∧ (∀ k, 1 ≤ a k) ∧
      M ⊆ {n : ℕ | 1 ≤ n} ∧ M.Infinite ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (Real.log (a (n + 1) : ℝ) - Real.log (a n : ℝ)) / Real.log (n : ℝ))
        Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, 1 ≤ n → 0 < restrictedPartitionCount n (Set.range a) M) ∧
      HasPolynomialGrowth (Set.range a) M := by
  obtain ⟨a, M, ha, ha1, hM1, hMinf, hlim, hpos, hpoly⟩ :=
    exists_strictMono_seq_restrictedPartitionCount_pos_all_and_polynomialGrowth
  refine ⟨a, M, ha, ha1, hM1, hMinf, ?_, hpos, hpoly⟩
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn2
  have hnum_nonneg : 0 ≤ Real.log (a (n + 1) : ℝ) - Real.log (a n : ℝ) := by
    have han : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast ha1 n
    have hle : (a n : ℝ) ≤ (a (n + 1) : ℝ) := by exact_mod_cast (ha (Nat.lt_succ_self n)).le
    exact sub_nonneg.mpr (Real.log_le_log han hle)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
  exact div_le_div_of_nonneg_left hnum_nonneg hlog_pos hlog_le

/-- `1`-indexed strictly increasing sequence form matching $\mathcal{A} = \{a_n\}_{n=1}^{\infty}$:
there exist `a : ℕ → ℕ` strictly increasing on `Set.Ici 1` with `a n ≥ 1` for `n ≥ 1` and an
infinite set `M ⊆ ℕ_{≥ 1}` such that `(log a_{n+1} - log a_n) / log n → +∞`,
`p(n, a '' Set.Ici 1, M) > 0` for all `n ≥ 1`, and `p(·, a '' Set.Ici 1, M)` has polynomial
growth. -/
theorem exists_oneIndexed_seq_pos_all_and_polynomialGrowth :
    ∃ (a : ℕ → ℕ) (M : Set ℕ),
      StrictMonoOn a (Set.Ici 1) ∧ (∀ n, 1 ≤ n → 1 ≤ a n) ∧
      (a '' Set.Ici 1).Infinite ∧ M ⊆ {n : ℕ | 1 ≤ n} ∧ M.Infinite ∧
      Filter.Tendsto
        (fun n : ℕ ↦
          (Real.log (a (n + 1) : ℝ) - Real.log (a n : ℝ)) / Real.log (n : ℝ))
        Filter.atTop Filter.atTop ∧
      (∀ n : ℕ, 1 ≤ n → 0 < restrictedPartitionCount n (a '' Set.Ici 1) M) ∧
      HasPolynomialGrowth (a '' Set.Ici 1) M := by
  obtain ⟨M, hM1, hMinf, hpos, hpoly⟩ := exists_multiplierSet_for_dingPartSet
  let a : ℕ → ℕ := fun n ↦ Nat.nth (· ∈ dingPartSet) (n - 1)
  have himg : a '' Set.Ici 1 = dingPartSet := by
    ext x
    simp only [a, Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨n, _, rfl⟩
      exact Nat.nth_mem_of_infinite infinite_dingPartSet (n - 1)
    · intro hx
      have hrange : Set.range (Nat.nth (· ∈ dingPartSet)) = dingPartSet :=
        Nat.range_nth_of_infinite infinite_dingPartSet
      rw [← hrange] at hx
      rcases hx with ⟨k, rfl⟩
      exact ⟨k + 1, Nat.le_add_left 1 k, rfl⟩
  refine ⟨a, M, ?_, ?_, ?_, hM1, hMinf, ?_, ?_, ?_⟩
  · intro n₁ hn₁ n₂ hn₂ hlt
    simp only [Set.mem_Ici] at hn₁ hn₂
    exact Nat.nth_strictMono infinite_dingPartSet (by omega : n₁ - 1 < n₂ - 1)
  · intro n _
    exact pos_of_mem_dingPartSet (Nat.nth_mem_of_infinite infinite_dingPartSet (n - 1))
  · rw [himg]
    exact infinite_dingPartSet
  · exact tendsto_log_nth_dingPartSet_one_indexed
  · simpa only [himg] using hpos
  · rwa [himg]

/-- Affirmative resolution of the Dai–Chen question: there exist two infinite subsets
`A, M ⊆ {n : ℕ | 1 ≤ n}` whose `1`-indexed enumeration `a_n = Nat.nth (· ∈ A) (n - 1)` satisfies
`(log a_{n+1} - log a_n) / log n → +∞`, `p(n, A, M) > 0` for all sufficiently large `n`, and
`p(·, A, M)` has polynomial growth. -/
theorem daiChenQuestion_affirmative : DaiChenQuestion := by
  rw [daiChenQuestion_iff]
  obtain ⟨A, M, hA1, hM1, hAinf, hMinf, hlim, hpos, hpoly⟩ :=
    exists_lacunary_restrictedPartitionCount_pos_all_and_polynomialGrowth
  refine ⟨A, M, hA1, hM1, hAinf, hMinf, hlim, ?_, hpoly⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact hpos n hn

end Papers.arxiv_2606_18027
