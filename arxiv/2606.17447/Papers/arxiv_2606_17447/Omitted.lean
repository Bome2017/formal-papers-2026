module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orion Shtrezi, "The greedy 3-sumfree
   sequence $S_{1,g,g+1}$", arXiv:2606.17447, https://arxiv.org/abs/2606.17447. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17447.Preliminaries

/-!
# Representing the Omitted Integers of $S_{1,g,g+1}$

This module formalizes the omitted-integer covering argument for the greedy 3-sumfree sequence
$S_{1,g,g+1}$ from Orion Shtrezi, *"The greedy 3-sumfree sequence $S_{1,g,g+1}$"*
(`arXiv:2606.17447`), under standard Lean axioms.

For an integer parameter $g \ge 2$, we introduce the auxiliary intervals $B = [g, 2g + 1]$
(`blockB`) and $D = [6g + 1, 7g + 1]$ (`blockD`) contained in the candidate set $A_g$
(`admittedSet g`), prove explicit interval-sumset inclusions into $\widehat{3}A_g$
(`threeSumSet (admittedSet g)`) covering both omitted gaps $[2g + 2, 6g]$ and $[7g + 2, 10g + 3]$
in the initial period as well as all three omitted gaps
$k(10g + 3) + [1, g - 1]$, $k(10g + 3) + [2g + 1, 6g + 1]$, and $k(10g + 3) + [7g + 2, 10g + 3]$
in every positive period $k \ge 1$, and deduce that every integer $n > g + 1$ outside $A_g$ is
forced (`isForced_of_gt_of_notMem_admittedSet`).

## Main declarations

* `Papers.arxiv_2606_17447.blockB`: the auxiliary interval $B = [g, 2g + 1] = I_0 \cup \{2g + 1\}$
  together with `blockB_eq_union` and `blockB_subset_admittedSet`.
* `Papers.arxiv_2606_17447.blockD`: the auxiliary interval
  $D = [6g + 1, 7g + 1] = \{6g + 1\} \cup J_0$ together with `blockD_eq_union` and
  `blockD_subset_admittedSet`.
* `Papers.arxiv_2606_17447.Icc_two_mul_add_two_six_mul_subset_threeSumSet`,
  `Papers.arxiv_2606_17447.Icc_seven_mul_add_two_period_subset_threeSumSet`: inclusions of the
  initial-block omitted intervals $[2g + 2, 6g]$ and $[7g + 2, 10g + 3]$ into $\widehat{3}A_g$.
* `Papers.arxiv_2606_17447.period_add_Icc_first_gap_subset_threeSumSet`,
  `Papers.arxiv_2606_17447.period_add_Icc_mid_gap_subset_threeSumSet`,
  `Papers.arxiv_2606_17447.period_add_Icc_last_gap_subset_threeSumSet`: inclusions of the
  periodic omitted intervals $k(10g + 3) + [1, g - 1]$, $k(10g + 3) + [2g + 1, 6g + 1]$, and
  $k(10g + 3) + [7g + 2, 10g + 3]$ for $k \ge 1$ into $\widehat{3}A_g$.
* `Papers.arxiv_2606_17447.isForced_of_gt_of_notMem_admittedSet`: every integer $n > g + 1$ with
  $n \notin A_g$ is a sum of three pairwise distinct elements of $A_g$.

## Source correspondence

* `\label{prop:omitted}` (Proposition 2): `isForced_of_gt_of_notMem_admittedSet`.
* `\label{sec:omitted}` (Section 3, proof of Proposition 2): auxiliary blocks `blockB` ($B$) and
  `blockD` ($D$), initial-period interval coverings
  `Icc_two_mul_add_two_six_mul_subset_threeSumSet` and
  `Icc_seven_mul_add_two_period_subset_threeSumSet`, and positive-period interval coverings
  `period_add_Icc_first_gap_subset_threeSumSet`, `period_add_Icc_mid_gap_subset_threeSumSet`, and
  `period_add_Icc_last_gap_subset_threeSumSet`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2606_17447

/-! ### Auxiliary intervals $B = [g, 2g + 1]$ and $D = [6g + 1, 7g + 1]$ -/

/-- The initial extended interval block $B = [g, 2g + 1]$ obtained by adjoining the exceptional
element $2g + 1$ to $I_0 = [g, 2g]$. -/
def blockB (g : ℤ) : Set ℤ :=
  Set.Icc g (2 * g + 1)

/-- Unfolding identity for `blockB`. -/
theorem blockB_def (g : ℤ) : blockB g = Set.Icc g (2 * g + 1) := by
  rfl

/-- Membership characterization for `blockB g`. -/
@[simp, grind =]
theorem mem_blockB {g z : ℤ} : z ∈ blockB g ↔ g ≤ z ∧ z ≤ 2 * g + 1 := by
  rw [blockB_def, Set.mem_Icc]

/-- For $g \ge 2$, the interval `blockB g` decomposes as `blockI g 0 ∪ {2 * g + 1}`. -/
theorem blockB_eq_union {g : ℤ} (hg : 2 ≤ g) : blockB g = blockI g 0 ∪ {2 * g + 1} := by
  ext z
  simp only [mem_blockB, Set.mem_union, mem_blockI, Nat.cast_zero, zero_mul, zero_add,
    Set.mem_singleton_iff]
  omega

/-- For $g \ge 2$, the auxiliary interval `blockB g` is contained in `admittedSet g`. -/
theorem blockB_subset_admittedSet {g : ℤ} (hg : 2 ≤ g) : blockB g ⊆ admittedSet g := by
  rw [blockB_eq_union hg, Set.union_subset_iff]
  exact ⟨blockI_subset_admittedSet g 0,
    Set.singleton_subset_iff.mpr (two_mul_add_one_mem_admittedSet g)⟩

/-- The second auxiliary interval block $D = [6g + 1, 7g + 1]$ obtained by adjoining the
exceptional element $6g + 1$ to $J_0 = [6g + 2, 7g + 1]$. -/
def blockD (g : ℤ) : Set ℤ :=
  Set.Icc (6 * g + 1) (7 * g + 1)

/-- Unfolding identity for `blockD`. -/
theorem blockD_def (g : ℤ) : blockD g = Set.Icc (6 * g + 1) (7 * g + 1) := by
  rfl

/-- Membership characterization for `blockD g`. -/
@[simp, grind =]
theorem mem_blockD {g z : ℤ} : z ∈ blockD g ↔ 6 * g + 1 ≤ z ∧ z ≤ 7 * g + 1 := by
  rw [blockD_def, Set.mem_Icc]

/-- For $g \ge 2$, the interval `blockD g` decomposes as `{6 * g + 1} ∪ blockJ g 0`. -/
theorem blockD_eq_union {g : ℤ} (hg : 2 ≤ g) : blockD g = {6 * g + 1} ∪ blockJ g 0 := by
  ext z
  simp only [mem_blockD, Set.mem_union, Set.mem_singleton_iff, mem_blockJ, Nat.cast_zero,
    zero_mul, zero_add]
  omega

/-- For $g \ge 2$, the auxiliary interval `blockD g` is contained in `admittedSet g`. -/
theorem blockD_subset_admittedSet {g : ℤ} (hg : 2 ≤ g) : blockD g ⊆ admittedSet g := by
  rw [blockD_eq_union hg, Set.union_subset_iff]
  exact ⟨Set.singleton_subset_iff.mpr (six_mul_add_one_mem_admittedSet g),
    blockJ_subset_admittedSet g 0⟩

/-! ### Private sumset and interval-covering helpers -/

private lemma disjoint_Icc_of_lt {a₁ b₁ a₂ b₂ : ℤ} (h : b₁ < a₂) :
    Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [Set.mem_Icc] at hz₁ hz₂
  omega

private lemma singleton_Icc_subset {A : Set ℤ} {c : ℤ} (hc : c ∈ A) :
    Set.Icc c c ⊆ A := by
  rw [Set.Icc_self, Set.singleton_subset_iff]
  exact hc

private lemma Icc_three_sum_subset_threeSumSet {A : Set ℤ} {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (h₁₂ : b₁ < a₂) (h₂₃ : b₂ < a₃)
    (hsub₁ : Set.Icc a₁ b₁ ⊆ A) (hsub₂ : Set.Icc a₂ b₂ ⊆ A) (hsub₃ : Set.Icc a₃ b₃ ⊆ A) :
    Set.Icc (a₁ + a₂ + a₃) (b₁ + b₂ + b₃) ⊆ threeSumSet A := by
  have hdisj₁₂ : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂) := disjoint_Icc_of_lt h₁₂
  have hdisj₁₃ : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₃ b₃) := disjoint_Icc_of_lt (by omega)
  have hdisj₂₃ : Disjoint (Set.Icc a₂ b₂) (Set.Icc a₃ b₃) := disjoint_Icc_of_lt h₂₃
  rw [← Icc_add_Icc (by omega : a₁ + a₂ ≤ b₁ + b₂) h₃, ← Icc_add_Icc h₁ h₂]
  exact add_add_subset_threeSumSet_of_disjoint hsub₁ hsub₂ hsub₃ hdisj₁₂ hdisj₁₃ hdisj₂₃

private lemma add_twoSumSet_blockB_subset_threeSumSet {g c : ℤ} (hg : 2 ≤ g)
    (hc : c ∈ admittedSet g) (hcB : c ∉ blockB g) :
    Set.Icc (c + (2 * g + 1)) (c + (4 * g + 1)) ⊆ threeSumSet (admittedSet g) := by
  have hsub : ({c} : Set ℤ) + twoSumSet (blockB g) ⊆ threeSumSet (admittedSet g) :=
    singleton_add_twoSumSet_subset_threeSumSet hc (blockB_subset_admittedSet hg) hcB
  rw [blockB_def, twoSumSet_Icc, singleton_add_Icc] at hsub
  refine Set.Subset.trans ?_ hsub
  intro z hz
  rw [Set.mem_Icc] at hz ⊢
  omega

private lemma Icc_subset_of_cover {S : Set ℤ} {a b a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : Set.Icc a₁ b₁ ⊆ S) (h₂ : Set.Icc a₂ b₂ ⊆ S)
    (ha : a₁ ≤ a) (hmid : a₂ ≤ b₁ + 1) (hb : b ≤ b₂) :
    Set.Icc a b ⊆ S := by
  intro z hz
  rw [Set.mem_Icc] at hz
  by_cases hle : z ≤ b₁
  · exact h₁ ⟨by omega, hle⟩
  · exact h₂ ⟨by omega, by omega⟩

private lemma mul_period_nonneg_of_le {g : ℤ} (hg : 2 ≤ g) (k : ℕ) :
    0 ≤ (k : ℤ) * (10 * g + 3) :=
  Int.mul_nonneg (Int.natCast_nonneg k) (by omega)

private lemma period_le_mul_period_of_one_le {g : ℤ} (hg : 2 ≤ g) {k : ℕ} (hk : 1 ≤ k) :
    10 * g + 3 ≤ (k : ℤ) * (10 * g + 3) := by
  have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hmul := Int.mul_le_mul_of_nonneg_right hk1 (by omega : 0 ≤ 10 * g + 3)
  rwa [one_mul] at hmul

private lemma pred_mul_period_add_period (g : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    ((k - 1 : ℕ) : ℤ) * (10 * g + 3) + (10 * g + 3) = (k : ℤ) * (10 * g + 3) := by
  have hk_cast : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by exact_mod_cast Nat.sub_add_cancel hk
  calc
    ((k - 1 : ℕ) : ℤ) * (10 * g + 3) + (10 * g + 3)
      = (((k - 1 : ℕ) : ℤ) + 1) * (10 * g + 3) := by rw [add_mul, one_mul]
    _ = (k : ℤ) * (10 * g + 3) := by rw [hk_cast]

private lemma blockI_Icc_subset_admittedSet (g : ℤ) (k : ℕ) :
    Set.Icc ((k : ℤ) * (10 * g + 3) + g) ((k : ℤ) * (10 * g + 3) + 2 * g) ⊆ admittedSet g := by
  rw [← blockI_eq_Icc]
  exact blockI_subset_admittedSet g k

private lemma period_seven_mul_add_one_mem_admittedSet {g : ℤ} (hg : 2 ≤ g) (k : ℕ) :
    (k : ℤ) * (10 * g + 3) + (7 * g + 1) ∈ admittedSet g :=
  blockJ_subset_admittedSet g k (mem_blockJ.mpr ⟨by omega, le_rfl⟩)

private lemma period_seven_mul_add_one_add_twoSumSet_blockB_subset {g : ℤ} (hg : 2 ≤ g) (k : ℕ) :
    Set.Icc (((k : ℤ) * (10 * g + 3) + (7 * g + 1)) + (2 * g + 1))
      (((k : ℤ) * (10 * g + 3) + (7 * g + 1)) + (4 * g + 1)) ⊆ threeSumSet (admittedSet g) := by
  have hk0 := mul_period_nonneg_of_le hg k
  refine add_twoSumSet_blockB_subset_threeSumSet hg
    (period_seven_mul_add_one_mem_admittedSet hg k) ?_
  rw [mem_blockB]
  omega

/-! ### Interval-covering inclusions into `threeSumSet (admittedSet g)` -/

/-- For $g \ge 2$, the first omitted interval $[2g + 2, 6g]$ in the initial block is covered by
$1 + \widehat{2}B = [2g + 2, 4g + 2]$ and $\widehat{3}B = [3g + 3, 6g]$, hence lies inside
`threeSumSet (admittedSet g)`. -/
theorem Icc_two_mul_add_two_six_mul_subset_threeSumSet {g : ℤ} (hg : 2 ≤ g) :
    Set.Icc (2 * g + 2) (6 * g) ⊆ threeSumSet (admittedSet g) := by
  have h1 : Set.Icc (1 + (2 * g + 1)) (1 + (4 * g + 1)) ⊆ threeSumSet (admittedSet g) := by
    refine add_twoSumSet_blockB_subset_threeSumSet hg (one_mem_admittedSet g) ?_
    rw [mem_blockB]
    omega
  have h2 : Set.Icc (3 * g + 3) (3 * (2 * g + 1) - 3) ⊆ threeSumSet (admittedSet g) := by
    rw [← threeSumSet_Icc, ← blockB_def]
    exact threeSumSet_mono (blockB_subset_admittedSet hg)
  exact Icc_subset_of_cover h1 h2 (by omega) (by omega) (by omega)

/-- For $g \ge 2$, the second omitted interval $[7g + 2, 10g + 3]$ in the initial block is covered
by $1 + B + D = [7g + 2, 9g + 3]$ and $(7g + 1) + \widehat{2}B = [9g + 2, 11g + 2]$, hence lies
inside `threeSumSet (admittedSet g)`. -/
theorem Icc_seven_mul_add_two_period_subset_threeSumSet {g : ℤ} (hg : 2 ≤ g) :
    Set.Icc (7 * g + 2) (10 * g + 3) ⊆ threeSumSet (admittedSet g) := by
  have hB : Set.Icc g (2 * g + 1) ⊆ admittedSet g := by
    rw [← blockB_def]
    exact blockB_subset_admittedSet hg
  have hD : Set.Icc (6 * g + 1) (7 * g + 1) ⊆ admittedSet g := by
    rw [← blockD_def]
    exact blockD_subset_admittedSet hg
  have h1 := Icc_three_sum_subset_threeSumSet le_rfl (by omega) (by omega) (by omega) (by omega)
    (singleton_Icc_subset (one_mem_admittedSet g)) hB hD
  have h2 := period_seven_mul_add_one_add_twoSumSet_blockB_subset hg 0
  simp only [Nat.cast_zero, zero_mul, zero_add] at h2
  exact Icc_subset_of_cover h1 h2 (by omega) (by omega) (by omega)

/-- For $g \ge 2$ and $k \ge 1$, the first omitted periodic gap $k(10g + 3) + [1, g - 1]$ equals
$[g + 2, 2g] + \{2g + 1\} + \{(k - 1)(10g + 3) + 7g + 1\}$ and therefore lies inside
`threeSumSet (admittedSet g)`. -/
theorem period_add_Icc_first_gap_subset_threeSumSet {g : ℤ} (hg : 2 ≤ g) {k : ℕ} (hk : 1 ≤ k) :
    ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc 1 (g - 1) ⊆ threeSumSet (admittedSet g) := by
  rw [singleton_add_Icc]
  have hpred := pred_mul_period_add_period g hk
  have hprev0 := mul_period_nonneg_of_le hg (k - 1)
  have hI0_sub : Set.Icc (g + 2) (2 * g) ⊆ admittedSet g := by
    refine Set.Subset.trans ?_ (blockI_Icc_subset_admittedSet g 0)
    intro z hz
    simp only [Set.mem_Icc, Nat.cast_zero, zero_mul, zero_add] at hz ⊢
    omega
  have hsum := Icc_three_sum_subset_threeSumSet (by omega) le_rfl le_rfl (by omega) (by omega)
    hI0_sub (singleton_Icc_subset (two_mul_add_one_mem_admittedSet g))
    (singleton_Icc_subset (period_seven_mul_add_one_mem_admittedSet hg (k - 1)))
  refine Set.Subset.trans ?_ hsum
  intro z hz
  rw [Set.mem_Icc] at hz ⊢
  omega

/-- For $g \ge 2$ and $k \ge 1$, the middle omitted periodic gap $k(10g + 3) + [2g + 1, 6g + 1]$
is covered by $1 + B + I_k$ and $(k(10g + 3) + 2g) + \widehat{2}B$, hence lies inside
`threeSumSet (admittedSet g)`. -/
theorem period_add_Icc_mid_gap_subset_threeSumSet {g : ℤ} (hg : 2 ≤ g) {k : ℕ} (hk : 1 ≤ k) :
    ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc (2 * g + 1) (6 * g + 1) ⊆
      threeSumSet (admittedSet g) := by
  rw [singleton_add_Icc]
  have hkm := period_le_mul_period_of_one_le hg hk
  have hB : Set.Icc g (2 * g + 1) ⊆ admittedSet g := by
    rw [← blockB_def]
    exact blockB_subset_admittedSet hg
  have h1 := Icc_three_sum_subset_threeSumSet le_rfl (by omega) (by omega) (by omega) (by omega)
    (singleton_Icc_subset (one_mem_admittedSet g)) hB (blockI_Icc_subset_admittedSet g k)
  have hc_mem : (k : ℤ) * (10 * g + 3) + 2 * g ∈ admittedSet g :=
    blockI_subset_admittedSet g k (mem_blockI.mpr ⟨by omega, le_rfl⟩)
  have h2 := add_twoSumSet_blockB_subset_threeSumSet hg hc_mem (by rw [mem_blockB]; omega)
  exact Icc_subset_of_cover h1 h2 (by omega) (by omega) (by omega)

/-- For $g \ge 2$ and $k \ge 1$, the last omitted periodic gap $k(10g + 3) + [7g + 2, 10g + 3]$
is covered by $1 + D + I_k$ and $(k(10g + 3) + 7g + 1) + \widehat{2}B$, hence lies inside
`threeSumSet (admittedSet g)`. -/
theorem period_add_Icc_last_gap_subset_threeSumSet {g : ℤ} (hg : 2 ≤ g) {k : ℕ} (hk : 1 ≤ k) :
    ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc (7 * g + 2) (10 * g + 3) ⊆
      threeSumSet (admittedSet g) := by
  rw [singleton_add_Icc]
  have hkm := period_le_mul_period_of_one_le hg hk
  have hD : Set.Icc (6 * g + 1) (7 * g + 1) ⊆ admittedSet g := by
    rw [← blockD_def]
    exact blockD_subset_admittedSet hg
  have h1 := Icc_three_sum_subset_threeSumSet le_rfl (by omega) (by omega) (by omega) (by omega)
    (singleton_Icc_subset (one_mem_admittedSet g)) hD (blockI_Icc_subset_admittedSet g k)
  have h2 := period_seven_mul_add_one_add_twoSumSet_blockB_subset hg k
  exact Icc_subset_of_cover h1 h2 (by omega) (by omega) (by omega)

/-! ### Every omitted integer exceeding $g + 1$ is forced -/

private lemma shifted_div_mod_period {g n : ℤ} (hg : 2 ≤ g) (hn : 10 * g + 3 < n) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ r : ℤ, 1 ≤ r ∧ r ≤ 10 * g + 3 ∧
      n = (k : ℤ) * (10 * g + 3) + r := by
  set m : ℤ := 10 * g + 3
  have hm_pos : 0 < m := by omega
  have hdivmod := Int.mul_ediv_add_emod (n - 1) m
  have hmod_nonneg : 0 ≤ (n - 1) % m := Int.emod_nonneg (n - 1) (by omega)
  have hmod_lt : (n - 1) % m < m := Int.emod_lt_of_pos (n - 1) hm_pos
  have hdiv_nonneg : 0 ≤ (n - 1) / m := Int.ediv_nonneg (by omega) (by omega)
  have hdiv_ge_one : 1 ≤ (n - 1) / m := by
    by_contra hlt
    have hzero : (n - 1) / m = 0 := by omega
    rw [hzero, mul_zero, zero_add] at hdivmod
    omega
  let k : ℕ := ((n - 1) / m).toNat
  have hk_cast : (k : ℤ) = (n - 1) / m := Int.toNat_of_nonneg hdiv_nonneg
  have hk_ge_one : 1 ≤ k := by
    have : (1 : ℤ) ≤ (k : ℤ) := by omega
    exact_mod_cast this
  have hcomm : (k : ℤ) * m = m * ((n - 1) / m) := by
    rw [hk_cast, mul_comm]
  refine ⟨k, hk_ge_one, (n - 1) % m + 1, by omega, by omega, ?_⟩
  omega

private lemma mem_period_add_Icc {g : ℤ} {k : ℕ} {a b n r : ℤ}
    (hn_eq : n = (k : ℤ) * (10 * g + 3) + r) (har : a ≤ r) (hrb : r ≤ b) :
    n ∈ ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc a b := by
  rw [singleton_add_Icc, Set.mem_Icc]
  omega

/-- For every integer parameter $g \ge 2$, every integer $n > g + 1$ that does not belong to
`admittedSet g` is forced, meaning that $n$ is a sum of three pairwise distinct elements of
`admittedSet g`. -/
theorem isForced_of_gt_of_notMem_admittedSet {g n : ℤ} (hg : 2 ≤ g) (hn : g + 1 < n)
    (hnot : n ∉ admittedSet g) : IsForced g n := by
  rw [isForced_iff]
  by_cases hle : n ≤ 10 * g + 3
  · by_cases h1 : n ≤ 2 * g + 1
    · exact False.elim (hnot (blockB_subset_admittedSet hg (mem_blockB.mpr ⟨by omega, h1⟩)))
    · by_cases h2 : n ≤ 6 * g
      · exact Icc_two_mul_add_two_six_mul_subset_threeSumSet hg ⟨by omega, h2⟩
      · by_cases h3 : n ≤ 7 * g + 1
        · exact False.elim (hnot (blockD_subset_admittedSet hg (mem_blockD.mpr ⟨by omega, h3⟩)))
        · exact Icc_seven_mul_add_two_period_subset_threeSumSet hg ⟨by omega, hle⟩
  · obtain ⟨k, hk, r, hr1, hrm, hn_eq⟩ := shifted_div_mod_period hg (by omega : 10 * g + 3 < n)
    by_cases hr_g : r ≤ g - 1
    · exact period_add_Icc_first_gap_subset_threeSumSet hg hk (mem_period_add_Icc hn_eq hr1 hr_g)
    · by_cases hr_2g : r ≤ 2 * g
      · exact False.elim
          (hnot (blockI_subset_admittedSet g k (mem_blockI.mpr ⟨by omega, by omega⟩)))
      · by_cases hr_6g1 : r ≤ 6 * g + 1
        · exact period_add_Icc_mid_gap_subset_threeSumSet hg hk
            (mem_period_add_Icc hn_eq (by omega) hr_6g1)
        · by_cases hr_7g1 : r ≤ 7 * g + 1
          · exact False.elim
              (hnot (blockJ_subset_admittedSet g k (mem_blockJ.mpr ⟨by omega, by omega⟩)))
          · exact period_add_Icc_last_gap_subset_threeSumSet hg hk
              (mem_period_add_Icc hn_eq (by omega) hrm)

end Papers.arxiv_2606_17447
