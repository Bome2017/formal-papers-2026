module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elsa Frankel, "Posets of Hyper $(b,t)$-ary
   Partitions are Distributive Lattices", arXiv:2609.19326, https://arxiv.org/abs/2609.19326.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19326.LatticeCriteria
public import Papers.arxiv_2609_19326.RefinementPoset

/-!
# Distributive Lattice Structure of Hyper `(b, t)`-ary Partitions

This module establishes the lattice, modular, and distributive lattice structures on the refinement
poset `HyperPartition b t n` of hyper `(b, t)`-ary partitions of `n`, together with the Boolean
cube $B_3$ interval isomorphism for three-cover configurations and concrete benchmark witnesses, in
standard Lean axioms.

## Main declarations

* **Uniqueness of length-maximizing and maximal partitions**:
  `existsUnique_max_card_parts_hyperPartition`, `existsUnique_isMax_hyperPartition`.
* **Coordinate join/meet, local diamond covering property, and lattice structure**:
  `supHyper`, `infHyper`, `splitCount_supHyper`, `splitCount_infHyper`, `isLUB_supHyper`,
  `isGLB_infHyper`, `covBy_iff_exists_splitCount_eq_ite`,
  `exists_isLUB_and_covBy_of_covBy_covBy`, `exists_isLUB_of_covBy_covBy`,
  `hyperPartitionLatticeOfBEZ`, `HyperPartition.instLattice`,
  `HyperPartition.instLattice_toPartialOrder`, `hyperPartitionLatticeOfBEZ_eq_instLattice`,
  `splitCount_sup`, `splitCount_inf`.
* **Modularity, $N_5$- and $M_3$-avoidance, and distributive lattice structure**:
  `covBy_sup_of_inf_covBy_hyperPartition`, `inf_covBy_of_covBy_sup_hyperPartition`,
  `rank_add_rank_eq_rank_inf_add_rank_sup`, `hyperPartition_isModularLattice`,
  `hyperPartition_no_pentagonN5`, `rank_sup_of_three_covBy`, `not_covBy_sup_of_three_covBy`,
  `hyperPartition_no_diamondM3`, `hyperPartition_isDistribLattice`,
  `hyperPartition_isDistribLattice_all`, `HyperPartition.instDistribLattice`,
  `HyperPartition.instDistribLattice_toLattice`.
* **Boolean cube $B_3$ interval isomorphism for three distinct covers**:
  `iccThreeCoversOrderIsoFinsetFinThree`,
  `iccThreeCoversOrderIsoFinsetFinThree_symm_empty`,
  `iccThreeCoversOrderIsoFinsetFinThree_symm_singleton_zero`,
  `iccThreeCoversOrderIsoFinsetFinThree_symm_singleton_one`,
  `iccThreeCoversOrderIsoFinsetFinThree_symm_singleton_two`,
  `iccThreeCoversOrderIsoFinsetFinThree_symm_univ`,
  `HyperPartition.instLocallyFiniteOrder`, `card_icc_threeCovers`.
* **Concrete non-vacuity and benchmark witnesses**:
  `hyperbinary_six_chain`, `hyperbinary_ten_diamond`, `hyperbinary_fortyTwo_boolean_cube`,
  `hyperTernary_twelve_diamond`.

## Source correspondence

* `main.tex` Section 3:
  - Lemma 3.4 (`main.tex:297-303`, uniqueness of longest and maximal partitions):
    `existsUnique_max_card_parts_hyperPartition`, `existsUnique_isMax_hyperPartition`.
  - Theorem 3.7 and Figure 3 (`main.tex:319-348`, local diamond cover-join property and lattice
    structure via the Björner–Edelman–Ziegler criterion):
    `supHyper`, `infHyper`, `splitCount_supHyper`, `splitCount_infHyper`, `isLUB_supHyper`,
    `isGLB_infHyper`, `covBy_iff_exists_splitCount_eq_ite`,
    `exists_isLUB_and_covBy_of_covBy_covBy`, `exists_isLUB_of_covBy_covBy`,
    `hyperPartitionLatticeOfBEZ`, `HyperPartition.instLattice`,
    `HyperPartition.instLattice_toPartialOrder`, `hyperPartitionLatticeOfBEZ_eq_instLattice`,
    `splitCount_sup`, `splitCount_inf`.
  - Theorem 3.10 (`main.tex:350-379`, modularity via Stanley's Propositions 3.8–3.9, $N_5$- and
    $M_3$-avoidance, and distributivity via Grätzer's forbidden-sublattice theorem):
    `covBy_sup_of_inf_covBy_hyperPartition`, `inf_covBy_of_covBy_sup_hyperPartition`,
    `rank_add_rank_eq_rank_inf_add_rank_sup`, `hyperPartition_isModularLattice`,
    `hyperPartition_no_pentagonN5`, `rank_sup_of_three_covBy`, `not_covBy_sup_of_three_covBy`,
    `hyperPartition_no_diamondM3`, `hyperPartition_isDistribLattice`,
    `hyperPartition_isDistribLattice_all`, `HyperPartition.instDistribLattice`,
    `HyperPartition.instDistribLattice_toLattice`.
  - Figure 4 and Remark 3.11 (`main.tex:380-424`, Boolean lattice $B_3$ interval isomorphism):
    `iccThreeCoversOrderIsoFinsetFinThree`,
    `iccThreeCoversOrderIsoFinsetFinThree_symm_empty`,
    `iccThreeCoversOrderIsoFinsetFinThree_symm_singleton_zero`,
    `iccThreeCoversOrderIsoFinsetFinThree_symm_singleton_one`,
    `iccThreeCoversOrderIsoFinsetFinThree_symm_singleton_two`,
    `iccThreeCoversOrderIsoFinsetFinThree_symm_univ`,
    `HyperPartition.instLocallyFiniteOrder`, `card_icc_threeCovers`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_19326

open PaperLib (IsDistribLattice DiamondM3)

/-! ### 1. Sharp Uniqueness of the Longest and Maximal Hyper `(b, t)`-ary Partition -/

/-- When `2 ≤ b` and `b ≤ t`, there is a unique hyper `(b, t)`-ary partition of `n` maximizing the
number of parts, namely `longestHyperPartition hb ht`. -/
theorem existsUnique_max_card_parts_hyperPartition {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) :
    ∃! μ : HyperPartition b t n,
      ∀ lam : HyperPartition b t n,
        lam.toPartition.parts.card ≤ μ.toPartition.parts.card := by
  refine ⟨longestHyperPartition hb ht, fun lam ↦ ?_, fun μ hμ ↦ ?_⟩
  · exact card_parts_le_of_refines (le_longestHyperPartition hb ht lam)
  · by_contra hne
    have hlt : μ < longestHyperPartition hb ht :=
      lt_of_le_of_ne (le_longestHyperPartition hb ht μ) hne
    have hrk : rank b μ < rank b (longestHyperPartition hb ht) := rank_strictMono hb ht hlt
    have hmul : (b - 1) * rank b μ < (b - 1) * rank b (longestHyperPartition hb ht) :=
      Nat.mul_lt_mul_of_pos_left hrk (by omega)
    have hc1 := card_parts_eq_mul_rank_add_baseRepr hb ht μ
    have hc2 := card_parts_eq_mul_rank_add_baseRepr hb ht (longestHyperPartition (n := n) hb ht)
    have hle := hμ (longestHyperPartition hb ht)
    omega

/-- When `2 ≤ b` and `b ≤ t`, `HyperPartition b t n` has a unique maximal element under partition
refinement, namely `longestHyperPartition hb ht`. -/
theorem existsUnique_isMax_hyperPartition {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) :
    ∃! μ : HyperPartition b t n, IsMax μ :=
  ⟨longestHyperPartition hb ht, fun _ _ ↦ le_longestHyperPartition hb ht _,
    fun μ hμ ↦ le_antisymm (le_longestHyperPartition hb ht μ)
      (hμ (le_longestHyperPartition hb ht μ))⟩

/-! ### 2. Coordinate Join and Meet, Local Diamond Property, and Lattice Structure -/

private lemma splitCount_lo_of_two_le {b t n : ℕ} (hb : 2 ≤ b) (x : HyperPartition b t n)
    (k : ℕ) : splitCount b x k ≤ n / b ^ k % b + b * splitCount b x (k + 1) := by
  have := expCount_add_splitCount_eq hb x k; omega

private lemma splitCount_hi_of_two_le {b t n : ℕ} (hb : 2 ≤ b) (x : HyperPartition b t n)
    (k : ℕ) : n / b ^ k % b + b * splitCount b x (k + 1) ≤ t + splitCount b x k := by
  have := expCount_add_splitCount_eq hb x k; have := expCount_le_t x k; omega

private lemma max_splitCount_lo {b t n : ℕ} (hb : 2 ≤ b) (x y : HyperPartition b t n) (k : ℕ) :
    max (splitCount b x k) (splitCount b y k) ≤
      n / b ^ k % b + b * max (splitCount b x (k + 1)) (splitCount b y (k + 1)) := by
  have hx := splitCount_lo_of_two_le hb x k; have hy := splitCount_lo_of_two_le hb y k
  rcases le_total (splitCount b x k) (splitCount b y k) with h0 | h0 <;>
    rcases le_total (splitCount b x (k + 1)) (splitCount b y (k + 1)) with h1 | h1
  · rw [max_eq_right h0, max_eq_right h1]; exact hy
  · rw [max_eq_right h0, max_eq_left h1]; have := Nat.mul_le_mul_left b h1; omega
  · rw [max_eq_left h0, max_eq_right h1]; have := Nat.mul_le_mul_left b h1; omega
  · rw [max_eq_left h0, max_eq_left h1]; exact hx

private lemma max_splitCount_hi {b t n : ℕ} (hb : 2 ≤ b) (x y : HyperPartition b t n) (k : ℕ) :
    n / b ^ k % b + b * max (splitCount b x (k + 1)) (splitCount b y (k + 1)) ≤
      t + max (splitCount b x k) (splitCount b y k) := by
  have hx := splitCount_hi_of_two_le hb x k; have hy := splitCount_hi_of_two_le hb y k
  rcases le_total (splitCount b x k) (splitCount b y k) with h0 | h0 <;>
    rcases le_total (splitCount b x (k + 1)) (splitCount b y (k + 1)) with h1 | h1
  · rw [max_eq_right h0, max_eq_right h1]; exact hy
  · rw [max_eq_right h0, max_eq_left h1]; omega
  · rw [max_eq_left h0, max_eq_right h1]; omega
  · rw [max_eq_left h0, max_eq_left h1]; exact hx

private lemma min_splitCount_lo {b t n : ℕ} (hb : 2 ≤ b) (x y : HyperPartition b t n) (k : ℕ) :
    min (splitCount b x k) (splitCount b y k) ≤
      n / b ^ k % b + b * min (splitCount b x (k + 1)) (splitCount b y (k + 1)) := by
  have hx := splitCount_lo_of_two_le hb x k; have hy := splitCount_lo_of_two_le hb y k
  rcases le_total (splitCount b x k) (splitCount b y k) with h0 | h0 <;>
    rcases le_total (splitCount b x (k + 1)) (splitCount b y (k + 1)) with h1 | h1
  · rw [min_eq_left h0, min_eq_left h1]; exact hx
  · rw [min_eq_left h0, min_eq_right h1]; omega
  · rw [min_eq_right h0, min_eq_left h1]; omega
  · rw [min_eq_right h0, min_eq_right h1]; exact hy

private lemma min_splitCount_hi {b t n : ℕ} (hb : 2 ≤ b) (x y : HyperPartition b t n) (k : ℕ) :
    n / b ^ k % b + b * min (splitCount b x (k + 1)) (splitCount b y (k + 1)) ≤
      t + min (splitCount b x k) (splitCount b y k) := by
  have hx := splitCount_hi_of_two_le hb x k; have hy := splitCount_hi_of_two_le hb y k
  rcases le_total (splitCount b x k) (splitCount b y k) with h0 | h0 <;>
    rcases le_total (splitCount b x (k + 1)) (splitCount b y (k + 1)) with h1 | h1
  · rw [min_eq_left h0, min_eq_left h1]; exact hx
  · rw [min_eq_left h0, min_eq_right h1]; have := Nat.mul_le_mul_left b h1; omega
  · rw [min_eq_right h0, min_eq_left h1]; have := Nat.mul_le_mul_left b h1; omega
  · rw [min_eq_right h0, min_eq_right h1]; exact hy

/-- Computable binary join of two hyper `(b, t)`-ary partitions (`2 ≤ b`), constructed from the
pointwise maximum of their cumulative `b`-ary split counts. -/
def supHyper {b t n : ℕ} (hb : 2 ≤ b) (x y : HyperPartition b t n) : HyperPartition b t n :=
  ofSplitCount hb (fun r ↦ max (splitCount b x r) (splitCount b y r)) (by simp)
    (by intro r hr; rw [splitCount_eq_zero_of_gt hb x hr, splitCount_eq_zero_of_gt hb y hr]; simp)
    (by intro k _; exact max_splitCount_lo hb x y k)
    (by intro k _; exact max_splitCount_hi hb x y k)

/-- Computable binary meet of two hyper `(b, t)`-ary partitions (`2 ≤ b`), constructed from the
pointwise minimum of their cumulative `b`-ary split counts. -/
def infHyper {b t n : ℕ} (hb : 2 ≤ b) (x y : HyperPartition b t n) : HyperPartition b t n :=
  ofSplitCount hb (fun r ↦ min (splitCount b x r) (splitCount b y r)) (by simp)
    (by intro r hr; rw [splitCount_eq_zero_of_gt hb x hr, splitCount_eq_zero_of_gt hb y hr]; simp)
    (by intro k _; exact min_splitCount_lo hb x y k)
    (by intro k _; exact min_splitCount_hi hb x y k)

/-- Cumulative `b`-ary split count of `supHyper hb x y` equals the pointwise maximum of the split
counts of `x` and `y`. -/
@[simp, grind =]
theorem splitCount_supHyper {b t n : ℕ} (hb : 2 ≤ b) (x y : HyperPartition b t n) (r : ℕ) :
    splitCount b (supHyper hb x y) r = max (splitCount b x r) (splitCount b y r) :=
  congrFun (splitCount_ofSplitCount hb _ _ _ _ _) r

/-- Cumulative `b`-ary split count of `infHyper hb x y` equals the pointwise minimum of the split
counts of `x` and `y`. -/
@[simp, grind =]
theorem splitCount_infHyper {b t n : ℕ} (hb : 2 ≤ b) (x y : HyperPartition b t n) (r : ℕ) :
    splitCount b (infHyper hb x y) r = min (splitCount b x r) (splitCount b y r) :=
  congrFun (splitCount_ofSplitCount hb _ _ _ _ _) r

/-- For `2 ≤ b` and `b ≤ t`, `supHyper hb x y` is the least upper bound of `{x, y}` in
`HyperPartition b t n`. -/
theorem isLUB_supHyper {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) (x y : HyperPartition b t n) :
    IsLUB {x, y} (supHyper hb x y) := by
  refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hz with rfl | hzy
    · exact (le_iff_forall_splitCount_le hb ht).mpr fun _ ↦ by simp
    · obtain rfl := Set.mem_singleton_iff.mp hzy
      exact (le_iff_forall_splitCount_le hb ht).mpr fun _ ↦ by simp
  · have hxw := (le_iff_forall_splitCount_le hb ht).mp (hw (Set.mem_insert x {y}))
    have hyw := (le_iff_forall_splitCount_le hb ht).mp (hw (Set.mem_insert_of_mem x rfl))
    exact (le_iff_forall_splitCount_le hb ht).mpr fun r ↦ by
      rw [splitCount_supHyper]; exact max_le (hxw r) (hyw r)

/-- For `2 ≤ b` and `b ≤ t`, `infHyper hb x y` is the greatest lower bound of `{x, y}` in
`HyperPartition b t n`. -/
theorem isGLB_infHyper {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) (x y : HyperPartition b t n) :
    IsGLB {x, y} (infHyper hb x y) := by
  refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩
  · rcases Set.mem_insert_iff.mp hz with rfl | hzy
    · exact (le_iff_forall_splitCount_le hb ht).mpr fun _ ↦ by simp
    · obtain rfl := Set.mem_singleton_iff.mp hzy
      exact (le_iff_forall_splitCount_le hb ht).mpr fun _ ↦ by simp
  · have hwx := (le_iff_forall_splitCount_le hb ht).mp (hw (Set.mem_insert x {y}))
    have hwy := (le_iff_forall_splitCount_le hb ht).mp (hw (Set.mem_insert_of_mem x rfl))
    exact (le_iff_forall_splitCount_le hb ht).mpr fun r ↦ by
      rw [splitCount_infHyper]; exact le_min (hwx r) (hwy r)

/-- Coordinate characterization of covering relations in `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`):
`x ⋖ y` holds if and only if `splitCount b y` increments `splitCount b x` by `1` at a single index
`k` with `1 ≤ k ≤ n` and agrees with `splitCount b x` everywhere else. -/
theorem covBy_iff_exists_splitCount_eq_ite {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {x y : HyperPartition b t n} :
    x ⋖ y ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧
      ∀ r : ℕ, splitCount b y r = if r = k then splitCount b x k + 1 else splitCount b x r := by
  constructor
  · intro hcov
    obtain ⟨k, hk1, hk_mem, hk_mult, rfl⟩ := (covBy_iff_exists_elementarySplit hb ht).mp hcov
    have hkn : k ≤ n := by
      by_contra hgt
      have hz := splitCount_eq_zero_of_gt (r := k) hb (elementarySplit hb hk1 hk_mem hk_mult)
        (by omega)
      rw [splitCount_elementarySplit hb hk1 hk_mem hk_mult k] at hz
      simp only [↓reduceIte] at hz; omega
    exact ⟨k, hk1, hkn, splitCount_elementarySplit hb hk1 hk_mem hk_mult⟩
  · rintro ⟨k, _, hkn, hsc⟩
    refine (covBy_iff_le_and_rank_eq_succ hb ht).mpr ⟨?_, ?_⟩
    · refine (le_iff_forall_splitCount_le hb ht).mpr fun r ↦ ?_
      rw [hsc r]; split_ifs with hrk <;> [subst hrk; skip] <;> omega
    · have hk_mem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [rank_def, rank_def, ← Finset.add_sum_erase _ _ hk_mem,
        ← Finset.add_sum_erase (Finset.range (n + 1)) (splitCount b x) hk_mem]
      have herase : ∑ r ∈ (Finset.range (n + 1)).erase k, splitCount b y r =
          ∑ r ∈ (Finset.range (n + 1)).erase k, splitCount b x r :=
        Finset.sum_congr rfl fun r hr ↦ by
          rw [hsc r]; simp only [(Finset.mem_erase.mp hr).1, ↓reduceIte]
      have hyk : splitCount b y k = splitCount b x k + 1 := by rw [hsc k]; simp only [↓reduceIte]
      rw [herase, hyk]; omega

/-- Local diamond cover-join property on `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`): any two
distinct partitions `μ ≠ μ'` covering a common partition `lam` admit a least upper bound `ν` that
covers both `μ` and `μ'`. -/
theorem exists_isLUB_and_covBy_of_covBy_covBy {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {lam μ μ' : HyperPartition b t n} (hμ : lam ⋖ μ) (hμ' : lam ⋖ μ') (hne : μ ≠ μ') :
    ∃ ν : HyperPartition b t n, IsLUB {μ, μ'} ν ∧ μ ⋖ ν ∧ μ' ⋖ ν := by
  obtain ⟨k, hk1, hkn, hk_eq⟩ := (covBy_iff_exists_splitCount_eq_ite hb ht).mp hμ
  obtain ⟨j, hj1, hjn, hj_eq⟩ := (covBy_iff_exists_splitCount_eq_ite hb ht).mp hμ'
  have hkj : k ≠ j := fun heq ↦ hne <| splitCount_injective hb <| funext fun r ↦ by
    subst heq; rw [hk_eq r, hj_eq r]
  refine ⟨supHyper hb μ μ', isLUB_supHyper hb ht μ μ', ?_, ?_⟩
  · refine (covBy_iff_exists_splitCount_eq_ite hb ht).mpr ⟨j, hj1, hjn, fun r ↦ ?_⟩
    rw [splitCount_supHyper, hk_eq r, hj_eq r, hk_eq j]
    simp only [max_def]; split_ifs <;> simp_all only <;> omega
  · refine (covBy_iff_exists_splitCount_eq_ite hb ht).mpr ⟨k, hk1, hkn, fun r ↦ ?_⟩
    rw [splitCount_supHyper, hk_eq r, hj_eq r, hj_eq k]
    simp only [max_def]; split_ifs <;> simp_all only <;> omega

/-- Unrestricted upper cover-join property on `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`): any two
partitions `μ` and `μ'` covering a common partition `lam` admit a least upper bound. -/
theorem exists_isLUB_of_covBy_covBy {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {lam μ μ' : HyperPartition b t n} (hμ : lam ⋖ μ) (hμ' : lam ⋖ μ') :
    ∃ ν : HyperPartition b t n, IsLUB {μ, μ'} ν := by
  by_cases hne : μ = μ'
  · subst hne; exact ⟨μ, by simpa only [Set.pair_eq_singleton] using isLUB_singleton (a := μ)⟩
  · obtain ⟨ν, hν, _, _⟩ := exists_isLUB_and_covBy_of_covBy_covBy hb ht hμ hμ' hne; exact ⟨ν, hν⟩

/-- Lattice structure on `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`) obtained directly from the
finite Björner–Edelman–Ziegler lattice criterion applied to `exists_isLUB_of_covBy_covBy`. -/
@[instance_reducible]
noncomputable def hyperPartitionLatticeOfBEZ {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) :
    Lattice (HyperPartition b t n) :=
  let _ : Fact (2 ≤ b) := ⟨hb⟩; let _ : Fact (b ≤ t) := ⟨ht⟩
  bjornerEdelmanZieglerLatticeOfFinite fun {_ _ _} hx hy ↦ exists_isLUB_of_covBy_covBy hb ht hx hy

private lemma subsingleton_hyperPartition_of_not_valid {b t n : ℕ} (h : ¬ (2 ≤ b ∧ b ≤ t)) :
    Subsingleton (HyperPartition b t n) := by
  by_cases hb : 2 ≤ b
  · exact subsingleton_hyperPartition_of_lt hb (by omega)
  · exact subsingleton_hyperPartition_of_lt_two (by omega)

/-- Global computable `Lattice` instance on `HyperPartition b t n` extending the refinement
`PartialOrder` for all parameters `b, t, n : ℕ`. -/
instance HyperPartition.instLattice {b t n : ℕ} : Lattice (HyperPartition b t n) :=
  { toSemilatticeSup :=
      { toPartialOrder := HyperPartition.instPartialOrder b t n
        sup := if h : 2 ≤ b ∧ b ≤ t then supHyper h.1 else fun x _ ↦ x
        le_sup_left := fun x y ↦ by
          split_ifs with h <;> [exact (isLUB_supHyper h.1 h.2 x y).1 (Set.mem_insert x {y});
            exact le_rfl]
        le_sup_right := fun x y ↦ by
          split_ifs with h <;> [exact (isLUB_supHyper h.1 h.2 x y).1 (Set.mem_insert_of_mem x rfl);
            exact ((subsingleton_hyperPartition_of_not_valid h).elim y x).le]
        sup_le := fun x y z hxz hyz ↦ by
          split_ifs with h
          · refine (isLUB_supHyper h.1 h.2 x y).2 fun w hw ↦ ?_
            rcases Set.mem_insert_iff.mp hw with rfl | hwy
            · exact hxz
            · rw [Set.mem_singleton_iff.mp hwy]; exact hyz
          · exact hxz }
    inf := if h : 2 ≤ b ∧ b ≤ t then infHyper h.1 else fun x _ ↦ x
    inf_le_left := fun x y ↦ by
      split_ifs with h <;> [exact (isGLB_infHyper h.1 h.2 x y).1 (Set.mem_insert x {y});
        exact le_rfl]
    inf_le_right := fun x y ↦ by
      split_ifs with h <;> [exact (isGLB_infHyper h.1 h.2 x y).1 (Set.mem_insert_of_mem x rfl);
        exact ((subsingleton_hyperPartition_of_not_valid h).elim x y).le]
    le_inf := fun x y z hxy hxz ↦ by
      split_ifs with h
      · refine (isGLB_infHyper h.1 h.2 y z).2 fun w hw ↦ ?_
        rcases Set.mem_insert_iff.mp hw with rfl | hwz
        · exact hxy
        · rw [Set.mem_singleton_iff.mp hwz]; exact hxz
      · exact ((subsingleton_hyperPartition_of_not_valid h).elim x y).le }

/-- The underlying `PartialOrder` of `HyperPartition.instLattice` is definitionally
`HyperPartition.instPartialOrder`. -/
@[simp]
theorem HyperPartition.instLattice_toPartialOrder (b t n : ℕ) :
    (HyperPartition.instLattice (b := b) (t := t) (n := n)).toPartialOrder =
      HyperPartition.instPartialOrder b t n := rfl

/-- Agreement between the Björner–Edelman–Ziegler lattice structure `hyperPartitionLatticeOfBEZ`
and the computable global instance `HyperPartition.instLattice` when `2 ≤ b` and `b ≤ t`. -/
theorem hyperPartitionLatticeOfBEZ_eq_instLattice {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) :
    hyperPartitionLatticeOfBEZ (n := n) hb ht = HyperPartition.instLattice :=
  Lattice.ext fun _ _ ↦ Iff.rfl

/-- Coordinate formula for the join `x ⊔ y` in `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`). -/
@[simp, grind =]
theorem splitCount_sup {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    (x y : HyperPartition b t n) (r : ℕ) :
    splitCount b (x ⊔ y) r = max (splitCount b x r) (splitCount b y r) := by
  have hsup : x ⊔ y = supHyper hb x y := by
    change (if h : 2 ≤ b ∧ b ≤ t then supHyper h.1 else fun x _ ↦ x) x y = supHyper hb x y
    split_ifs with h <;> [rfl; exact absurd ⟨hb, ht⟩ h]
  rw [hsup, splitCount_supHyper]

/-- Coordinate formula for the meet `x ⊓ y` in `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`). -/
@[simp, grind =]
theorem splitCount_inf {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    (x y : HyperPartition b t n) (r : ℕ) :
    splitCount b (x ⊓ y) r = min (splitCount b x r) (splitCount b y r) := by
  have hinf : x ⊓ y = infHyper hb x y := by
    change (if h : 2 ≤ b ∧ b ≤ t then infHyper h.1 else fun x _ ↦ x) x y = infHyper hb x y
    split_ifs with h <;> [rfl; exact absurd ⟨hb, ht⟩ h]
  rw [hinf, splitCount_infHyper]

/-! ### 3. Modularity, Forbidden Sublattice Avoidance, and Distributivity -/

/-- Upper-semimodular covering implication on `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`): if `μ` and
`μ'` both cover their meet `μ ⊓ μ'`, then their join `μ ⊔ μ'` covers both `μ` and `μ'`. -/
theorem covBy_sup_of_inf_covBy_hyperPartition {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {μ μ' : HyperPartition b t n} (hμ : μ ⊓ μ' ⋖ μ) (hμ' : μ ⊓ μ' ⋖ μ') :
    μ ⋖ μ ⊔ μ' ∧ μ' ⋖ μ ⊔ μ' := by
  have hne : μ ≠ μ' := fun heq ↦ by subst heq; rw [inf_idem] at hμ; exact hμ.ne rfl
  obtain ⟨ν, hν_lub, hμν, hμ'ν⟩ := exists_isLUB_and_covBy_of_covBy_covBy hb ht hμ hμ' hne
  obtain rfl : ν = μ ⊔ μ' := hν_lub.unique isLUB_pair
  exact ⟨hμν, hμ'ν⟩

private lemma inf_covBy_left_of_covBy_sup {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {μ μ' : HyperPartition b t n} (hμ : μ ⋖ μ ⊔ μ') (hμ' : μ' ⋖ μ ⊔ μ') :
    μ ⊓ μ' ⋖ μ := by
  have hne : μ ≠ μ' := fun heq ↦ by subst heq; rw [sup_idem] at hμ; exact hμ.ne rfl
  obtain ⟨k, _, _, hk_eq⟩ := (covBy_iff_exists_splitCount_eq_ite hb ht).mp hμ
  obtain ⟨j, hj1, hjn, hj_eq⟩ := (covBy_iff_exists_splitCount_eq_ite hb ht).mp hμ'
  have hkj : k ≠ j := fun heq ↦ hne <| splitCount_injective hb <| funext fun r ↦ by
    subst heq; have h1 := hk_eq r; have h2 := hj_eq r
    by_cases hrk : r = k
    · subst hrk; simp only [↓reduceIte] at h1 h2; omega
    · simp only [hrk, ↓reduceIte] at h1 h2; omega
  refine (covBy_iff_exists_splitCount_eq_ite hb ht).mpr ⟨j, hj1, hjn, fun r ↦ ?_⟩
  rw [splitCount_inf hb ht, splitCount_inf hb ht]
  by_cases hrj : r = j
  · subst hrj; have h1 := hk_eq r; have h2 := hj_eq r
    simp only [hkj.symm, ↓reduceIte, min_def] at h1 h2 ⊢; split_ifs <;> omega
  · simp only [hrj, ↓reduceIte, min_def]
    by_cases hrk : r = k
    · subst hrk; have h1 := hk_eq r; have h2 := hj_eq r
      simp only [hkj, ↓reduceIte] at h1 h2; split_ifs <;> omega
    · have h1 := hk_eq r; have h2 := hj_eq r
      simp only [hrk, hrj, ↓reduceIte] at h1 h2; split_ifs <;> omega

/-- Lower-semimodular covering implication on `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`): if `μ ⊔ μ'`
covers both `μ` and `μ'`, then `μ` and `μ'` both cover their meet `μ ⊓ μ'`. -/
theorem inf_covBy_of_covBy_sup_hyperPartition {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {μ μ' : HyperPartition b t n} (hμ : μ ⋖ μ ⊔ μ') (hμ' : μ' ⋖ μ ⊔ μ') :
    μ ⊓ μ' ⋖ μ ∧ μ ⊓ μ' ⋖ μ' :=
  ⟨inf_covBy_left_of_covBy_sup hb ht hμ hμ',
    inf_comm μ μ' ▸ inf_covBy_left_of_covBy_sup hb ht (sup_comm μ μ' ▸ hμ') (sup_comm μ μ' ▸ hμ)⟩

private lemma grade_nat_eq_rank_aux {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) :
    ∀ (d : ℕ) {y x : HyperPartition b t n}, y ≤ x → rank b x - rank b y = d →
      @grade ℕ _ _ _ (@HyperPartition.instGradeOrderNat b t n ⟨hb⟩ ⟨ht⟩) x =
        @grade ℕ _ _ _ (@HyperPartition.instGradeOrderNat b t n ⟨hb⟩ ⟨ht⟩) y + d
  | 0, y, x, hle, hd => by
    let _ : Fact (2 ≤ b) := ⟨hb⟩; let _ : Fact (b ≤ t) := ⟨ht⟩
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp only [add_zero]
    · have := rank_strictMono hb ht hlt; omega
  | d + 1, y, x, hle, hd => by
    let _ : Fact (2 ≤ b) := ⟨hb⟩; let _ : Fact (b ≤ t) := ⟨ht⟩
    have hsc_le := (le_iff_forall_splitCount_le hb ht).mp hle
    have hlt_sc : ∃ r, splitCount b y r < splitCount b x r := by
      by_contra hno; push Not at hno
      have heq : y = x := splitCount_injective hb (funext fun r ↦ le_antisymm (hsc_le r) (hno r))
      subst heq; omega
    obtain ⟨k, hk1, hk_lt, hk_mem, hk_mult⟩ := exists_elementarySplit_step hb ht hsc_le hlt_sc
    let y' := elementarySplit hb hk1 hk_mem hk_mult
    have hcov : y ⋖ y' :=
      (covBy_iff_exists_elementarySplit hb ht).mpr ⟨k, hk1, hk_mem, hk_mult, rfl⟩
    have hy'x : y' ≤ x := (le_iff_forall_splitCount_le hb ht).mpr fun r ↦ by
      rw [splitCount_elementarySplit hb hk1 hk_mem hk_mult r]
      split_ifs with hrk; · subst hrk; omega
      · exact hsc_le r
    have hrk_y' : rank b y' = rank b y + 1 := rank_elementarySplit hb hk1 hk_mem hk_mult
    have hgy' : grade ℕ y' = grade ℕ y + 1 :=
      (Order.succ_eq_iff_covBy.mpr (hcov.grade ℕ)).symm
    have ih := grade_nat_eq_rank_aux hb ht d hy'x (by omega)
    change grade ℕ x = grade ℕ y' + d at ih
    change grade ℕ x = grade ℕ y + (d + 1); omega

private lemma grade_nat_eq_rank {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    (x : HyperPartition b t n) :
    @grade ℕ _ _ _ (@HyperPartition.instGradeOrderNat b t n ⟨hb⟩ ⟨ht⟩) x = rank b x := by
  let _ : Fact (2 ≤ b) := ⟨hb⟩; let _ : Fact (b ≤ t) := ⟨ht⟩
  have hmin : IsMin (baseRepr (n := n) hb ht) := fun z _ ↦ baseRepr_le hb ht z
  have hg0 : grade ℕ (baseRepr (n := n) hb ht) = 0 :=
    le_antisymm (hmin.grade ℕ (Nat.zero_le _)) (by omega)
  have hstep := grade_nat_eq_rank_aux hb ht (rank b x - rank b (baseRepr (n := n) hb ht))
    (baseRepr_le hb ht x) rfl
  change grade ℕ x = grade ℕ (baseRepr (n := n) hb ht) + _ at hstep
  rw [hg0, rank_baseRepr, Nat.sub_zero, zero_add] at hstep; exact hstep

/-- Modular rank-additivity identity on `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`), deduced from
Stanley's semimodular and supermodular rank theorems. -/
theorem rank_add_rank_eq_rank_inf_add_rank_sup {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    (x y : HyperPartition b t n) :
    rank b x + rank b y = rank b (x ⊓ y) + rank b (x ⊔ y) := by
  let _ : Fact (2 ≤ b) := ⟨hb⟩; let _ : Fact (b ≤ t) := ⟨ht⟩
  have hsub := stanley_semimodular_of_covBy_sup
    (fun u v hu hv ↦ covBy_sup_of_inf_covBy_hyperPartition hb ht hu hv) x y
  have hsup := stanley_supermodular_of_inf_covBy
    (fun u v hu hv ↦ inf_covBy_of_covBy_sup_hyperPartition hb ht hu hv) x y
  change @grade ℕ _ _ _ (@HyperPartition.instGradeOrderNat b t n ⟨hb⟩ ⟨ht⟩) (x ⊓ y) +
    @grade ℕ _ _ _ (@HyperPartition.instGradeOrderNat b t n ⟨hb⟩ ⟨ht⟩) (x ⊔ y) ≤ _ at hsub
  change _ ≤ @grade ℕ _ _ _ (@HyperPartition.instGradeOrderNat b t n ⟨hb⟩ ⟨ht⟩) (x ⊓ y) +
    @grade ℕ _ _ _ (@HyperPartition.instGradeOrderNat b t n ⟨hb⟩ ⟨ht⟩) (x ⊔ y) at hsup
  rw [grade_nat_eq_rank hb ht, grade_nat_eq_rank hb ht, grade_nat_eq_rank hb ht,
    grade_nat_eq_rank hb ht] at hsub hsup; omega

/-- For `2 ≤ b` and `b ≤ t`, `HyperPartition b t n` is a modular lattice. -/
theorem hyperPartition_isModularLattice {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) :
    IsModularLattice (HyperPartition b t n) := by
  let _ : Fact (2 ≤ b) := ⟨hb⟩; let _ : Fact (b ≤ t) := ⟨ht⟩
  refine stanley_modular_iff_grade_add.mpr fun x y ↦ ?_
  change @grade ℕ _ _ _ (@HyperPartition.instGradeOrderNat b t n ⟨hb⟩ ⟨ht⟩) x +
    @grade ℕ _ _ _ (@HyperPartition.instGradeOrderNat b t n ⟨hb⟩ ⟨ht⟩) y =
    @grade ℕ _ _ _ (@HyperPartition.instGradeOrderNat b t n ⟨hb⟩ ⟨ht⟩) (x ⊓ y) +
    @grade ℕ _ _ _ (@HyperPartition.instGradeOrderNat b t n ⟨hb⟩ ⟨ht⟩) (x ⊔ y)
  rw [grade_nat_eq_rank hb ht, grade_nat_eq_rank hb ht, grade_nat_eq_rank hb ht,
    grade_nat_eq_rank hb ht]
  exact rank_add_rank_eq_rank_inf_add_rank_sup hb ht x y

/-- Pentagon $N_5$-avoidance for `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`): no sublattice of
`HyperPartition b t n` is order-isomorphic to `PentagonN5`. -/
theorem hyperPartition_no_pentagonN5 {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    (K : Sublattice (HyperPartition b t n)) :
    IsEmpty (K ≃o PentagonN5) :=
  gratzer_isModularLattice_iff.mp (hyperPartition_isModularLattice hb ht) K

/-- If `μ₀, μ₁, μ₂` are three pairwise distinct partitions covering `lam` in `HyperPartition b t n`
(`2 ≤ b`, `b ≤ t`), then their join `μ₀ ⊔ μ₁ ⊔ μ₂` has rank `rank b lam + 3`. -/
theorem rank_sup_of_three_covBy {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {lam μ₀ μ₁ μ₂ : HyperPartition b t n}
    (hcov₀ : lam ⋖ μ₀) (hcov₁ : lam ⋖ μ₁) (hcov₂ : lam ⋖ μ₂)
    (hne₀₁ : μ₀ ≠ μ₁) (hne₀₂ : μ₀ ≠ μ₂) (hne₁₂ : μ₁ ≠ μ₂) :
    rank b (μ₀ ⊔ μ₁ ⊔ μ₂) = rank b lam + 3 := by
  obtain ⟨k₀, _, _, hk₀_eq⟩ := (covBy_iff_exists_splitCount_eq_ite hb ht).mp hcov₀
  obtain ⟨k₁, _, _, hk₁_eq⟩ := (covBy_iff_exists_splitCount_eq_ite hb ht).mp hcov₁
  obtain ⟨k₂, _, _, hk₂_eq⟩ := (covBy_iff_exists_splitCount_eq_ite hb ht).mp hcov₂
  have h01 : k₀ ≠ k₁ := fun e ↦ hne₀₁ <| splitCount_injective hb <| funext fun r ↦ by
    subst e; rw [hk₀_eq r, hk₁_eq r]
  have h02 : k₀ ≠ k₂ := fun e ↦ hne₀₂ <| splitCount_injective hb <| funext fun r ↦ by
    subst e; rw [hk₀_eq r, hk₂_eq r]
  have h12 : k₁ ≠ k₂ := fun e ↦ hne₁₂ <| splitCount_injective hb <| funext fun r ↦ by
    subst e; rw [hk₁_eq r, hk₂_eq r]
  have hinf01 : μ₀ ⊓ μ₁ = lam := splitCount_injective hb <| funext fun r ↦ by
    rw [splitCount_inf hb ht, hk₀_eq r, hk₁_eq r]
    simp only [min_def]; split_ifs <;> simp_all only <;> omega
  have hinf012 : (μ₀ ⊔ μ₁) ⊓ μ₂ = lam := splitCount_injective hb <| funext fun r ↦ by
    rw [splitCount_inf hb ht, splitCount_sup hb ht, hk₀_eq r, hk₁_eq r, hk₂_eq r]
    simp only [min_def, max_def]; split_ifs <;> simp_all only <;> omega
  have hr₀ := ((covBy_iff_le_and_rank_eq_succ hb ht).mp hcov₀).2
  have hr₁ := ((covBy_iff_le_and_rank_eq_succ hb ht).mp hcov₁).2
  have hr₂ := ((covBy_iff_le_and_rank_eq_succ hb ht).mp hcov₂).2
  have hmod1 := rank_add_rank_eq_rank_inf_add_rank_sup hb ht μ₀ μ₁
  have hmod2 := rank_add_rank_eq_rank_inf_add_rank_sup hb ht (μ₀ ⊔ μ₁) μ₂
  rw [hinf01] at hmod1; rw [hinf012] at hmod2; omega

/-- Cover-level non-$M_3$ obstruction in `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`): the join
`μ₀ ⊔ μ₁ ⊔ μ₂` of three pairwise distinct covers of `lam` never covers `μ₀`. -/
theorem not_covBy_sup_of_three_covBy {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {lam μ₀ μ₁ μ₂ : HyperPartition b t n}
    (hcov₀ : lam ⋖ μ₀) (hcov₁ : lam ⋖ μ₁) (hcov₂ : lam ⋖ μ₂)
    (hne₀₁ : μ₀ ≠ μ₁) (hne₀₂ : μ₀ ≠ μ₂) (hne₁₂ : μ₁ ≠ μ₂) :
    ¬ (μ₀ ⋖ μ₀ ⊔ μ₁ ⊔ μ₂) := fun hcov ↦ by
  have hr_sup := rank_sup_of_three_covBy hb ht hcov₀ hcov₁ hcov₂ hne₀₁ hne₀₂ hne₁₂
  have hr₀ := ((covBy_iff_le_and_rank_eq_succ hb ht).mp hcov₀).2
  have hr_cov := ((covBy_iff_le_and_rank_eq_succ hb ht).mp hcov).2
  omega

private lemma inf_eq_bot_of_covBy_covBy_ne {L : Type*} [Lattice L] {lam u v : L}
    (hu : lam ⋖ u) (hv : lam ⋖ v) (hne : u ≠ v) : u ⊓ v = lam := by
  rcases hu.eq_or_eq (le_inf hu.le hv.le) inf_le_left with heq | heq
  · exact heq
  · rcases hv.eq_or_eq hu.le (inf_eq_left.mp heq) with h1 | h2
    · exact absurd h1 hu.ne'
    · exact absurd h2 hne

private lemma sup_eq_top_of_covBy_covBy_ne {L : Type*} [Lattice L] {u v top : L}
    (hu : u ⋖ top) (hv : v ⋖ top) (hne : u ≠ v) : u ⊔ v = top :=
  inf_eq_bot_of_covBy_covBy_ne (L := Lᵒᵈ) hu.toDual hv.toDual hne

/-- Diamond $M_3$-avoidance for `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`): no sublattice of
`HyperPartition b t n` is order-isomorphic to `DiamondM3`. -/
theorem hyperPartition_no_diamondM3 {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    (K : Sublattice (HyperPartition b t n)) :
    IsEmpty (K ≃o DiamondM3) := ⟨fun e ↦ by
  let x₀ : HyperPartition b t n := e.symm DiamondM3.bot
  let a₁ : HyperPartition b t n := e.symm DiamondM3.a
  let a₂ : HyperPartition b t n := e.symm DiamondM3.b
  let a₃ : HyperPartition b t n := e.symm DiamondM3.c
  let x₁ : HyperPartition b t n := e.symm DiamondM3.top
  have hlt : x₀ < a₁ := Subtype.coe_lt_coe.mpr (e.symm.lt_iff_lt.mpr diamondM3_bot_covBy_a.lt)
  have hle_sc := (le_iff_forall_splitCount_le hb ht).mp hlt.le
  obtain ⟨r, hr⟩ : ∃ r, splitCount b x₀ r < splitCount b a₁ r := by
    by_contra hno; push Not at hno
    exact hlt.ne (splitCount_injective hb (funext fun r ↦ le_antisymm (hle_sc r) (hno r)))
  have h_inf12 : a₁ ⊓ a₂ = x₀ := by
    have h := congrArg Subtype.val (e.symm.map_inf DiamondM3.a DiamondM3.b).symm
    rw [inf_eq_bot_of_covBy_covBy_ne diamondM3_bot_covBy_a diamondM3_bot_covBy_b (by decide),
      Sublattice.coe_inf] at h; exact h
  have h_inf13 : a₁ ⊓ a₃ = x₀ := by
    have h := congrArg Subtype.val (e.symm.map_inf DiamondM3.a DiamondM3.c).symm
    rw [inf_eq_bot_of_covBy_covBy_ne diamondM3_bot_covBy_a diamondM3_bot_covBy_c (by decide),
      Sublattice.coe_inf] at h; exact h
  have h_sup12 : a₁ ⊔ a₂ = x₁ := by
    have h := congrArg Subtype.val (e.symm.map_sup DiamondM3.a DiamondM3.b).symm
    rw [sup_eq_top_of_covBy_covBy_ne diamondM3_a_covBy_top diamondM3_b_covBy_top (by decide),
      Sublattice.coe_sup] at h; exact h
  have h_sup23 : a₂ ⊔ a₃ = x₁ := by
    have h := congrArg Subtype.val (e.symm.map_sup DiamondM3.b DiamondM3.c).symm
    rw [sup_eq_top_of_covBy_covBy_ne diamondM3_b_covBy_top diamondM3_c_covBy_top (by decide),
      Sublattice.coe_sup] at h; exact h
  have hi12 := splitCount_inf hb ht a₁ a₂ r ▸ congrArg (fun z ↦ splitCount b z r) h_inf12
  have hi13 := splitCount_inf hb ht a₁ a₃ r ▸ congrArg (fun z ↦ splitCount b z r) h_inf13
  have hs12 := splitCount_sup hb ht a₁ a₂ r ▸ congrArg (fun z ↦ splitCount b z r) h_sup12
  have hs23 := splitCount_sup hb ht a₂ a₃ r ▸ congrArg (fun z ↦ splitCount b z r) h_sup23
  simp only [min_def, max_def] at hi12 hi13 hs12 hs23
  split_ifs at hi12 hi13 hs12 hs23 <;> omega⟩

/-- For `2 ≤ b` and `b ≤ t`, `HyperPartition b t n` is a distributive lattice, proved via Grätzer's
forbidden-sublattice theorem from $M_3$-avoidance and $N_5$-avoidance. -/
theorem hyperPartition_isDistribLattice {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) :
    IsDistribLattice (HyperPartition b t n) :=
  gratzer_isDistribLattice_iff.mpr
    ⟨hyperPartition_no_diamondM3 hb ht, hyperPartition_no_pentagonN5 hb ht⟩

/-- Unrestricted distributivity of `HyperPartition b t n` for all `b, t, n : ℕ`. -/
theorem hyperPartition_isDistribLattice_all (b t n : ℕ) :
    IsDistribLattice (HyperPartition b t n) := by
  by_cases h : 2 ≤ b ∧ b ≤ t
  · exact hyperPartition_isDistribLattice h.1 h.2
  · exact ⟨fun _ _ _ ↦ ((subsingleton_hyperPartition_of_not_valid (n := n) h).elim _ _).le⟩

/-- Global computable `DistribLattice` instance on `HyperPartition b t n` for all `b, t, n : ℕ`. -/
instance HyperPartition.instDistribLattice {b t n : ℕ} :
    DistribLattice (HyperPartition b t n) :=
  distribLatticeOfIsDistribLattice (hyperPartition_isDistribLattice_all b t n)

/-- The underlying `Lattice` of `HyperPartition.instDistribLattice` is definitionally
`HyperPartition.instLattice`. -/
@[simp]
theorem HyperPartition.instDistribLattice_toLattice (b t n : ℕ) :
    (HyperPartition.instDistribLattice (b := b) (t := t) (n := n)).toLattice =
      HyperPartition.instLattice := rfl

/-! ### 4. Boolean Cube $B_3$ Interval Isomorphism for Three Distinct Covers -/

/-- Order isomorphism between the closed interval `[lam, μ₀ ⊔ μ₁ ⊔ μ₂]` generated by three pairwise
distinct covers `μ₀, μ₁, μ₂` of `lam` in `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`) and the Boolean
cube `Finset (Fin 3)` ($B_3$). -/
def iccThreeCoversOrderIsoFinsetFinThree {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {lam μ₀ μ₁ μ₂ : HyperPartition b t n}
    (hcov₀ : lam ⋖ μ₀) (hcov₁ : lam ⋖ μ₁) (hcov₂ : lam ⋖ μ₂)
    (hne₀₁ : μ₀ ≠ μ₁) (hne₀₂ : μ₀ ≠ μ₂) (hne₁₂ : μ₁ ≠ μ₂) :
    Set.Icc lam (μ₀ ⊔ μ₁ ⊔ μ₂) ≃o Finset (Fin 3) where
  toFun z := Finset.univ.filter fun i : Fin 3 ↦
    (if i = 0 then μ₀ else if i = 1 then μ₁ else μ₂) ⊓ z.1 =
      (if i = 0 then μ₀ else if i = 1 then μ₁ else μ₂)
  invFun S := ⟨(if (0 : Fin 3) ∈ S then μ₀ else lam) ⊔
      (if (1 : Fin 3) ∈ S then μ₁ else lam) ⊔
      (if (2 : Fin 3) ∈ S then μ₂ else lam), by
    refine ⟨le_trans ?_ (le_trans le_sup_left le_sup_left), sup_le (sup_le ?_ ?_) ?_⟩
    · split_ifs <;> [exact hcov₀.le; exact le_rfl]
    · split_ifs <;> [exact le_trans le_sup_left le_sup_left;
        exact le_trans hcov₀.le (le_trans le_sup_left le_sup_left)]
    · split_ifs <;> [exact le_trans le_sup_right le_sup_left;
        exact le_trans hcov₁.le (le_trans le_sup_right le_sup_left)]
    · split_ifs <;> [exact le_sup_right; exact le_trans hcov₂.le le_sup_right]⟩
  left_inv z := by
    have hdist := (hyperPartition_isDistribLattice (n := n) hb ht).inf_sup_left
    ext1
    have hz_eq : z.1 = (z.1 ⊓ μ₀) ⊔ (z.1 ⊓ μ₁) ⊔ (z.1 ⊓ μ₂) := by
      calc
        z.1 = z.1 ⊓ (μ₀ ⊔ μ₁ ⊔ μ₂) := (inf_eq_left.mpr z.2.2).symm
        _ = (z.1 ⊓ (μ₀ ⊔ μ₁)) ⊔ (z.1 ⊓ μ₂) := hdist z.1 (μ₀ ⊔ μ₁) μ₂
        _ = (z.1 ⊓ μ₀) ⊔ (z.1 ⊓ μ₁) ⊔ (z.1 ⊓ μ₂) := by rw [hdist z.1 μ₀ μ₁]
    have hterm : ∀ (u : HyperPartition b t n) (hc : lam ⋖ u) (i : Fin 3),
        (if i = 0 then μ₀ else if i = 1 then μ₁ else μ₂) = u →
        (if i ∈ Finset.univ.filter (fun j : Fin 3 ↦
            (if j = 0 then μ₀ else if j = 1 then μ₁ else μ₂) ⊓ z.1 =
              (if j = 0 then μ₀ else if j = 1 then μ₁ else μ₂)) then u else lam) =
          z.1 ⊓ u := by
      intro u hc i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi]
      rcases hc.eq_or_eq (le_inf z.2.1 hc.le) inf_le_right with h_lam | h_u
      · rw [h_lam, inf_comm, h_lam]; simp only [hc.ne, ↓reduceIte]
      · rw [h_u, inf_comm, h_u]; simp only [↓reduceIte]
    change (if (0 : Fin 3) ∈ _ then μ₀ else lam) ⊔ (if (1 : Fin 3) ∈ _ then μ₁ else lam) ⊔
        (if (2 : Fin 3) ∈ _ then μ₂ else lam) = z.1
    rw [hterm μ₀ hcov₀ 0 rfl, hterm μ₁ hcov₁ 1 rfl, hterm μ₂ hcov₂ 2 rfl, ← hz_eq]
  right_inv S := by
    have hdist := (hyperPartition_isDistribLattice (n := n) hb ht).inf_sup_left
    have hi01 := inf_eq_bot_of_covBy_covBy_ne hcov₀ hcov₁ hne₀₁
    have hi02 := inf_eq_bot_of_covBy_covBy_ne hcov₀ hcov₂ hne₀₂
    have hi12 := inf_eq_bot_of_covBy_covBy_ne hcov₁ hcov₂ hne₁₂
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases i
    · change μ₀ ⊓ ((if (0 : Fin 3) ∈ S then μ₀ else lam) ⊔
        (if (1 : Fin 3) ∈ S then μ₁ else lam) ⊔ (if (2 : Fin 3) ∈ S then μ₂ else lam)) = μ₀ ↔
        (0 : Fin 3) ∈ S
      rw [hdist, hdist]
      have h1 : μ₀ ⊓ (if (1 : Fin 3) ∈ S then μ₁ else lam) = lam := by
        split_ifs <;> [exact hi01; exact inf_eq_right.mpr hcov₀.le]
      have h2 : μ₀ ⊓ (if (2 : Fin 3) ∈ S then μ₂ else lam) = lam := by
        split_ifs <;> [exact hi02; exact inf_eq_right.mpr hcov₀.le]
      rw [h1, h2]; by_cases h0 : (0 : Fin 3) ∈ S
      · simp only [h0, ↓reduceIte, inf_idem, sup_of_le_left hcov₀.le]
      · simp only [h0, ↓reduceIte, inf_eq_right.mpr hcov₀.le, sup_idem, hcov₀.ne]
    · change μ₁ ⊓ ((if (0 : Fin 3) ∈ S then μ₀ else lam) ⊔
        (if (1 : Fin 3) ∈ S then μ₁ else lam) ⊔ (if (2 : Fin 3) ∈ S then μ₂ else lam)) = μ₁ ↔
        (1 : Fin 3) ∈ S
      rw [hdist, hdist]
      have h0 : μ₁ ⊓ (if (0 : Fin 3) ∈ S then μ₀ else lam) = lam := by
        split_ifs <;> [exact inf_comm μ₁ μ₀ ▸ hi01; exact inf_eq_right.mpr hcov₁.le]
      have h2 : μ₁ ⊓ (if (2 : Fin 3) ∈ S then μ₂ else lam) = lam := by
        split_ifs <;> [exact hi12; exact inf_eq_right.mpr hcov₁.le]
      rw [h0, h2]; by_cases h1 : (1 : Fin 3) ∈ S
      · simp only [h1, ↓reduceIte, inf_idem, sup_of_le_right hcov₁.le, sup_of_le_left hcov₁.le]
      · simp only [h1, ↓reduceIte, inf_eq_right.mpr hcov₁.le, sup_idem, hcov₁.ne]
    · change μ₂ ⊓ ((if (0 : Fin 3) ∈ S then μ₀ else lam) ⊔
        (if (1 : Fin 3) ∈ S then μ₁ else lam) ⊔ (if (2 : Fin 3) ∈ S then μ₂ else lam)) = μ₂ ↔
        (2 : Fin 3) ∈ S
      rw [hdist, hdist]
      have h0 : μ₂ ⊓ (if (0 : Fin 3) ∈ S then μ₀ else lam) = lam := by
        split_ifs <;> [exact inf_comm μ₂ μ₀ ▸ hi02; exact inf_eq_right.mpr hcov₂.le]
      have h1 : μ₂ ⊓ (if (1 : Fin 3) ∈ S then μ₁ else lam) = lam := by
        split_ifs <;> [exact inf_comm μ₂ μ₁ ▸ hi12; exact inf_eq_right.mpr hcov₂.le]
      rw [h0, h1, sup_idem]; by_cases h2 : (2 : Fin 3) ∈ S
      · simp only [h2, ↓reduceIte, inf_idem, sup_of_le_right hcov₂.le]
      · simp only [h2, ↓reduceIte, inf_eq_right.mpr hcov₂.le, sup_idem, hcov₂.ne]
  map_rel_iff' {z w} := by
    constructor
    · intro hsub
      dsimp only [Equiv.coe_fn_mk] at hsub
      have hdist := (hyperPartition_isDistribLattice (n := n) hb ht).inf_sup_left
      have hrec : ∀ x : Set.Icc lam (μ₀ ⊔ μ₁ ⊔ μ₂),
          x.1 = (x.1 ⊓ μ₀) ⊔ (x.1 ⊓ μ₁) ⊔ (x.1 ⊓ μ₂) := fun x ↦ by
        calc
          x.1 = x.1 ⊓ (μ₀ ⊔ μ₁ ⊔ μ₂) := (inf_eq_left.mpr x.2.2).symm
          _ = (x.1 ⊓ (μ₀ ⊔ μ₁)) ⊔ (x.1 ⊓ μ₂) := hdist x.1 (μ₀ ⊔ μ₁) μ₂
          _ = (x.1 ⊓ μ₀) ⊔ (x.1 ⊓ μ₁) ⊔ (x.1 ⊓ μ₂) := by rw [hdist x.1 μ₀ μ₁]
      have hcomp : ∀ (u : HyperPartition b t n) (hc : lam ⋖ u) (i : Fin 3),
          (if i = 0 then μ₀ else if i = 1 then μ₁ else μ₂) = u → z.1 ⊓ u ≤ w.1 ⊓ u := by
        intro u hc i hi
        rcases hc.eq_or_eq (le_inf z.2.1 hc.le) inf_le_right with hz_lam | hz_u
        · rw [hz_lam]; exact le_inf w.2.1 hc.le
        · have hi_z : i ∈ Finset.univ.filter (fun j : Fin 3 ↦
              (if j = 0 then μ₀ else if j = 1 then μ₁ else μ₂) ⊓ z.1 =
                (if j = 0 then μ₀ else if j = 1 then μ₁ else μ₂)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hi, inf_comm, hz_u]⟩
          have hi_w := (Finset.mem_filter.mp (hsub hi_z)).2
          rw [hi, inf_comm] at hi_w
          rw [hz_u, hi_w]
      change z.1 ≤ w.1
      rw [hrec z, hrec w]
      exact sup_le_sup (sup_le_sup (hcomp μ₀ hcov₀ 0 rfl) (hcomp μ₁ hcov₁ 1 rfl))
        (hcomp μ₂ hcov₂ 2 rfl)
    · intro hzw i hi
      have hmem := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        inf_eq_left.mpr ((inf_eq_left.mp hmem).trans hzw)⟩

/-- `iccThreeCoversOrderIsoFinsetFinThree.symm` sends `∅` to `lam`. -/
@[simp]
theorem iccThreeCoversOrderIsoFinsetFinThree_symm_empty {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {lam μ₀ μ₁ μ₂ : HyperPartition b t n} (hcov₀ : lam ⋖ μ₀) (hcov₁ : lam ⋖ μ₁) (hcov₂ : lam ⋖ μ₂)
    (hne₀₁ : μ₀ ≠ μ₁) (hne₀₂ : μ₀ ≠ μ₂) (hne₁₂ : μ₁ ≠ μ₂) :
    (iccThreeCoversOrderIsoFinsetFinThree hb ht hcov₀ hcov₁ hcov₂ hne₀₁ hne₀₂ hne₁₂).symm ∅ =
      ⟨lam, le_rfl, hcov₀.le.trans (le_sup_left.trans le_sup_left)⟩ := by
  ext1; change ((if (0 : Fin 3) ∈ (∅ : Finset (Fin 3)) then μ₀ else lam) ⊔
    (if (1 : Fin 3) ∈ (∅ : Finset (Fin 3)) then μ₁ else lam) ⊔
    (if (2 : Fin 3) ∈ (∅ : Finset (Fin 3)) then μ₂ else lam)) = lam
  simp only [Finset.notMem_empty, ↓reduceIte, sup_idem]

/-- `iccThreeCoversOrderIsoFinsetFinThree.symm` sends `{0}` to `μ₀`. -/
@[simp]
theorem iccThreeCoversOrderIsoFinsetFinThree_symm_singleton_zero
    {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) {lam μ₀ μ₁ μ₂ : HyperPartition b t n}
    (hcov₀ : lam ⋖ μ₀) (hcov₁ : lam ⋖ μ₁) (hcov₂ : lam ⋖ μ₂)
    (hne₀₁ : μ₀ ≠ μ₁) (hne₀₂ : μ₀ ≠ μ₂) (hne₁₂ : μ₁ ≠ μ₂) :
    (iccThreeCoversOrderIsoFinsetFinThree hb ht hcov₀ hcov₁ hcov₂ hne₀₁ hne₀₂ hne₁₂).symm {0} =
      ⟨μ₀, hcov₀.le, le_sup_left.trans le_sup_left⟩ := by
  ext1; let S : Finset (Fin 3) := {0}
  change ((if 0 ∈ S then μ₀ else lam) ⊔ (if 1 ∈ S then μ₁ else lam) ⊔
    (if 2 ∈ S then μ₂ else lam)) = μ₀
  simp only [S, Finset.mem_singleton, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, sup_of_le_left hcov₀.le]

/-- `iccThreeCoversOrderIsoFinsetFinThree.symm` sends `{1}` to `μ₁`. -/
@[simp]
theorem iccThreeCoversOrderIsoFinsetFinThree_symm_singleton_one
    {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) {lam μ₀ μ₁ μ₂ : HyperPartition b t n}
    (hcov₀ : lam ⋖ μ₀) (hcov₁ : lam ⋖ μ₁) (hcov₂ : lam ⋖ μ₂)
    (hne₀₁ : μ₀ ≠ μ₁) (hne₀₂ : μ₀ ≠ μ₂) (hne₁₂ : μ₁ ≠ μ₂) :
    (iccThreeCoversOrderIsoFinsetFinThree hb ht hcov₀ hcov₁ hcov₂ hne₀₁ hne₀₂ hne₁₂).symm {1} =
      ⟨μ₁, hcov₁.le, le_sup_right.trans le_sup_left⟩ := by
  ext1; let S : Finset (Fin 3) := {1}
  change ((if 0 ∈ S then μ₀ else lam) ⊔ (if 1 ∈ S then μ₁ else lam) ⊔
    (if 2 ∈ S then μ₂ else lam)) = μ₁
  simp only [S, Finset.mem_singleton, show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, sup_of_le_right hcov₁.le, sup_of_le_left hcov₁.le]

/-- `iccThreeCoversOrderIsoFinsetFinThree.symm` sends `{2}` to `μ₂`. -/
@[simp]
theorem iccThreeCoversOrderIsoFinsetFinThree_symm_singleton_two
    {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t) {lam μ₀ μ₁ μ₂ : HyperPartition b t n}
    (hcov₀ : lam ⋖ μ₀) (hcov₁ : lam ⋖ μ₁) (hcov₂ : lam ⋖ μ₂)
    (hne₀₁ : μ₀ ≠ μ₁) (hne₀₂ : μ₀ ≠ μ₂) (hne₁₂ : μ₁ ≠ μ₂) :
    (iccThreeCoversOrderIsoFinsetFinThree hb ht hcov₀ hcov₁ hcov₂ hne₀₁ hne₀₂ hne₁₂).symm {2} =
      ⟨μ₂, hcov₂.le, le_sup_right⟩ := by
  ext1; let S : Finset (Fin 3) := {2}
  change ((if 0 ∈ S then μ₀ else lam) ⊔ (if 1 ∈ S then μ₁ else lam) ⊔
    (if 2 ∈ S then μ₂ else lam)) = μ₂
  simp only [S, Finset.mem_singleton, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, sup_idem, sup_of_le_right hcov₂.le]

/-- `iccThreeCoversOrderIsoFinsetFinThree.symm` sends `Finset.univ` to `μ₀ ⊔ μ₁ ⊔ μ₂`. -/
@[simp]
theorem iccThreeCoversOrderIsoFinsetFinThree_symm_univ {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {lam μ₀ μ₁ μ₂ : HyperPartition b t n} (hcov₀ : lam ⋖ μ₀) (hcov₁ : lam ⋖ μ₁) (hcov₂ : lam ⋖ μ₂)
    (hne₀₁ : μ₀ ≠ μ₁) (hne₀₂ : μ₀ ≠ μ₂) (hne₁₂ : μ₁ ≠ μ₂) :
    (iccThreeCoversOrderIsoFinsetFinThree hb ht hcov₀ hcov₁ hcov₂ hne₀₁ hne₀₂ hne₁₂).symm
        Finset.univ =
      ⟨μ₀ ⊔ μ₁ ⊔ μ₂, hcov₀.le.trans (le_sup_left.trans le_sup_left), le_rfl⟩ := by
  ext1; let S : Finset (Fin 3) := Finset.univ
  change ((if 0 ∈ S then μ₀ else lam) ⊔ (if 1 ∈ S then μ₁ else lam) ⊔
    (if 2 ∈ S then μ₂ else lam)) = μ₀ ⊔ μ₁ ⊔ μ₂
  simp only [S, Finset.mem_univ, ↓reduceIte]

/-- Computable `LocallyFiniteOrder` instance on `HyperPartition b t n`, giving canonical finite
intervals `Finset.Icc` and `Fintype (Set.Icc x y)` for all `x, y`. -/
instance HyperPartition.instLocallyFiniteOrder {b t n : ℕ} :
    LocallyFiniteOrder (HyperPartition b t n) where
  finsetIcc x y := Finset.univ.filter fun z ↦ x ⊓ z = x ∧ z ⊓ y = z
  finsetIco x y := Finset.univ.filter fun z ↦ x ⊓ z = x ∧ z ⊓ y = z ∧ z ≠ y
  finsetIoc x y := Finset.univ.filter fun z ↦ x ⊓ z = x ∧ x ≠ z ∧ z ⊓ y = z
  finsetIoo x y := Finset.univ.filter fun z ↦ x ⊓ z = x ∧ x ≠ z ∧ z ⊓ y = z ∧ z ≠ y
  finset_mem_Icc _ _ _ := by simp only [Finset.mem_filter, Finset.mem_univ, true_and, inf_eq_left]
  finset_mem_Ico _ _ _ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inf_eq_left, lt_iff_le_and_ne]
  finset_mem_Ioc _ _ _ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inf_eq_left, lt_iff_le_and_ne,
      and_assoc]
  finset_mem_Ioo _ _ _ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inf_eq_left, lt_iff_le_and_ne,
      and_assoc]

/-- The closed interval `[lam, μ₀ ⊔ μ₁ ⊔ μ₂]` generated by three pairwise distinct covers of `lam`
in `HyperPartition b t n` (`2 ≤ b`, `b ≤ t`) has cardinality `8`. -/
theorem card_icc_threeCovers {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {lam μ₀ μ₁ μ₂ : HyperPartition b t n}
    (hcov₀ : lam ⋖ μ₀) (hcov₁ : lam ⋖ μ₁) (hcov₂ : lam ⋖ μ₂)
    (hne₀₁ : μ₀ ≠ μ₁) (hne₀₂ : μ₀ ≠ μ₂) (hne₁₂ : μ₁ ≠ μ₂) :
    Fintype.card (Set.Icc lam (μ₀ ⊔ μ₁ ⊔ μ₂)) = 8 :=
  (Fintype.card_congr
    (iccThreeCoversOrderIsoFinsetFinThree hb ht hcov₀ hcov₁ hcov₂ hne₀₁ hne₀₂ hne₁₂).toEquiv).trans
    (by decide)

/-! ### 5. Concrete Intended-Domain Non-Vacuity and Benchmark Witnesses -/

private lemma parts_eq_of_splitCount {b t n : ℕ} (hb : 2 ≤ b)
    (x : HyperPartition b t n) {M : ℕ} (hM : n < b ^ M) :
    x.toPartition.parts =
      ∑ k ∈ Finset.range M,
        Multiset.replicate (n / b ^ k % b + b * splitCount b x (k + 1) - splitCount b x k)
          (b ^ k) := by
  rw [Multiset.ext]; intro p; rw [Multiset.count_sum']
  by_cases hp : p ∈ x.toPartition.parts
  · obtain ⟨k, rfl⟩ := x.parts_mem_powers p hp
    have hkM : k ∈ Finset.range M := Finset.mem_range.mpr <|
      (Nat.pow_lt_pow_iff_right hb).mp (lt_of_le_of_lt (Nat.Partition.le_of_mem_parts hp) hM)
    rw [Finset.sum_eq_single k]
    · rw [Multiset.count_replicate_self, ← expCount_def]
      have := expCount_add_splitCount_eq hb x k; omega
    · intro j _ hjk; have hne : b ^ j ≠ b ^ k := fun e ↦ hjk (Nat.pow_right_injective hb e)
      simp only [Multiset.count_replicate, hne, ↓reduceIte]
    · exact fun hnot ↦ absurd hkM hnot
  · rw [Multiset.count_eq_zero_of_notMem hp]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hpk : b ^ k = p
    · subst hpk; have hexp0 : expCount b x k = 0 := by
        rw [expCount_def, Multiset.count_eq_zero_of_notMem hp]
      have := expCount_add_splitCount_eq hb x k
      have hsub0 : n / b ^ k % b + b * splitCount b x (k + 1) - splitCount b x k = 0 := by omega
      simp only [hsub0, Multiset.replicate_zero, Multiset.count_zero]
    · simp only [Multiset.count_replicate, hpk, ↓reduceIte]

private lemma multiset_eq_of_count_eq {m₁ m₂ : Multiset ℕ} {B : ℕ}
    (h₁ : ∀ x ∈ m₁, x < B) (h₂ : ∀ x ∈ m₂, x < B)
    (hc : ∀ x ∈ Finset.range B, m₁.count x = m₂.count x) : m₁ = m₂ := by
  rw [Multiset.ext]; intro x; by_cases hx : x < B
  · exact hc x (Finset.mem_range.mpr hx)
  · rw [Multiset.count_eq_zero_of_notMem (fun hm ↦ hx (h₁ x hm)),
      Multiset.count_eq_zero_of_notMem (fun hm ↦ hx (h₂ x hm))]

private lemma parts_of_sc (M B : ℕ) {b t n : ℕ} (hb : 2 ≤ b) (x : HyperPartition b t n)
    (hM : n < b ^ M) {u : ℕ → ℕ} (hsc : ∀ r, splitCount b x r = u r) {m : Multiset ℕ}
    (h1 : ∀ p ∈ ∑ k ∈ Finset.range M,
      Multiset.replicate (n / b ^ k % b + b * u (k + 1) - u k) (b ^ k), p < B)
    (h2 : ∀ p ∈ m, p < B)
    (hc : ∀ p ∈ Finset.range B, (∑ k ∈ Finset.range M,
      Multiset.replicate (n / b ^ k % b + b * u (k + 1) - u k) (b ^ k)).count p = m.count p) :
    x.toPartition.parts = m := by
  rw [parts_eq_of_splitCount hb x hM]; simp only [hsc]; exact multiset_eq_of_count_eq h1 h2 hc

private lemma not_le_of_splitCount_gt {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {x y : HyperPartition b t n} (r : ℕ) (h : splitCount b y r < splitCount b x r) : ¬ x ≤ y :=
  fun hle ↦ not_le_of_gt h ((le_iff_forall_splitCount_le hb ht).mp hle r)

private lemma covBy_baseRepr_of_single {b t n : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    {μ : HyperPartition b t n} (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hsc : ∀ r, splitCount b μ r = if r = k then 1 else 0) :
    baseRepr (n := n) hb ht ⋖ μ :=
  (covBy_iff_exists_splitCount_eq_ite hb ht).mpr ⟨k, hk1, hkn, fun r ↦ by
    rw [hsc r, splitCount_baseRepr hb ht r, splitCount_baseRepr hb ht k]⟩

/-- At `(b, t, n) = (2, 2, 6)`, `HyperPartition 2 2 6` is a three-element chain
`{4, 2} ⋖ {4, 1, 1} ⋖ {2, 2, 1, 1}` of cardinality `3`. -/
theorem hyperbinary_six_chain :
    Fintype.card (HyperPartition 2 2 6) = 3 ∧
      ∃ p₀ p₁ p₂ : HyperPartition 2 2 6,
        p₀.toPartition.parts = {4, 2} ∧ p₁.toPartition.parts = {4, 1, 1} ∧
        p₂.toPartition.parts = {2, 2, 1, 1} ∧ p₀ ⋖ p₁ ∧ p₁ ⋖ p₂ := by
  let p₀ : HyperPartition 2 2 6 := baseRepr (by decide) (by decide)
  let p₁ : HyperPartition 2 2 6 := ofSplitCount (by decide) (fun r ↦ if r = 1 then 1 else 0)
    rfl (fun r hr ↦ by simp only [show r ≠ 1 by omega, ↓reduceIte]) (by decide) (by decide)
  let p₂ : HyperPartition 2 2 6 := ofSplitCount (by decide)
    (fun r ↦ if r = 1 ∨ r = 2 then 1 else 0)
    rfl (fun r hr ↦ by simp only [show ¬ (r = 1 ∨ r = 2) by omega, ↓reduceIte])
    (by decide) (by decide)
  have hsc₀ : ∀ r, splitCount 2 p₀ r = 0 := splitCount_baseRepr (by decide) (by decide)
  have hsc₁ : ∀ r, splitCount 2 p₁ r = if r = 1 then 1 else 0 :=
    congrFun (splitCount_ofSplitCount (by decide) _ _ _ _ _)
  have hsc₂ : ∀ r, splitCount 2 p₂ r = if r = 1 ∨ r = 2 then 1 else 0 :=
    congrFun (splitCount_ofSplitCount (by decide) _ _ _ _ _)
  have hcov₀₁ : p₀ ⋖ p₁ := covBy_baseRepr_of_single (by decide) (by decide) 1 le_rfl (by decide)
    hsc₁
  have hcov₁₂ : p₁ ⋖ p₂ := (covBy_iff_exists_splitCount_eq_ite (by decide) (by decide)).mpr
    ⟨2, by decide, by decide, fun r ↦ by rw [hsc₂ r, hsc₁ r, hsc₁ 2]; split_ifs <;> omega⟩
  have hexhaust : ∀ x : HyperPartition 2 2 6, x = p₀ ∨ x = p₁ ∨ x = p₂ := fun x ↦ by
    have h0 := splitCount_zero 2 x
    have hge3 : ∀ r ≥ 3, splitCount 2 x r = 0 := fun r hr ↦
      splitCount_eq_zero_of_lt_pow (by decide) x
        (lt_of_lt_of_le (by decide : 6 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hr))
    have he0 := expCount_add_splitCount_eq (by decide) x 0
    have he1 := expCount_add_splitCount_eq (by decide) x 1
    have he2 := expCount_add_splitCount_eq (by decide) x 2
    have ht0 := expCount_le_t x 0; have ht1 := expCount_le_t x 1
    rw [h0, (by decide : 6 / 2 ^ 0 % 2 = 0)] at he0
    rw [(by decide : 6 / 2 ^ 1 % 2 = 1)] at he1
    rw [hge3 3 le_rfl, (by decide : 6 / 2 ^ 2 % 2 = 1)] at he2
    change expCount 2 x 0 + 0 = 0 + 2 * splitCount 2 x 1 at he0
    change expCount 2 x 1 + splitCount 2 x 1 = 1 + 2 * splitCount 2 x 2 at he1
    change expCount 2 x 2 + splitCount 2 x 2 = 1 + 2 * 0 at he2
    rcases (show splitCount 2 x 1 = 0 ∨ splitCount 2 x 1 = 1 by omega) with hx1 | hx1
    · have hx2 : splitCount 2 x 2 = 0 := by omega
      refine .inl (splitCount_injective (by decide) (funext fun r ↦ ?_))
      rw [hsc₀ r]; rcases r with _ | _ | _ | r; exacts [h0, hx1, hx2, hge3 (r + 3) (by omega)]
    · rcases (show splitCount 2 x 2 = 0 ∨ splitCount 2 x 2 = 1 by omega) with hx2 | hx2
      · refine .inr (.inl (splitCount_injective (by decide) (funext fun r ↦ ?_)))
        rw [hsc₁ r]; rcases r with _ | _ | _ | r; exacts [h0, hx1, hx2, by
          rw [hge3 (r + 3) (by omega)]; simp only [show r + 3 ≠ 1 by omega, ↓reduceIte]]
      · refine .inr (.inr (splitCount_injective (by decide) (funext fun r ↦ ?_)))
        rw [hsc₂ r]; rcases r with _ | _ | _ | r; exacts [h0, hx1, hx2, by
          rw [hge3 (r + 3) (by omega)]
          simp only [show ¬ (r + 3 = 1 ∨ r + 3 = 2) by omega, ↓reduceIte]]
  have hcard : Fintype.card (HyperPartition 2 2 6) = 3 := by
    have huniv : (Finset.univ : Finset (HyperPartition 2 2 6)) = {p₀, p₁, p₂} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hexhaust x
    rw [Fintype.card, huniv, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hcov₁₂.ne
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hcov₀₁.ne, (hcov₀₁.lt.trans hcov₁₂.lt).ne⟩
  exact ⟨hcard, p₀, p₁, p₂,
    parts_of_sc 3 5 (by decide) p₀ (by decide) hsc₀ (by decide) (by decide) (by decide),
    parts_of_sc 3 5 (by decide) p₁ (by decide) hsc₁ (by decide) (by decide) (by decide),
    parts_of_sc 3 5 (by decide) p₂ (by decide) hsc₂ (by decide) (by decide) (by decide),
    hcov₀₁, hcov₁₂⟩

/-- At `(b, t, n) = (2, 2, 10)`, `baseRepr` (`{8, 2}`) admits two incomparable covers `{8, 1, 1}`
and `{4, 4, 2}` joining to `{4, 4, 1, 1}`, witnessing that `HyperPartition 2 2 10` is not totally
ordered. -/
theorem hyperbinary_ten_diamond :
    (∃ lam μ μ' ν : HyperPartition 2 2 10,
        lam = baseRepr (by decide) (by decide) ∧ lam.toPartition.parts = {8, 2} ∧
        μ.toPartition.parts = {8, 1, 1} ∧ μ'.toPartition.parts = {4, 4, 2} ∧
        ν.toPartition.parts = {4, 4, 1, 1} ∧
        lam ⋖ μ ∧ lam ⋖ μ' ∧ ¬ μ ≤ μ' ∧ ¬ μ' ≤ μ ∧ μ ⊔ μ' = ν) ∧
      ¬ Std.Total (· ≤ · : HyperPartition 2 2 10 → HyperPartition 2 2 10 → Prop) := by
  let lam : HyperPartition 2 2 10 := baseRepr (by decide) (by decide)
  let μ : HyperPartition 2 2 10 := ofSplitCount (by decide) (fun r ↦ if r = 1 then 1 else 0)
    rfl (fun r hr ↦ by simp only [show r ≠ 1 by omega, ↓reduceIte]) (by decide) (by decide)
  let μ' : HyperPartition 2 2 10 := ofSplitCount (by decide) (fun r ↦ if r = 3 then 1 else 0)
    rfl (fun r hr ↦ by simp only [show r ≠ 3 by omega, ↓reduceIte]) (by decide) (by decide)
  let ν : HyperPartition 2 2 10 := ofSplitCount (by decide)
    (fun r ↦ if r = 1 ∨ r = 3 then 1 else 0)
    rfl (fun r hr ↦ by simp only [show ¬ (r = 1 ∨ r = 3) by omega, ↓reduceIte])
    (by decide) (by decide)
  have hsc_lam : ∀ r, splitCount 2 lam r = 0 := splitCount_baseRepr (by decide) (by decide)
  have hsc_μ : ∀ r, splitCount 2 μ r = if r = 1 then 1 else 0 :=
    congrFun (splitCount_ofSplitCount (by decide) _ _ _ _ _)
  have hsc_μ' : ∀ r, splitCount 2 μ' r = if r = 3 then 1 else 0 :=
    congrFun (splitCount_ofSplitCount (by decide) _ _ _ _ _)
  have hsc_ν : ∀ r, splitCount 2 ν r = if r = 1 ∨ r = 3 then 1 else 0 :=
    congrFun (splitCount_ofSplitCount (by decide) _ _ _ _ _)
  have hcov_μ : lam ⋖ μ := covBy_baseRepr_of_single (by decide) (by decide) 1 le_rfl (by decide)
    hsc_μ
  have hcov_μ' : lam ⋖ μ' := covBy_baseRepr_of_single (by decide) (by decide) 3 (by decide)
    (by decide) hsc_μ'
  have hnle1 : ¬ μ ≤ μ' := not_le_of_splitCount_gt (by decide) (by decide) 1
    (by rw [hsc_μ 1, hsc_μ' 1]; decide)
  have hnle2 : ¬ μ' ≤ μ := not_le_of_splitCount_gt (by decide) (by decide) 3
    (by rw [hsc_μ' 3, hsc_μ 3]; decide)
  have hsup : μ ⊔ μ' = ν := splitCount_injective (by decide) <| funext fun r ↦ by
    rw [splitCount_sup (by decide) (by decide), hsc_μ r, hsc_μ' r, hsc_ν r]
    simp only [max_def]; split_ifs <;> omega
  refine ⟨⟨lam, μ, μ', ν, rfl,
    parts_of_sc 4 9 (by decide) lam (by decide) hsc_lam (by decide) (by decide) (by decide),
    parts_of_sc 4 9 (by decide) μ (by decide) hsc_μ (by decide) (by decide) (by decide),
    parts_of_sc 4 9 (by decide) μ' (by decide) hsc_μ' (by decide) (by decide) (by decide),
    parts_of_sc 4 9 (by decide) ν (by decide) hsc_ν (by decide) (by decide) (by decide),
    hcov_μ, hcov_μ', hnle1, hnle2, hsup⟩, fun htot ↦ ?_⟩
  rcases htot.total μ μ' with h1 | h2 <;> [exact hnle1 h1; exact hnle2 h2]

private lemma singleSplit42_lo {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) (k : ℕ) :
    (if k = m then 1 else 0) ≤ 42 / 2 ^ k % 2 + 2 * (if k + 1 = m then 1 else 0) := by
  by_cases hk : k < 6
  · revert hk; rcases k with _ | _ | _ | _ | _ | _ | k
    all_goals intro hk
    any_goals (rcases hm with rfl | rfl | rfl <;> decide)
    omega
  · rcases hm with rfl | rfl | rfl <;> (split_ifs <;> omega)

private lemma singleSplit42_hi {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) (k : ℕ) :
    42 / 2 ^ k % 2 + 2 * (if k + 1 = m then 1 else 0) ≤ 2 + (if k = m then 1 else 0) := by
  by_cases hk : k < 6
  · revert hk; rcases k with _ | _ | _ | _ | _ | _ | k
    all_goals intro hk
    any_goals (rcases hm with rfl | rfl | rfl <;> decide)
    omega
  · have := Nat.mod_lt (42 / 2 ^ k) (by decide : 0 < 2)
    rcases hm with rfl | rfl | rfl <;> (split_ifs <;> omega)

/-- At `(b, t, n) = (2, 2, 42)`, `baseRepr` (`{32, 8, 2}`) admits three pairwise distinct covers
`μ₀, μ₁, μ₂` (splitting at exponents `1, 3, 5`) whose interval `[lam, μ₀ ⊔ μ₁ ⊔ μ₂]` is
order-isomorphic to the Boolean cube `Finset (Fin 3)` ($B_3$). -/
theorem hyperbinary_fortyTwo_boolean_cube :
    ∃ lam μ₀ μ₁ μ₂ : HyperPartition 2 2 42,
      lam = baseRepr (by decide) (by decide) ∧ lam.toPartition.parts = {32, 8, 2} ∧
      lam ⋖ μ₀ ∧ lam ⋖ μ₁ ∧ lam ⋖ μ₂ ∧ μ₀ ≠ μ₁ ∧ μ₀ ≠ μ₂ ∧ μ₁ ≠ μ₂ ∧
      Nonempty (Set.Icc lam (μ₀ ⊔ μ₁ ⊔ μ₂) ≃o Finset (Fin 3)) := by
  let lam : HyperPartition 2 2 42 := baseRepr (by decide) (by decide)
  let μ₀ : HyperPartition 2 2 42 := ofSplitCount (by decide) (fun r ↦ if r = 1 then 1 else 0)
    rfl (fun r hr ↦ by simp only [show r ≠ 1 by omega, ↓reduceIte])
    (fun k _ ↦ singleSplit42_lo (.inl rfl) k) (fun k _ ↦ singleSplit42_hi (.inl rfl) k)
  let μ₁ : HyperPartition 2 2 42 := ofSplitCount (by decide) (fun r ↦ if r = 3 then 1 else 0)
    rfl (fun r hr ↦ by simp only [show r ≠ 3 by omega, ↓reduceIte])
    (fun k _ ↦ singleSplit42_lo (.inr (.inl rfl)) k)
    (fun k _ ↦ singleSplit42_hi (.inr (.inl rfl)) k)
  let μ₂ : HyperPartition 2 2 42 := ofSplitCount (by decide) (fun r ↦ if r = 5 then 1 else 0)
    rfl (fun r hr ↦ by simp only [show r ≠ 5 by omega, ↓reduceIte])
    (fun k _ ↦ singleSplit42_lo (.inr (.inr rfl)) k)
    (fun k _ ↦ singleSplit42_hi (.inr (.inr rfl)) k)
  have hsc_lam : ∀ r, splitCount 2 lam r = 0 := splitCount_baseRepr (by decide) (by decide)
  have hsc₀ : ∀ r, splitCount 2 μ₀ r = if r = 1 then 1 else 0 :=
    congrFun (splitCount_ofSplitCount (by decide) _ _ _ _ _)
  have hsc₁ : ∀ r, splitCount 2 μ₁ r = if r = 3 then 1 else 0 :=
    congrFun (splitCount_ofSplitCount (by decide) _ _ _ _ _)
  have hsc₂ : ∀ r, splitCount 2 μ₂ r = if r = 5 then 1 else 0 :=
    congrFun (splitCount_ofSplitCount (by decide) _ _ _ _ _)
  have hcov₀ : lam ⋖ μ₀ := covBy_baseRepr_of_single (by decide) (by decide) 1 le_rfl (by decide)
    hsc₀
  have hcov₁ : lam ⋖ μ₁ := covBy_baseRepr_of_single (by decide) (by decide) 3 (by decide)
    (by decide) hsc₁
  have hcov₂ : lam ⋖ μ₂ := covBy_baseRepr_of_single (by decide) (by decide) 5 (by decide)
    (by decide) hsc₂
  have hne01 : μ₀ ≠ μ₁ :=
    (not_le_of_splitCount_gt (by decide) (by decide) 1 (by rw [hsc₀ 1, hsc₁ 1]; decide)) ∘ le_of_eq
  have hne02 : μ₀ ≠ μ₂ :=
    (not_le_of_splitCount_gt (by decide) (by decide) 1 (by rw [hsc₀ 1, hsc₂ 1]; decide)) ∘ le_of_eq
  have hne12 : μ₁ ≠ μ₂ :=
    (not_le_of_splitCount_gt (by decide) (by decide) 3 (by rw [hsc₁ 3, hsc₂ 3]; decide)) ∘ le_of_eq
  exact ⟨lam, μ₀, μ₁, μ₂, rfl,
    parts_of_sc 6 33 (by decide) lam (by decide) hsc_lam (by decide) (by decide) (by decide),
    hcov₀, hcov₁, hcov₂, hne01, hne02, hne12,
    ⟨iccThreeCoversOrderIsoFinsetFinThree (by decide) (by decide)
      hcov₀ hcov₁ hcov₂ hne01 hne02 hne12⟩⟩

/-- At `(b, t, n) = (3, 4, 12)` (`b = 3 > 2`, `t = 4 > b`), `baseRepr` (`{9, 3}`) admits two
incomparable covers `{9, 1, 1, 1}` and `{3, 3, 3, 3}` (achieving multiplicity `4 > b`) joining to
`{3, 3, 3, 1, 1, 1}`. -/
theorem hyperTernary_twelve_diamond :
    ∃ lam μ μ' ν : HyperPartition 3 4 12,
      lam = baseRepr (by decide) (by decide) ∧ lam.toPartition.parts = {9, 3} ∧
      μ.toPartition.parts = {9, 1, 1, 1} ∧ μ'.toPartition.parts = {3, 3, 3, 3} ∧
      ν.toPartition.parts = {3, 3, 3, 1, 1, 1} ∧
      lam ⋖ μ ∧ lam ⋖ μ' ∧ ¬ μ ≤ μ' ∧ ¬ μ' ≤ μ ∧ μ ⊔ μ' = ν := by
  let lam : HyperPartition 3 4 12 := baseRepr (by decide) (by decide)
  let μ : HyperPartition 3 4 12 := ofSplitCount (by decide) (fun r ↦ if r = 1 then 1 else 0)
    rfl (fun r hr ↦ by simp only [show r ≠ 1 by omega, ↓reduceIte]) (by decide) (by decide)
  let μ' : HyperPartition 3 4 12 := ofSplitCount (by decide) (fun r ↦ if r = 2 then 1 else 0)
    rfl (fun r hr ↦ by simp only [show r ≠ 2 by omega, ↓reduceIte]) (by decide) (by decide)
  let ν : HyperPartition 3 4 12 := ofSplitCount (by decide)
    (fun r ↦ if r = 1 ∨ r = 2 then 1 else 0)
    rfl (fun r hr ↦ by simp only [show ¬ (r = 1 ∨ r = 2) by omega, ↓reduceIte])
    (by decide) (by decide)
  have hsc_lam : ∀ r, splitCount 3 lam r = 0 := splitCount_baseRepr (by decide) (by decide)
  have hsc_μ : ∀ r, splitCount 3 μ r = if r = 1 then 1 else 0 :=
    congrFun (splitCount_ofSplitCount (by decide) _ _ _ _ _)
  have hsc_μ' : ∀ r, splitCount 3 μ' r = if r = 2 then 1 else 0 :=
    congrFun (splitCount_ofSplitCount (by decide) _ _ _ _ _)
  have hsc_ν : ∀ r, splitCount 3 ν r = if r = 1 ∨ r = 2 then 1 else 0 :=
    congrFun (splitCount_ofSplitCount (by decide) _ _ _ _ _)
  have hcov_μ : lam ⋖ μ := covBy_baseRepr_of_single (by decide) (by decide) 1 le_rfl (by decide)
    hsc_μ
  have hcov_μ' : lam ⋖ μ' := covBy_baseRepr_of_single (by decide) (by decide) 2 (by decide)
    (by decide) hsc_μ'
  have hnle1 : ¬ μ ≤ μ' := not_le_of_splitCount_gt (by decide) (by decide) 1
    (by rw [hsc_μ 1, hsc_μ' 1]; decide)
  have hnle2 : ¬ μ' ≤ μ := not_le_of_splitCount_gt (by decide) (by decide) 2
    (by rw [hsc_μ' 2, hsc_μ 2]; decide)
  have hsup : μ ⊔ μ' = ν := splitCount_injective (by decide) <| funext fun r ↦ by
    rw [splitCount_sup (by decide) (by decide), hsc_μ r, hsc_μ' r, hsc_ν r]
    simp only [max_def]; split_ifs <;> omega
  exact ⟨lam, μ, μ', ν, rfl,
    parts_of_sc 3 10 (by decide) lam (by decide) hsc_lam (by decide) (by decide) (by decide),
    parts_of_sc 3 10 (by decide) μ (by decide) hsc_μ (by decide) (by decide) (by decide),
    parts_of_sc 3 10 (by decide) μ' (by decide) hsc_μ' (by decide) (by decide) (by decide),
    parts_of_sc 3 10 (by decide) ν (by decide) hsc_ν (by decide) (by decide) (by decide),
    hcov_μ, hcov_μ', hnle1, hnle2, hsup⟩

end Papers.arxiv_2609_19326
