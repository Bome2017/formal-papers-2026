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
# Excluding the Admitted Integers from Forced Sums

This module formalizes the exclusion argument for the admitted integer set $A_g$ of the greedy
3-sumfree sequence $S_{1,g,g+1}$ from `arXiv:2606.17447` under standard Lean axioms.

For $g \ge 2$ and period modulus $m = 10g + 3$, we define the periodic complement-pattern set
$$C = \bigcup_{k \ge 0} \bigl(km + [0, g - 1]\bigr)
  \cup \bigcup_{k \ge 0} \bigl(km + [2g + 1, 6g + 1]\bigr)
  \cup \bigcup_{k \ge 0} \bigl(km + [7g + 2, m]\bigr),$$
characterize its membership via Euclidean residues modulo $10g + 3$, establish the exact
intersection $A_g \cap C = \{1, 2g + 1, 6g + 1\}$, prove that every sum of three pairwise distinct
elements of $A_g$ belongs to $C$, and eliminate the three remaining exceptional candidates
$1, 2g + 1, 6g + 1$ by sharp extremal bounds on 3-sums from $A_g$. Consequently, no element of
$A_g$ is forced, equivalently $A_g$ is disjoint from $\widehat{3}A_g$.

## Main declarations

* `Papers.arxiv_2606_17447.complementPatternSet`: the periodic complement-pattern set $C$ with
  unfolding lemma `complementPatternSet_def` and interval characterization
  `mem_complementPatternSet`.
* `Papers.arxiv_2606_17447.mem_complementPatternSet_iff_mod`,
  `Papers.arxiv_2606_17447.mem_complementPatternSet_iff_notMem_mod`: congruence characterizations
  of `complementPatternSet g` modulo $10g + 3$.
* `Papers.arxiv_2606_17447.admittedSet_inter_complementPatternSet`: the intersection identity
  $A_g \cap C = \{1, 2g + 1, 6g + 1\}$.
* `Papers.arxiv_2606_17447.threeSumSet_admittedSet_subset_complementPatternSet`,
  `Papers.arxiv_2606_17447.mem_complementPatternSet_of_isForced`: every sum of three distinct
  elements of $A_g$ lies in $C$.
* `Papers.arxiv_2606_17447.two_mul_add_two_le_of_isForced`,
  `Papers.arxiv_2606_17447.isForced_two_mul_add_two`: the least forced integer is $2g + 2$.
* `Papers.arxiv_2606_17447.le_six_mul_of_mem_threeSumSet_admittedSet_inter_Iio`,
  `Papers.arxiv_2606_17447.six_mul_mem_threeSumSet_admittedSet_inter_Iio`,
  `Papers.arxiv_2606_17447.not_isForced_six_mul_add_one`: the largest sum of three distinct
  elements of $A_g$ strictly below $6g + 1$ is $6g$, so $6g + 1$ is not forced.
* `Papers.arxiv_2606_17447.not_isForced_of_mem_admittedSet`,
  `Papers.arxiv_2606_17447.disjoint_admittedSet_threeSumSet`: no element of $A_g$ is forced.

## Source correspondence

* Section 4: definition of the periodic complement-pattern set $C$
  (`complementPatternSet`, `complementPatternSet_def`, `mem_complementPatternSet`,
  `mem_complementPatternSet_iff_mod`, `mem_complementPatternSet_iff_notMem_mod`).
* Eq. (3): $A_g \cap C = \{1, e, f\}$ (`admittedSet_inter_complementPatternSet`).
* Lemma 4: $\widehat{3}A_g \subseteq C$
  (`threeSumSet_admittedSet_subset_complementPatternSet`, `mem_complementPatternSet_of_isForced`).
* Proposition 3: no element of $A_g$ is forced
  (`two_mul_add_two_le_of_isForced`, `isForced_two_mul_add_two`,
  `le_six_mul_of_mem_threeSumSet_admittedSet_inter_Iio`,
  `six_mul_mem_threeSumSet_admittedSet_inter_Iio`, `not_isForced_six_mul_add_one`,
  `not_isForced_of_mem_admittedSet`, `disjoint_admittedSet_threeSumSet`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2606_17447

/-! ### The periodic complement-pattern set $C$ and its modular characterization -/

/-- The periodic complement-pattern set
$$C = \bigcup_{k \ge 0} \bigl(k(10g+3) + [0, g-1]\bigr)
  \cup \bigcup_{k \ge 0} \bigl(k(10g+3) + [2g+1, 6g+1]\bigr)
  \cup \bigcup_{k \ge 0} \bigl(k(10g+3) + [7g+2, 10g+3]\bigr),$$
which contains all sums of three pairwise distinct elements of `admittedSet g` for $g \ge 2$. -/
def complementPatternSet (g : ℤ) : Set ℤ :=
  (⋃ k : ℕ, ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc 0 (g - 1)) ∪
    (⋃ k : ℕ, ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc (2 * g + 1) (6 * g + 1)) ∪
    (⋃ k : ℕ, ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc (7 * g + 2) (10 * g + 3))

/-- Unfolding identity for `complementPatternSet`. -/
theorem complementPatternSet_def (g : ℤ) :
    complementPatternSet g =
      (⋃ k : ℕ, ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc 0 (g - 1)) ∪
        (⋃ k : ℕ, ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc (2 * g + 1) (6 * g + 1)) ∪
        (⋃ k : ℕ, ({(k : ℤ) * (10 * g + 3)} : Set ℤ) + Set.Icc (7 * g + 2) (10 * g + 3)) := by
  rfl

/-- Expanded membership characterization for `complementPatternSet g` in terms of closed integer
intervals translated by nonnegative multiples of `10 * g + 3`. -/
@[simp, grind =]
theorem mem_complementPatternSet {g z : ℤ} :
    z ∈ complementPatternSet g ↔
      (∃ k : ℕ, z ∈ Set.Icc ((k : ℤ) * (10 * g + 3)) ((k : ℤ) * (10 * g + 3) + (g - 1))) ∨
        (∃ k : ℕ,
          z ∈ Set.Icc ((k : ℤ) * (10 * g + 3) + (2 * g + 1))
            ((k : ℤ) * (10 * g + 3) + (6 * g + 1))) ∨
        (∃ k : ℕ,
          z ∈ Set.Icc ((k : ℤ) * (10 * g + 3) + (7 * g + 2))
            ((k : ℤ) * (10 * g + 3) + (10 * g + 3))) := by
  simp only [complementPatternSet_def, singleton_add_Icc, add_zero, Set.mem_union, Set.mem_iUnion,
    or_assoc]

private lemma nonneg_and_emod_mem_Icc_of_mem_shifted {g a b z : ℤ} (hg : 2 ≤ g) {k : ℕ}
    (ha : 0 ≤ a) (hb : b < 10 * g + 3)
    (hz : z ∈ Set.Icc ((k : ℤ) * (10 * g + 3) + a) ((k : ℤ) * (10 * g + 3) + b)) :
    0 ≤ z ∧ z % (10 * g + 3) ∈ Set.Icc a b := by
  rw [Set.mem_Icc] at hz ⊢
  have hk0 : 0 ≤ (k : ℤ) * (10 * g + 3) := Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
  refine ⟨by omega, ?_⟩
  have hz_eq : z = (z - (k : ℤ) * (10 * g + 3)) + (10 * g + 3) * (k : ℤ) := by
    have hcomm : (k : ℤ) * (10 * g + 3) = (10 * g + 3) * (k : ℤ) := mul_comm _ _
    omega
  rw [hz_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private lemma exists_mem_shifted_of_nonneg_of_emod_mem_Icc {g a b z : ℤ} (hg : 2 ≤ g)
    (hz0 : 0 ≤ z) (hmod : z % (10 * g + 3) ∈ Set.Icc a b) :
    ∃ k : ℕ, z ∈ Set.Icc ((k : ℤ) * (10 * g + 3) + a) ((k : ℤ) * (10 * g + 3) + b) := by
  rw [Set.mem_Icc] at hmod
  have hdiv : 0 ≤ z / (10 * g + 3) := Int.ediv_nonneg hz0 (by omega)
  refine ⟨(z / (10 * g + 3)).toNat, ?_⟩
  rw [Set.mem_Icc, Int.toNat_of_nonneg hdiv, mul_comm]
  have hdm := Int.mul_ediv_add_emod z (10 * g + 3)
  omega

/-- Congruence characterization of `complementPatternSet g` modulo `10 * g + 3` for $g \ge 2$:
an integer `z` belongs to `complementPatternSet g` if and only if `0 ≤ z` and its Euclidean
residue `z % (10 * g + 3)` lies in `[0, g - 1]`, `[2 * g + 1, 6 * g + 1]`, or
`[7 * g + 2, 10 * g + 2]`. -/
theorem mem_complementPatternSet_iff_mod {g z : ℤ} (hg : 2 ≤ g) :
    z ∈ complementPatternSet g ↔
      0 ≤ z ∧
        (z % (10 * g + 3) ∈ Set.Icc 0 (g - 1) ∨
          z % (10 * g + 3) ∈ Set.Icc (2 * g + 1) (6 * g + 1) ∨
          z % (10 * g + 3) ∈ Set.Icc (7 * g + 2) (10 * g + 2)) := by
  rw [mem_complementPatternSet]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩)
    · have hk' : z ∈ Set.Icc ((k : ℤ) * (10 * g + 3) + 0) ((k : ℤ) * (10 * g + 3) + (g - 1)) := by
        rwa [add_zero]
      obtain ⟨hz0, hmod⟩ := nonneg_and_emod_mem_Icc_of_mem_shifted hg le_rfl (by omega) hk'
      exact ⟨hz0, Or.inl hmod⟩
    · obtain ⟨hz0, hmod⟩ := nonneg_and_emod_mem_Icc_of_mem_shifted hg (by omega) (by omega) hk
      exact ⟨hz0, Or.inr (Or.inl hmod)⟩
    · rw [Set.mem_Icc] at hk
      rcases eq_or_lt_of_le hk.2 with rfl | hlt
      · have hk0 : 0 ≤ (k : ℤ) * (10 * g + 3) := Int.mul_nonneg (Int.natCast_nonneg k) (by omega)
        refine ⟨by omega, Or.inl ?_⟩
        have hmul : (k : ℤ) * (10 * g + 3) + (10 * g + 3) = (10 * g + 3) * ((k : ℤ) + 1) := by
          rw [mul_comm (10 * g + 3), add_mul, one_mul]
        rw [hmul, Int.mul_emod_right, Set.mem_Icc]
        omega
      · have hk' :
            z ∈ Set.Icc ((k : ℤ) * (10 * g + 3) + (7 * g + 2))
              ((k : ℤ) * (10 * g + 3) + (10 * g + 2)) :=
          ⟨hk.1, by omega⟩
        obtain ⟨hz0, hmod⟩ := nonneg_and_emod_mem_Icc_of_mem_shifted hg (by omega) (by omega) hk'
        exact ⟨hz0, Or.inr (Or.inr hmod)⟩
  · rintro ⟨hz0, h1 | h2 | h3⟩
    · obtain ⟨k, hk⟩ := exists_mem_shifted_of_nonneg_of_emod_mem_Icc hg hz0 h1
      rw [add_zero] at hk
      exact Or.inl ⟨k, hk⟩
    · exact Or.inr (Or.inl (exists_mem_shifted_of_nonneg_of_emod_mem_Icc hg hz0 h2))
    · obtain ⟨k, hk⟩ := exists_mem_shifted_of_nonneg_of_emod_mem_Icc hg hz0 h3
      rw [Set.mem_Icc] at hk
      exact Or.inr (Or.inr ⟨k, hk.1, by omega⟩)

/-- Complement residue characterization of `complementPatternSet g` for $g \ge 2$: an integer `z`
belongs to `complementPatternSet g` if and only if `0 ≤ z` and its Euclidean residue modulo
`10 * g + 3` avoids `[g, 2 * g] ∪ [6 * g + 2, 7 * g + 1]`. -/
theorem mem_complementPatternSet_iff_notMem_mod {g z : ℤ} (hg : 2 ≤ g) :
    z ∈ complementPatternSet g ↔
      0 ≤ z ∧
        z % (10 * g + 3) ∉ Set.Icc g (2 * g) ∪ Set.Icc (6 * g + 2) (7 * g + 1) := by
  rw [mem_complementPatternSet_iff_mod hg]
  have h0 : 0 ≤ z % (10 * g + 3) := Int.emod_nonneg z (by omega)
  have hlt : z % (10 * g + 3) < 10 * g + 3 := Int.emod_lt_of_pos z (by omega)
  simp only [Set.mem_Icc, Set.mem_union]
  omega

/-- For $g \ge 2$, the intersection of `admittedSet g` and `complementPatternSet g` consists
precisely of the three exceptional elements `1`, `2 * g + 1`, and `6 * g + 1`. -/
theorem admittedSet_inter_complementPatternSet {g : ℤ} (hg : 2 ≤ g) :
    admittedSet g ∩ complementPatternSet g = {1, 2 * g + 1, 6 * g + 1} := by
  ext z
  rw [Set.mem_inter_iff, mem_admittedSet_iff_mod hg, mem_complementPatternSet_iff_notMem_mod hg]
  constructor
  · rintro ⟨hz | ⟨_, hmem⟩, _, hnot⟩
    · exact hz
    · exact False.elim (hnot hmem)
  · intro hz
    refine ⟨Or.inl hz, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;>
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]
        simp only [Set.mem_union, Set.mem_Icc]
        omega

/-! ### Inclusion of all 3-sums of $A_g$ in $C$ -/

private lemma admittedSet_residue_cases {g x : ℤ} (hg : 2 ≤ g) (hx : x ∈ admittedSet g) :
    let r := x % (10 * g + 3)
    (x = 1 ∧ r = 1) ∨
      (x = 2 * g + 1 ∧ r = 2 * g + 1) ∨
      (x = 6 * g + 1 ∧ r = 6 * g + 1) ∨
      (g ≤ r ∧ r ≤ 2 * g) ∨
      (6 * g + 2 ≤ r ∧ r ≤ 7 * g + 1) := by
  dsimp only
  rw [mem_admittedSet_iff_mod hg] at hx
  rcases hx with hx_exc | ⟨_, hmod⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx_exc
    rcases hx_exc with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, Int.emod_eq_of_lt (by omega) (by omega)⟩
    · exact Or.inr (Or.inl ⟨rfl, Int.emod_eq_of_lt (by omega) (by omega)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, Int.emod_eq_of_lt (by omega) (by omega)⟩))
  · rcases hmod with hI | hJ
    · rw [Set.mem_Icc] at hI
      exact Or.inr (Or.inr (Or.inr (Or.inl hI)))
    · rw [Set.mem_Icc] at hJ
      exact Or.inr (Or.inr (Or.inr (Or.inr hJ)))

private lemma add_three_emod_cases {m a b c : ℤ} (hm : 0 < m)
    (hlt : a % m + b % m + c % m < 3 * m) :
    let s := a % m + b % m + c % m
    let r := (a + b + c) % m
    (s < m ∧ r = s) ∨
      (m ≤ s ∧ s < 2 * m ∧ r = s - m) ∨
      (2 * m ≤ s ∧ r = s - 2 * m) := by
  dsimp only
  have ha0 : 0 ≤ a % m := Int.emod_nonneg a (ne_of_gt hm)
  have hb0 : 0 ≤ b % m := Int.emod_nonneg b (ne_of_gt hm)
  have hc0 : 0 ≤ c % m := Int.emod_nonneg c (ne_of_gt hm)
  have ha_eq := Int.mul_ediv_add_emod a m
  have hb_eq := Int.mul_ediv_add_emod b m
  have hc_eq := Int.mul_ediv_add_emod c m
  have hsum : a + b + c = (a % m + b % m + c % m) + m * (a / m + b / m + c / m) := by
    rw [mul_add, mul_add]
    omega
  rw [hsum, Int.add_mul_emod_self_left]
  set s := a % m + b % m + c % m
  by_cases hs1 : s < m
  · exact Or.inl ⟨hs1, Int.emod_eq_of_lt (by omega) hs1⟩
  · by_cases hs2 : s < 2 * m
    · refine Or.inr (Or.inl ⟨by omega, hs2, ?_⟩)
      have hs_eq : s = (s - m) + m * 1 := by omega
      conv_lhs => rw [hs_eq]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    · refine Or.inr (Or.inr ⟨by omega, ?_⟩)
      have hs_eq : s = (s - 2 * m) + m * 2 := by omega
      conv_lhs => rw [hs_eq]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

/-- For $g \ge 2$, every sum of three pairwise distinct elements of `admittedSet g` belongs to
`complementPatternSet g`. -/
theorem threeSumSet_admittedSet_subset_complementPatternSet {g : ℤ} (hg : 2 ≤ g) :
    threeSumSet (admittedSet g) ⊆ complementPatternSet g := by
  intro s hs
  rw [mem_threeSumSet] at hs
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, rfl⟩ := hs
  have ha0 : 0 < a := pos_of_mem_admittedSet hg ha
  have hb0 : 0 < b := pos_of_mem_admittedSet hg hb
  have hc0 : 0 < c := pos_of_mem_admittedSet hg hc
  have ha_cls := admittedSet_residue_cases hg ha
  have hb_cls := admittedSet_residue_cases hg hb
  have hc_cls := admittedSet_residue_cases hg hc
  dsimp only at ha_cls hb_cls hc_cls
  have hmod := add_three_emod_cases (m := 10 * g + 3) (a := a) (b := b) (c := c)
    (by omega) (by omega)
  dsimp only at hmod
  rw [mem_complementPatternSet_iff_notMem_mod hg]
  refine ⟨by omega, ?_⟩
  simp only [Set.mem_union, Set.mem_Icc]
  omega

/-- For $g \ge 2$, every forced integer belongs to `complementPatternSet g`. -/
theorem mem_complementPatternSet_of_isForced {g n : ℤ} (hg : 2 ≤ g) (hn : IsForced g n) :
    n ∈ complementPatternSet g :=
  threeSumSet_admittedSet_subset_complementPatternSet hg (isForced_iff.mp hn)

/-! ### Excluding the exceptional elements $1$, $2g + 1$, and $6g + 1$ -/

private lemma eq_one_or_le_of_mem_admittedSet {g x : ℤ} (hg : 2 ≤ g) (hx : x ∈ admittedSet g) :
    x = 1 ∨ g ≤ x := by
  by_cases hle : x ≤ g + 1
  · have hmem : x ∈ ({1, g, g + 1} : Set ℤ) := by
      rw [← admittedSet_inter_Iic_add_one hg]
      exact ⟨hx, hle⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    omega
  · omega

/-- For $g \ge 2$, every forced integer is at least `2 * g + 2 = 1 + g + (g + 1)`. -/
theorem two_mul_add_two_le_of_isForced {g n : ℤ} (hg : 2 ≤ g) (hn : IsForced g n) :
    2 * g + 2 ≤ n := by
  rw [isForced_iff, mem_threeSumSet] at hn
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, rfl⟩ := hn
  have ha0 : 0 < a := pos_of_mem_admittedSet hg ha
  have hb_ge : b = 1 ∨ g ≤ b := eq_one_or_le_of_mem_admittedSet hg hb
  omega

/-- For $g \ge 2$, the lower bound `2 * g + 2` on forced integers is attained by
`1 + g + (g + 1)`. -/
theorem isForced_two_mul_add_two {g : ℤ} (hg : 2 ≤ g) : IsForced g (2 * g + 2) := by
  have hsub : ({1, g, g + 1} : Set ℤ) ⊆ admittedSet g := by
    rw [← admittedSet_inter_Iic_add_one hg]
    exact Set.inter_subset_left
  rw [isForced_iff, mem_threeSumSet]
  exact ⟨1, hsub (Or.inl rfl), g, hsub (Or.inr (Or.inl rfl)),
    g + 1, hsub (Or.inr (Or.inr rfl)), by omega, by omega, by omega⟩

/-- For $g \ge 2$, every sum of three pairwise distinct elements of `admittedSet g` strictly below
`6 * g + 1` is at most `6 * g`. -/
theorem le_six_mul_of_mem_threeSumSet_admittedSet_inter_Iio {g n : ℤ} (hg : 2 ≤ g)
    (hn : n ∈ threeSumSet (admittedSet g ∩ Set.Iio (6 * g + 1))) :
    n ≤ 6 * g := by
  rw [admittedSet_inter_Iio_six_mul_add_one hg, mem_threeSumSet] at hn
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, rfl⟩ := hn
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc] at ha hb hc
  omega

/-- For $g \ge 2$, the upper bound `6 * g` on sums of three distinct elements of `admittedSet g`
strictly below `6 * g + 1` is attained by `(2 * g - 1) + 2 * g + (2 * g + 1)`. -/
theorem six_mul_mem_threeSumSet_admittedSet_inter_Iio {g : ℤ} (hg : 2 ≤ g) :
    6 * g ∈ threeSumSet (admittedSet g ∩ Set.Iio (6 * g + 1)) := by
  rw [admittedSet_inter_Iio_six_mul_add_one hg, mem_threeSumSet]
  exact ⟨2 * g - 1, Or.inr ⟨by omega, by omega⟩,
    2 * g, Or.inr ⟨by omega, by omega⟩,
    2 * g + 1, Or.inr ⟨by omega, le_rfl⟩,
    by omega, by omega, by omega⟩

/-- For $g \ge 2$, the exceptional element `6 * g + 1` is not forced. -/
theorem not_isForced_six_mul_add_one {g : ℤ} (hg : 2 ≤ g) : ¬ IsForced g (6 * g + 1) := by
  intro hn
  rw [isForced_iff_mem_threeSumSet_Iio hg] at hn
  have hle := le_six_mul_of_mem_threeSumSet_admittedSet_inter_Iio hg hn
  omega

/-- For $g \ge 2$, no element of `admittedSet g` is forced. -/
theorem not_isForced_of_mem_admittedSet {g n : ℤ} (hg : 2 ≤ g) (hn : n ∈ admittedSet g) :
    ¬ IsForced g n := by
  intro hforced
  have hC : n ∈ complementPatternSet g := mem_complementPatternSet_of_isForced hg hforced
  have hexc : n ∈ ({1, 2 * g + 1, 6 * g + 1} : Set ℤ) := by
    rw [← admittedSet_inter_complementPatternSet hg]
    exact ⟨hn, hC⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hexc
  rcases hexc with rfl | rfl | rfl
  · have hge := two_mul_add_two_le_of_isForced hg hforced
    omega
  · have hge := two_mul_add_two_le_of_isForced hg hforced
    omega
  · exact not_isForced_six_mul_add_one hg hforced

/-- For $g \ge 2$, `admittedSet g` is disjoint from its restricted 3-sumset
`threeSumSet (admittedSet g)`. -/
theorem disjoint_admittedSet_threeSumSet {g : ℤ} (hg : 2 ≤ g) :
    Disjoint (admittedSet g) (threeSumSet (admittedSet g)) :=
  Set.disjoint_left.mpr fun _ hn hsum ↦
    not_isForced_of_mem_admittedSet hg hn (isForced_iff.mpr hsum)

end Papers.arxiv_2606_17447
