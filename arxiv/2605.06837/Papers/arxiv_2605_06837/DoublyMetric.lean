module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Kratica, Mirjana Čangalović, Vera
   Kovačević-Vujčić, "The strong and doubly metric dimensions of Johnson and Kneser graphs",
   arXiv:2605.06837 (v1), https://arxiv.org/abs/2605.06837v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06837.Basic
public import Papers.arxiv_2605_06837.JohnsonKneserPrelim
public import Papers.arxiv_2605_06837.MetricDimension
public import Papers.arxiv_2605_06837.StrongMetric

/-!
# Doubly Metric Dimension of `J_{n,2}` and `K_{n,2}`

This module formalizes Section 3 ("The doubly metric dimension of $J_{n,2}$ and $K_{n,2}$") of
Kratica, Čangalović, and Kovačević-Vujčić (*The strong and doubly metric dimensions of Johnson and
Kneser graphs*, `arXiv:2605.06837v1`), under standard Lean axioms:

1. **Doubly metric dimension of `J_{n,2}`**:
   - `isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet_of_fifteen_le`,
     `doublyMetricDim_johnsonGraph_two_fin_of_fifteen_le`, and
     `doublyMetricDim_johnsonGraph_two_of_fifteen_le` prove $\psi(J_{n,2}) = \lceil 2n / 3 \rceil$
     for $n \ge 15$ by combining the Bailey--Cameron metric generator with a disjoint block pair.
   - `isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet`,
     `doublyMetricDim_johnsonGraph_fin_five_two`,
     `doublyMetricDim_johnsonGraph_two_fin_of_four_le_fourteen`, and
     `isDoublyMetricBasis_johnsonGraph_two_baileyCameronSet` establish
     $\psi(J_{n,2}) = \lceil 2n / 3 \rceil$ for $4 \le n \le 14$ together with the fact that
     `baileyCameronSet n` is a doubly metric basis of $J_{n,2}$ for all $n \ge 4$.
   - `doublyMetricDim_johnsonGraph_two_fin` and `doublyMetricDim_johnsonGraph_two` combine both
     ranges to obtain $\psi(J_{n,2}) = \lceil 2n / 3 \rceil$ for all $n \ge 4$.
2. **Doubly metric dimension of `K_{n,2}` and the Petersen graph `K_{5,2}`**:
   - `isDoublyResolvingSet_kneserGraph_two_baileyCameronSet_of_fifteen_le`,
     `doublyMetricDim_kneserGraph_two_fin_of_fifteen_le`, and
     `doublyMetricDim_kneserGraph_two_of_fifteen_le` prove $\psi(K_{n,2}) = \lceil 2n / 3 \rceil$
     for $n \ge 15$ via the complement distance relation $d_K(A, B) = 3 - d_J(A, B)$.
   - `isDoublyResolvingSet_kneserGraph_two_baileyCameronSet`,
     `doublyMetricDim_kneserGraph_two_fin_of_six_le_fourteen`, and
     `isDoublyMetricBasis_kneserGraph_two_baileyCameronSet` establish
     $\psi(K_{n,2}) = \lceil 2n / 3 \rceil$ for $6 \le n \le 14$ and show that `baileyCameronSet n`
     is a doubly metric basis of $K_{n,2}$ for all $n \ge 6$, while `petersenDoublyBasis`,
     `doublyMetricDim_kneserGraph_fin_five_two`, and `isDoublyMetricBasis_petersenDoublyBasis`
     prove $\psi(K_{5,2}) = 3$ with explicit doubly metric basis $\{\{0, 1\}, \{0, 2\}, \{0, 3\}\}$.
   - `doublyMetricDim_kneserGraph_two_fin` and `doublyMetricDim_kneserGraph_two` combine both
     ranges to obtain $\psi(K_{n,2}) = \lceil 2n / 3 \rceil$ for all $n \ge 6$.
3. **Intended-domain joint non-vacuity witnesses**:
   - `intended_domain_witness_fifteen_two` simultaneously evaluates strong and doubly metric
     dimensions on $J_{15,2}$ (`91` and `10`) and $K_{15,2}$ (`98` and `10`), and
     `intended_domain_witness_eight_three` evaluates strong metric dimensions on $J_{8,3}$ (`35`)
     and $K_{8,3}$ (`54`).

## Main declarations

* `Papers.arxiv_2605_06837.isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet_of_fifteen_le`,
  `Papers.arxiv_2605_06837.isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet`,
  `Papers.arxiv_2605_06837.doublyMetricDim_johnsonGraph_fin_five_two`,
  `Papers.arxiv_2605_06837.doublyMetricDim_johnsonGraph_two_fin_of_fifteen_le`,
  `Papers.arxiv_2605_06837.doublyMetricDim_johnsonGraph_two_of_fifteen_le`,
  `Papers.arxiv_2605_06837.doublyMetricDim_johnsonGraph_two_fin_of_four_le_fourteen`,
  `Papers.arxiv_2605_06837.isDoublyMetricBasis_johnsonGraph_two_baileyCameronSet`,
  `Papers.arxiv_2605_06837.doublyMetricDim_johnsonGraph_two_fin`,
  `Papers.arxiv_2605_06837.doublyMetricDim_johnsonGraph_two`.
* `Papers.arxiv_2605_06837.isDoublyResolvingSet_kneserGraph_two_baileyCameronSet_of_fifteen_le`,
  `Papers.arxiv_2605_06837.isDoublyResolvingSet_kneserGraph_two_baileyCameronSet`,
  `Papers.arxiv_2605_06837.petersenDoublyBasis`,
  `Papers.arxiv_2605_06837.doublyMetricDim_kneserGraph_fin_five_two`,
  `Papers.arxiv_2605_06837.isDoublyMetricBasis_petersenDoublyBasis`,
  `Papers.arxiv_2605_06837.doublyMetricDim_kneserGraph_two_fin_of_fifteen_le`,
  `Papers.arxiv_2605_06837.doublyMetricDim_kneserGraph_two_of_fifteen_le`,
  `Papers.arxiv_2605_06837.doublyMetricDim_kneserGraph_two_fin_of_six_le_fourteen`,
  `Papers.arxiv_2605_06837.isDoublyMetricBasis_kneserGraph_two_baileyCameronSet`,
  `Papers.arxiv_2605_06837.doublyMetricDim_kneserGraph_two_fin`,
  `Papers.arxiv_2605_06837.doublyMetricDim_kneserGraph_two`.
* `Papers.arxiv_2605_06837.intended_domain_witness_fifteen_two`,
  `Papers.arxiv_2605_06837.intended_domain_witness_eight_three`.

## Source correspondence

* `paper.tex` (`arXiv:2605.06837v1`), Section 3 (lines 488--580):
  * Theorem `\ref{j2}` and Eq. `\eqref{dbas}`:
    `isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet_of_fifteen_le`,
    `doublyMetricDim_johnsonGraph_two_fin_of_fifteen_le`,
    `doublyMetricDim_johnsonGraph_two_of_fifteen_le`.
  * Observation `\ref{j2o}`:
    `isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet`,
    `doublyMetricDim_johnsonGraph_fin_five_two`,
    `doublyMetricDim_johnsonGraph_two_fin_of_four_le_fourteen`,
    `isDoublyMetricBasis_johnsonGraph_two_baileyCameronSet`.
  * Corollary `\ref{j2b}`:
    `doublyMetricDim_johnsonGraph_two_fin`, `doublyMetricDim_johnsonGraph_two`.
  * Theorem `\ref{k2}`:
    `isDoublyResolvingSet_kneserGraph_two_baileyCameronSet_of_fifteen_le`,
    `doublyMetricDim_kneserGraph_two_fin_of_fifteen_le`,
    `doublyMetricDim_kneserGraph_two_of_fifteen_le`.
  * Observation `\ref{k2a}`:
    `isDoublyResolvingSet_kneserGraph_two_baileyCameronSet`,
    `petersenDoublyBasis`, `petersenDoublyBasis_def`, `card_petersenDoublyBasis`,
    `doublyMetricDim_kneserGraph_fin_five_two`, `isDoublyMetricBasis_petersenDoublyBasis`,
    `doublyMetricDim_kneserGraph_two_fin_of_six_le_fourteen`,
    `isDoublyMetricBasis_kneserGraph_two_baileyCameronSet`.
  * Corollary `\ref{k2b}`:
    `doublyMetricDim_kneserGraph_two_fin`, `doublyMetricDim_kneserGraph_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_06837

open Finset

/-! ### 1. Combinatorial Helpers on `baileyCameronSet` -/

section BaileyCameronHelpers

private def mkPair {n : ℕ} (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    {s : Finset (Fin n) // s.card = 2} :=
  ⟨{(⟨a, ha⟩ : Fin n), ⟨b, hb⟩}, Finset.card_pair (fun h ↦ hab (Fin.ext_iff.mp h))⟩

private lemma mem_mkPair_iff {n a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b) (x : Fin n) :
    x ∈ (mkPair a b ha hb hab).1 ↔ x.1 = a ∨ x.1 = b := by
  simp [mkPair, Fin.ext_iff]

private lemma mem_baileyCameron_iff {n : ℕ} (s : {s : Finset (Fin n) // s.card = 2}) :
    s ∈ baileyCameronSet n ↔
      let t := n / 3
      (∃ j < t, ∃ h1 : 3 * j + 1 < n, ∃ h2 : 3 * j + 2 < n,
        s.1 = {(⟨3 * j, by omega⟩ : Fin n), ⟨3 * j + 1, h1⟩} ∨
        s.1 = {(⟨3 * j + 1, h1⟩ : Fin n), ⟨3 * j + 2, h2⟩}) ∨
      (n % 3 = 1 ∧ 1 ≤ t ∧ ∃ h1 : 3 * t < n,
        s.1 = {(⟨3 * t - 2, by omega⟩ : Fin n), ⟨3 * t, h1⟩}) ∨
      (n % 3 = 2 ∧ 1 ≤ t ∧ ∃ h1 : 3 * t + 1 < n,
        (s.1 = {(⟨3 * t - 2, by omega⟩ : Fin n), ⟨3 * t, by omega⟩} ∨
         s.1 = {(⟨3 * t - 2, by omega⟩ : Fin n), ⟨3 * t + 1, h1⟩})) :=
  mem_baileyCameronSet_iff s

private lemma mkPair_left_mem {n j : ℕ} (hj : j < n / 3) :
    mkPair (3 * j) (3 * j + 1) (by omega) (by omega) (by omega) ∈ baileyCameronSet n := by
  rw [mem_baileyCameron_iff]
  exact Or.inl ⟨j, hj, by omega, by omega, Or.inl rfl⟩

private lemma mkPair_right_mem {n j : ℕ} (hj : j < n / 3) :
    mkPair (3 * j + 1) (3 * j + 2) (by omega) (by omega) (by omega) ∈ baileyCameronSet n := by
  rw [mem_baileyCameron_iff]
  exact Or.inl ⟨j, hj, by omega, by omega, Or.inr rfl⟩

private lemma mkPair_tail_mem {n : ℕ} (ht : 1 ≤ n / 3) (hmod : n % 3 = 1 ∨ n % 3 = 2) :
    mkPair (3 * (n / 3) - 2) (3 * (n / 3)) (by omega) (by omega) (by omega) ∈
      baileyCameronSet n := by
  rw [mem_baileyCameron_iff]
  rcases hmod with hm | hm
  · exact Or.inr (Or.inl ⟨hm, ht, by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨hm, ht, by omega, Or.inl rfl⟩)

private lemma mkPair_tail_two_mem {n : ℕ} (ht : 1 ≤ n / 3) (hmod : n % 3 = 2) :
    mkPair (3 * (n / 3) - 2) (3 * (n / 3) + 1) (by omega) (by omega) (by omega) ∈
      baileyCameronSet n := by
  rw [mem_baileyCameron_iff]
  exact Or.inr (Or.inr ⟨hmod, ht, by omega, Or.inr rfl⟩)

private lemma dist_johnson_two_of_disjoint {n : ℕ}
    {A Y : {s : Finset (Fin n) // s.card = 2}} (h : Disjoint A.1 Y.1) :
    (SimpleGraph.johnsonGraph (Fin n) 2).dist A Y = 2 := by
  rw [SimpleGraph.dist_johnsonGraph,
    Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp h)]

private lemma dist_kneser_two_of_disjoint {n : ℕ}
    {A X : {s : Finset (Fin n) // s.card = 2}} (h : Disjoint A.1 X.1) :
    (SimpleGraph.kneserGraph (Fin n) 2).dist A X = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr
    ((SimpleGraph.kneserGraph_adj_iff_disjoint (by omega) A X).mpr h)

private lemma dist_kneser_two_of_not_disjoint {n : ℕ} (hn : 5 ≤ n)
    {A X : {s : Finset (Fin n) // s.card = 2}} (hne : A ≠ X) (hnd : ¬ Disjoint A.1 X.1) :
    (SimpleGraph.kneserGraph (Fin n) 2).dist A X = 2 := by
  rw [dist_kneserGraph_two_add_dist_johnsonGraph_two (by simpa using hn) hne,
    SimpleGraph.dist_johnsonGraph]
  have hpos : 0 < (A.1 ∩ X.1).card :=
    Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnd)
  have hlt2 : (A.1 ∩ X.1).card < 2 := by
    by_contra hge
    have hle2 : (A.1 ∩ X.1).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    have heq2 : (A.1 ∩ X.1).card = 2 := by omega
    have hA : A.1 ∩ X.1 = A.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [heq2, A.2])
    have hX : A.1 ∩ X.1 = X.1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [heq2, X.2])
    exact hne (Subtype.ext (hA.symm.trans hX))
  omega

private lemma exists_mem_baileyCameron_inter {n : ℕ}
    {B : {s : Finset (Fin n) // s.card = 2}} (hB : B ∈ baileyCameronSet n) :
    ∃ X ∈ baileyCameronSet n, X ≠ B ∧ ¬ Disjoint B.1 X.1 := by
  rw [mem_baileyCameron_iff] at hB
  rcases hB with ⟨j, hj, h1, h2, hB1 | hB2⟩ | ⟨_, ht, h1, hBt⟩ | ⟨_, ht, h1, hBt1 | hBt2⟩
  · let X := mkPair (n := n) (3 * j + 1) (3 * j + 2) h1 h2 (by omega)
    refine ⟨X, mkPair_right_mem hj, fun heq ↦ ?_, Finset.not_disjoint_iff.mpr ?_⟩
    · have hm : (⟨3 * j + 2, h2⟩ : Fin n) ∈ B.1 := by
        rw [← congrArg Subtype.val heq]; simp [X, mkPair]
      rw [hB1, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff] at hm
      dsimp only at hm; omega
    · exact ⟨⟨3 * j + 1, h1⟩, by rw [hB1]; simp, by simp [X, mkPair]⟩
  · let X := mkPair (n := n) (3 * j) (3 * j + 1) (by omega) h1 (by omega)
    refine ⟨X, mkPair_left_mem hj, fun heq ↦ ?_, Finset.not_disjoint_iff.mpr ?_⟩
    · have hm : (⟨3 * j, by omega⟩ : Fin n) ∈ B.1 := by
        rw [← congrArg Subtype.val heq]; simp [X, mkPair]
      rw [hB2, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff] at hm
      dsimp only at hm; omega
    · exact ⟨⟨3 * j + 1, h1⟩, by rw [hB2]; simp, by simp [X, mkPair]⟩
  · let X := mkPair (n := n) (3 * (n / 3 - 1)) (3 * (n / 3 - 1) + 1)
      (by omega) (by omega) (by omega)
    refine ⟨X, mkPair_left_mem (by omega), fun heq ↦ ?_, Finset.not_disjoint_iff.mpr ?_⟩
    · have hm : (⟨3 * (n / 3), h1⟩ : Fin n) ∈ X.1 := by
        rw [congrArg Subtype.val heq, hBt]; simp
      rw [mem_mkPair_iff] at hm; dsimp only at hm; omega
    · refine ⟨⟨3 * (n / 3) - 2, by omega⟩, by rw [hBt]; simp, ?_⟩
      rw [mem_mkPair_iff]; dsimp only; omega
  · let X := mkPair (n := n) (3 * (n / 3 - 1)) (3 * (n / 3 - 1) + 1)
      (by omega) (by omega) (by omega)
    refine ⟨X, mkPair_left_mem (by omega), fun heq ↦ ?_, Finset.not_disjoint_iff.mpr ?_⟩
    · have hm : (⟨3 * (n / 3), by omega⟩ : Fin n) ∈ X.1 := by
        rw [congrArg Subtype.val heq, hBt1]; simp
      rw [mem_mkPair_iff] at hm; dsimp only at hm; omega
    · refine ⟨⟨3 * (n / 3) - 2, by omega⟩, by rw [hBt1]; simp, ?_⟩
      rw [mem_mkPair_iff]; dsimp only; omega
  · let X := mkPair (n := n) (3 * (n / 3 - 1)) (3 * (n / 3 - 1) + 1)
      (by omega) (by omega) (by omega)
    refine ⟨X, mkPair_left_mem (by omega), fun heq ↦ ?_, Finset.not_disjoint_iff.mpr ?_⟩
    · have hm : (⟨3 * (n / 3) + 1, h1⟩ : Fin n) ∈ X.1 := by
        rw [congrArg Subtype.val heq, hBt2]; simp
      rw [mem_mkPair_iff] at hm; dsimp only at hm; omega
    · refine ⟨⟨3 * (n / 3) - 2, by omega⟩, by rw [hBt2]; simp, ?_⟩
      rw [mem_mkPair_iff]; dsimp only; omega

private lemma no_pos_inter_diff_of_nine_le {n : ℕ} (hn : 9 ≤ n)
    (A B : {s : Finset (Fin n) // s.card = 2})
    (hpos : ∀ X ∈ baileyCameronSet n, (A.1 ∩ X.1).card + 1 ≤ (B.1 ∩ X.1).card) : False := by
  let X₀ := mkPair (n := n) 0 1 (by omega) (by omega) (by omega)
  let X₁ := mkPair (n := n) 3 4 (by omega) (by omega) (by omega)
  let X₂ := mkPair (n := n) 6 7 (by omega) (by omega) (by omega)
  have h0 : 0 < (B.1 ∩ X₀.1).card := by
    have := hpos X₀ (by simpa [X₀] using mkPair_left_mem (n := n) (j := 0) (by omega)); omega
  have h1 : 0 < (B.1 ∩ X₁.1).card := by
    have := hpos X₁ (by simpa [X₁] using mkPair_left_mem (n := n) (j := 1) (by omega)); omega
  have h2 : 0 < (B.1 ∩ X₂.1).card := by
    have := hpos X₂ (by simpa [X₂] using mkPair_left_mem (n := n) (j := 2) (by omega)); omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp h0
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp h1
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp h2
  obtain ⟨hx₀B, hx₀X⟩ := Finset.mem_inter.mp hx₀
  obtain ⟨hx₁B, hx₁X⟩ := Finset.mem_inter.mp hx₁
  obtain ⟨hx₂B, hx₂X⟩ := Finset.mem_inter.mp hx₂
  rw [mem_mkPair_iff] at hx₀X hx₁X hx₂X
  have hne01 : x₀ ≠ x₁ := fun h ↦ by have := congrArg Fin.val h; omega
  have hne02 : x₀ ≠ x₂ := fun h ↦ by have := congrArg Fin.val h; omega
  have hne12 : x₁ ≠ x₂ := fun h ↦ by have := congrArg Fin.val h; omega
  have hsub : ({x₀, x₁, x₂} : Finset (Fin n)) ⊆ B.1 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12, B.2] at hcard
  omega

private lemma no_pos_inter_diff_of_six_le_eight {n : ℕ} (hn6 : 6 ≤ n) (hn8 : n ≤ 8)
    (A B : {s : Finset (Fin n) // s.card = 2})
    (hpos : ∀ X ∈ baileyCameronSet n, (A.1 ∩ X.1).card + 1 ≤ (B.1 ∩ X.1).card) : False := by
  let P₀ := mkPair (n := n) 0 1 (by omega) (by omega) (by omega)
  let Q₀ := mkPair (n := n) 1 2 (by omega) (by omega) (by omega)
  let P₁ := mkPair (n := n) 3 4 (by omega) (by omega) (by omega)
  let Q₁ := mkPair (n := n) 4 5 (by omega) (by omega) (by omega)
  have hP₀ : P₀ ∈ baileyCameronSet n := by
    simpa [P₀] using mkPair_left_mem (n := n) (j := 0) (by omega)
  have hQ₀ : Q₀ ∈ baileyCameronSet n := by
    simpa [Q₀] using mkPair_right_mem (n := n) (j := 0) (by omega)
  have hP₁ : P₁ ∈ baileyCameronSet n := by
    simpa [P₁] using mkPair_left_mem (n := n) (j := 1) (by omega)
  have hQ₁ : Q₁ ∈ baileyCameronSet n := by
    simpa [Q₁] using mkPair_right_mem (n := n) (j := 1) (by omega)
  have hp0_pos : 0 < (B.1 ∩ P₀.1).card := by have := hpos P₀ hP₀; omega
  have hp1_pos : 0 < (B.1 ∩ P₁.1).card := by have := hpos P₁ hP₁; omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hp0_pos
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp hp1_pos
  obtain ⟨hx₀B, hx₀P⟩ := Finset.mem_inter.mp hx₀
  obtain ⟨hx₁B, hx₁P⟩ := Finset.mem_inter.mp hx₁
  rw [mem_mkPair_iff] at hx₀P hx₁P
  have hne01 : x₀ ≠ x₁ := fun h ↦ by have := congrArg Fin.val h; omega
  have hBeq : B.1 = {x₀, x₁} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hx₀B (Finset.singleton_subset_iff.mpr hx₁B))
    (by rw [B.2, Finset.card_pair hne01])).symm
  have hq0_pos : 0 < (B.1 ∩ Q₀.1).card := by have := hpos Q₀ hQ₀; omega
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hq0_pos
  obtain ⟨hy₀B, hy₀Q⟩ := Finset.mem_inter.mp hy₀
  rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hy₀B
  rw [mem_mkPair_iff] at hy₀Q
  have hx₀_val : x₀.1 = 1 := by rcases hy₀B with rfl | rfl <;> omega
  have hq1_pos : 0 < (B.1 ∩ Q₁.1).card := by have := hpos Q₁ hQ₁; omega
  obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp hq1_pos
  obtain ⟨hy₁B, hy₁Q⟩ := Finset.mem_inter.mp hy₁
  rw [hBeq, Finset.mem_insert, Finset.mem_singleton] at hy₁B
  rw [mem_mkPair_iff] at hy₁Q
  have hx₁_val : x₁.1 = 4 := by rcases hy₁B with rfl | rfl <;> omega
  have hcard1 : ∀ {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b),
      ((a = 1 ∨ b = 1) ∧ a ≠ 4 ∧ b ≠ 4) ∨ ((a = 4 ∨ b = 4) ∧ a ≠ 1 ∧ b ≠ 1) →
      (B.1 ∩ (mkPair a b ha hb hab).1).card = 1 := by
    intro a b ha hb hab hcond
    rcases hcond with ⟨h1, na4, nb4⟩ | ⟨h4, na1, nb1⟩
    · have hinter : B.1 ∩ (mkPair a b ha hb hab).1 = {x₀} := by
        ext z
        simp only [hBeq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          mem_mkPair_iff, Fin.ext_iff, hx₀_val, hx₁_val]
        omega
      rw [hinter, Finset.card_singleton]
    · have hinter : B.1 ∩ (mkPair a b ha hb hab).1 = {x₁} := by
        ext z
        simp only [hBeq, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          mem_mkPair_iff, Fin.ext_iff, hx₀_val, hx₁_val]
        omega
      rw [hinter, Finset.card_singleton]
  have hA_disj : ∀ {a b : ℕ} (ha : a < n) (hb : b < n) (hab : a ≠ b),
      mkPair a b ha hb hab ∈ baileyCameronSet n →
      (((a = 1 ∨ b = 1) ∧ a ≠ 4 ∧ b ≠ 4) ∨ ((a = 4 ∨ b = 4) ∧ a ≠ 1 ∧ b ≠ 1)) →
      ∀ z ∈ A.1, z.1 ≠ a ∧ z.1 ≠ b := by
    intro a b ha hb hab hmem hcond z hzA
    have hle := hpos _ hmem
    rw [hcard1 ha hb hab hcond] at hle
    have hzero : A.1 ∩ (mkPair a b ha hb hab).1 = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨fun hza ↦ ?_, fun hzb ↦ ?_⟩
    · have : z ∈ A.1 ∩ (mkPair a b ha hb hab).1 :=
        Finset.mem_inter.mpr ⟨hzA, (mem_mkPair_iff ha hb hab z).mpr (Or.inl hza)⟩
      rw [hzero] at this; simp at this
    · have : z ∈ A.1 ∩ (mkPair a b ha hb hab).1 :=
        Finset.mem_inter.mpr ⟨hzA, (mem_mkPair_iff ha hb hab z).mpr (Or.inr hzb)⟩
      rw [hzero] at this; simp at this
  have hA_ge6 : ∀ z ∈ A.1, 6 ≤ z.1 := by
    intro z hzA
    have h01 := hA_disj (a := 0) (b := 1) (by omega) (by omega) (by omega) hP₀ (by omega) z hzA
    have h12 := hA_disj (a := 1) (b := 2) (by omega) (by omega) (by omega) hQ₀ (by omega) z hzA
    have h34 := hA_disj (a := 3) (b := 4) (by omega) (by omega) (by omega) hP₁ (by omega) z hzA
    have h45 := hA_disj (a := 4) (b := 5) (by omega) (by omega) (by omega) hQ₁ (by omega) z hzA
    omega
  obtain ⟨a₁, a₂, ha12, hAeq⟩ := Finset.card_eq_two.mp A.2
  have ha₁6 : 6 ≤ a₁.1 := hA_ge6 a₁ (hAeq ▸ Finset.mem_insert_self _ _)
  have ha₂6 : 6 ≤ a₂.1 := hA_ge6 a₂ (hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have ha₁lt : a₁.1 < n := a₁.isLt
  have ha₂lt : a₂.1 < n := a₂.isLt
  have ha_ne_val : a₁.1 ≠ a₂.1 := fun h ↦ ha12 (Fin.ext h)
  have hn_eq8 : n = 8 := by omega
  have hR : mkPair (n := n) 4 6 (by omega) (by omega) (by omega) ∈ baileyCameronSet n := by
    have htail := mkPair_tail_mem (n := n) (by omega) (by omega)
    have h1 : 3 * (n / 3) - 2 = 4 := by omega
    have h2 : 3 * (n / 3) = 6 := by omega
    simpa only [h1, h2] using htail
  have hA_no46 := hA_disj (a := 4) (b := 6) (by omega) (by omega) (by omega) hR (by omega)
  have ha₁_no6 := (hA_no46 a₁ (hAeq ▸ Finset.mem_insert_self _ _)).2
  have ha₂_no6 := (hA_no46 a₂ (hAeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2
  omega

private lemma no_pos_inter_diff_of_four_le_five {n : ℕ} (hn4 : 4 ≤ n) (hn5 : n ≤ 5)
    (A B : {s : Finset (Fin n) // s.card = 2})
    (hpos : ∀ X ∈ baileyCameronSet n, (A.1 ∩ X.1).card + 1 ≤ (B.1 ∩ X.1).card) : False := by
  let c : Fin n := ⟨1, by omega⟩
  have hstar : ∀ z : Fin n, z ≠ c →
      ∃ X ∈ baileyCameronSet n, X.1 = {c, z} := by
    intro z hzc
    have hz_lt : z.1 < n := z.isLt
    have hzne : z.1 ≠ 1 := fun h ↦ hzc (Fin.ext h)
    rcases (show z.1 = 0 ∨ z.1 = 2 ∨ z.1 = 3 ∨ z.1 = 4 by omega) with hz0 | hz2 | hz3 | hz4
    · refine ⟨mkPair (n := n) 0 1 (by omega) (by omega) (by omega),
        by simpa using mkPair_left_mem (n := n) (j := 0) (by omega), ?_⟩
      ext w; simp [mkPair, c, Fin.ext_iff, hz0, or_comm]
    · refine ⟨mkPair (n := n) 1 2 (by omega) (by omega) (by omega),
        by simpa using mkPair_right_mem (n := n) (j := 0) (by omega), ?_⟩
      ext w; simp [mkPair, c, Fin.ext_iff, hz2]
    · refine ⟨mkPair (n := n) 1 3 (by omega) (by omega) (by omega), ?_, ?_⟩
      · have htail := mkPair_tail_mem (n := n) (by omega) (by omega)
        have ht1 : 3 * (n / 3) - 2 = 1 := by omega
        have ht3 : 3 * (n / 3) = 3 := by omega
        simpa only [ht1, ht3] using htail
      · ext w; simp [mkPair, c, Fin.ext_iff, hz3]
    · refine ⟨mkPair (n := n) 1 4 (by omega) (by omega) (by omega), ?_, ?_⟩
      · have htail := mkPair_tail_two_mem (n := n) (by omega) (by omega)
        have ht1 : 3 * (n / 3) - 2 = 1 := by omega
        have ht4 : 3 * (n / 3) + 1 = 4 := by omega
        simpa only [ht1, ht4] using htail
      · ext w; simp [mkPair, c, Fin.ext_iff, hz4]
  have hcB : c ∈ B.1 := by
    by_contra hncB
    have hmemB : ∀ z : Fin n, z ≠ c → z ∈ B.1 := by
      intro z hzc
      obtain ⟨X, hX, hXeq⟩ := hstar z hzc
      have hx_pos : 0 < (B.1 ∩ X.1).card := by have := hpos X hX; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hx_pos
      obtain ⟨hwB, hwX⟩ := Finset.mem_inter.mp hw
      rw [hXeq, Finset.mem_insert, Finset.mem_singleton] at hwX
      rcases hwX with rfl | rfl
      · exact (hncB hwB).elim
      · exact hwB
    have hsub :
        ({(⟨0, by omega⟩ : Fin n), ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin n)) ⊆ B.1 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;>
        exact hmemB _ (fun h ↦ by have := Fin.ext_iff.mp h; dsimp [c] at this; omega)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_pair (by simp [Fin.ext_iff]), B.2] at hcard
    omega
  obtain ⟨b₁, b₂, hb12, hBeq⟩ := Finset.card_eq_two.mp B.2
  have hc_or : c = b₁ ∨ c = b₂ := by
    have := hBeq ▸ hcB
    simpa [Finset.mem_insert, Finset.mem_singleton] using this
  obtain ⟨y, hyc, hBy⟩ : ∃ y : Fin n, y ≠ c ∧ B.1 = {c, y} := by
    rcases hc_or with rfl | rfl
    · exact ⟨b₂, hb12.symm, hBeq⟩
    · exact ⟨b₁, hb12, by rw [hBeq, Finset.pair_comm]⟩
  have hex_z : ∃ z : Fin n, z ≠ c ∧ z ≠ y := by
    by_cases hy0 : y = ⟨0, by omega⟩
    · exact ⟨⟨2, by omega⟩, fun h ↦ by have := Fin.ext_iff.mp h; dsimp [c] at this; omega,
        fun h ↦ by have := Fin.ext_iff.mp (h.trans hy0); dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ by have := Fin.ext_iff.mp h; dsimp [c] at this; omega,
        fun h ↦ hy0 h.symm⟩
  obtain ⟨z₀, hz₀c, hz₀y⟩ := hex_z
  have hzeroA : ∀ z : Fin n, z ≠ c → z ≠ y → A.1 ∩ {c, z} = ∅ := by
    intro z hzc hzy
    obtain ⟨X, hX, hXeq⟩ := hstar z hzc
    have hB1 : B.1 ∩ X.1 = {c} := by
      rw [hBy, hXeq]
      ext w
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hwy ↦
        h2.elim id fun hwz ↦ (hzy (hwz.symm.trans hwy)).elim, fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
    have hle := hpos X hX
    rw [hB1, Finset.card_singleton] at hle
    rw [← hXeq]
    exact Finset.card_eq_zero.mp (by omega)
  have hcA : c ∉ A.1 := fun hm ↦ by
    have : c ∈ A.1 ∩ ({c, z₀} : Finset (Fin n)) := Finset.mem_inter.mpr ⟨hm, by simp⟩
    rw [hzeroA z₀ hz₀c hz₀y] at this; simp at this
  have hsubA : A.1 ⊆ {y} := by
    intro w hwA
    rw [Finset.mem_singleton]
    by_contra hwy
    have hwc : w ≠ c := fun h ↦ hcA (h ▸ hwA)
    have : w ∈ A.1 ∩ ({c, w} : Finset (Fin n)) := Finset.mem_inter.mpr ⟨hwA, by simp⟩
    rw [hzeroA w hwc hwy] at this; simp at this
  have hcardA := Finset.card_le_card hsubA
  rw [A.2, Finset.card_singleton] at hcardA
  omega

private lemma isDoublyResolvingSet_johnson_of_no_pos_inter_diff {n : ℕ} (hn : 4 ≤ n)
    (hno : ∀ A B : {s : Finset (Fin n) // s.card = 2},
      (∀ X ∈ baileyCameronSet n, (A.1 ∩ X.1).card + 1 ≤ (B.1 ∩ X.1).card) → False) :
    IsDoublyResolvingSet (SimpleGraph.johnsonGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2}) := by
  rw [isDoublyResolvingSet_def]
  intro A B hne
  by_contra hnot
  push Not at hnot
  have hconn := SimpleGraph.connected_johnsonGraph (V := Fin n) (r := 2) (by simpa using by omega)
  obtain ⟨X₀, hX₀, hd₀⟩ := (hconn.isMetricGenerator_iff_dist _).mp
    (isMetricGenerator_johnsonGraph_two_baileyCameronSet hn) hne
  rw [SimpleGraph.dist_comm (u := X₀) (v := A),
    SimpleGraph.dist_comm (u := X₀) (v := B)] at hd₀
  have hsub_eq : ∀ X ∈ baileyCameronSet n,
      ((B.1 ∩ X.1).card : ℤ) - ((A.1 ∩ X.1).card : ℤ) =
        ((B.1 ∩ X₀.1).card : ℤ) - ((A.1 ∩ X₀.1).card : ℤ) := by
    intro X hX
    have heq := hnot X hX X₀ hX₀
    rw [doublyResolves_iff_sub_ne, not_ne_iff] at heq
    rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph,
      SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph] at heq
    have hAX : (A.1 ∩ X.1).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    have hBX : (B.1 ∩ X.1).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq B.2
    have hAX₀ : (A.1 ∩ X₀.1).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    have hBX₀ : (B.1 ∩ X₀.1).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq B.2
    omega
  have hc_ne : ((B.1 ∩ X₀.1).card : ℤ) - ((A.1 ∩ X₀.1).card : ℤ) ≠ 0 := by
    intro h0
    apply hd₀
    rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph]
    omega
  rcases (show 1 ≤ ((B.1 ∩ X₀.1).card : ℤ) - ((A.1 ∩ X₀.1).card : ℤ) ∨
      1 ≤ ((A.1 ∩ X₀.1).card : ℤ) - ((B.1 ∩ X₀.1).card : ℤ) by omega) with hpos | hneg
  · exact hno A B fun X hX ↦ by have := hsub_eq X hX; omega
  · exact hno B A fun X hX ↦ by have := hsub_eq X hX; omega

end BaileyCameronHelpers

/-! ### 2. Doubly Metric Dimension of `J_{n,2}` -/

section JohnsonDoublyMetric

/-- For `n ≥ 15`, `baileyCameronSet n` is a doubly resolving set of
`SimpleGraph.johnsonGraph (Fin n) 2` via the resolving-plus-equidistant disjoint-block criterion. -/
theorem isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet_of_fifteen_le {n : ℕ}
    (hn : 15 ≤ n) :
    IsDoublyResolvingSet (SimpleGraph.johnsonGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2}) := by
  have hconn := SimpleGraph.connected_johnsonGraph (V := Fin n) (r := 2) (by simpa using by omega)
  refine isDoublyResolvingSet_of_resolves_and_eq_dist (fun A B hne ↦ ?_) (fun A B _ ↦ ?_)
  · obtain ⟨X, hX, hd⟩ := (hconn.isMetricGenerator_iff_dist _).mp
      (isMetricGenerator_johnsonGraph_two_baileyCameronSet (by omega)) hne
    exact ⟨X, hX, by simpa only [SimpleGraph.dist_comm] using hd⟩
  · obtain ⟨Y, hY, hdA, hdB⟩ := exists_mem_baileyCameronSet_disjoint hn A B
    exact ⟨Y, hY, (dist_johnson_two_of_disjoint hdA).trans (dist_johnson_two_of_disjoint hdB).symm⟩

private lemma isDoublyResolvingSet_johnson_of_four_le_fourteen {n : ℕ}
    (hn4 : 4 ≤ n) (hn14 : n ≤ 14) :
    IsDoublyResolvingSet (SimpleGraph.johnsonGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2}) := by
  rcases (show n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isDoublyResolvingSet_johnson_of_no_pos_inter_diff (by omega)
      (no_pos_inter_diff_of_four_le_five (by omega) (by omega))
  · exact isDoublyResolvingSet_johnson_of_no_pos_inter_diff (by omega)
      (no_pos_inter_diff_of_four_le_five (by omega) (by omega))
  · exact isDoublyResolvingSet_johnson_of_no_pos_inter_diff (by omega)
      (no_pos_inter_diff_of_six_le_eight (by omega) (by omega))
  · exact isDoublyResolvingSet_johnson_of_no_pos_inter_diff (by omega)
      (no_pos_inter_diff_of_six_le_eight (by omega) (by omega))
  · exact isDoublyResolvingSet_johnson_of_no_pos_inter_diff (by omega)
      (no_pos_inter_diff_of_six_le_eight (by omega) (by omega))
  · exact isDoublyResolvingSet_johnson_of_no_pos_inter_diff (by omega)
      (no_pos_inter_diff_of_nine_le (by omega))
  · exact isDoublyResolvingSet_johnson_of_no_pos_inter_diff (by omega)
      (no_pos_inter_diff_of_nine_le (by omega))
  · exact isDoublyResolvingSet_johnson_of_no_pos_inter_diff (by omega)
      (no_pos_inter_diff_of_nine_le (by omega))
  · exact isDoublyResolvingSet_johnson_of_no_pos_inter_diff (by omega)
      (no_pos_inter_diff_of_nine_le (by omega))
  · exact isDoublyResolvingSet_johnson_of_no_pos_inter_diff (by omega)
      (no_pos_inter_diff_of_nine_le (by omega))
  · exact isDoublyResolvingSet_johnson_of_no_pos_inter_diff (by omega)
      (no_pos_inter_diff_of_nine_le (by omega))

/-- For all `n ≥ 4`, `baileyCameronSet n` is a doubly resolving set of
`SimpleGraph.johnsonGraph (Fin n) 2`. -/
theorem isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet {n : ℕ} (hn : 4 ≤ n) :
    IsDoublyResolvingSet (SimpleGraph.johnsonGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2}) := by
  by_cases hn14 : n ≤ 14
  · exact isDoublyResolvingSet_johnson_of_four_le_fourteen hn hn14
  · exact isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet_of_fifteen_le (by omega)

private def vertexDegFive (D : Finset {s : Finset (Fin 5) // s.card = 2}) (v : Fin 5) : ℕ :=
  (D.filter fun X ↦ v ∈ X.1).card

private lemma pairSubtype_ne {α : Type*} [DecidableEq α] {u x v y : α}
    (hux : u ≠ x) (hvy : v ≠ y) (huv : u ≠ v) (huy : u ≠ y) :
    (⟨{u, x}, Finset.card_pair hux⟩ : {s : Finset α // s.card = 2}) ≠
      ⟨{v, y}, Finset.card_pair hvy⟩ := fun h ↦ by
  have hval : ({u, x} : Finset α) = {v, y} := congrArg Subtype.val h
  have hm : u ∈ ({v, y} : Finset α) := hval ▸ Finset.mem_insert_self u _
  rcases Finset.mem_insert.mp hm with rfl | hm'
  · exact huv rfl
  · exact huy (Finset.mem_singleton.mp hm')

private lemma exists_compl_pair_five {u v : Fin 5} (huv : u ≠ v) :
    ∃ z : Fin 5, z ≠ u ∧ z ≠ v := by
  have hpos : 0 < ((Finset.univ : Finset (Fin 5)) \ {u, v}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair huv]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, hz.2.1, hz.2.2⟩

private lemma no_two_zero_deg_five {D : Finset {s : Finset (Fin 5) // s.card = 2}}
    (hres : ∀ ⦃A B : {s : Finset (Fin 5) // s.card = 2}⦄, A ≠ B →
      ∃ X ∈ D, (A.1 ∩ X.1).card ≠ (B.1 ∩ X.1).card)
    {u v : Fin 5} (hu : vertexDegFive D u = 0) (hv : vertexDegFive D v = 0) : u = v := by
  by_contra huv
  obtain ⟨z, hzu, hzv⟩ := exists_compl_pair_five huv
  let A : {s : Finset (Fin 5) // s.card = 2} := ⟨{u, z}, Finset.card_pair hzu.symm⟩
  let B : {s : Finset (Fin 5) // s.card = 2} := ⟨{v, z}, Finset.card_pair hzv.symm⟩
  obtain ⟨X, hX, hne_c⟩ := hres (pairSubtype_ne hzu.symm hzv.symm huv hzu.symm)
  have huX : u ∉ X.1 := fun hm ↦ by
    have : X ∈ D.filter (u ∈ ·.1) := Finset.mem_filter.mpr ⟨hX, hm⟩
    rw [Finset.card_eq_zero.mp hu] at this; simp at this
  have hvX : v ∉ X.1 := fun hm ↦ by
    have : X ∈ D.filter (v ∈ ·.1) := Finset.mem_filter.mpr ⟨hX, hm⟩
    rw [Finset.card_eq_zero.mp hv] at this; simp at this
  have heq_inter : A.1 ∩ X.1 = B.1 ∩ X.1 := by
    ext w
    simp only [A, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, hwX⟩ ↦ ⟨h1.elim (fun h ↦ (huX (h ▸ hwX)).elim) Or.inr, hwX⟩,
      fun ⟨h1, hwX⟩ ↦ ⟨h1.elim (fun h ↦ (hvX (h ▸ hwX)).elim) Or.inr, hwX⟩⟩
  exact hne_c (congrArg Finset.card heq_inter)

private lemma no_adj_one_deg_five {D : Finset {s : Finset (Fin 5) // s.card = 2}}
    (hres : ∀ ⦃A B : {s : Finset (Fin 5) // s.card = 2}⦄, A ≠ B →
      ∃ X ∈ D, (A.1 ∩ X.1).card ≠ (B.1 ∩ X.1).card)
    {X₀ : {s : Finset (Fin 5) // s.card = 2}} {u v : Fin 5}
    (hX₀ : X₀ ∈ D) (huv : u ≠ v) (hX₀eq : X₀.1 = {u, v})
    (hdu : vertexDegFive D u ≤ 1) (hdv : vertexDegFive D v ≤ 1) : False := by
  obtain ⟨z, hzu, hzv⟩ := exists_compl_pair_five huv
  let A : {s : Finset (Fin 5) // s.card = 2} := ⟨{u, z}, Finset.card_pair hzu.symm⟩
  let B : {s : Finset (Fin 5) // s.card = 2} := ⟨{v, z}, Finset.card_pair hzv.symm⟩
  obtain ⟨X, hX, hne_c⟩ := hres (pairSubtype_ne hzu.symm hzv.symm huv hzu.symm)
  by_cases hXX₀ : X = X₀
  · subst hXX₀
    have hA1 : A.1 ∩ X.1 = {u} := by
      rw [hX₀eq]; ext w
      simp only [A, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hwz ↦
        h2.elim (fun hwu ↦ (hzu (hwz.symm.trans hwu)).elim)
          (fun hwv ↦ (hzv (hwz.symm.trans hwv)).elim),
        fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
    have hB1 : B.1 ∩ X.1 = {v} := by
      rw [hX₀eq]; ext w
      simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hwz ↦
        h2.elim (fun hwu ↦ (hzu (hwz.symm.trans hwu)).elim)
          (fun hwv ↦ (hzv (hwz.symm.trans hwv)).elim),
        fun h ↦ ⟨Or.inl h, Or.inr h⟩⟩
    exact hne_c (by rw [hA1, hB1, Finset.card_singleton, Finset.card_singleton])
  · have huX : u ∉ X.1 := fun hm ↦ by
      have hsub : ({X, X₀} : Finset _) ⊆ D.filter (u ∈ ·.1) :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨hX, hm⟩)
          (Finset.singleton_subset_iff.mpr
            (Finset.mem_filter.mpr ⟨hX₀, hX₀eq ▸ Finset.mem_insert_self _ _⟩))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hXX₀] at hle; unfold vertexDegFive at hdu; omega
    have hvX : v ∉ X.1 := fun hm ↦ by
      have hsub : ({X, X₀} : Finset _) ⊆ D.filter (v ∈ ·.1) :=
        Finset.insert_subset (Finset.mem_filter.mpr ⟨hX, hm⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
            ⟨hX₀, hX₀eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hXX₀] at hle; unfold vertexDegFive at hdv; omega
    have heq_inter : A.1 ∩ X.1 = B.1 ∩ X.1 := by
      ext w
      simp only [A, B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, hwX⟩ ↦ ⟨h1.elim (fun h ↦ (huX (h ▸ hwX)).elim) Or.inr, hwX⟩,
        fun ⟨h1, hwX⟩ ↦ ⟨h1.elim (fun h ↦ (hvX (h ▸ hwX)).elim) Or.inr, hwX⟩⟩
    exact hne_c (congrArg Finset.card heq_inter)

private lemma not_doublyResolving_five_of_claw
    {D : Finset {s : Finset (Fin 5) // s.card = 2}} (hD3 : D.card = 3)
    (hsum_deg : ∑ v : Fin 5, vertexDegFive D v = 6)
    (hD : IsDoublyResolvingSet (SimpleGraph.johnsonGraph (Fin 5) 2) (D : Set _))
    {a : Fin 5} (ha3 : 3 ≤ vertexDegFive D a) : False := by
  have hDf : D.filter (a ∈ ·.1) = D :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hD3]; exact ha3)
  have hall_a : ∀ X ∈ D, a ∈ X.1 := fun X hX ↦ by
    rw [← hDf, Finset.mem_filter] at hX; exact hX.2
  have hda : vertexDegFive D a = 3 := by unfold vertexDegFive; rw [hDf, hD3]
  have hsum_er : ∑ v ∈ (Finset.univ : Finset (Fin 5)).erase a, vertexDegFive D v = 3 := by
    have := Finset.add_sum_erase (Finset.univ : Finset (Fin 5)) (vertexDegFive D)
      (Finset.mem_univ a)
    omega
  have hex0 : ∃ w ∈ (Finset.univ : Finset (Fin 5)).erase a, vertexDegFive D w = 0 := by
    by_contra hall1
    push Not at hall1
    have hge4 : 4 ≤ ∑ v ∈ (Finset.univ : Finset (Fin 5)).erase a, vertexDegFive D v := by
      calc 4 = ∑ _ ∈ (Finset.univ : Finset (Fin 5)).erase a, 1 := by simp
        _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin 5)).erase a, vertexDegFive D v :=
          Finset.sum_le_sum fun v hv ↦ Nat.pos_of_ne_zero (hall1 v hv)
    omega
  obtain ⟨w, hw_er, hdw⟩ := hex0
  have hwa : w ≠ a := (Finset.mem_erase.mp hw_er).1
  have hall_nw : ∀ X ∈ D, w ∉ X.1 := fun X hX hm ↦ by
    have : X ∈ D.filter (w ∈ ·.1) := Finset.mem_filter.mpr ⟨hX, hm⟩
    rw [Finset.card_eq_zero.mp hdw] at this; simp at this
  obtain ⟨X₀, hX₀⟩ := Finset.card_pos.mp (by rw [hD3]; omega)
  obtain ⟨u₁, u₂, hu12, hX₀eq⟩ := Finset.card_eq_two.mp X₀.2
  have ha_or : a = u₁ ∨ a = u₂ := by
    have hm := hall_a X₀ hX₀
    rwa [hX₀eq, Finset.mem_insert, Finset.mem_singleton] at hm
  obtain ⟨b, hab, hbX₀⟩ : ∃ b : Fin 5, a ≠ b ∧ b ∈ X₀.1 := by
    rcases ha_or with rfl | rfl
    · exact ⟨u₂, hu12, hX₀eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · exact ⟨u₁, hu12.symm, hX₀eq ▸ Finset.mem_insert_self _ _⟩
  have hbw : b ≠ w := fun h ↦ hall_nw X₀ hX₀ (h ▸ hbX₀)
  let A : {s : Finset (Fin 5) // s.card = 2} := ⟨{a, b}, Finset.card_pair hab⟩
  let B : {s : Finset (Fin 5) // s.card = 2} := ⟨{b, w}, Finset.card_pair hbw⟩
  have hAB : A ≠ B := fun h ↦ by
    have hm : a ∈ B.1 := congrArg Subtype.val h ▸ Finset.mem_insert_self a _
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hab rfl
    · exact hwa.symm rfl
  have hdiff1 : ∀ X ∈ D, (A.1 ∩ X.1).card = (B.1 ∩ X.1).card + 1 := by
    intro X hX
    have haX := hall_a X hX
    have hwX := hall_nw X hX
    by_cases hbX : b ∈ X.1
    · have hXab : X.1 = {a, b} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset haX (Finset.singleton_subset_iff.mpr hbX))
        (by rw [X.2, Finset.card_pair hab])).symm
      have hAi : A.1 ∩ X.1 = {a, b} := by simp [A, hXab]
      have hBi : B.1 ∩ X.1 = {b} := by
        rw [hXab]; ext z
        simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hzw ↦
          h2.elim (fun hza ↦ (hwa (hzw.symm.trans hza)).elim) id,
          fun h ↦ ⟨Or.inl h, Or.inr h⟩⟩
      rw [hAi, hBi, Finset.card_pair hab, Finset.card_singleton]
    · have hAi : A.1 ∩ X.1 = {a} := by
        ext z
        simp only [A, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨h1, hzX⟩ ↦ h1.elim id fun hzb ↦ (hbX (hzb ▸ hzX)).elim,
          fun h ↦ ⟨Or.inl h, h ▸ haX⟩⟩
      have hBi : B.1 ∩ X.1 = ∅ := by
        ext z
        simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) hzX <;> contradiction
      rw [hAi, hBi, Finset.card_singleton, Finset.card_empty]
  obtain ⟨X, hX, Y, hY, hdbl⟩ := (isDoublyResolvingSet_def _ _).mp hD hAB
  rw [doublyResolves_iff_add_ne, SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph,
    SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph] at hdbl
  have hAX := hdiff1 X hX
  have hAY := hdiff1 Y hY
  have hBX : (B.1 ∩ X.1).card ≤ 1 := by
    have : (A.1 ∩ X.1).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    omega
  have hBY : (B.1 ∩ Y.1).card ≤ 1 := by
    have : (A.1 ∩ Y.1).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq A.2
    omega
  omega

private lemma not_resolving_five_of_isol_and_deg_le_two
    {D : Finset {s : Finset (Fin 5) // s.card = 2}} (hD3 : D.card = 3)
    (hsum_deg : ∑ v : Fin 5, vertexDegFive D v = 6)
    (hres : ∀ ⦃A B : {s : Finset (Fin 5) // s.card = 2}⦄, A ≠ B →
      ∃ X ∈ D, (A.1 ∩ X.1).card ≠ (B.1 ∩ X.1).card)
    (hle2 : ∀ v : Fin 5, vertexDegFive D v ≤ 2)
    {w : Fin 5} (hdw : vertexDegFive D w = 0) : False := by
  let U := (Finset.univ : Finset (Fin 5)).erase w
  have hU_card : U.card = 4 := by simp [U]
  have hU_ge1 : ∀ v ∈ U, 1 ≤ vertexDegFive D v := fun v hv ↦ by
    have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
    have hne0 : vertexDegFive D v ≠ 0 := fun h0 ↦ hvw (no_two_zero_deg_five hres h0 hdw)
    omega
  have hsum_U : ∑ v ∈ U, vertexDegFive D v = 6 := by
    have := Finset.add_sum_erase (Finset.univ : Finset (Fin 5)) (vertexDegFive D)
      (Finset.mem_univ w)
    dsimp only [U]; omega
  let S2 := U.filter fun v ↦ vertexDegFive D v = 2
  have hS2_card : S2.card = 2 := by
    have hdecomp : ∀ v ∈ U,
        vertexDegFive D v = 1 + (if vertexDegFive D v = 2 then 1 else 0) := fun v hv ↦ by
      have := hU_ge1 v hv; have := hle2 v; split_ifs <;> omega
    have hsum2 : ∑ v ∈ U, vertexDegFive D v = U.card + S2.card := by
      rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_const,
        smul_eq_mul, mul_one, ← Finset.card_filter]
    omega
  obtain ⟨b, c, hbc, hS2_eq⟩ := Finset.card_eq_two.mp hS2_card
  have hbS2 : b ∈ S2 := hS2_eq ▸ Finset.mem_insert_self _ _
  have hcS2' : c ∈ S2 := hS2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hb_deg : vertexDegFive D b = 2 := (Finset.mem_filter.mp hbS2).2
  have hc_deg : vertexDegFive D c = 2 := (Finset.mem_filter.mp hcS2').2
  have hother_le1 : ∀ v : Fin 5, v ≠ b → v ≠ c → vertexDegFive D v ≤ 1 := fun v hvb hvc ↦ by
    by_cases hvw : v = w
    · subst hvw; omega
    · have hvU : v ∈ U := Finset.mem_erase.mpr ⟨hvw, Finset.mem_univ v⟩
      have hv_n2 : vertexDegFive D v ≠ 2 := fun h2 ↦ by
        have hvS2 : v ∈ S2 := Finset.mem_filter.mpr ⟨hvU, h2⟩
        rw [hS2_eq, Finset.mem_insert, Finset.mem_singleton] at hvS2
        rcases hvS2 with rfl | rfl <;> contradiction
      have := hle2 v; omega
  let Db := D.filter fun X ↦ b ∈ X.1
  let Dc := D.filter fun X ↦ c ∈ X.1
  have hD_union : Db ∪ Dc = D := by
    ext X
    simp only [Db, Dc, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hX ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨u, v, huv, hXeq⟩ := Finset.card_eq_two.mp X.2
    have hub : u ≠ b := fun h ↦ hnot.1 hX (h ▸ hXeq ▸ Finset.mem_insert_self _ _)
    have huc : u ≠ c := fun h ↦ hnot.2 hX (h ▸ hXeq ▸ Finset.mem_insert_self _ _)
    have hvb : v ≠ b := fun h ↦ hnot.1 hX
      (h ▸ hXeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hvc : v ≠ c := fun h ↦ hnot.2 hX
      (h ▸ hXeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact no_adj_one_deg_five hres hX huv hXeq (hother_le1 u hub huc) (hother_le1 v hvb hvc)
  have hinter_card : (Db ∩ Dc).card = 1 := by
    have hu := Finset.card_union_add_card_inter Db Dc
    have hDb_c : Db.card = 2 := hb_deg
    have hDc_c : Dc.card = 2 := hc_deg
    rw [hD_union, hD3, hDb_c, hDc_c] at hu
    omega
  obtain ⟨X_mid, hX_mid_eq⟩ := Finset.card_eq_one.mp hinter_card
  have hX_mid_mem : X_mid ∈ Db ∩ Dc := hX_mid_eq ▸ Finset.mem_singleton_self _
  have hb_mid : b ∈ X_mid.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hX_mid_mem).1).2
  have hc_mid : c ∈ X_mid.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hX_mid_mem).2).2
  have hX_mid_val : X_mid.1 = {b, c} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hb_mid (Finset.singleton_subset_iff.mpr hc_mid))
    (by rw [X_mid.2, Finset.card_pair hbc])).symm
  have hDb_er_card : (Db.erase X_mid).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hX_mid_mem).1]
    exact Nat.pred_eq_of_eq_succ hb_deg
  have hDc_er_card : (Dc.erase X_mid).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_inter.mp hX_mid_mem).2]
    exact Nat.pred_eq_of_eq_succ hc_deg
  obtain ⟨Xb, hXb_eq⟩ := Finset.card_eq_one.mp hDb_er_card
  obtain ⟨Xc, hXc_eq⟩ := Finset.card_eq_one.mp hDc_er_card
  have hXb_er : Xb ∈ Db.erase X_mid := hXb_eq ▸ Finset.mem_singleton_self _
  have hXc_er : Xc ∈ Dc.erase X_mid := hXc_eq ▸ Finset.mem_singleton_self _
  have hXb_ne_mid : Xb ≠ X_mid := (Finset.mem_erase.mp hXb_er).1
  have hXc_ne_mid : Xc ≠ X_mid := (Finset.mem_erase.mp hXc_er).1
  have hXb_D : Xb ∈ D := (Finset.mem_filter.mp (Finset.mem_erase.mp hXb_er).2).1
  have hXc_D : Xc ∈ D := (Finset.mem_filter.mp (Finset.mem_erase.mp hXc_er).2).1
  have hb_Xb : b ∈ Xb.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hXb_er).2).2
  have hc_Xc : c ∈ Xc.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hXc_er).2).2
  have hc_nXb : c ∉ Xb.1 := fun hm ↦ hXb_ne_mid <| Finset.mem_singleton.mp <|
    hX_mid_eq ▸ Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hXb_er).2,
      Finset.mem_filter.mpr ⟨hXb_D, hm⟩⟩
  have hb_nXc : b ∉ Xc.1 := fun hm ↦ hXc_ne_mid <| Finset.mem_singleton.mp <|
    hX_mid_eq ▸ Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hXc_D, hm⟩,
      (Finset.mem_erase.mp hXc_er).2⟩
  obtain ⟨u₁, u₂, hu12, hXb_pair⟩ := Finset.card_eq_two.mp Xb.2
  obtain ⟨u, hub, hXb_val⟩ : ∃ u : Fin 5, u ≠ b ∧ Xb.1 = {u, b} := by
    have hb_or : b = u₁ ∨ b = u₂ := by
      have hm := hb_Xb
      rwa [hXb_pair, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hb_or with rfl | rfl
    · exact ⟨u₂, hu12.symm, by rw [hXb_pair, Finset.pair_comm]⟩
    · exact ⟨u₁, hu12, hXb_pair⟩
  obtain ⟨v₁, v₂, hv12, hXc_pair⟩ := Finset.card_eq_two.mp Xc.2
  obtain ⟨d, hcd, hXc_val⟩ : ∃ d : Fin 5, c ≠ d ∧ Xc.1 = {c, d} := by
    have hc_or : c = v₁ ∨ c = v₂ := by
      have hm := hc_Xc
      rwa [hXc_pair, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hc_or with rfl | rfl
    · exact ⟨v₂, hv12, hXc_pair⟩
    · exact ⟨v₁, hv12.symm, by rw [hXc_pair, Finset.pair_comm]⟩
  have huc : u ≠ c := fun h ↦ hc_nXb (h ▸ hXb_val ▸ Finset.mem_insert_self _ _)
  have hdb : d ≠ b := fun h ↦ hb_nXc
    (h ▸ hXc_val ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hud : u ≠ d := fun h ↦ by
    subst h
    have hXb_ne_Xc : Xb ≠ Xc := fun hEq ↦ hc_nXb (congrArg Subtype.val hEq ▸ hc_Xc)
    have hsub : ({Xb, Xc} : Finset _) ⊆ D.filter (u ∈ ·.1) :=
      Finset.insert_subset
        (Finset.mem_filter.mpr ⟨hXb_D, hXb_val ▸ Finset.mem_insert_self _ _⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
          ⟨hXc_D, hXc_val ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hXb_ne_Xc] at hle
    have hdu := hother_le1 u hub huc
    unfold vertexDegFive at hdu; omega
  let A : {s : Finset (Fin 5) // s.card = 2} := ⟨{u, c}, Finset.card_pair huc⟩
  let B : {s : Finset (Fin 5) // s.card = 2} := ⟨{b, d}, Finset.card_pair hdb.symm⟩
  obtain ⟨X, hX, hne_c⟩ := hres (pairSubtype_ne huc hdb.symm hub hud)
  have hX_three : X = X_mid ∨ X = Xb ∨ X = Xc := by
    rw [← hD_union, Finset.mem_union] at hX
    rcases hX with hXb' | hXc'
    · by_cases h1 : X = X_mid
      · exact Or.inl h1
      · exact Or.inr (Or.inl
          (Finset.mem_singleton.mp (hXb_eq ▸ Finset.mem_erase.mpr ⟨h1, hXb'⟩)))
    · by_cases h1 : X = X_mid
      · exact Or.inl h1
      · exact Or.inr (Or.inr
          (Finset.mem_singleton.mp (hXc_eq ▸ Finset.mem_erase.mpr ⟨h1, hXc'⟩)))
  rcases hX_three with rfl | rfl | rfl
  · have hA1 : A.1 ∩ X.1 = {c} := by
      rw [hX_mid_val]; ext z
      simp only [A, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hzu ↦ h2.elim
        (fun hzb ↦ (hub (hzu.symm.trans hzb)).elim) (fun hzc ↦ (huc (hzu.symm.trans hzc)).elim))
        id, fun h ↦ ⟨Or.inr h, Or.inr h⟩⟩
    have hB1 : B.1 ∩ X.1 = {b} := by
      rw [hX_mid_val]; ext z
      simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hzd ↦ h2.elim
        (fun hzb ↦ (hdb (hzd.symm.trans hzb)).elim)
        (fun hzc ↦ (hcd (hzc.symm.trans hzd)).elim), fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
    exact hne_c (by rw [hA1, hB1, Finset.card_singleton, Finset.card_singleton])
  · have hA1 : A.1 ∩ X.1 = {u} := by
      rw [hXb_val]; ext z
      simp only [A, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hzc ↦ h2.elim
        (fun hzu ↦ (huc (hzu.symm.trans hzc)).elim)
        (fun hzb ↦ (hbc (hzb.symm.trans hzc)).elim), fun h ↦ ⟨Or.inl h, Or.inl h⟩⟩
    have hB1 : B.1 ∩ X.1 = {b} := by
      rw [hXb_val]; ext z
      simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hzd ↦ h2.elim
        (fun hzu ↦ (hud (hzu.symm.trans hzd)).elim)
        (fun hzb ↦ (hdb (hzd.symm.trans hzb)).elim), fun h ↦ ⟨Or.inl h, Or.inr h⟩⟩
    exact hne_c (by rw [hA1, hB1, Finset.card_singleton, Finset.card_singleton])
  · have hA1 : A.1 ∩ X.1 = {c} := by
      rw [hXc_val]; ext z
      simp only [A, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hzu ↦ h2.elim
        (fun hzc ↦ (huc (hzu.symm.trans hzc)).elim)
        (fun hzd ↦ (hud (hzu.symm.trans hzd)).elim)) id, fun h ↦ ⟨Or.inr h, Or.inl h⟩⟩
    have hB1 : B.1 ∩ X.1 = {d} := by
      rw [hXc_val]; ext z
      simp only [B, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hzb ↦ h2.elim
        (fun hzc ↦ (hbc (hzb.symm.trans hzc)).elim)
        (fun hzd ↦ (hdb (hzd.symm.trans hzb)).elim)) id, fun h ↦ ⟨Or.inr h, Or.inr h⟩⟩
    exact hne_c (by rw [hA1, hB1, Finset.card_singleton, Finset.card_singleton])

private lemma not_doublyResolving_johnson_five_of_card_three
    {D : Finset {s : Finset (Fin 5) // s.card = 2}} (hD3 : D.card = 3)
    (hD : IsDoublyResolvingSet (SimpleGraph.johnsonGraph (Fin 5) 2) (D : Set _)) : False := by
  have hconn := SimpleGraph.connected_johnsonGraph (V := Fin 5) (r := 2) (by simp)
  have hgen := (hconn.isMetricGenerator_iff_dist _).mp (hD.isMetricGenerator hconn)
  have hres : ∀ ⦃A B : {s : Finset (Fin 5) // s.card = 2}⦄, A ≠ B →
      ∃ X ∈ D, (A.1 ∩ X.1).card ≠ (B.1 ∩ X.1).card := by
    intro A B hne
    obtain ⟨X, hX, hd⟩ := hgen hne
    refine ⟨X, hX, fun hceq ↦ hd ?_⟩
    rw [SimpleGraph.dist_johnsonGraph, SimpleGraph.dist_johnsonGraph,
      Finset.inter_comm X.1 A.1, Finset.inter_comm X.1 B.1, hceq]
  have hsum_deg : ∑ v : Fin 5, vertexDegFive D v = 6 := by
    simp only [vertexDegFive, Finset.card_filter]
    rw [Finset.sum_comm]
    have h2 : ∀ X ∈ D, (∑ v : Fin 5, if v ∈ X.1 then 1 else 0) = 2 := fun X _ ↦ by
      have hfv : (Finset.univ : Finset (Fin 5)).filter (· ∈ X.1) = X.1 := by ext v; simp
      rw [← Finset.card_filter, hfv, X.2]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, hD3, smul_eq_mul]
  by_cases hex3 : ∃ a : Fin 5, 3 ≤ vertexDegFive D a
  · obtain ⟨a, ha3⟩ := hex3
    exact not_doublyResolving_five_of_claw hD3 hsum_deg hD ha3
  · push Not at hex3
    have hle2 : ∀ v : Fin 5, vertexDegFive D v ≤ 2 := fun v ↦ by have := hex3 v; omega
    by_cases hex0 : ∃ w : Fin 5, vertexDegFive D w = 0
    · obtain ⟨w, hdw⟩ := hex0
      exact not_resolving_five_of_isol_and_deg_le_two hD3 hsum_deg hres hle2 hdw
    · push Not at hex0
      have hge1 : ∀ v : Fin 5, 1 ≤ vertexDegFive D v := fun v ↦ Nat.pos_of_ne_zero (hex0 v)
      let S2 := (Finset.univ : Finset (Fin 5)).filter fun v ↦ vertexDegFive D v = 2
      have hS2_card : S2.card = 1 := by
        have hdecomp : ∀ v ∈ (Finset.univ : Finset (Fin 5)),
            vertexDegFive D v = 1 + (if vertexDegFive D v = 2 then 1 else 0) := fun v _ ↦ by
          have := hge1 v; have := hle2 v; split_ifs <;> omega
        have hsum2 : ∑ v : Fin 5, vertexDegFive D v = 5 + S2.card := by
          rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← Finset.card_filter]
        omega
      obtain ⟨c, hcS2⟩ := Finset.card_eq_one.mp hS2_card
      have hc_mem : c ∈ S2 := hcS2 ▸ Finset.mem_singleton_self _
      have hc_deg : vertexDegFive D c = 2 := (Finset.mem_filter.mp hc_mem).2
      have hother_le1 : ∀ v : Fin 5, v ≠ c → vertexDegFive D v ≤ 1 := fun v hvc ↦ by
        have hn2 : vertexDegFive D v ≠ 2 := fun h2 ↦ hvc <| Finset.mem_singleton.mp <|
          hcS2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩
        have := hle2 v; omega
      have hcompl_pos : 0 < (D \ D.filter (c ∈ ·.1)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hD3]
        unfold vertexDegFive at hc_deg; rw [hc_deg]; omega
      obtain ⟨X₀, hX₀s⟩ := Finset.card_pos.mp hcompl_pos
      obtain ⟨hX₀, hnXc⟩ := Finset.mem_sdiff.mp hX₀s
      have hc_not : c ∉ X₀.1 := fun hm ↦ hnXc (Finset.mem_filter.mpr ⟨hX₀, hm⟩)
      obtain ⟨u, v, huv, hX₀eq⟩ := Finset.card_eq_two.mp X₀.2
      have huc : u ≠ c := fun h ↦ hc_not (h ▸ hX₀eq ▸ Finset.mem_insert_self _ _)
      have hvc : v ≠ c := fun h ↦ hc_not
        (h ▸ hX₀eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact no_adj_one_deg_five hres hX₀ huv hX₀eq (hother_le1 u huc) (hother_le1 v hvc)

/-- Exact doubly metric dimension $\psi(J_{5,2}) = 4$ on `Fin 5`. -/
theorem doublyMetricDim_johnsonGraph_fin_five_two :
    doublyMetricDim (SimpleGraph.johnsonGraph (Fin 5) 2) = 4 := by
  have hup : doublyMetricDim (SimpleGraph.johnsonGraph (Fin 5) 2) ≤ 4 :=
    (doublyMetricDim_le_of_isDoublyResolvingSet
      (isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet (n := 5) (by omega))).trans_eq
      (by rw [card_baileyCameronSet (by omega), ceil_two_mul_div_three_eq])
  have hconn := SimpleGraph.connected_johnsonGraph (V := Fin 5) (r := 2) (by simp)
  have h3 : 3 ≤ doublyMetricDim (SimpleGraph.johnsonGraph (Fin 5) 2) := by
    have hle := metricDim_le_doublyMetricDim hconn
    rwa [metricDim_johnsonGraph_fin_five_two] at hle
  obtain ⟨D, hcard, hD⟩ := exists_finset_card_eq_doublyMetricDim hconn
  have hne3 : D.card ≠ 3 := fun hD3 ↦ not_doublyResolving_johnson_five_of_card_three hD3 hD
  omega

private lemma doublyMetricDim_johnson_eq_of_six_le {n : ℕ} (hn : 6 ≤ n)
    (hD : IsDoublyResolvingSet (SimpleGraph.johnsonGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2})) :
    doublyMetricDim (SimpleGraph.johnsonGraph (Fin n) 2) = ⌈(2 * (n : ℚ)) / 3⌉₊ := by
  refine le_antisymm ?_ ?_
  · exact (doublyMetricDim_le_of_isDoublyResolvingSet hD).trans_eq
      (card_baileyCameronSet (by omega))
  · have hconn :=
      SimpleGraph.connected_johnsonGraph (V := Fin n) (r := 2) (by simpa using by omega)
    exact (metricDim_johnsonGraph_two_fin hn).symm.trans_le (metricDim_le_doublyMetricDim hconn)

/-- For `n ≥ 15`, the doubly metric dimension of `SimpleGraph.johnsonGraph (Fin n) 2` equals
`⌈2n / 3⌉`. -/
theorem doublyMetricDim_johnsonGraph_two_fin_of_fifteen_le {n : ℕ} (hn : 15 ≤ n) :
    doublyMetricDim (SimpleGraph.johnsonGraph (Fin n) 2) = ⌈(2 * (n : ℚ)) / 3⌉₊ :=
  doublyMetricDim_johnson_eq_of_six_le (by omega)
    (isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet_of_fifteen_le hn)

/-- General `Fintype V` version of `doublyMetricDim_johnsonGraph_two_fin_of_fifteen_le`: for
`15 ≤ Fintype.card V`, $\psi(J(V, 2)) = \lceil 2 |V| / 3 \rceil$. -/
theorem doublyMetricDim_johnsonGraph_two_of_fifteen_le {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 15 ≤ Fintype.card V) :
    doublyMetricDim (SimpleGraph.johnsonGraph V 2) = ⌈(2 * (Fintype.card V : ℚ)) / 3⌉₊ := by
  rw [iso_doublyMetricDim_eq (SimpleGraph.johnsonGraphIso (Fintype.equivFin V) 2),
    doublyMetricDim_johnsonGraph_two_fin_of_fifteen_le hn]

/-- For `4 ≤ n ≤ 14`, the doubly metric dimension of `SimpleGraph.johnsonGraph (Fin n) 2` equals
`⌈2n / 3⌉`. -/
theorem doublyMetricDim_johnsonGraph_two_fin_of_four_le_fourteen {n : ℕ}
    (hn4 : 4 ≤ n) (hn14 : n ≤ 14) :
    doublyMetricDim (SimpleGraph.johnsonGraph (Fin n) 2) = ⌈(2 * (n : ℚ)) / 3⌉₊ := by
  have hD := isDoublyResolvingSet_johnson_of_four_le_fourteen hn4 hn14
  rcases (show n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl | rfl | hn6
  · refine le_antisymm ?_ ?_
    · exact (doublyMetricDim_le_of_isDoublyResolvingSet hD).trans_eq
        (card_baileyCameronSet (by omega))
    · have hconn := SimpleGraph.connected_johnsonGraph (V := Fin 4) (r := 2) (by simp)
      have hle := metricDim_le_doublyMetricDim hconn
      rw [metricDim_johnsonGraph_fin_four_two] at hle
      rw [ceil_two_mul_div_three_eq]; omega
  · rw [doublyMetricDim_johnsonGraph_fin_five_two, ceil_two_mul_div_three_eq]
  · exact doublyMetricDim_johnson_eq_of_six_le hn6 hD

/-- For all `n ≥ 4`, the doubly metric dimension of `SimpleGraph.johnsonGraph (Fin n) 2` equals
`⌈2n / 3⌉`. -/
theorem doublyMetricDim_johnsonGraph_two_fin {n : ℕ} (hn : 4 ≤ n) :
    doublyMetricDim (SimpleGraph.johnsonGraph (Fin n) 2) = ⌈(2 * (n : ℚ)) / 3⌉₊ := by
  by_cases hn14 : n ≤ 14
  · exact doublyMetricDim_johnsonGraph_two_fin_of_four_le_fourteen hn hn14
  · exact doublyMetricDim_johnsonGraph_two_fin_of_fifteen_le (by omega)

/-- General `Fintype V` version of `doublyMetricDim_johnsonGraph_two_fin`: for
`4 ≤ Fintype.card V`, $\psi(J(V, 2)) = \lceil 2 |V| / 3 \rceil$. -/
theorem doublyMetricDim_johnsonGraph_two {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 4 ≤ Fintype.card V) :
    doublyMetricDim (SimpleGraph.johnsonGraph V 2) = ⌈(2 * (Fintype.card V : ℚ)) / 3⌉₊ := by
  rw [iso_doublyMetricDim_eq (SimpleGraph.johnsonGraphIso (Fintype.equivFin V) 2),
    doublyMetricDim_johnsonGraph_two_fin hn]

/-- For all `n ≥ 4`, `baileyCameronSet n` is a doubly metric basis of
`SimpleGraph.johnsonGraph (Fin n) 2`. -/
theorem isDoublyMetricBasis_johnsonGraph_two_baileyCameronSet {n : ℕ} (hn : 4 ≤ n) :
    IsDoublyMetricBasis (SimpleGraph.johnsonGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2}) := by
  rw [isDoublyMetricBasis_def]
  refine ⟨(baileyCameronSet n).finite_toSet,
    isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet hn, ?_⟩
  rw [Set.ncard_coe_finset, card_baileyCameronSet (by omega),
    doublyMetricDim_johnsonGraph_two_fin hn]

end JohnsonDoublyMetric

/-! ### 3. Doubly Metric Dimension of `K_{n,2}` and the Petersen Graph `K_{5,2}` -/

section KneserDoublyMetric

/-- For `n ≥ 15`, `baileyCameronSet n` is a doubly resolving set of
`SimpleGraph.kneserGraph (Fin n) 2` via complement distances and disjoint block pairs. -/
theorem isDoublyResolvingSet_kneserGraph_two_baileyCameronSet_of_fifteen_le {n : ℕ}
    (hn : 15 ≤ n) :
    IsDoublyResolvingSet (SimpleGraph.kneserGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2}) := by
  have hconn_K := connected_kneserGraph (V := Fin n) (k := 2) (by omega) (by simpa using by omega)
  have hconn_J := SimpleGraph.connected_johnsonGraph (V := Fin n) (r := 2) (by simpa using by omega)
  refine isDoublyResolvingSet_of_resolves_and_eq_dist (fun A B hne ↦ ?_) (fun A B _ ↦ ?_)
  · by_cases hA : A ∈ baileyCameronSet n
    · refine ⟨A, hA, ?_⟩
      rw [SimpleGraph.dist_self]
      exact (hconn_K.pos_dist_of_ne hne.symm).ne
    · by_cases hB : B ∈ baileyCameronSet n
      · refine ⟨B, hB, ?_⟩
        rw [SimpleGraph.dist_self]
        exact (hconn_K.pos_dist_of_ne hne).ne'
      · obtain ⟨Y, hY, hdJ⟩ := (hconn_J.isMetricGenerator_iff_dist _).mp
          (isMetricGenerator_johnsonGraph_two_baileyCameronSet (by omega)) hne
        have hAY : A ≠ Y := fun h ↦ hA (h ▸ hY)
        have hBY : B ≠ Y := fun h ↦ hB (h ▸ hY)
        refine ⟨Y, hY, ?_⟩
        rw [dist_kneserGraph_two_add_dist_johnsonGraph_two (by simpa using by omega) hAY,
          dist_kneserGraph_two_add_dist_johnsonGraph_two (by simpa using by omega) hBY]
        rw [SimpleGraph.dist_comm (u := Y) (v := A),
          SimpleGraph.dist_comm (u := Y) (v := B)] at hdJ
        have hleA : (SimpleGraph.johnsonGraph (Fin n) 2).dist A Y ≤ 2 := by
          rw [SimpleGraph.dist_johnsonGraph]; omega
        have hleB : (SimpleGraph.johnsonGraph (Fin n) 2).dist B Y ≤ 2 := by
          rw [SimpleGraph.dist_johnsonGraph]; omega
        omega
  · obtain ⟨X, hX, hdA, hdB⟩ := exists_mem_baileyCameronSet_disjoint hn A B
    exact ⟨X, hX, (dist_kneser_two_of_disjoint hdA).trans (dist_kneser_two_of_disjoint hdB).symm⟩

private lemma no_pos_const_diff_kneser_baileyCameron {n : ℕ} (hn : 5 ≤ n)
    (hj : IsDoublyResolvingSet (SimpleGraph.johnsonGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2}))
    {A B : {s : Finset (Fin n) // s.card = 2}} (hne : A ≠ B)
    {c : ℤ} (hc : 1 ≤ c)
    (hdiff : ∀ X ∈ baileyCameronSet n,
      ((SimpleGraph.kneserGraph (Fin n) 2).dist A X : ℤ) -
        ((SimpleGraph.kneserGraph (Fin n) 2).dist B X : ℤ) = c) : False := by
  by_cases hA : A ∈ baileyCameronSet n
  · have hAA := hdiff A hA
    rw [SimpleGraph.dist_self] at hAA
    omega
  · by_cases hB : B ∈ baileyCameronSet n
    · obtain ⟨X', hX', hX'ne, hnd⟩ := exists_mem_baileyCameron_inter hB
      have hdB : (SimpleGraph.kneserGraph (Fin n) 2).dist B X' = 2 :=
        dist_kneser_two_of_not_disjoint hn hX'ne.symm hnd
      have : Nonempty {s : Finset (Fin n) // s.card = 2} := ⟨A⟩
      have hconn := connected_kneserGraph (V := Fin n) (k := 2) (by omega) (by simpa using by omega)
      have hdA : (SimpleGraph.kneserGraph (Fin n) 2).dist A X' ≤ 2 := by
        calc (SimpleGraph.kneserGraph (Fin n) 2).dist A X'
            ≤ (SimpleGraph.kneserGraph (Fin n) 2).diam :=
              SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hconn)
          _ = 2 := diam_kneserGraph_eq_two (V := Fin n) (by omega) (by simpa using by omega)
      have hXX' := hdiff X' hX'
      omega
    · obtain ⟨X, hX, Y, hY, hres⟩ := (isDoublyResolvingSet_def _ _).mp hj hne
      have hAX : A ≠ X := fun h ↦ hA (h ▸ hX)
      have hBX : B ≠ X := fun h ↦ hB (h ▸ hX)
      have hAY : A ≠ Y := fun h ↦ hA (h ▸ hY)
      have hBY : B ≠ Y := fun h ↦ hB (h ▸ hY)
      have hdX := hdiff X hX
      have hdY := hdiff Y hY
      rw [dist_kneserGraph_two_add_dist_johnsonGraph_two (by simpa using hn) hAX,
        dist_kneserGraph_two_add_dist_johnsonGraph_two (by simpa using hn) hBX] at hdX
      rw [dist_kneserGraph_two_add_dist_johnsonGraph_two (by simpa using hn) hAY,
        dist_kneserGraph_two_add_dist_johnsonGraph_two (by simpa using hn) hBY] at hdY
      have hleAX : (SimpleGraph.johnsonGraph (Fin n) 2).dist A X ≤ 2 := by
        rw [SimpleGraph.dist_johnsonGraph]; omega
      have hleBX : (SimpleGraph.johnsonGraph (Fin n) 2).dist B X ≤ 2 := by
        rw [SimpleGraph.dist_johnsonGraph]; omega
      have hleAY : (SimpleGraph.johnsonGraph (Fin n) 2).dist A Y ≤ 2 := by
        rw [SimpleGraph.dist_johnsonGraph]; omega
      have hleBY : (SimpleGraph.johnsonGraph (Fin n) 2).dist B Y ≤ 2 := by
        rw [SimpleGraph.dist_johnsonGraph]; omega
      rw [doublyResolves_iff_sub_ne] at hres
      exact hres (by omega)

private lemma isDoublyResolvingSet_kneser_of_johnson {n : ℕ} (hn : 5 ≤ n)
    (hj : IsDoublyResolvingSet (SimpleGraph.johnsonGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2})) :
    IsDoublyResolvingSet (SimpleGraph.kneserGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2}) := by
  rw [isDoublyResolvingSet_def]
  intro A B hne
  by_contra hnot
  push Not at hnot
  have hconn := connected_kneserGraph (V := Fin n) (k := 2) (by omega) (by simpa using by omega)
  obtain ⟨X₀, hX₀, hd₀⟩ := (hconn.isMetricGenerator_iff_dist _).mp
    (isMetricGenerator_kneserGraph_two_baileyCameronSet hn) hne
  rw [SimpleGraph.dist_comm (u := X₀) (v := A),
    SimpleGraph.dist_comm (u := X₀) (v := B)] at hd₀
  let c : ℤ := ((SimpleGraph.kneserGraph (Fin n) 2).dist A X₀ : ℤ) -
    ((SimpleGraph.kneserGraph (Fin n) 2).dist B X₀ : ℤ)
  have hc_ne : c ≠ 0 := by dsimp only [c]; omega
  have hconst : ∀ X ∈ baileyCameronSet n,
      ((SimpleGraph.kneserGraph (Fin n) 2).dist A X : ℤ) -
        ((SimpleGraph.kneserGraph (Fin n) 2).dist B X : ℤ) = c := by
    intro X hX
    have heq := hnot X hX X₀ hX₀
    rw [doublyResolves_iff_sub_ne, not_ne_iff] at heq
    exact heq
  rcases (show 1 ≤ c ∨ 1 ≤ -c by omega) with hpos | hneg
  · exact no_pos_const_diff_kneser_baileyCameron hn hj hne hpos hconst
  · exact no_pos_const_diff_kneser_baileyCameron hn hj hne.symm hneg fun X hX ↦ by
      have := hconst X hX; omega

/-- For all `n ≥ 5`, `baileyCameronSet n` is a doubly resolving set of
`SimpleGraph.kneserGraph (Fin n) 2`. -/
theorem isDoublyResolvingSet_kneserGraph_two_baileyCameronSet {n : ℕ} (hn : 5 ≤ n) :
    IsDoublyResolvingSet (SimpleGraph.kneserGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2}) :=
  isDoublyResolvingSet_kneser_of_johnson hn
    (isDoublyResolvingSet_johnsonGraph_two_baileyCameronSet (by omega))

/-- Explicit doubly metric basis `{{0, 1}, {0, 2}, {0, 3}}` of cardinality `3` for the Petersen
graph `SimpleGraph.kneserGraph (Fin 5) 2` (0-indexed version of `{{1, 2}, {1, 3}, {1, 4}}`). -/
def petersenDoublyBasis : Finset {s : Finset (Fin 5) // s.card = 2} :=
  {⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩}

/-- Definitional expansion of `petersenDoublyBasis`. -/
theorem petersenDoublyBasis_def :
    petersenDoublyBasis =
      ({⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩} :
        Finset {s : Finset (Fin 5) // s.card = 2}) := rfl

/-- The explicit doubly metric basis `petersenDoublyBasis` of $K_{5,2}$ has cardinality `3`. -/
@[simp, grind =]
theorem card_petersenDoublyBasis : petersenDoublyBasis.card = 3 := by decide

private lemma isDoublyResolvingSet_petersenDoublyBasis :
    IsDoublyResolvingSet (SimpleGraph.kneserGraph (Fin 5) 2)
      (petersenDoublyBasis : Set {s : Finset (Fin 5) // s.card = 2}) := by
  let dk : {s : Finset (Fin 5) // s.card = 2} → {s : Finset (Fin 5) // s.card = 2} → ℕ :=
    fun A B ↦ if A = B then 0 else if Disjoint A.1 B.1 then 1 else 2
  have hdk_eq : ∀ A B : {s : Finset (Fin 5) // s.card = 2},
      (SimpleGraph.kneserGraph (Fin 5) 2).dist A B = dk A B := by
    intro A B
    dsimp only [dk]
    split_ifs with hAB hdisj
    · subst hAB; exact SimpleGraph.dist_self
    · exact dist_kneser_two_of_disjoint hdisj
    · exact dist_kneser_two_of_not_disjoint (by omega) hAB hdisj
  have hdec : ∀ A B : {s : Finset (Fin 5) // s.card = 2}, A ≠ B →
      ∃ X ∈ petersenDoublyBasis, ∃ Y ∈ petersenDoublyBasis,
        dk A X + dk B Y ≠ dk B X + dk A Y := by
    decide
  rw [isDoublyResolvingSet_def]
  intro A B hne
  obtain ⟨X, hX, Y, hY, hd⟩ := hdec A B hne
  refine ⟨X, hX, Y, hY, (doublyResolves_iff_add_ne _ _ _ _ _).mpr ?_⟩
  simpa only [hdk_eq] using hd

/-- Exact doubly metric dimension $\psi(K_{5,2}) = 3$ of the Petersen graph on `Fin 5`. -/
theorem doublyMetricDim_kneserGraph_fin_five_two :
    doublyMetricDim (SimpleGraph.kneserGraph (Fin 5) 2) = 3 := by
  refine le_antisymm ?_ ?_
  · exact (doublyMetricDim_le_of_isDoublyResolvingSet
      isDoublyResolvingSet_petersenDoublyBasis).trans_eq card_petersenDoublyBasis
  · have hconn := connected_kneserGraph (V := Fin 5) (k := 2) (by omega) (by simp)
    exact metricDim_kneserGraph_fin_five_two ▸ metricDim_le_doublyMetricDim hconn

/-- `petersenDoublyBasis` is a doubly metric basis of the Petersen graph
`SimpleGraph.kneserGraph (Fin 5) 2`. -/
theorem isDoublyMetricBasis_petersenDoublyBasis :
    IsDoublyMetricBasis (SimpleGraph.kneserGraph (Fin 5) 2)
      (petersenDoublyBasis : Set {s : Finset (Fin 5) // s.card = 2}) := by
  rw [isDoublyMetricBasis_def]
  refine ⟨petersenDoublyBasis.finite_toSet, isDoublyResolvingSet_petersenDoublyBasis, ?_⟩
  rw [Set.ncard_coe_finset, card_petersenDoublyBasis, doublyMetricDim_kneserGraph_fin_five_two]

private lemma doublyMetricDim_kneser_eq_of_six_le {n : ℕ} (hn : 6 ≤ n)
    (hD : IsDoublyResolvingSet (SimpleGraph.kneserGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2})) :
    doublyMetricDim (SimpleGraph.kneserGraph (Fin n) 2) = ⌈(2 * (n : ℚ)) / 3⌉₊ := by
  refine le_antisymm ?_ ?_
  · exact (doublyMetricDim_le_of_isDoublyResolvingSet hD).trans_eq
      (card_baileyCameronSet (by omega))
  · have hconn :=
      connected_kneserGraph (V := Fin n) (k := 2) (by omega) (by simpa using by omega)
    exact (metricDim_kneserGraph_two_fin hn).symm.trans_le (metricDim_le_doublyMetricDim hconn)

/-- For `n ≥ 15`, the doubly metric dimension of `SimpleGraph.kneserGraph (Fin n) 2` equals
`⌈2n / 3⌉`. -/
theorem doublyMetricDim_kneserGraph_two_fin_of_fifteen_le {n : ℕ} (hn : 15 ≤ n) :
    doublyMetricDim (SimpleGraph.kneserGraph (Fin n) 2) = ⌈(2 * (n : ℚ)) / 3⌉₊ :=
  doublyMetricDim_kneser_eq_of_six_le (by omega)
    (isDoublyResolvingSet_kneserGraph_two_baileyCameronSet_of_fifteen_le hn)

/-- General `Fintype V` version of `doublyMetricDim_kneserGraph_two_fin_of_fifteen_le`: for
`15 ≤ Fintype.card V`, $\psi(K(V, 2)) = \lceil 2 |V| / 3 \rceil$. -/
theorem doublyMetricDim_kneserGraph_two_of_fifteen_le {V : Type*} [Fintype V]
    (hn : 15 ≤ Fintype.card V) :
    doublyMetricDim (SimpleGraph.kneserGraph V 2) = ⌈(2 * (Fintype.card V : ℚ)) / 3⌉₊ := by
  rw [iso_doublyMetricDim_eq (SimpleGraph.kneserGraphIso (Fintype.equivFin V) 2),
    doublyMetricDim_kneserGraph_two_fin_of_fifteen_le hn]

/-- For `6 ≤ n ≤ 14`, the doubly metric dimension of `SimpleGraph.kneserGraph (Fin n) 2` equals
`⌈2n / 3⌉`. -/
theorem doublyMetricDim_kneserGraph_two_fin_of_six_le_fourteen {n : ℕ}
    (hn6 : 6 ≤ n) (hn14 : n ≤ 14) :
    doublyMetricDim (SimpleGraph.kneserGraph (Fin n) 2) = ⌈(2 * (n : ℚ)) / 3⌉₊ :=
  doublyMetricDim_kneser_eq_of_six_le hn6
    (isDoublyResolvingSet_kneser_of_johnson (by omega)
      (isDoublyResolvingSet_johnson_of_four_le_fourteen (by omega) hn14))

/-- For all `n ≥ 6`, the doubly metric dimension of `SimpleGraph.kneserGraph (Fin n) 2` equals
`⌈2n / 3⌉`. -/
theorem doublyMetricDim_kneserGraph_two_fin {n : ℕ} (hn : 6 ≤ n) :
    doublyMetricDim (SimpleGraph.kneserGraph (Fin n) 2) = ⌈(2 * (n : ℚ)) / 3⌉₊ := by
  by_cases hn14 : n ≤ 14
  · exact doublyMetricDim_kneserGraph_two_fin_of_six_le_fourteen hn hn14
  · exact doublyMetricDim_kneserGraph_two_fin_of_fifteen_le (by omega)

/-- General `Fintype V` version of `doublyMetricDim_kneserGraph_two_fin`: for
`6 ≤ Fintype.card V`, $\psi(K(V, 2)) = \lceil 2 |V| / 3 \rceil$. -/
theorem doublyMetricDim_kneserGraph_two {V : Type*} [Fintype V]
    (hn : 6 ≤ Fintype.card V) :
    doublyMetricDim (SimpleGraph.kneserGraph V 2) = ⌈(2 * (Fintype.card V : ℚ)) / 3⌉₊ := by
  rw [iso_doublyMetricDim_eq (SimpleGraph.kneserGraphIso (Fintype.equivFin V) 2),
    doublyMetricDim_kneserGraph_two_fin hn]

/-- For all `n ≥ 6`, `baileyCameronSet n` is a doubly metric basis of
`SimpleGraph.kneserGraph (Fin n) 2`. -/
theorem isDoublyMetricBasis_kneserGraph_two_baileyCameronSet {n : ℕ} (hn : 6 ≤ n) :
    IsDoublyMetricBasis (SimpleGraph.kneserGraph (Fin n) 2)
      (baileyCameronSet n : Set {s : Finset (Fin n) // s.card = 2}) := by
  rw [isDoublyMetricBasis_def]
  refine ⟨(baileyCameronSet n).finite_toSet,
    isDoublyResolvingSet_kneserGraph_two_baileyCameronSet (by omega), ?_⟩
  rw [Set.ncard_coe_finset, card_baileyCameronSet (by omega),
    doublyMetricDim_kneserGraph_two_fin hn]

end KneserDoublyMetric

/-! ### 4. Concrete Intended-Domain Joint Non-Vacuity Witnesses -/

section IntendedDomainWitnesses

/-- Joint intended-domain evaluation on `J_{15,2}` and `K_{15,2}` (`n = 15`), witnessing
connectivity alongside exact strong and doubly metric dimensions (`91`, `10`, `98`, and `10`). -/
theorem intended_domain_witness_fifteen_two :
    (SimpleGraph.johnsonGraph (Fin 15) 2).Connected ∧
      (SimpleGraph.kneserGraph (Fin 15) 2).Connected ∧
      strongMetricDim (SimpleGraph.johnsonGraph (Fin 15) 2) = 91 ∧
      doublyMetricDim (SimpleGraph.johnsonGraph (Fin 15) 2) = 10 ∧
      strongMetricDim (SimpleGraph.kneserGraph (Fin 15) 2) = 98 ∧
      doublyMetricDim (SimpleGraph.kneserGraph (Fin 15) 2) = 10 := by
  refine ⟨SimpleGraph.connected_johnsonGraph (by simp),
    connected_kneserGraph (by omega) (by simp), ?_, ?_, ?_, ?_⟩
  · rw [strongMetricDim_johnsonGraph_fin (by omega) (by omega)]; decide
  · rw [doublyMetricDim_johnsonGraph_two_fin_of_fifteen_le (by omega),
      ceil_two_mul_div_three_eq]
  · rw [strongMetricDim_kneserGraph_fin (by omega) (by omega)]; decide
  · rw [doublyMetricDim_kneserGraph_two_fin_of_fifteen_le (by omega),
      ceil_two_mul_div_three_eq]

/-- Joint intended-domain evaluation on `J_{8,3}` and `K_{8,3}` (`k = 3`, `n = 3k - 1 = 8`),
witnessing connectivity alongside exact strong metric dimensions (`35` and `54`). -/
theorem intended_domain_witness_eight_three :
    (SimpleGraph.johnsonGraph (Fin 8) 3).Connected ∧
      (SimpleGraph.kneserGraph (Fin 8) 3).Connected ∧
      strongMetricDim (SimpleGraph.johnsonGraph (Fin 8) 3) = 35 ∧
      strongMetricDim (SimpleGraph.kneserGraph (Fin 8) 3) = 54 := by
  refine ⟨SimpleGraph.connected_johnsonGraph (by simp),
    connected_kneserGraph (by omega) (by simp), ?_, ?_⟩
  · rw [strongMetricDim_johnsonGraph_fin (by omega) (by omega)]; decide
  · rw [strongMetricDim_kneserGraph_fin (by omega) (by omega)]; decide

end IntendedDomainWitnesses

end Papers.arxiv_2605_06837
