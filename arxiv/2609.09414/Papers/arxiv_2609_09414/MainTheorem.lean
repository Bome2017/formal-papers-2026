module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Abdollahi, J. Bagherian, F. Jafari, M.
   Khatami, Z. Shokoohi, R. Sobhani, "Existence of regular sets in circulant quartic graphs: a
   complete characterization", arXiv:2609.09414v2, https://arxiv.org/abs/2609.09414v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09414.DiagonalAndExtremal
public import Papers.arxiv_2609_09414.OneThreeAndThreeOne
public import Papers.arxiv_2609_09414.TwoOneAndZeroTwo
public import Papers.arxiv_2609_09414.OneTwo
public import Papers.arxiv_2609_09414.ZeroOneAndOneOne

/-!
# Main Characterization Theorem and Completeness of the Classification

This module formalizes the top-level results of Section 1 of
`submission_revised_v7.tex` (`arXiv:2609.09414v2`), assembling the
complete characterization of `(a, b)`-regular sets in connected circulant quartic graphs from the
case analyses proved in the preceding modules. All proofs use standard Lean axioms.

## Main declarations

* **Complementary symmetry**:
  * `Papers.arxiv_2609_09414.fifteenRegularPairs`,
    `Papers.arxiv_2609_09414.fifteenRegularPairs_def`: the fifteen representative pairs `(a, b)`
    up to `(a, b) ↦ (4 - b, 4 - a)`.
  * `Papers.arxiv_2609_09414.mem_fifteenRegularPairs_or_compl`: every `(a, b)` with `a, b ≤ 4`
    lies in `fifteenRegularPairs` or has complement `(4 - b, 4 - a)` in `fifteenRegularPairs`.
  * `Papers.arxiv_2609_09414.hasProperRegularSet_quartic_iff_compl`: bounds `a, b ≤ 4` and
    complement equivalence for `4`-regular circulant quartic graphs.
* **Main characterization**:
  * `Papers.arxiv_2609_09414.pos_of_circulantQuarticFinset_card_eq_four`: derives `0 < k` and
    `0 < ℓ` from `(circulantQuarticFinset n k ℓ).card = 4`.
  * `Papers.arxiv_2609_09414.thm_main`: all fifteen rows of the main characterization table for
    connected circulant quartic graphs with positive coprime jumps `k, ℓ`.
  * `Papers.arxiv_2609_09414.thm_main_compl_pairs`: the ten complementary pairs
    `(4, 4), (3, 4), (2, 4), (4, 3), (4, 2), (4, 1), (3, 3), (2, 3), (3, 2), (0, 3)`.
* **Completeness of the table**:
  * `Papers.arxiv_2609_09414.completenessDivisor`: the necessary vertex-count divisor `m` for
    each row of the table.
  * `Papers.arxiv_2609_09414.tableHypSatisfied`: the disjunction of congruence hypotheses of the
    table row for `(a, b)`.
  * `Papers.arxiv_2609_09414.prop_completeness`: every connected `4`-regular circulant quartic
    graph and pair `(a, b) ∈ fifteenRegularPairs` falls into nonexistence `(a)`, non-divisibility
    nonexistence `(b)`, or is isomorphic to a graph with positive coprime jumps satisfying the
    table row hypothesis `(c)`.
* **Non-vacuity witnesses**:
  * `Papers.arxiv_2609_09414.thm_main_completeness_witness`: concrete joint-hypothesis witnesses
    on `circulantQuarticGraph 8 1 3` and `circulantQuarticGraph 5 1 2`.

## Source correspondence

Formalizes Section 1 and the proof of
`\label{prop:completeness}` in Section 2 of
`submission_revised_v7.tex` (`arXiv:2609.09414v2`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_09414

/-! ### 1. Complementary Symmetry -/

section ComplementaryRelation

/-- The fifteen representative parameter pairs `(a, b)` for regular sets in quartic graphs up to
complement duality `(a, b) ↦ (4 - b, 4 - a)`. -/
def fifteenRegularPairs : Finset (ℕ × ℕ) :=
  {(0, 0), (0, 1), (0, 2), (0, 4), (1, 0), (2, 0), (3, 0), (4, 0),
    (1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (3, 1)}

/-- Definitional unfolding of `fifteenRegularPairs`. -/
theorem fifteenRegularPairs_def :
    fifteenRegularPairs =
      {(0, 0), (0, 1), (0, 2), (0, 4), (1, 0), (2, 0), (3, 0), (4, 0),
        (1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (3, 1)} := rfl

/-- Every pair `(a, b)` with `a ≤ 4` and `b ≤ 4` either belongs to `fifteenRegularPairs` or its
quartic complement `(4 - b, 4 - a)` belongs to `fifteenRegularPairs`. -/
theorem mem_fifteenRegularPairs_or_compl {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    (a, b) ∈ fifteenRegularPairs ∨ (4 - b, 4 - a) ∈ fifteenRegularPairs := by
  interval_cases a <;> interval_cases b <;> decide

/-- In a `4`-regular circulant quartic graph, existence of an `(a, b)`-regular set forces `a ≤ 4`
and `b ≤ 4`, and for `a ≤ 4` and `b ≤ 4` it is equivalent to existence of a
`(4 - b, 4 - a)`-regular set. -/
theorem hasProperRegularSet_quartic_iff_compl {n a b : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    ((circulantQuarticGraph n k ℓ).HasProperRegularSet a b → a ≤ 4 ∧ b ≤ 4) ∧
    (a ≤ 4 → b ≤ 4 →
      ((circulantQuarticGraph n k ℓ).HasProperRegularSet a b ↔
        (circulantQuarticGraph n k ℓ).HasProperRegularSet (4 - b) (4 - a))) :=
  ⟨fun ⟨_, hC⟩ ↦ ⟨hC.le_degree_left hreg, hC.le_degree_right hreg⟩,
    fun ha hb ↦ hasRegularSet_nat_iff_compl hreg ha hb⟩

end ComplementaryRelation

/-! ### 2. Main Characterization Theorem -/

section MainTheorem

private lemma isRegularOfDegree_symm_params {n : ℕ} [NeZero n] {k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4) :
    (circulantQuarticGraph n ℓ k).IsRegularOfDegree 4 := by
  rw [circulantQuarticGraph_isRegularOfDegree_iff] at hreg ⊢
  have hfin : circulantQuarticFinset n ℓ k = circulantQuarticFinset n k ℓ := by
    ext g
    simp only [mem_circulantQuarticFinset]
    tauto
  rwa [hfin]

private lemma odd_int_of_nat_mod_two {a : ℕ} (ha : a % 2 = 1) : Odd (a : ℤ) :=
  Int.odd_iff.mpr (by omega)

private lemma even_int_of_nat_mod_two {a : ℕ} (ha : a % 2 = 0) : Even (a : ℤ) :=
  Int.even_iff.mpr (by omega)

private lemma four_dvd_int_of_nat_mod_four {a : ℕ} (ha : a % 4 = 0) : (4 : ℤ) ∣ (a : ℤ) :=
  Int.dvd_of_emod_eq_zero (by omega)

/-- Distinctness of the four jumps `x^k, x^{-k}, x^ℓ, x^{-ℓ}` in `circulantQuarticFinset`
already implies `0 < k` and `0 < ℓ`. -/
theorem pos_of_circulantQuarticFinset_card_eq_four {n k ℓ : ℕ}
    (hcard : (circulantQuarticFinset n k ℓ).card = 4) : 0 < k ∧ 0 < ℓ := by
  refine ⟨Nat.pos_of_ne_zero fun hk0 ↦ ?_, Nat.pos_of_ne_zero fun hℓ0 ↦ ?_⟩
  · subst hk0
    have hsub : circulantQuarticFinset n (0 : ℕ) ℓ =
        {circulantGen n (0 : ℤ), circulantGen n (ℓ : ℤ), circulantGen n (-(ℓ : ℤ))} := by
      ext g
      simp only [mem_circulantQuarticFinset, Nat.cast_zero, neg_zero, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    have hle : (circulantQuarticFinset n (0 : ℕ) ℓ).card ≤ 3 := by
      rw [hsub]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  · subst hℓ0
    have hsub : circulantQuarticFinset n k (0 : ℕ) =
        {circulantGen n (k : ℤ), circulantGen n (-(k : ℤ)), circulantGen n (0 : ℤ)} := by
      ext g
      simp only [mem_circulantQuarticFinset, Nat.cast_zero, neg_zero, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    have hle : (circulantQuarticFinset n k (0 : ℕ)).card ≤ 3 := by
      rw [hsub]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega

/-- **Main characterization theorem**:
complete characterization of `(a, b)`-regular sets in a connected circulant quartic graph
`circulantQuarticGraph n k ℓ` with coprime jumps `k, ℓ` for all fifteen representative pairs in
`fifteenRegularPairs` (the paper's positivity hypotheses `0 < k` and `0 < ℓ` follow from `hcard`
via `pos_of_circulantQuarticFinset_card_eq_four`). -/
theorem thm_main {n k ℓ : ℕ} (hn : 0 < n)
    (hcop : Nat.Coprime k ℓ) (hcard : (circulantQuarticFinset n k ℓ).card = 4) :
    let Γ := circulantQuarticGraph n k ℓ
    (¬ Γ.HasProperRegularSet 0 0) ∧
    (Γ.HasProperRegularSet 0 1 ↔
      5 ∣ n ∧ ¬ 5 ∣ k ∧ ¬ 5 ∣ ℓ ∧ ¬ (5 : ℤ) ∣ (k : ℤ) - ℓ ∧ ¬ (5 : ℤ) ∣ (k : ℤ) + ℓ) ∧
    ((k % 3 = 1 ∧ ℓ % 3 = 1 → (Γ.HasProperRegularSet 0 2 ↔ 3 ∣ n)) ∧
      (((k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0)) →
        ¬ Γ.HasProperRegularSet 0 2)) ∧
    ((((k % 2 = 1 ∧ ℓ % 2 = 0) ∨ (ℓ % 2 = 1 ∧ k % 2 = 0)) → ¬ Γ.HasProperRegularSet 0 4) ∧
      ((k % 2 = 1 ∧ ℓ % 2 = 1) → (Γ.HasProperRegularSet 0 4 ↔ 2 ∣ n))) ∧
    (¬ Γ.HasProperRegularSet 1 0 ∧ ¬ Γ.HasProperRegularSet 2 0 ∧
      ¬ Γ.HasProperRegularSet 3 0 ∧ ¬ Γ.HasProperRegularSet 4 0) ∧
    ((k % 8 = 1 ∧ (ℓ % 8 = 1 ∨ ℓ % 8 = 3) →
        (Γ.HasProperRegularSet 1 1 ↔
          ∃ m : ℕ, 0 < m ∧ n = 8 * m ∧
            (ℓ % 8 = 3 ∨
              (ℓ % 8 = 1 ∧
                Nat.gcd (8 * m) (Int.natAbs ((k : ℤ) - ℓ)) =
                  Nat.gcd (4 * m) (Int.natAbs ((k : ℤ) - ℓ)))))) ∧
      (((k % 2 = 1 ∧ ℓ % 2 = 0) ∨ (ℓ % 2 = 1 ∧ k % 2 = 0)) →
        ¬ Γ.HasProperRegularSet 1 1)) ∧
    ((((k % 5 = 1 ∧ ℓ % 5 = 2) ∨ (ℓ % 5 = 1 ∧ k % 5 = 2)) →
        (Γ.HasProperRegularSet 1 2 ↔ 5 ∣ n)) ∧
      ((k % 5 = 1 ∧ ℓ % 5 = 1) → ¬ Γ.HasProperRegularSet 1 2) ∧
      (((k % 5 = 1 ∧ ℓ % 5 = 0) ∨ (ℓ % 5 = 1 ∧ k % 5 = 0)) →
        ¬ Γ.HasProperRegularSet 1 2)) ∧
    ((((k % 2 = 1 ∧ ℓ % 4 = 2) ∨ (ℓ % 2 = 1 ∧ k % 4 = 2)) →
        (Γ.HasProperRegularSet 1 3 ↔ 4 ∣ n)) ∧
      (((k % 2 = 1 ∧ ℓ % 4 = 0) ∨ (ℓ % 2 = 1 ∧ k % 4 = 0)) →
        ¬ Γ.HasProperRegularSet 1 3) ∧
      ((k % 2 = 1 ∧ ℓ % 2 = 1) → ¬ Γ.HasProperRegularSet 1 3)) ∧
    (¬ Γ.HasProperRegularSet 1 4) ∧
    ((((k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0)) →
        (Γ.HasProperRegularSet 2 1 ↔ 3 ∣ n)) ∧
      ((k % 3 = 1 ∧ ℓ % 3 = 1) → ¬ Γ.HasProperRegularSet 2 1)) ∧
    ((((k % 2 = 1 ∧ ℓ % 2 = 0) ∨ (ℓ % 2 = 1 ∧ k % 2 = 0)) →
        (Γ.HasProperRegularSet 2 2 ↔ 2 ∣ n)) ∧
      ((k % 2 = 1 ∧ ℓ % 2 = 1) → (Γ.HasProperRegularSet 2 2 ↔ 4 ∣ n))) ∧
    ((((k % 2 = 1 ∧ ℓ % 4 = 0) ∨ (ℓ % 2 = 1 ∧ k % 4 = 0)) →
        (Γ.HasProperRegularSet 3 1 ↔ 4 ∣ n)) ∧
      (((k % 2 = 1 ∧ ℓ % 4 = 2) ∨ (ℓ % 2 = 1 ∧ k % 4 = 2)) →
        ¬ Γ.HasProperRegularSet 3 1) ∧
      ((k % 2 = 1 ∧ ℓ % 2 = 1) → ¬ Γ.HasProperRegularSet 3 1)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mpr hcard
  have hconn : (circulantQuarticGraph n k ℓ).Connected := by
    rw [circulantQuarticGraph_connected_iff]
    simp [hcop.gcd_eq_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (0, 0)
    exact not_hasRegularSet_zero_right hconn
  · -- (0, 1)
    rw [hasRegularSet_zero_one_iff hreg hconn]
    have hk5 : (5 : ℤ) ∣ (k : ℤ) ↔ 5 ∣ k := Int.ofNat_dvd
    have hℓ5 : (5 : ℤ) ∣ (ℓ : ℤ) ↔ 5 ∣ ℓ := Int.ofNat_dvd
    rw [hk5, hℓ5]
  · -- (0, 2)
    refine ⟨fun ⟨hk3, hℓ3⟩ ↦
        hasRegularSet_zero_two_iff_three_dvd hreg (by omega) (by omega),
      fun h ↦ not_hasRegularSet_zero_two_of_mod_three_one_zero hreg ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · -- (0, 4)
    refine ⟨fun h ↦ ?_,
      fun ⟨hk2, hℓ2⟩ ↦ hasRegularSet_zero_four_iff_even hreg hconn (by omega) (by omega)⟩
    rcases h with ⟨hk2, hℓ2⟩ | ⟨hℓ2, hk2⟩
    · exact hasRegularSet_zero_four_of_odd_even hreg (by omega) (by omega)
    · rw [circulantQuarticGraph_symm_params]
      exact hasRegularSet_zero_four_of_odd_even (isRegularOfDegree_symm_params hreg)
        (by omega) (by omega)
  · -- (1, 0), (2, 0), (3, 0), (4, 0)
    exact ⟨not_hasRegularSet_zero_right hconn, not_hasRegularSet_zero_right hconn,
      not_hasRegularSet_zero_right hconn, not_hasRegularSet_zero_right hconn⟩
  · -- (1, 1)
    refine ⟨fun ⟨hk8, hℓ8⟩ ↦ hasRegularSet_one_one_iff_of_mod_eight hreg hk8 hℓ8,
      fun h ↦ not_hasRegularSet_one_one_of_odd_even hreg ?_⟩
    rcases h with ⟨hk2, hℓ2⟩ | ⟨hℓ2, hk2⟩
    · exact Or.inl ⟨odd_int_of_nat_mod_two hk2, even_int_of_nat_mod_two hℓ2⟩
    · exact Or.inr ⟨even_int_of_nat_mod_two hk2, odd_int_of_nat_mod_two hℓ2⟩
  · -- (1, 2)
    refine ⟨fun h ↦ hasRegularSet_one_two_iff_five_dvd hreg ?_,
      fun ⟨hk5, hℓ5⟩ ↦ not_hasRegularSet_one_two_of_mod_five_one_one hreg (by omega) (by omega),
      fun h ↦ not_hasRegularSet_one_two_of_mod_five_one_zero hreg ?_⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  · -- (1, 3)
    refine ⟨fun h ↦ hasRegularSet_one_three_iff_four_dvd hreg ?_,
      fun h ↦ not_hasRegularSet_one_three_of_odd_four_dvd hreg ?_,
      fun ⟨hk2, hℓ2⟩ ↦ not_hasRegularSet_one_three_of_odd_odd hreg
        (odd_int_of_nat_mod_two hk2) (odd_int_of_nat_mod_two hℓ2)⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨odd_int_of_nat_mod_two h1, by omega⟩
      · exact Or.inr ⟨odd_int_of_nat_mod_two h1, by omega⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨odd_int_of_nat_mod_two h1, four_dvd_int_of_nat_mod_four h2⟩
      · exact Or.inr ⟨odd_int_of_nat_mod_two h1, four_dvd_int_of_nat_mod_four h2⟩
  · -- (1, 4)
    exact not_hasRegularSet_one_four_quartic hreg
  · -- (2, 1)
    refine ⟨fun h ↦ hasRegularSet_two_one_iff_three_dvd hreg ?_,
      fun ⟨hk3, hℓ3⟩ ↦ not_hasRegularSet_two_one_of_mod_three_one_one hreg (by omega) (by omega)⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · -- (2, 2)
    refine ⟨fun h ↦ ?_,
      fun ⟨hk2, hℓ2⟩ ↦ hasRegularSet_two_two_iff_four_dvd hreg (by omega) (by omega)⟩
    rcases h with ⟨hk2, hℓ2⟩ | ⟨hℓ2, hk2⟩
    · exact hasRegularSet_two_two_iff_even hreg (by omega) (by omega)
    · rw [circulantQuarticGraph_symm_params]
      exact hasRegularSet_two_two_iff_even (isRegularOfDegree_symm_params hreg)
        (by omega) (by omega)
  · -- (3, 1)
    refine ⟨fun h ↦ hasRegularSet_three_one_iff_four_dvd hreg ?_,
      fun h ↦ not_hasRegularSet_three_one_of_odd_mod_four_two hreg ?_,
      fun ⟨hk2, hℓ2⟩ ↦ not_hasRegularSet_three_one_of_odd_odd hreg
        (odd_int_of_nat_mod_two hk2) (odd_int_of_nat_mod_two hℓ2)⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨odd_int_of_nat_mod_two h1, four_dvd_int_of_nat_mod_four h2⟩
      · exact Or.inr ⟨odd_int_of_nat_mod_two h1, four_dvd_int_of_nat_mod_four h2⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨odd_int_of_nat_mod_two h1, by omega⟩
      · exact Or.inr ⟨odd_int_of_nat_mod_two h1, by omega⟩

/-- **Complementary pairs of `\label{thm:main}` via `\label{ComplementaryRelation}`**: complete
characterization of the ten remaining pairs
`(4, 4), (3, 4), (2, 4), (4, 3), (4, 2), (4, 1), (3, 3), (2, 3), (3, 2), (0, 3)` in a connected
circulant quartic graph with coprime jumps `k, ℓ` (where `0 < k` and `0 < ℓ` follow from
`hcard` via `pos_of_circulantQuarticFinset_card_eq_four`). -/
theorem thm_main_compl_pairs {n k ℓ : ℕ} (hn : 0 < n)
    (hcop : Nat.Coprime k ℓ) (hcard : (circulantQuarticFinset n k ℓ).card = 4) :
    let Γ := circulantQuarticGraph n k ℓ
    (¬ Γ.HasProperRegularSet 4 4) ∧
    (Γ.HasProperRegularSet 3 4 ↔
      5 ∣ n ∧ ¬ 5 ∣ k ∧ ¬ 5 ∣ ℓ ∧ ¬ (5 : ℤ) ∣ (k : ℤ) - ℓ ∧ ¬ (5 : ℤ) ∣ (k : ℤ) + ℓ) ∧
    ((k % 3 = 1 ∧ ℓ % 3 = 1 → (Γ.HasProperRegularSet 2 4 ↔ 3 ∣ n)) ∧
      (((k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0)) →
        ¬ Γ.HasProperRegularSet 2 4)) ∧
    (¬ Γ.HasProperRegularSet 4 3 ∧ ¬ Γ.HasProperRegularSet 4 2 ∧
      ¬ Γ.HasProperRegularSet 4 1) ∧
    ((k % 8 = 1 ∧ (ℓ % 8 = 1 ∨ ℓ % 8 = 3) →
        (Γ.HasProperRegularSet 3 3 ↔
          ∃ m : ℕ, 0 < m ∧ n = 8 * m ∧
            (ℓ % 8 = 3 ∨
              (ℓ % 8 = 1 ∧
                Nat.gcd (8 * m) (Int.natAbs ((k : ℤ) - ℓ)) =
                  Nat.gcd (4 * m) (Int.natAbs ((k : ℤ) - ℓ)))))) ∧
      (((k % 2 = 1 ∧ ℓ % 2 = 0) ∨ (ℓ % 2 = 1 ∧ k % 2 = 0)) →
        ¬ Γ.HasProperRegularSet 3 3)) ∧
    ((((k % 5 = 1 ∧ ℓ % 5 = 2) ∨ (ℓ % 5 = 1 ∧ k % 5 = 2)) →
        (Γ.HasProperRegularSet 2 3 ↔ 5 ∣ n)) ∧
      ((k % 5 = 1 ∧ ℓ % 5 = 1) → ¬ Γ.HasProperRegularSet 2 3) ∧
      (((k % 5 = 1 ∧ ℓ % 5 = 0) ∨ (ℓ % 5 = 1 ∧ k % 5 = 0)) →
        ¬ Γ.HasProperRegularSet 2 3)) ∧
    ((((k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0)) →
        (Γ.HasProperRegularSet 3 2 ↔ 3 ∣ n)) ∧
      ((k % 3 = 1 ∧ ℓ % 3 = 1) → ¬ Γ.HasProperRegularSet 3 2)) ∧
    (¬ Γ.HasProperRegularSet 0 3) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hreg : (circulantQuarticGraph n k ℓ).IsRegularOfDegree 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mpr hcard
  obtain ⟨h00, h01, h02, _, ⟨h10, h20, h30, _⟩, h11, h12, _, h14, h21, _, _⟩ :=
    thm_main hn hcop hcard
  have hcompl := fun {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) ↦
    hasRegularSet_nat_iff_compl hreg ha hb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← hcompl (a := 0) (b := 0) (by decide) (by decide)]
  · rwa [← hcompl (a := 0) (b := 1) (by decide) (by decide)]
  · rw [← hcompl (a := 0) (b := 2) (by decide) (by decide)]
    exact h02
  · refine ⟨?_, ?_, ?_⟩
    · rwa [← hcompl (a := 1) (b := 0) (by decide) (by decide)]
    · rwa [← hcompl (a := 2) (b := 0) (by decide) (by decide)]
    · rwa [← hcompl (a := 3) (b := 0) (by decide) (by decide)]
  · rw [← hcompl (a := 1) (b := 1) (by decide) (by decide)]
    exact h11
  · rw [← hcompl (a := 1) (b := 2) (by decide) (by decide)]
    exact h12
  · rw [← hcompl (a := 2) (b := 1) (by decide) (by decide)]
    exact h21
  · rwa [← hcompl (a := 1) (b := 4) (by decide) (by decide)]

end MainTheorem

/-! ### 3. Completeness of the Characterization -/

section Completeness

/-- Necessary divisibility modulus `m` on the vertex count `n` for each row `(a, b)` of
`\label{tab:main-characterization}`. -/
def completenessDivisor : ℕ → ℕ → ℕ
  | 0, 1 | 1, 2 => 5
  | 0, 2 | 2, 1 => 3
  | 1, 1 => 8
  | 0, 4 | 1, 3 | 2, 2 | 3, 1 => 2
  | _, _ => 1

/-- Disjunction of the congruence hypotheses occurring in the row of
`\label{tab:main-characterization}` corresponding to `(a, b)`. -/
def tableHypSatisfied : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, 0, _, _ => True
  | 0, 1, _, _ => True
  | 0, 2, k, ℓ =>
      (k % 3 = 1 ∧ ℓ % 3 = 1) ∨ ((k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0))
  | 0, 4, k, ℓ =>
      ((k % 2 = 1 ∧ ℓ % 2 = 0) ∨ (ℓ % 2 = 1 ∧ k % 2 = 0)) ∨ (k % 2 = 1 ∧ ℓ % 2 = 1)
  | 1, 0, _, _ => True
  | 2, 0, _, _ => True
  | 3, 0, _, _ => True
  | 4, 0, _, _ => True
  | 1, 1, k, ℓ =>
      (k % 8 = 1 ∧ (ℓ % 8 = 1 ∨ ℓ % 8 = 3)) ∨
        ((k % 2 = 1 ∧ ℓ % 2 = 0) ∨ (ℓ % 2 = 1 ∧ k % 2 = 0))
  | 1, 2, k, ℓ =>
      ((k % 5 = 1 ∧ ℓ % 5 = 2) ∨ (ℓ % 5 = 1 ∧ k % 5 = 2)) ∨
        (k % 5 = 1 ∧ ℓ % 5 = 1) ∨
        ((k % 5 = 1 ∧ ℓ % 5 = 0) ∨ (ℓ % 5 = 1 ∧ k % 5 = 0))
  | 1, 3, k, ℓ =>
      ((k % 2 = 1 ∧ ℓ % 4 = 2) ∨ (ℓ % 2 = 1 ∧ k % 4 = 2)) ∨
        ((k % 2 = 1 ∧ ℓ % 4 = 0) ∨ (ℓ % 2 = 1 ∧ k % 4 = 0)) ∨
        (k % 2 = 1 ∧ ℓ % 2 = 1)
  | 1, 4, _, _ => True
  | 2, 1, k, ℓ =>
      ((k % 3 = 1 ∧ ℓ % 3 = 0) ∨ (ℓ % 3 = 1 ∧ k % 3 = 0)) ∨ (k % 3 = 1 ∧ ℓ % 3 = 1)
  | 2, 2, k, ℓ =>
      ((k % 2 = 1 ∧ ℓ % 2 = 0) ∨ (ℓ % 2 = 1 ∧ k % 2 = 0)) ∨ (k % 2 = 1 ∧ ℓ % 2 = 1)
  | 3, 1, k, ℓ =>
      ((k % 2 = 1 ∧ ℓ % 4 = 0) ∨ (ℓ % 2 = 1 ∧ k % 4 = 0)) ∨
        ((k % 2 = 1 ∧ ℓ % 4 = 2) ∨ (ℓ % 2 = 1 ∧ k % 4 = 2)) ∨
        (k % 2 = 1 ∧ ℓ % 2 = 1)
  | _, _, _, _ => False

private lemma iso_isRegularOfDegree {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite] {d : ℕ}
    (e : G ≃g H) (hreg : G.IsRegularOfDegree d) : H.IsRegularOfDegree d := by
  intro w
  rw [← e.symm.degree_eq w]
  exact hreg (e.symm w)

private lemma card_four_of_iso {n : ℕ} [NeZero n] {k₀ ℓ₀ k ℓ : ℤ}
    (hreg : (circulantQuarticGraph n k₀ ℓ₀).IsRegularOfDegree 4)
    (e : circulantQuarticGraph n k₀ ℓ₀ ≃g circulantQuarticGraph n k ℓ) :
    (circulantQuarticFinset n k ℓ).card = 4 :=
  circulantQuarticGraph_isRegularOfDegree_iff.mp (iso_isRegularOfDegree e hreg)

private lemma restore_coprime_of_iso {n d k' ℓ' : ℕ} [NeZero n] {k₀ ℓ₀ : ℤ}
    (hreg : (circulantQuarticGraph n k₀ ℓ₀).IsRegularOfDegree 4)
    (hconn : (circulantQuarticGraph n k₀ ℓ₀).Connected)
    (hd : d ∣ n) (hk' : 0 < k') (hℓ' : 0 < ℓ')
    (e : circulantQuarticGraph n k₀ ℓ₀ ≃g circulantQuarticGraph n k' ℓ') :
    ∃ k ℓ : ℕ, 0 < k ∧ 0 < ℓ ∧ Nat.Coprime k ℓ ∧ (circulantQuarticFinset n k ℓ).card = 4 ∧
      k % d = k' % d ∧ ℓ % d = ℓ' % d ∧
      Nonempty (circulantQuarticGraph n k₀ ℓ₀ ≃g circulantQuarticGraph n k ℓ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hconn' : (circulantQuarticGraph n k' ℓ').Connected := e.connected_iff.mp hconn
  have hgcd : Nat.gcd n (Nat.gcd k' ℓ') = 1 := by
    simpa [Int.natAbs_natCast] using circulantQuarticGraph_connected_iff.mp hconn'
  obtain ⟨t, hℓ_pos, hcop⟩ := exists_add_mul_coprime hn hk' hℓ' hgcd
  have hcongr : circulantQuarticGraph n k' ℓ' = circulantQuarticGraph n k' (ℓ' + t * n : ℕ) := by
    refine circulantQuarticGraph_congr Int.ModEq.rfl ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨(t : ℤ), ?_⟩
    push_cast
    ring
  have e' : circulantQuarticGraph n k₀ ℓ₀ ≃g circulantQuarticGraph n k' (ℓ' + t * n : ℕ) :=
    hcongr ▸ e
  refine ⟨k', ℓ' + t * n, hk', hℓ_pos, hcop, card_four_of_iso hreg e', rfl, ?_, ⟨e'⟩⟩
  obtain ⟨q, rfl⟩ := hd
  rw [show ℓ' + t * (d * q) = ℓ' + d * (t * q) by ring, Nat.add_mul_mod_self_left]

private lemma completenessDivisor_dvd_of_hasRegularSet {n a b : ℕ} [NeZero n] {k₀ ℓ₀ : ℤ}
    (hreg : (circulantQuarticGraph n k₀ ℓ₀).IsRegularOfDegree 4)
    (hab : (a, b) ∈ ({(0, 1), (0, 2), (0, 4), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)} :
      Finset (ℕ × ℕ)))
    (hhas : (circulantQuarticGraph n k₀ ℓ₀).HasProperRegularSet a b) :
    completenessDivisor a b ∣ n := by
  have hcard : ∀ {a' b' : ℕ}, (circulantQuarticGraph n k₀ ℓ₀).HasProperRegularSet a' b' →
      ∃ c : ℕ, (c : ℤ) * (4 + (b' : ℤ) - (a' : ℤ)) = (b' : ℤ) * (n : ℤ) := by
    intro a' b' ⟨C, hC⟩
    have hid := isProperRegularSet_card_mul_eq_of_regular hreg hC
    rw [Fintype.card_multiplicative, ZMod.card] at hid
    exact ⟨C.ncard, by simpa using hid⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (0, 1): 5 * c = n
    obtain ⟨c, hc⟩ := hcard hhas
    exact ⟨c, by simp only [completenessDivisor]; omega⟩
  · -- (0, 2): 6 * c = 2 * n
    obtain ⟨c, hc⟩ := hcard hhas
    exact ⟨c, by simp only [completenessDivisor]; omega⟩
  · -- (0, 4): 8 * c = 4 * n
    obtain ⟨c, hc⟩ := hcard hhas
    exact ⟨c, by simp only [completenessDivisor]; omega⟩
  · -- (1, 1): 8 ∣ n by Lemma \label{lem:11}
    simpa [completenessDivisor, Fintype.card_multiplicative, ZMod.card] using
      eight_dvd_of_hasProperRegularSet_one_one hreg hhas
  · -- (1, 2): 5 * c = 2 * n
    obtain ⟨c, hc⟩ := hcard hhas
    have h5_2n : 5 ∣ 2 * n := ⟨c, by omega⟩
    exact (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5_2n
  · -- (1, 3): 6 * c = 3 * n
    obtain ⟨c, hc⟩ := hcard hhas
    exact ⟨c, by simp only [completenessDivisor]; omega⟩
  · -- (2, 1): 3 * c = n
    obtain ⟨c, hc⟩ := hcard hhas
    exact ⟨c, by simp only [completenessDivisor]; omega⟩
  · -- (2, 2): 4 * c = 2 * n
    obtain ⟨c, hc⟩ := hcard hhas
    exact ⟨c, by simp only [completenessDivisor]; omega⟩
  · -- (3, 1): 2 * c = n
    obtain ⟨c, hc⟩ := hcard hhas
    exact ⟨c, by simp only [completenessDivisor]; omega⟩

private lemma exists_iso_mod_eight_of_odd_odd {n k₁ ℓ₁ : ℕ} (hn : 0 < n) (h8 : 8 ∣ n)
    (hk₁ : 0 < k₁) (hℓ₁ : 0 < ℓ₁) (hk₁_odd : k₁ % 2 = 1) (hℓ₁_odd : ℓ₁ % 2 = 1) :
    ∃ k₂ ℓ₂ : ℕ, 0 < k₂ ∧ 0 < ℓ₂ ∧ k₂ % 8 = 1 ∧ (ℓ₂ % 8 = 1 ∨ ℓ₂ % 8 = 3) ∧
      Nonempty (circulantQuarticGraph n k₁ ℓ₁ ≃g circulantQuarticGraph n k₂ ℓ₂) := by
  have hcop8 : Nat.Coprime k₁ 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hk₁_odd)).pow_right 3
  obtain ⟨u, hu_pos, hu_cop, hu_mod⟩ := exists_pos_coprime_mul_modEq hn h8 hcop8
  have hk₂_pos : 0 < k₁ * u := Nat.mul_pos hk₁ hu_pos
  have hℓ'_pos : 0 < ℓ₁ * u := Nat.mul_pos hℓ₁ hu_pos
  have hk₂_mod : (k₁ * u) % 8 = 1 := by simpa [Nat.ModEq] using hu_mod
  have hu_odd : u % 2 = 1 := by
    have hmul2 : (k₁ * u) % 2 = 1 := by omega
    rw [Nat.mul_mod, hk₁_odd] at hmul2
    omega
  have hℓ'_odd : (ℓ₁ * u) % 2 = 1 := by rw [Nat.mul_mod, hℓ₁_odd, hu_odd]
  obtain ⟨iso_u⟩ := circulantQuarticGraph_iso_mul_coprime hu_cop (k₁ : ℤ) (ℓ₁ : ℤ)
  have hiso_u :
      circulantQuarticGraph n k₁ ℓ₁ ≃g circulantQuarticGraph n (k₁ * u : ℕ) (ℓ₁ * u : ℕ) := by
    simpa [Nat.cast_mul] using iso_u
  by_cases hℓ'_ok : (ℓ₁ * u) % 8 = 1 ∨ (ℓ₁ * u) % 8 = 3
  · exact ⟨k₁ * u, ℓ₁ * u, hk₂_pos, hℓ'_pos, hk₂_mod, hℓ'_ok, ⟨hiso_u⟩⟩
  · let r : ℕ := (ℓ₁ * u) % n
    have hr_lt : r < n := Nat.mod_lt _ hn
    have hr_mod8 : r % 8 = (ℓ₁ * u) % 8 := Nat.mod_mod_of_dvd (ℓ₁ * u) h8
    have hℓ₂_pos : 0 < n - r := by omega
    have hℓ₂_mod8 : (n - r) % 8 = 1 ∨ (n - r) % 8 = 3 := by
      have hr57 : r % 8 = 5 ∨ r % 8 = 7 := by omega
      obtain ⟨m, rfl⟩ := h8
      omega
    have hgraph_eq :
        circulantQuarticGraph n (k₁ * u : ℕ) (ℓ₁ * u : ℕ) =
          circulantQuarticGraph n (k₁ * u : ℕ) (n - r : ℕ) := by
      rw [← circulantQuarticGraph_neg_right n (k₁ * u : ℕ) (ℓ₁ * u : ℕ)]
      refine circulantQuarticGraph_congr Int.ModEq.rfl ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨1 + ((ℓ₁ * u / n : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod (ℓ₁ * u) n
      have hsub_z : ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := Int.ofNat_sub hr_lt.le
      have hdiv_z : (n : ℤ) * ((ℓ₁ * u / n : ℕ) : ℤ) + (r : ℤ) = ((ℓ₁ * u : ℕ) : ℤ) := by
        exact_mod_cast hdiv
      rw [hsub_z]
      linarith
    exact ⟨k₁ * u, n - r, hk₂_pos, hℓ₂_pos, hk₂_mod, hℓ₂_mod8, ⟨hgraph_eq ▸ hiso_u⟩⟩

/-- **Completeness of the characterization**: for every connected
`4`-regular circulant quartic graph `circulantQuarticGraph n k₀ ℓ₀` and every pair
`(a, b) ∈ fifteenRegularPairs`, at least one of the following holds:
(a) `(a, b)` is one of the six universally empty pairs and no `(a, b)`-regular set exists;
(b) `completenessDivisor a b` does not divide `n` and no `(a, b)`-regular set exists; or
(c) the graph is isomorphic to `circulantQuarticGraph n k ℓ` for positive coprime jumps `k, ℓ`
with `(circulantQuarticFinset n k ℓ).card = 4` satisfying the congruence hypothesis of the table
row for `(a, b)`. -/
theorem prop_completeness {n a b : ℕ} [NeZero n] {k₀ ℓ₀ : ℤ}
    (hreg : (circulantQuarticGraph n k₀ ℓ₀).IsRegularOfDegree 4)
    (hconn : (circulantQuarticGraph n k₀ ℓ₀).Connected)
    (hab : (a, b) ∈ fifteenRegularPairs) :
    ((a, b) ∈ ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (1, 4)} : Finset (ℕ × ℕ)) ∧
        ¬ (circulantQuarticGraph n k₀ ℓ₀).HasProperRegularSet a b) ∨
      (¬ completenessDivisor a b ∣ n ∧
        ¬ (circulantQuarticGraph n k₀ ℓ₀).HasProperRegularSet a b) ∨
      (∃ k ℓ : ℕ, 0 < k ∧ 0 < ℓ ∧ Nat.Coprime k ℓ ∧ (circulantQuarticFinset n k ℓ).card = 4 ∧
        tableHypSatisfied a b k ℓ ∧
        Nonempty (circulantQuarticGraph n k₀ ℓ₀ ≃g circulantQuarticGraph n k ℓ)) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases ha_empty :
      (a, b) ∈ ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (1, 4)} : Finset (ℕ × ℕ))
  · refine Or.inl ⟨ha_empty, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha_empty
    rcases ha_empty with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact not_hasRegularSet_zero_right hconn
    · exact not_hasRegularSet_zero_right hconn
    · exact not_hasRegularSet_zero_right hconn
    · exact not_hasRegularSet_zero_right hconn
    · exact not_hasRegularSet_zero_right hconn
    · exact not_hasRegularSet_one_four_quartic hreg
  · have hsub :
        fifteenRegularPairs \ ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (1, 4)} : Finset (ℕ × ℕ)) =
          {(0, 1), (0, 2), (0, 4), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)} := by
      decide
    have hab_rem :
        (a, b) ∈ ({(0, 1), (0, 2), (0, 4), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)} :
          Finset (ℕ × ℕ)) :=
      hsub ▸ Finset.mem_sdiff.mpr ⟨hab, ha_empty⟩
    by_cases hdvd : completenessDivisor a b ∣ n
    · refine Or.inr (Or.inr ?_)
      obtain ⟨k₁, ℓ₁, hk₁, hℓ₁, hgcd₁, ⟨iso₁⟩⟩ := connected_quartic_iso_gcd_one hconn hreg
      have hcop₁ : Nat.Coprime k₁ ℓ₁ := hgcd₁
      have hcard₁ : (circulantQuarticFinset n k₁ ℓ₁).card = 4 := card_four_of_iso hreg iso₁
      have hnot_both_even : ¬ (k₁ % 2 = 0 ∧ ℓ₁ % 2 = 0) := by
        rintro ⟨hk_ev, hℓ_ev⟩
        have h2 : 2 ∣ Nat.gcd k₁ ℓ₁ :=
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hk_ev) (Nat.dvd_of_mod_eq_zero hℓ_ev)
        rw [hgcd₁] at h2
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab_rem
      rcases hab_rem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · -- (0, 1)
        exact ⟨k₁, ℓ₁, hk₁, hℓ₁, hcop₁, hcard₁, trivial, ⟨iso₁⟩⟩
      · -- (0, 2)
        simp only [completenessDivisor] at hdvd
        obtain ⟨m, rfl⟩ := hdvd
        have hm : 0 < m := by omega
        obtain ⟨k₂, ℓ₂, hk₂, hℓ₂, hk₂_m, hℓ₂_m, ⟨iso₂⟩⟩ :=
          circulantQuarticGraph_iso_mod_three hm hk₁ hℓ₁ hcop₁
        obtain ⟨k, ℓ, hk, hℓ, hcop, hcard, hk_m, hℓ_m, hiso⟩ :=
          restore_coprime_of_iso hreg hconn (dvd_mul_right 3 m) hk₂ hℓ₂ (iso₁.trans iso₂)
        refine ⟨k, ℓ, hk, hℓ, hcop, hcard, ?_, hiso⟩
        simp only [tableHypSatisfied]
        rcases hℓ₂_m with h0 | h1
        · exact Or.inr (Or.inl ⟨hk_m.trans hk₂_m, hℓ_m.trans h0⟩)
        · exact Or.inl ⟨hk_m.trans hk₂_m, hℓ_m.trans h1⟩
      · -- (0, 4)
        refine ⟨k₁, ℓ₁, hk₁, hℓ₁, hcop₁, hcard₁, ?_, ⟨iso₁⟩⟩
        simp only [tableHypSatisfied]
        omega
      · -- (1, 1)
        simp only [completenessDivisor] at hdvd
        by_cases hmixed : (k₁ % 2 = 1 ∧ ℓ₁ % 2 = 0) ∨ (ℓ₁ % 2 = 1 ∧ k₁ % 2 = 0)
        · exact ⟨k₁, ℓ₁, hk₁, hℓ₁, hcop₁, hcard₁, Or.inr hmixed, ⟨iso₁⟩⟩
        · have hk₁_odd : k₁ % 2 = 1 := by omega
          have hℓ₁_odd : ℓ₁ % 2 = 1 := by omega
          obtain ⟨k₂, ℓ₂, hk₂, hℓ₂, hk₂_m, hℓ₂_m, ⟨iso₂⟩⟩ :=
            exists_iso_mod_eight_of_odd_odd hn hdvd hk₁ hℓ₁ hk₁_odd hℓ₁_odd
          obtain ⟨k, ℓ, hk, hℓ, hcop, hcard, hk_m, hℓ_m, hiso⟩ :=
            restore_coprime_of_iso hreg hconn hdvd hk₂ hℓ₂ (iso₁.trans iso₂)
          refine ⟨k, ℓ, hk, hℓ, hcop, hcard, ?_, hiso⟩
          simp only [tableHypSatisfied]
          exact Or.inl ⟨hk_m.trans hk₂_m, by omega⟩
      · -- (1, 2)
        simp only [completenessDivisor] at hdvd
        obtain ⟨m, rfl⟩ := hdvd
        have hm : 0 < m := by omega
        obtain ⟨k₂, ℓ₂, hk₂, hℓ₂, hk₂_m, hℓ₂_m, ⟨iso₂⟩⟩ :=
          circulantQuarticGraph_iso_mod_five hm hk₁ hℓ₁ hcop₁
        obtain ⟨k, ℓ, hk, hℓ, hcop, hcard, hk_m, hℓ_m, hiso⟩ :=
          restore_coprime_of_iso hreg hconn (dvd_mul_right 5 m) hk₂ hℓ₂ (iso₁.trans iso₂)
        refine ⟨k, ℓ, hk, hℓ, hcop, hcard, ?_, hiso⟩
        simp only [tableHypSatisfied]
        rcases hℓ₂_m with h0 | h1 | h2
        · exact Or.inr (Or.inr (Or.inl ⟨hk_m.trans hk₂_m, hℓ_m.trans h0⟩))
        · exact Or.inr (Or.inl ⟨hk_m.trans hk₂_m, hℓ_m.trans h1⟩)
        · exact Or.inl (Or.inl ⟨hk_m.trans hk₂_m, hℓ_m.trans h2⟩)
      · -- (1, 3)
        refine ⟨k₁, ℓ₁, hk₁, hℓ₁, hcop₁, hcard₁, ?_, ⟨iso₁⟩⟩
        simp only [tableHypSatisfied]
        omega
      · -- (2, 1)
        simp only [completenessDivisor] at hdvd
        obtain ⟨m, rfl⟩ := hdvd
        have hm : 0 < m := by omega
        obtain ⟨k₂, ℓ₂, hk₂, hℓ₂, hk₂_m, hℓ₂_m, ⟨iso₂⟩⟩ :=
          circulantQuarticGraph_iso_mod_three hm hk₁ hℓ₁ hcop₁
        obtain ⟨k, ℓ, hk, hℓ, hcop, hcard, hk_m, hℓ_m, hiso⟩ :=
          restore_coprime_of_iso hreg hconn (dvd_mul_right 3 m) hk₂ hℓ₂ (iso₁.trans iso₂)
        refine ⟨k, ℓ, hk, hℓ, hcop, hcard, ?_, hiso⟩
        simp only [tableHypSatisfied]
        rcases hℓ₂_m with h0 | h1
        · exact Or.inl (Or.inl ⟨hk_m.trans hk₂_m, hℓ_m.trans h0⟩)
        · exact Or.inr ⟨hk_m.trans hk₂_m, hℓ_m.trans h1⟩
      · -- (2, 2)
        refine ⟨k₁, ℓ₁, hk₁, hℓ₁, hcop₁, hcard₁, ?_, ⟨iso₁⟩⟩
        simp only [tableHypSatisfied]
        omega
      · -- (3, 1)
        refine ⟨k₁, ℓ₁, hk₁, hℓ₁, hcop₁, hcard₁, ?_, ⟨iso₁⟩⟩
        simp only [tableHypSatisfied]
        omega
    · exact Or.inr (Or.inl ⟨hdvd, fun hhas ↦
        hdvd (completenessDivisor_dvd_of_hasRegularSet hreg hab_rem hhas)⟩)

end Completeness

/-! ### 4. Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete joint-hypothesis non-vacuity witnesses on `circulantQuarticGraph 8 1 3` and
`circulantQuarticGraph 5 1 2` verifying `thm_main`, `thm_main_compl_pairs`, and
`prop_completeness` on genuine connected `4`-regular circulant quartic graphs. -/
theorem thm_main_completeness_witness :
    (0 < (8 : ℕ) ∧ 0 < (1 : ℕ) ∧ 0 < (3 : ℕ) ∧ Nat.Coprime 1 3 ∧
      (circulantQuarticFinset 8 1 3).card = 4 ∧
      (circulantQuarticGraph 8 1 3).IsRegularOfDegree 4 ∧
      (circulantQuarticGraph 8 1 3).Connected ∧
      tableHypSatisfied 1 1 1 3 ∧
      (circulantQuarticGraph 8 1 3).HasProperRegularSet 1 1 ∧
      (circulantQuarticGraph 8 1 3).HasProperRegularSet 3 3 ∧
      (circulantQuarticGraph 8 1 3).HasProperRegularSet 0 4 ∧
      (circulantQuarticGraph 8 1 3).HasProperRegularSet 2 2) ∧
    (0 < (5 : ℕ) ∧ 0 < (1 : ℕ) ∧ 0 < (2 : ℕ) ∧ Nat.Coprime 1 2 ∧
      (circulantQuarticFinset 5 1 2).card = 4 ∧
      (circulantQuarticGraph 5 1 2).IsRegularOfDegree 4 ∧
      (circulantQuarticGraph 5 1 2).Connected ∧
      tableHypSatisfied 0 1 1 2 ∧
      tableHypSatisfied 1 2 1 2 ∧
      (circulantQuarticGraph 5 1 2).HasProperRegularSet 0 1 ∧
      (circulantQuarticGraph 5 1 2).HasProperRegularSet 1 2 ∧
      (circulantQuarticGraph 5 1 2).HasProperRegularSet 3 4 ∧
      (circulantQuarticGraph 5 1 2).HasProperRegularSet 2 3) := by
  have hcard8 : (circulantQuarticFinset 8 1 3).card = 4 := by
    rw [circulantQuarticFinset_card_eq_four_iff]
    omega
  have hreg8 : (circulantQuarticGraph 8 1 3).IsRegularOfDegree 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mpr hcard8
  have hconn8 : (circulantQuarticGraph 8 1 3).Connected := by
    rw [circulantQuarticGraph_connected_iff]
    decide
  obtain ⟨_, _, _, h04_8, _, h11_8, _, _, _, _, h22_8, _⟩ :=
    thm_main (by decide : 0 < 8) (by decide : Nat.Coprime 1 3) hcard8
  obtain ⟨_, _, _, _, h33_8, _, _, _⟩ :=
    thm_main_compl_pairs (by decide : 0 < 8) (by decide : Nat.Coprime 1 3) hcard8
  have hcard5 : (circulantQuarticFinset 5 1 2).card = 4 := by
    rw [circulantQuarticFinset_card_eq_four_iff]
    omega
  have hreg5 : (circulantQuarticGraph 5 1 2).IsRegularOfDegree 4 :=
    circulantQuarticGraph_isRegularOfDegree_iff.mpr hcard5
  have hconn5 : (circulantQuarticGraph 5 1 2).Connected := by
    rw [circulantQuarticGraph_connected_iff]
    decide
  obtain ⟨_, h01_5, _, _, _, _, h12_5, _, _, _, _, _⟩ :=
    thm_main (by decide : 0 < 5) (by decide : Nat.Coprime 1 2) hcard5
  obtain ⟨_, h34_5, _, _, _, h23_5, _, _⟩ :=
    thm_main_compl_pairs (by decide : 0 < 5) (by decide : Nat.Coprime 1 2) hcard5
  refine ⟨⟨by decide, by decide, by decide, by decide, hcard8, hreg8, hconn8,
      Or.inl ⟨rfl, Or.inr rfl⟩, ?_, ?_, ?_, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, hcard5, hreg5, hconn5,
      trivial, Or.inl (Or.inl ⟨rfl, rfl⟩), ?_, ?_, ?_, ?_⟩⟩
  · exact (h11_8.1 ⟨rfl, Or.inr rfl⟩).mpr ⟨1, by decide, rfl, Or.inl rfl⟩
  · exact (h33_8.1 ⟨rfl, Or.inr rfl⟩).mpr ⟨1, by decide, rfl, Or.inl rfl⟩
  · exact (h04_8.2 ⟨rfl, rfl⟩).mpr (by decide)
  · exact (h22_8.2 ⟨rfl, rfl⟩).mpr (by decide)
  · exact h01_5.mpr ⟨dvd_rfl, by omega, by omega, by omega, by omega⟩
  · exact (h12_5.1 (Or.inl ⟨rfl, rfl⟩)).mpr dvd_rfl
  · exact h34_5.mpr ⟨dvd_rfl, by omega, by omega, by omega, by omega⟩
  · exact (h23_5.1 (Or.inl ⟨rfl, rfl⟩)).mpr dvd_rfl

end NonVacuity

end Papers.arxiv_2609_09414
