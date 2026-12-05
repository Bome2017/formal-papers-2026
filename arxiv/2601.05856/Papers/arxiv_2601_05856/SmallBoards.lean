module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Nielsen, "The n-queens solution count
   Q(n) is divisible by 4", arXiv:2601.05856, https://arxiv.org/abs/2601.05856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05856.Symmetry

/-!
# Small-Board Evaluations and Symmetry Witnesses

This module classifies all $n$-queens configurations for $n \le 5$, proves that no $4$-queens
configuration is fixed by any reflection in $D_4$, verifies the Figure 2 witnesses on the
$5 \times 5$ board, and constructs concrete intended-domain configurations on the $6 \times 6$
and $12 \times 12$ boards witnessing non-emptiness of $F_{r^2 \setminus r}(6)$ and $F_r(12)$ for
Hugo Møller Nielsen, *"$Q(n)$ is divisible by $4$"* (`arXiv:2601.05856`).

## Main declarations

- **Small-board classifications ($n \le 5$)**:
  `Papers.arxiv_2601_05856.nQueensConfigs_zero`, `Papers.arxiv_2601_05856.queenCount_zero`,
  `Papers.arxiv_2601_05856.nQueensConfigs_one`, `Papers.arxiv_2601_05856.queenCount_one`,
  `Papers.arxiv_2601_05856.nQueensConfigs_two`, `Papers.arxiv_2601_05856.queenCount_two`,
  `Papers.arxiv_2601_05856.nQueensConfigs_three`, `Papers.arxiv_2601_05856.queenCount_three`,
  `Papers.arxiv_2601_05856.configFourA`, `Papers.arxiv_2601_05856.configFourB`,
  `Papers.arxiv_2601_05856.nQueensConfigs_four`, `Papers.arxiv_2601_05856.queenCount_four`,
  `Papers.arxiv_2601_05856.no_refl_fixed_four`, `Papers.arxiv_2601_05856.queenCount_five`.
- **Figure 2 and intended-domain witnesses**:
  `Papers.arxiv_2601_05856.fig2RSymmetricFive`, `Papers.arxiv_2601_05856.fig2AsymmetricFive`,
  `Papers.arxiv_2601_05856.fig2RSymmetricFive_mem_fixedR`,
  `Papers.arxiv_2601_05856.fig2AsymmetricFive_mem_fixedIdOnly`,
  `Papers.arxiv_2601_05856.configSix`, `Papers.arxiv_2601_05856.configSix_mem_fixedR2Only`,
  `Papers.arxiv_2601_05856.configTwelveR`, `Papers.arxiv_2601_05856.configTwelveR_mem_fixedR`.

## Source correspondence

Corresponds to `Qn_div_4.tex` (`arXiv:2601.05856`):
- Section 2.2 (Figure 2 , and the $n \in \{2, 3, 4\}$ base cases
  in the proof of Lemma ).
- Section 1 (sharpness of excluding $n \in \{1, 4, 5\}$ in Theorem ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_05856

open Combinatorics.Chessboard

/-! ### 1. Exact Evaluations for $n \le 4$ -/

section SmallBoards

/-- On the $0 \times 0$ board, the empty set is the unique $0$-queens configuration. -/
theorem nQueensConfigs_zero : nQueensConfigs 0 = {∅} := by
  ext Q
  simp only [mem_nQueensConfigs_iff, Finset.mem_singleton]
  constructor
  · intro hQ
    exact Finset.card_eq_zero.mp hQ.card_eq
  · rintro rfl
    simp [isNQueensConfig_iff_queenAdj]

/-- $Q(0) = 1$. -/
theorem queenCount_zero : queenCount 0 = 1 := by
  rw [queenCount_def, nQueensConfigs_zero, Finset.card_singleton]

/-- On the $1 \times 1$ board, $\{(1, 1)\}$ is the unique $1$-queens configuration. -/
theorem nQueensConfigs_one : nQueensConfigs 1 = {{(1, 1)}} := by
  ext Q
  simp only [mem_nQueensConfigs_iff, Finset.mem_singleton]
  constructor
  · intro hQ
    obtain ⟨j, hj, hmem⟩ := (hQ.existsUnique_mem_row 1 (by simp)).exists
    rw [mem_boardInterval_iff] at hj
    have hj1 : j = 1 := by omega
    subst hj1
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
      (by rw [hQ.card_eq, Finset.card_singleton])).symm
  · rintro rfl
    rw [isNQueensConfig_iff_queenAdj]
    refine ⟨?_, Finset.card_singleton _, ?_⟩
    · rw [Finset.singleton_subset_iff, mem_boardGrid_iff]
      omega
    · rw [Finset.coe_singleton]
      exact Set.pairwise_singleton _ _

/-- $Q(1) = 1$. -/
theorem queenCount_one : queenCount 1 = 1 := by
  rw [queenCount_def, nQueensConfigs_one, Finset.card_singleton]

private lemma row_queen_exists {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q)
    {i : ℤ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    ∃ j : ℤ, (1 ≤ j ∧ j ≤ n) ∧ (i, j) ∈ Q := by
  obtain ⟨j, ⟨hj, hmem⟩, _⟩ := hQ.existsUnique_mem_row i (mem_boardInterval_iff.mpr ⟨hi1, hin⟩)
  exact ⟨j, mem_boardInterval_iff.mp hj, hmem⟩

private lemma row_queen_sep {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q)
    {i₁ j₁ i₂ j₂ : ℤ} (h1 : (i₁, j₁) ∈ Q) (h2 : (i₂, j₂) ∈ Q) (hne : i₁ ≠ i₂) :
    j₁ ≠ j₂ ∧ i₁ - j₁ ≠ i₂ - j₂ ∧ i₁ + j₁ ≠ i₂ + j₂ := by
  have hn := hQ.not_queenAdj h1 h2
  rw [queenAdj_iff_sub_or_add] at hn
  have hne' : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ hne (congrArg Prod.fst h)
  tauto

/-- There are no $2$-queens configurations on the $2 \times 2$ board. -/
theorem nQueensConfigs_two : nQueensConfigs 2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro Q hQ
  rw [mem_nQueensConfigs_iff] at hQ
  obtain ⟨j₁, hj₁, h1⟩ := row_queen_exists hQ (i := 1) (by omega) (by omega)
  obtain ⟨j₂, hj₂, h2⟩ := row_queen_exists hQ (i := 2) (by omega) (by omega)
  have h12 := row_queen_sep hQ h1 h2 (by omega)
  omega

/-- $Q(2) = 0$. -/
theorem queenCount_two : queenCount 2 = 0 := by
  rw [queenCount_def, nQueensConfigs_two, Finset.card_empty]

/-- There are no $3$-queens configurations on the $3 \times 3$ board. -/
theorem nQueensConfigs_three : nQueensConfigs 3 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro Q hQ
  rw [mem_nQueensConfigs_iff] at hQ
  obtain ⟨j₁, hj₁, h1⟩ := row_queen_exists hQ (i := 1) (by omega) (by omega)
  obtain ⟨j₂, hj₂, h2⟩ := row_queen_exists hQ (i := 2) (by omega) (by omega)
  obtain ⟨j₃, hj₃, h3⟩ := row_queen_exists hQ (i := 3) (by omega) (by omega)
  have h12 := row_queen_sep hQ h1 h2 (by omega)
  have h13 := row_queen_sep hQ h1 h3 (by omega)
  have h23 := row_queen_sep hQ h2 h3 (by omega)
  omega

/-- $Q(3) = 0$. -/
theorem queenCount_three : queenCount 3 = 0 := by
  rw [queenCount_def, nQueensConfigs_three, Finset.card_empty]

private lemma isNQueensConfig_of_finset_check {n : ℕ} {Q : Finset (ℤ × ℤ)}
    (hsub : ∀ p ∈ Q, 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n) (hcard : Q.card = n)
    (hpair : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ¬ queenAdj u v) : IsNQueensConfig n Q := by
  rw [isNQueensConfig_iff_queenAdj]
  refine ⟨fun p hp ↦ mem_boardGrid_iff.mpr (hsub p hp), hcard, ?_⟩
  intro u hu v hv huv
  exact hpair u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) huv

/-- First $4$-queens configuration $\{(1, 2), (2, 4), (3, 1), (4, 3)\}$ on the $4 \times 4$ board.
-/
def configFourA : Finset (ℤ × ℤ) := {(1, 2), (2, 4), (3, 1), (4, 3)}

lemma configFourA_def : configFourA = {(1, 2), (2, 4), (3, 1), (4, 3)} := by rfl

/-- Second $4$-queens configuration $\{(1, 3), (2, 1), (3, 4), (4, 2)\}$ on the $4 \times 4$ board.
-/
def configFourB : Finset (ℤ × ℤ) := {(1, 3), (2, 1), (3, 4), (4, 2)}

lemma configFourB_def : configFourB = {(1, 3), (2, 1), (3, 4), (4, 2)} := by rfl

/-- `configFourA` is a valid $4$-queens configuration. -/
theorem isNQueensConfig_configFourA : IsNQueensConfig 4 configFourA := by
  rw [configFourA_def]
  exact isNQueensConfig_of_finset_check (by decide) (by decide) (by decide)

/-- `configFourB` is a valid $4$-queens configuration. -/
theorem isNQueensConfig_configFourB : IsNQueensConfig 4 configFourB := by
  rw [configFourB_def]
  exact isNQueensConfig_of_finset_check (by decide) (by decide) (by decide)

/-- On the $4 \times 4$ board, `configFourA` and `configFourB` are the only $4$-queens
configurations. -/
theorem nQueensConfigs_four : nQueensConfigs 4 = {configFourA, configFourB} := by
  ext Q
  simp only [mem_nQueensConfigs_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hQ ↦ ?_, ?_⟩
  · obtain ⟨j₁, hj₁, h1⟩ := row_queen_exists hQ (i := 1) (by omega) (by omega)
    obtain ⟨j₂, hj₂, h2⟩ := row_queen_exists hQ (i := 2) (by omega) (by omega)
    obtain ⟨j₃, hj₃, h3⟩ := row_queen_exists hQ (i := 3) (by omega) (by omega)
    obtain ⟨j₄, hj₄, h4⟩ := row_queen_exists hQ (i := 4) (by omega) (by omega)
    have h12 := row_queen_sep hQ h1 h2 (by omega)
    have h13 := row_queen_sep hQ h1 h3 (by omega)
    have h14 := row_queen_sep hQ h1 h4 (by omega)
    have h23 := row_queen_sep hQ h2 h3 (by omega)
    have h24 := row_queen_sep hQ h2 h4 (by omega)
    have h34 := row_queen_sep hQ h3 h4 (by omega)
    have hsol :
        (j₁ = 2 ∧ j₂ = 4 ∧ j₃ = 1 ∧ j₄ = 3) ∨ (j₁ = 3 ∧ j₂ = 1 ∧ j₃ = 4 ∧ j₄ = 2) := by
      omega
    rcases hsol with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · left
      have hsub : configFourA ⊆ Q := by
        intro p hp
        rw [configFourA_def] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hQ.card_eq, configFourA_def]; decide)).symm
    · right
      have hsub : configFourB ⊆ Q := by
        intro p hp
        rw [configFourB_def] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hQ.card_eq, configFourB_def]; decide)).symm
  · rintro (rfl | rfl)
    · exact isNQueensConfig_configFourA
    · exact isNQueensConfig_configFourB

/-- $Q(4) = 2$. -/
theorem queenCount_four : queenCount 4 = 2 := by
  rw [queenCount_def, nQueensConfigs_four, configFourA_def, configFourB_def]
  decide

/-- The $90^\circ$ rotation $r$ fixes `configFourA`. -/
theorem boardSymm_rotSymm_configFourA : boardSymm 4 rotSymm configFourA = configFourA := by
  rw [boardSymm_rotSymm, configFourA_def]
  decide

/-- Vertical reflection maps `configFourA` to `configFourB`. -/
theorem boardSymm_reflSymm_configFourA : boardSymm 4 reflSymm configFourA = configFourB := by
  rw [boardSymm_reflSymm, configFourA_def, configFourB_def]
  decide

/-- Vertical reflection maps `configFourB` to `configFourA`. -/
theorem boardSymm_reflSymm_configFourB : boardSymm 4 reflSymm configFourB = configFourA := by
  rw [← boardSymm_reflSymm_configFourA, ← boardSymm_mul, reflSymm_mul_self, boardSymm_one]

/-- No $4$-queens configuration is fixed by any of the four reflections $s, rs, r^2 s, r^3 s$. -/
theorem no_refl_fixed_four {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig 4 Q)
    {g : DihedralGroup 4}
    (hg : g = reflSymm ∨ g = rotSymm * reflSymm ∨
      g = rotSymm ^ 2 * reflSymm ∨ g = rotSymm ^ 3 * reflSymm) :
    boardSymm 4 g Q ≠ Q := by
  have hQ' : Q ∈ nQueensConfigs 4 := mem_nQueensConfigs_iff.mpr hQ
  rw [nQueensConfigs_four, Finset.mem_insert, Finset.mem_singleton] at hQ'
  have hrotB : boardSymm 4 rotSymm configFourB = configFourB := by
    have hmem : configFourA ∈ fixedR 4 :=
      mem_fixedR_iff.mpr ⟨isNQueensConfig_configFourA, boardSymm_rotSymm_configFourA⟩
    rw [← boardSymm_reflSymm_configFourA]
    exact (mem_fixedR_iff.mp ((boardSymm_mem_fixedR_iff reflSymm).mpr hmem)).2
  have hneAB : configFourA ≠ configFourB := by
    rw [configFourA_def, configFourB_def]; decide
  have hrotPow : ∀ {X : Finset (ℤ × ℤ)}, boardSymm 4 rotSymm X = X →
      ∀ k : ℕ, boardSymm 4 (rotSymm ^ k) X = X := by
    intro X hX k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', boardSymm_mul, ih, hX]
  rcases hQ' with rfl | rfl
  · rcases hg with rfl | rfl | rfl | rfl
    · rw [boardSymm_reflSymm_configFourA]; exact hneAB.symm
    · rw [boardSymm_mul, boardSymm_reflSymm_configFourA, hrotB]; exact hneAB.symm
    · rw [boardSymm_mul, boardSymm_reflSymm_configFourA, hrotPow hrotB 2]; exact hneAB.symm
    · rw [boardSymm_mul, boardSymm_reflSymm_configFourA, hrotPow hrotB 3]; exact hneAB.symm
  · rcases hg with rfl | rfl | rfl | rfl
    · rw [boardSymm_reflSymm_configFourB]; exact hneAB
    · rw [boardSymm_mul, boardSymm_reflSymm_configFourB, boardSymm_rotSymm_configFourA]
      exact hneAB
    · rw [boardSymm_mul, boardSymm_reflSymm_configFourB,
        hrotPow boardSymm_rotSymm_configFourA 2]
      exact hneAB
    · rw [boardSymm_mul, boardSymm_reflSymm_configFourB,
        hrotPow boardSymm_rotSymm_configFourA 3]
      exact hneAB

end SmallBoards

/-! ### 2. Figure 2 Witnesses, $Q(5) = 10$, and Intended-Domain Witnesses ($n = 6, 12$) -/

section Witnesses

/-- The $r$-symmetric $5$-queens configuration $\{(1, 4), (2, 1), (3, 3), (4, 5), (5, 2)\}$ on the
$5 \times 5$ board. -/
def fig2RSymmetricFive : Finset (ℤ × ℤ) := {(1, 4), (2, 1), (3, 3), (4, 5), (5, 2)}

lemma fig2RSymmetricFive_def :
    fig2RSymmetricFive = {(1, 4), (2, 1), (3, 3), (4, 5), (5, 2)} := by rfl

/-- The asymmetric $5$-queens configuration $\{(1, 4), (2, 2), (3, 5), (4, 3), (5, 1)\}$ on the
$5 \times 5$ board. -/
def fig2AsymmetricFive : Finset (ℤ × ℤ) := {(1, 4), (2, 2), (3, 5), (4, 3), (5, 1)}

lemma fig2AsymmetricFive_def :
    fig2AsymmetricFive = {(1, 4), (2, 2), (3, 5), (4, 3), (5, 1)} := by rfl

/-- `fig2RSymmetricFive` belongs to $F_r(5)$ (`fixedR 5`). -/
theorem fig2RSymmetricFive_mem_fixedR : fig2RSymmetricFive ∈ fixedR 5 := by
  rw [mem_fixedR_iff, boardSymm_rotSymm, fig2RSymmetricFive_def]
  exact ⟨isNQueensConfig_of_finset_check (by decide) (by decide) (by decide), by decide⟩

/-- `fig2AsymmetricFive` belongs to $F_e(5)$ (`fixedIdOnly 5`). -/
theorem fig2AsymmetricFive_mem_fixedIdOnly : fig2AsymmetricFive ∈ fixedIdOnly 5 := by
  rw [mem_fixedIdOnly_iff]
  refine ⟨?_, fun g hg ↦ ?_⟩
  · rw [fig2AsymmetricFive_def]
    exact isNQueensConfig_of_finset_check (by decide) (by decide) (by decide)
  · rcases dihedralGroup_four_cases g with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · rfl
    all_goals
      exfalso
      rw [boardSymm_def, fig2AsymmetricFive_def] at hg
      simp only [Finset.image_insert, Finset.image_singleton, boardSymmCell_rotSymm,
        boardSymmCell_rotSymm_sq, boardSymmCell_rotSymm_cube, boardSymmCell_reflSymm,
        boardSymmCell_rotSymm_mul_reflSymm, boardSymmCell_rotSymm_sq_mul_reflSymm,
        boardSymmCell_rotSymm_cube_mul_reflSymm] at hg
      exact absurd hg (by decide)

private def fiveTupleConfig (j₁ j₂ j₃ j₄ j₅ : ℤ) : Finset (ℤ × ℤ) :=
  {(1, j₁), (2, j₂), (3, j₃), (4, j₄), (5, j₅)}

private lemma eq_fiveTupleConfig {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig 5 Q)
    {j₁ j₂ j₃ j₄ j₅ : ℤ}
    (h1 : (1, j₁) ∈ Q) (h2 : (2, j₂) ∈ Q) (h3 : (3, j₃) ∈ Q) (h4 : (4, j₄) ∈ Q)
    (h5 : (5, j₅) ∈ Q) : Q = fiveTupleConfig j₁ j₂ j₃ j₄ j₅ := by
  have hsub : fiveTupleConfig j₁ j₂ j₃ j₄ j₅ ⊆ Q := by
    intro p hp
    simp only [fiveTupleConfig, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : (fiveTupleConfig j₁ j₂ j₃ j₄ j₅).card = 5 := by
    simp [fiveTupleConfig]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hQ.card_eq, hcard])).symm

/-- Exact evaluation $Q(5) = 10$ (confirming that $n = 5$ fails divisibility by $4$). -/
theorem queenCount_five : queenCount 5 = 10 := by
  let S : Finset (Finset (ℤ × ℤ)) :=
    {fiveTupleConfig 1 3 5 2 4, fiveTupleConfig 1 4 2 5 3,
     fiveTupleConfig 2 4 1 3 5, fiveTupleConfig 2 5 3 1 4,
     fiveTupleConfig 3 1 4 2 5, fiveTupleConfig 3 5 2 4 1,
     fiveTupleConfig 4 1 3 5 2, fiveTupleConfig 4 2 5 3 1,
     fiveTupleConfig 5 2 4 1 3, fiveTupleConfig 5 3 1 4 2}
  have hEq : nQueensConfigs 5 = S := by
    ext Q
    rw [mem_nQueensConfigs_iff]
    constructor
    · intro hQ
      obtain ⟨j₁, hj₁, h1⟩ := row_queen_exists hQ (i := 1) (by omega) (by omega)
      obtain ⟨j₂, hj₂, h2⟩ := row_queen_exists hQ (i := 2) (by omega) (by omega)
      obtain ⟨j₃, hj₃, h3⟩ := row_queen_exists hQ (i := 3) (by omega) (by omega)
      obtain ⟨j₄, hj₄, h4⟩ := row_queen_exists hQ (i := 4) (by omega) (by omega)
      obtain ⟨j₅, hj₅, h5⟩ := row_queen_exists hQ (i := 5) (by omega) (by omega)
      have h12 := row_queen_sep hQ h1 h2 (by omega)
      have h13 := row_queen_sep hQ h1 h3 (by omega)
      have h14 := row_queen_sep hQ h1 h4 (by omega)
      have h15 := row_queen_sep hQ h1 h5 (by omega)
      have h23 := row_queen_sep hQ h2 h3 (by omega)
      have h24 := row_queen_sep hQ h2 h4 (by omega)
      have h25 := row_queen_sep hQ h2 h5 (by omega)
      have h34 := row_queen_sep hQ h3 h4 (by omega)
      have h35 := row_queen_sep hQ h3 h5 (by omega)
      have h45 := row_queen_sep hQ h4 h5 (by omega)
      rw [eq_fiveTupleConfig hQ h1 h2 h3 h4 h5]
      have hj1_cases : j₁ = 1 ∨ j₁ = 2 ∨ j₁ = 3 ∨ j₁ = 4 ∨ j₁ = 5 := by omega
      rcases hj1_cases with rfl | rfl | rfl | rfl | rfl
      · have hj2_cases : j₂ = 3 ∨ j₂ = 4 ∨ j₂ = 5 := by omega
        rcases hj2_cases with rfl | rfl | rfl
        · have : j₃ = 5 ∧ j₄ = 2 ∧ j₅ = 4 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp [S]
        · have : j₃ = 2 ∧ j₄ = 5 ∧ j₅ = 3 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp [S]
        · omega
      · have hj2_cases : j₂ = 4 ∨ j₂ = 5 := by omega
        rcases hj2_cases with rfl | rfl
        · have : j₃ = 1 ∧ j₄ = 3 ∧ j₅ = 5 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp [S]
        · have : j₃ = 3 ∧ j₄ = 1 ∧ j₅ = 4 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp [S]
      · have hj2_cases : j₂ = 1 ∨ j₂ = 5 := by omega
        rcases hj2_cases with rfl | rfl
        · have : j₃ = 4 ∧ j₄ = 2 ∧ j₅ = 5 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp [S]
        · have : j₃ = 2 ∧ j₄ = 4 ∧ j₅ = 1 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp [S]
      · have hj2_cases : j₂ = 1 ∨ j₂ = 2 := by omega
        rcases hj2_cases with rfl | rfl
        · have : j₃ = 3 ∧ j₄ = 5 ∧ j₅ = 2 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp [S]
        · have : j₃ = 5 ∧ j₄ = 3 ∧ j₅ = 1 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp [S]
      · have hj2_cases : j₂ = 1 ∨ j₂ = 2 ∨ j₂ = 3 := by omega
        rcases hj2_cases with rfl | rfl | rfl
        · omega
        · have : j₃ = 4 ∧ j₄ = 1 ∧ j₅ = 3 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp [S]
        · have : j₃ = 1 ∧ j₄ = 4 ∧ j₅ = 2 := by omega
          rcases this with ⟨rfl, rfl, rfl⟩; simp [S]
    · intro hQS
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hQS
      rcases hQS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact isNQueensConfig_of_finset_check (by decide) (by decide) (by decide)
  rw [queenCount_def, hEq]
  decide

/-- The excluded board sizes $n \in \{1, 4, 5\}$ do not have $4 \mid Q(n)$. -/
theorem not_four_dvd_queenCount_excluded :
    ¬ 4 ∣ queenCount 1 ∧ ¬ 4 ∣ queenCount 4 ∧ ¬ 4 ∣ queenCount 5 := by
  rw [queenCount_one, queenCount_four, queenCount_five]
  decide

/-- A $180^\circ$-symmetric (and non-$90^\circ$-symmetric) $6$-queens configuration
$\{(1, 2), (2, 4), (3, 6), (4, 1), (5, 3), (6, 5)\}$ witnessing $F_{r^2 \setminus r}(6) \neq
\emptyset$. -/
def configSix : Finset (ℤ × ℤ) := {(1, 2), (2, 4), (3, 6), (4, 1), (5, 3), (6, 5)}

lemma configSix_def : configSix = {(1, 2), (2, 4), (3, 6), (4, 1), (5, 3), (6, 5)} := by rfl

/-- `configSix` belongs to $F_{r^2 \setminus r}(6)$ (`fixedR2Only 6`). -/
theorem configSix_mem_fixedR2Only : configSix ∈ fixedR2Only 6 := by
  rw [mem_fixedR2Only_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [configSix_def]
    exact isNQueensConfig_of_finset_check (by decide) (by decide) (by decide)
  · rw [boardSymm_def, configSix_def]
    simp only [Finset.image_insert, Finset.image_singleton, boardSymmCell_rotSymm_sq]
    decide
  · rw [boardSymm_rotSymm, configSix_def]
    decide

/-- An $r$-symmetric $12$-queens configuration with border queens $U_5$ on the $12 \times 12$ board,
witnessing $F_r(12) \neq \emptyset$ for $n \ge 6$. -/
def configTwelveR : Finset (ℤ × ℤ) :=
  {(1, 5), (2, 3), (3, 11), (4, 6), (5, 12), (6, 9),
   (7, 4), (8, 1), (9, 7), (10, 2), (11, 10), (12, 8)}

lemma configTwelveR_def :
    configTwelveR =
      {(1, 5), (2, 3), (3, 11), (4, 6), (5, 12), (6, 9),
       (7, 4), (8, 1), (9, 7), (10, 2), (11, 10), (12, 8)} := by rfl

/-- `configTwelveR` belongs to $F_r(12)$ (`fixedR 12`). -/
theorem configTwelveR_mem_fixedR : configTwelveR ∈ fixedR 12 := by
  rw [mem_fixedR_iff, boardSymm_rotSymm, configTwelveR_def]
  exact ⟨isNQueensConfig_of_finset_check (by decide) (by decide) (by decide), by decide⟩

end Witnesses

end Papers.arxiv_2601_05856
