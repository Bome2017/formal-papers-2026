module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On the
   representation number of chessboard graphs", arXiv:2609.22311,
   https://arxiv.org/abs/2609.22311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22311.Defs
public import Papers.arxiv_2609_22311.KingBasic
public import Papers.arxiv_2609_22311.KingFour
public import Papers.arxiv_2609_22311.Queen
public import Papers.arxiv_2609_22311.Rook
public import Papers.arxiv_2609_22311.Bishop
public import Papers.arxiv_2609_22311.Knight

/-!
# Complete Classification of Queen Graphs and Circle Chessboard Graphs

This module combines the results of `KingBasic`, `KingFour`, `Queen`, `Rook`, `Bishop`, and
`Knight` to establish:

- The complete classification of $\mathcal{R}(\mathrm{Queen}_{m,n})$ for all $m, n \ge 1$
  (`repNumENat_queenGraph_classification`, Table 1(b) of `chessboard_graphs_final.tex:122-141`).
- The complete characterization of all chessboard graphs — King (`isCircleGraph_kingGraph_iff`),
  Queen (`isCircleGraph_queenGraph_iff`), Rook (`isCircleGraph_rookGraph_iff`), Bishop
  (`isCircleGraph_bishopGraph_iff`), and Knight (`isCircleGraph_knightGraph_iff`) — that are
  circle graphs (`SimpleGraph.IsCircleGraph`), matching the Abstract
  (`chessboard_graphs_final.tex:57`), Introduction (`chessboard_graphs_final.tex:69`), and
  Section 2 of Kitaev and Pyatkin (`arXiv:2609.22311`).
-/

public section

namespace Papers.arxiv_2609_22311

open Combinatorics.Chessboard SimpleGraph

/-! ### Complete classification of Queen graphs -/

/-- Complete classification of the representation number $\mathcal{R}(\mathrm{Queen}_{m,n})$ for
all $m, n \ge 1$ (Table 1(b), `chessboard_graphs_final.tex:122-141`). -/
theorem repNumENat_queenGraph_classification {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (queenGraph (rectBoard m n)).repNumENat =
      if m = 1 ∨ n = 1 ∨ (m = 2 ∧ n = 2) then 1
      else if (m = 2 ∧ (n = 3 ∨ n = 4)) ∨ (n = 2 ∧ (m = 3 ∨ m = 4)) then 2
      else if (m = 2 ∧ 5 ≤ n) ∨ (n = 2 ∧ 5 ≤ m) then 3
      else ⊤ := by
  by_cases h1 : m = 1 ∨ n = 1 ∨ (m = 2 ∧ n = 2)
  · simp only [h1, ↓reduceIte]
    rcases h1 with rfl | rfl | ⟨rfl, rfl⟩
    · exact repNumENat_queenGraph_one_n hn
    · exact repNumENat_queenGraph_m_one hm
    · exact repNumENat_queenGraph_two_two
  simp only [h1, ↓reduceIte]
  by_cases h2 : (m = 2 ∧ (n = 3 ∨ n = 4)) ∨ (n = 2 ∧ (m = 3 ∨ m = 4))
  · simp only [h2, ↓reduceIte]
    rcases h2 with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact repNumENat_queenGraph_two_three
    · exact repNumENat_queenGraph_two_four
    · exact repNumENat_queenGraph_three_two
    · exact repNumENat_queenGraph_four_two
  simp only [h2, ↓reduceIte]
  by_cases h3 : (m = 2 ∧ 5 ≤ n) ∨ (n = 2 ∧ 5 ≤ m)
  · simp only [h3, ↓reduceIte]
    rcases h3 with ⟨rfl, hn5⟩ | ⟨rfl, hm5⟩
    · exact repNumENat_queenGraph_two_n hn5
    · exact repNumENat_queenGraph_n_two hm5
  simp only [h3, ↓reduceIte]
  exact thm_Q33 (by omega) (by omega)

/-! ### Complete characterization of chessboard circle graphs -/

private lemma isCircleGraph_iff_repNumENat_le_two {V : Type*} (G : SimpleGraph V) :
    G.IsCircleGraph ↔ G.repNumENat ≤ 2 := by
  rw [isCircleGraph_iff_isKWordRepresentable_two]
  exact (repNumENat_le_iff (G := G) (k := 2)).symm

private lemma repNumENat_le_two_of_isKWordRepresentable_two {V : Type*} {G : SimpleGraph V}
    (h : G.IsKWordRepresentable 2) : G.repNumENat ≤ 2 :=
  (repNumENat_le_iff (G := G) (k := 2)).mpr h

/-- Complete characterization of King graphs that are circle graphs: for $m, n \ge 1$,
$\mathrm{King}_{m,n}$ is a circle graph if and only if $m \le 2$ or $n \le 2$. -/
theorem isCircleGraph_kingGraph_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (kingGraph (rectBoard m n)).IsCircleGraph ↔ m ≤ 2 ∨ n ≤ 2 := by
  rw [isCircleGraph_iff_repNumENat_le_two]
  constructor
  · intro hle
    by_contra h
    have h3 : 3 ≤ (kingGraph (rectBoard m n)).repNumENat :=
      three_le_repNumENat_kingGraph (by omega) (by omega)
    have h32 : (3 : ℕ∞) ≤ 2 := h3.trans hle
    exact (by decide : ¬ ((3 : ℕ∞) ≤ 2)) h32
  · intro h
    rcases h with hm2 | hn2
    · interval_cases m
      · by_cases hn2' : n ≤ 2
        · interval_cases n
          · rw [repNumENat_kingGraph_one_one]; decide
          · rw [repNumENat_kingGraph_one_two]; decide
        · rw [repNumENat_kingGraph_one_n (by omega)]
      · exact repNumENat_le_two_of_isKWordRepresentable_two
          (isKWordRepresentable_two_kingGraph_two_n n)
    · rw [repNumENat_kingGraph_comm m n]
      interval_cases n
      · by_cases hm2' : m ≤ 2
        · interval_cases m
          · rw [repNumENat_kingGraph_one_one]; decide
          · rw [repNumENat_kingGraph_one_two]; decide
        · rw [repNumENat_kingGraph_one_n (by omega)]
      · exact repNumENat_le_two_of_isKWordRepresentable_two
          (isKWordRepresentable_two_kingGraph_two_n m)

/-- Complete characterization of Queen graphs that are circle graphs: for $m, n \ge 1$,
$\mathrm{Queen}_{m,n}$ is a circle graph if and only if $m = 1$, $n = 1$, $(m = 2 \land n \le 4)$,
or $(n = 2 \land m \le 4)$. -/
theorem isCircleGraph_queenGraph_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (queenGraph (rectBoard m n)).IsCircleGraph ↔
      m = 1 ∨ n = 1 ∨ (m = 2 ∧ n ≤ 4) ∨ (n = 2 ∧ m ≤ 4) := by
  rw [isCircleGraph_iff_repNumENat_le_two, repNumENat_queenGraph_classification hm hn]
  split_ifs with h1 h2 h3
  · constructor
    · intro _; omega
    · intro _; decide
  · constructor
    · intro _; omega
    · intro _; exact le_rfl
  · constructor
    · intro hle
      exfalso
      exact (by decide : ¬ ((3 : ℕ∞) ≤ 2)) hle
    · intro h; omega
  · constructor
    · intro hle
      exfalso
      exact (by decide : ¬ ((⊤ : ℕ∞) ≤ 2)) hle
    · intro h; omega

/-- Complete characterization of Rook graphs that are circle graphs: for $m, n \ge 1$,
$\mathrm{Rook}_{m,n}$ is a circle graph if and only if $m = 1$, $n = 1$, or $m = n = 2$. -/
theorem isCircleGraph_rookGraph_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (rookGraph (rectBoard m n)).IsCircleGraph ↔ m = 1 ∨ n = 1 ∨ (m = 2 ∧ n = 2) := by
  rw [isCircleGraph_iff_repNumENat_le_two]
  constructor
  · intro hle
    by_contra h
    have h3 : 3 ≤ (rookGraph (rectBoard m n)).repNumENat := by
      by_cases h23 : 2 ≤ m ∧ 3 ≤ n
      · exact three_le_repNumENat_rookGraph h23.1 h23.2
      · exact three_le_repNumENat_rookGraph_of_three_two (by omega) (by omega)
    exact (by decide : ¬ ((3 : ℕ∞) ≤ 2)) (h3.trans hle)
  · rintro (rfl | rfl | ⟨rfl, rfl⟩)
    · rw [repNumENat_rookGraph_one_n]; decide
    · rw [repNumENat_rookGraph_m_one]; decide
    · rw [repNumENat_rookGraph_two_two]

/-- Complete characterization of Bishop graphs that are circle graphs: for $m, n \ge 1$,
$\mathrm{Bishop}_{m,n}$ is a circle graph if and only if $m \le 3$ or $n \le 3$. -/
theorem isCircleGraph_bishopGraph_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (bishopGraph (rectBoard m n)).IsCircleGraph ↔ m ≤ 3 ∨ n ≤ 3 := by
  rw [isCircleGraph_iff_repNumENat_le_two]
  constructor
  · intro hle
    by_contra h
    have h3 : 3 ≤ (bishopGraph (rectBoard m n)).repNumENat :=
      three_le_repNumENat_bishopGraph (by omega) (by omega)
    exact (by decide : ¬ ((3 : ℕ∞) ≤ 2)) (h3.trans hle)
  · intro h
    rcases h with hm3 | hn3
    · interval_cases m
      · exact repNumENat_le_two_of_isKWordRepresentable_two
          (isKWordRepresentable_two_bishopGraph_one_n n)
      · exact repNumENat_le_two_of_isKWordRepresentable_two
          (isKWordRepresentable_two_bishopGraph_two_n n)
      · rw [repNumENat_bishopGraph_three_n hn]
    · rw [repNumENat_bishopGraph_comm m n]
      interval_cases n
      · exact repNumENat_le_two_of_isKWordRepresentable_two
          (isKWordRepresentable_two_bishopGraph_one_n m)
      · exact repNumENat_le_two_of_isKWordRepresentable_two
          (isKWordRepresentable_two_bishopGraph_two_n m)
      · rw [repNumENat_bishopGraph_three_n hm]

/-- Complete characterization of Knight graphs that are circle graphs: for $m, n \ge 1$,
$\mathrm{Knight}_{m,n}$ is a circle graph if and only if $m \le 2$, $n \le 2$,
$(m = 3 \land n \le 4)$, or $(n = 3 \land m \le 4)$. -/
theorem isCircleGraph_knightGraph_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (knightGraph (rectBoard m n)).IsCircleGraph ↔
      m ≤ 2 ∨ n ≤ 2 ∨ (m = 3 ∧ n ≤ 4) ∨ (n = 3 ∧ m ≤ 4) := by
  rw [isCircleGraph_iff_repNumENat_le_two]
  constructor
  · intro hle
    by_contra h
    have h3 : 3 ≤ (knightGraph (rectBoard m n)).repNumENat := by
      by_cases h35 : 3 ≤ m ∧ 5 ≤ n
      · exact three_le_repNumENat_knightGraph_of_three_five h35.1 h35.2
      · by_cases h53 : 5 ≤ m ∧ 3 ≤ n
        · exact three_le_repNumENat_knightGraph_of_five_three h53.1 h53.2
        · exact three_le_repNumENat_knightGraph_of_four_four (by omega) (by omega)
    exact (by decide : ¬ ((3 : ℕ∞) ≤ 2)) (h3.trans hle)
  · intro h
    rcases h with hm2 | hn2 | ⟨rfl, hn4⟩ | ⟨rfl, hm4⟩
    · interval_cases m
      · exact repNumENat_le_two_of_isKWordRepresentable_two
          (isKWordRepresentable_two_knightGraph_one_n n)
      · exact repNumENat_le_two_of_isKWordRepresentable_two
          (isKWordRepresentable_two_knightGraph_two_n n)
    · rw [repNumENat_knightGraph_comm m n]
      interval_cases n
      · exact repNumENat_le_two_of_isKWordRepresentable_two
          (isKWordRepresentable_two_knightGraph_one_n m)
      · exact repNumENat_le_two_of_isKWordRepresentable_two
          (isKWordRepresentable_two_knightGraph_two_n m)
    · interval_cases n
      · rw [repNumENat_knightGraph_m_one (by decide)]
      · rw [repNumENat_knightGraph_m_two (by decide)]
      · rw [repNumENat_knightGraph_three_three]
      · rw [repNumENat_knightGraph_three_four]
    · interval_cases m
      · rw [repNumENat_knightGraph_one_n (by decide)]
      · rw [repNumENat_knightGraph_two_n (by decide)]
      · rw [repNumENat_knightGraph_three_three]
      · rw [repNumENat_knightGraph_four_three]

end Papers.arxiv_2609_22311
