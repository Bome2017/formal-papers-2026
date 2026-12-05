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

public import PaperLib.Combinatorics.Chessboard.Basic

/-!
# Board Lines, $n$-Queens Configurations, and Solution Counts

This module formalizes the chessboard grid $[n] \times [n]$, row/column/diagonal/anti-diagonal
lines, $n$-queens configurations, completions, solution counts $Q(n)$, bridges to the canonical
chessboard carrier `Combinatorics.Chessboard.squareBoard` and `Combinatorics.Chessboard.queenGraph`,
and involutive fixed-point-free parity for Hugo Møller Nielsen, *"$Q(n)$ is divisible by $4$"*
(`arXiv:2601.05856`).

## Main declarations

- **Board grid and lines**:
  `Papers.arxiv_2601_05856.boardInterval`, `Papers.arxiv_2601_05856.boardGrid`,
  `Papers.arxiv_2601_05856.rowLine`, `Papers.arxiv_2601_05856.colLine`,
  `Papers.arxiv_2601_05856.diagMinus`, `Papers.arxiv_2601_05856.diagPlus`.
- **$n$-queens configurations, completions, and counts**:
  `Papers.arxiv_2601_05856.IsNQueensConfig`, `Papers.arxiv_2601_05856.IsCompletion`,
  `Papers.arxiv_2601_05856.nQueensConfigs`, `Papers.arxiv_2601_05856.queenCount`,
  `Papers.arxiv_2601_05856.NQueensConfig`, together with bridges to `queenAdj` and `queenGraph`
  (`isNQueensConfig_iff_queenAdj`, `isNQueensConfig_iff_isIndepSet_queenGraph`) and unique
  row/column occupancy (`IsNQueensConfig.existsUnique_mem_row`,
  `IsNQueensConfig.existsUnique_mem_col`).
- **Combinatorial parity**:
  `Papers.arxiv_2601_05856.even_card_of_involutive_fixed_point_free`.

## Source correspondence

Corresponds to `Qn_div_4.tex` (`arXiv:2601.05856`):
- Section 2.1 (, equations (1)–(6), ,
  ): `boardInterval`, `boardGrid`, `rowLine`, `colLine`, `diagMinus`,
  `diagPlus`, `IsNQueensConfig`, `IsCompletion`, `nQueensConfigs`, `queenCount`, `NQueensConfig`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_05856

open Combinatorics.Chessboard

/-! ### 1. Board Grid and Lines -/

section BoardAndLines

/-- The discrete coordinate interval $[N] = \{1, 2, \dots, N\} \subseteq \mathbb{Z}$. -/
def boardInterval (N : ℕ) : Finset ℤ := Finset.Icc (1 : ℤ) N

lemma boardInterval_def (N : ℕ) : boardInterval N = Finset.Icc (1 : ℤ) N := by rfl

@[simp, grind =]
lemma mem_boardInterval_iff {N : ℕ} {i : ℤ} :
    i ∈ boardInterval N ↔ 1 ≤ i ∧ i ≤ N := by
  rw [boardInterval_def, Finset.mem_Icc]

@[simp]
lemma coe_boardInterval (N : ℕ) : (boardInterval N : Set ℤ) = Set.Icc (1 : ℤ) N := by
  rw [boardInterval_def, Finset.coe_Icc]

/-- The interval $[N]$ has cardinality $N$. -/
@[simp]
theorem card_boardInterval (N : ℕ) : (boardInterval N).card = N := by
  rw [boardInterval_def, Int.card_Icc]
  omega

@[simp]
lemma boardInterval_zero : boardInterval 0 = ∅ := by
  ext i
  simp only [mem_boardInterval_iff, Finset.notMem_empty, iff_false]
  omega

/-- The finite $n \times n$ chessboard grid $[n] \times [n] \subseteq \mathbb{Z} \times \mathbb{Z}$.
-/
def boardGrid (n : ℕ) : Finset (ℤ × ℤ) := boardInterval n ×ˢ boardInterval n

lemma boardGrid_def (n : ℕ) : boardGrid n = boardInterval n ×ˢ boardInterval n := by rfl

@[simp, grind =]
lemma mem_boardGrid_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ boardGrid n ↔ 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
  rw [boardGrid_def, Finset.mem_product, mem_boardInterval_iff, mem_boardInterval_iff, and_assoc]

/-- Coercion of `boardGrid n` to `Set (ℤ × ℤ)` agrees with `squareBoard n`. -/
@[simp]
theorem coe_boardGrid (n : ℕ) : (boardGrid n : Set (ℤ × ℤ)) = squareBoard n := by
  ext p
  simp only [Finset.mem_coe, mem_boardGrid_iff, mem_squareBoard_iff]

/-- The $n \times n$ chessboard grid has $n^2$ cells. -/
@[simp]
theorem card_boardGrid (n : ℕ) : (boardGrid n).card = n ^ 2 := by
  rw [boardGrid_def, Finset.card_product, card_boardInterval, sq]

@[simp]
lemma boardGrid_zero : boardGrid 0 = ∅ := by
  rw [boardGrid_def, boardInterval_zero, Finset.empty_product]

/-- Row $i$ on the $n \times n$ board: $R_i = \{(i, j) \mid j \in [n]\}$. -/
def rowLine (n : ℕ) (i : ℤ) : Finset (ℤ × ℤ) :=
  (boardInterval n).image (fun j ↦ (i, j))

lemma rowLine_def (n : ℕ) (i : ℤ) :
    rowLine n i = (boardInterval n).image (fun j ↦ (i, j)) := by rfl

@[simp, grind =]
lemma mem_rowLine_iff {n : ℕ} {i : ℤ} {p : ℤ × ℤ} :
    p ∈ rowLine n i ↔ p.1 = i ∧ p.2 ∈ boardInterval n := by
  rw [rowLine_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨rfl, hj⟩
  · rintro ⟨rfl, hp2⟩
    exact ⟨p.2, hp2, rfl⟩

lemma rowLine_subset_boardGrid {n : ℕ} {i : ℤ} (hi : i ∈ boardInterval n) :
    rowLine n i ⊆ boardGrid n := by
  intro p hp
  rw [mem_rowLine_iff] at hp
  rw [mem_boardGrid_iff]
  rw [mem_boardInterval_iff] at hi hp
  omega

@[simp]
lemma card_rowLine (n : ℕ) (i : ℤ) : (rowLine n i).card = n := by
  rw [rowLine_def, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    card_boardInterval]

/-- Column $j$ on the $n \times n$ board: $C_j = \{(i, j) \mid i \in [n]\}$. -/
def colLine (n : ℕ) (j : ℤ) : Finset (ℤ × ℤ) :=
  (boardInterval n).image (fun i ↦ (i, j))

lemma colLine_def (n : ℕ) (j : ℤ) :
    colLine n j = (boardInterval n).image (fun i ↦ (i, j)) := by rfl

@[simp, grind =]
lemma mem_colLine_iff {n : ℕ} {j : ℤ} {p : ℤ × ℤ} :
    p ∈ colLine n j ↔ p.1 ∈ boardInterval n ∧ p.2 = j := by
  rw [colLine_def, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨hp1, rfl⟩
    exact ⟨p.1, hp1, rfl⟩

lemma colLine_subset_boardGrid {n : ℕ} {j : ℤ} (hj : j ∈ boardInterval n) :
    colLine n j ⊆ boardGrid n := by
  intro p hp
  rw [mem_colLine_iff] at hp
  rw [mem_boardGrid_iff]
  rw [mem_boardInterval_iff] at hj hp
  omega

@[simp]
lemma card_colLine (n : ℕ) (j : ℤ) : (colLine n j).card = n := by
  rw [colLine_def, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    card_boardInterval]

/-- Diagonal $D_k^- = \{(i, j) \in [n] \times [n] \mid j - i + n = k\}$ on the $n \times n$ board.
-/
def diagMinus (n : ℕ) (k : ℤ) : Finset (ℤ × ℤ) :=
  (boardGrid n).filter (fun p ↦ p.2 - p.1 + (n : ℤ) = k)

lemma diagMinus_def (n : ℕ) (k : ℤ) :
    diagMinus n k = (boardGrid n).filter (fun p ↦ p.2 - p.1 + (n : ℤ) = k) := by rfl

@[simp, grind =]
lemma mem_diagMinus_iff {n : ℕ} {k : ℤ} {p : ℤ × ℤ} :
    p ∈ diagMinus n k ↔ p ∈ boardGrid n ∧ p.2 - p.1 + (n : ℤ) = k := by
  rw [diagMinus_def, Finset.mem_filter]

lemma diagMinus_subset_boardGrid (n : ℕ) (k : ℤ) : diagMinus n k ⊆ boardGrid n :=
  Finset.filter_subset _ _

/-- Anti-diagonal $D_k^+ = \{(i, j) \in [n] \times [n] \mid i + j - 1 = k\}$ on the $n \times n$
board. -/
def diagPlus (n : ℕ) (k : ℤ) : Finset (ℤ × ℤ) :=
  (boardGrid n).filter (fun p ↦ p.1 + p.2 - 1 = k)

lemma diagPlus_def (n : ℕ) (k : ℤ) :
    diagPlus n k = (boardGrid n).filter (fun p ↦ p.1 + p.2 - 1 = k) := by rfl

@[simp, grind =]
lemma mem_diagPlus_iff {n : ℕ} {k : ℤ} {p : ℤ × ℤ} :
    p ∈ diagPlus n k ↔ p ∈ boardGrid n ∧ p.1 + p.2 - 1 = k := by
  rw [diagPlus_def, Finset.mem_filter]

lemma diagPlus_subset_boardGrid (n : ℕ) (k : ℤ) : diagPlus n k ⊆ boardGrid n :=
  Finset.filter_subset _ _

end BoardAndLines

/-! ### 2. $n$-Queens Configurations, Completions, and Solution Counts -/

section ConfigurationsAndCounts

/-- An $n$-queens configuration on $[n] \times [n]$ is a subset $Q \subseteq [n] \times [n]$ of
cardinality $n$ intersecting each row $R_i$, column $C_j$, diagonal $D_k^-$, and anti-diagonal
$D_k^+$ in at most one cell. -/
def IsNQueensConfig (n : ℕ) (Q : Finset (ℤ × ℤ)) : Prop :=
  Q ⊆ boardGrid n ∧
  Q.card = n ∧
  (∀ i ∈ boardInterval n, (Q ∩ rowLine n i).card ≤ 1) ∧
  (∀ j ∈ boardInterval n, (Q ∩ colLine n j).card ≤ 1) ∧
  (∀ k ∈ boardInterval (2 * n - 1), (Q ∩ diagMinus n k).card ≤ 1) ∧
  (∀ k ∈ boardInterval (2 * n - 1), (Q ∩ diagPlus n k).card ≤ 1)

lemma isNQueensConfig_def (n : ℕ) (Q : Finset (ℤ × ℤ)) :
    IsNQueensConfig n Q ↔
      Q ⊆ boardGrid n ∧
      Q.card = n ∧
      (∀ i ∈ boardInterval n, (Q ∩ rowLine n i).card ≤ 1) ∧
      (∀ j ∈ boardInterval n, (Q ∩ colLine n j).card ≤ 1) ∧
      (∀ k ∈ boardInterval (2 * n - 1), (Q ∩ diagMinus n k).card ≤ 1) ∧
      (∀ k ∈ boardInterval (2 * n - 1), (Q ∩ diagPlus n k).card ≤ 1) :=
  Iff.rfl

/-- Decidability of `IsNQueensConfig n`. -/
instance instDecidablePredIsNQueensConfig (n : ℕ) : DecidablePred (IsNQueensConfig n) :=
  fun Q ↦ inferInstanceAs (Decidable
    (Q ⊆ boardGrid n ∧
      Q.card = n ∧
      (∀ i ∈ boardInterval n, (Q ∩ rowLine n i).card ≤ 1) ∧
      (∀ j ∈ boardInterval n, (Q ∩ colLine n j).card ≤ 1) ∧
      (∀ k ∈ boardInterval (2 * n - 1), (Q ∩ diagMinus n k).card ≤ 1) ∧
      (∀ k ∈ boardInterval (2 * n - 1), (Q ∩ diagPlus n k).card ≤ 1)))

/-- Every $n$-queens configuration is contained in `boardGrid n`. -/
theorem IsNQueensConfig.subset_boardGrid {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q) :
    Q ⊆ boardGrid n :=
  hQ.1

/-- Every cell of an $n$-queens configuration lies in `boardGrid n`. -/
theorem IsNQueensConfig.mem_boardGrid {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q)
    {p : ℤ × ℤ} (hp : p ∈ Q) : p ∈ boardGrid n :=
  hQ.1 hp

/-- Row coordinate of any queen in an $n$-queens configuration belongs to `boardInterval n`. -/
theorem IsNQueensConfig.fst_mem_boardInterval {n : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsNQueensConfig n Q) {p : ℤ × ℤ} (hp : p ∈ Q) : p.1 ∈ boardInterval n := by
  have hp' := mem_boardGrid_iff.mp (hQ.mem_boardGrid hp)
  exact mem_boardInterval_iff.mpr ⟨hp'.1, hp'.2.1⟩

/-- Column coordinate of any queen in an $n$-queens configuration belongs to `boardInterval n`. -/
theorem IsNQueensConfig.snd_mem_boardInterval {n : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsNQueensConfig n Q) {p : ℤ × ℤ} (hp : p ∈ Q) : p.2 ∈ boardInterval n := by
  have hp' := mem_boardGrid_iff.mp (hQ.mem_boardGrid hp)
  exact mem_boardInterval_iff.mpr ⟨hp'.2.2.1, hp'.2.2.2⟩

/-- Every $n$-queens configuration has cardinality $n$. -/
theorem IsNQueensConfig.card_eq {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q) :
    Q.card = n :=
  hQ.2.1

/-- Row-occupancy bound $|Q \cap R_i| \le 1$ for $i \in [n]$. -/
theorem IsNQueensConfig.card_inter_rowLine_le {n : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsNQueensConfig n Q) {i : ℤ} (hi : i ∈ boardInterval n) :
    (Q ∩ rowLine n i).card ≤ 1 :=
  hQ.2.2.1 i hi

/-- Column-occupancy bound $|Q \cap C_j| \le 1$ for $j \in [n]$. -/
theorem IsNQueensConfig.card_inter_colLine_le {n : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsNQueensConfig n Q) {j : ℤ} (hj : j ∈ boardInterval n) :
    (Q ∩ colLine n j).card ≤ 1 :=
  hQ.2.2.2.1 j hj

/-- Diagonal-occupancy bound $|Q \cap D_k^-| \le 1$ for $k \in [2n - 1]$. -/
theorem IsNQueensConfig.card_inter_diagMinus_le {n : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsNQueensConfig n Q) {k : ℤ} (hk : k ∈ boardInterval (2 * n - 1)) :
    (Q ∩ diagMinus n k).card ≤ 1 :=
  hQ.2.2.2.2.1 k hk

/-- Anti-diagonal-occupancy bound $|Q \cap D_k^+| \le 1$ for $k \in [2n - 1]$. -/
theorem IsNQueensConfig.card_inter_diagPlus_le {n : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsNQueensConfig n Q) {k : ℤ} (hk : k ∈ boardInterval (2 * n - 1)) :
    (Q ∩ diagPlus n k).card ≤ 1 :=
  hQ.2.2.2.2.2 k hk

/-- Characterization of `IsNQueensConfig n Q` via pairwise non-attack under `queenAdj`. -/
theorem isNQueensConfig_iff_queenAdj {n : ℕ} {Q : Finset (ℤ × ℤ)} :
    IsNQueensConfig n Q ↔
      Q ⊆ boardGrid n ∧ Q.card = n ∧ (Q : Set (ℤ × ℤ)).Pairwise (fun u v ↦ ¬ queenAdj u v) := by
  rw [isNQueensConfig_def]
  refine ⟨fun ⟨hsub, hcard, hrow, hcol, hdm, hdp⟩ ↦ ⟨hsub, hcard, fun u hu v hv huv hadj ↦ ?_⟩,
    fun ⟨hsub, hcard, hpair⟩ ↦ ⟨hsub, hcard, ?_, ?_, ?_, ?_⟩⟩
  · rw [Finset.mem_coe] at hu hv
    have huB := mem_boardGrid_iff.mp (hsub hu)
    have hvB := mem_boardGrid_iff.mp (hsub hv)
    rw [queenAdj_iff_sub_or_add] at hadj
    rcases hadj.2 with h1 | h2 | h3 | h4
    · have hi : u.1 ∈ boardInterval n := mem_boardInterval_iff.mpr ⟨huB.1, huB.2.1⟩
      exact huv (Finset.card_le_one.mp (hrow u.1 hi) u
        (Finset.mem_inter.mpr ⟨hu, mem_rowLine_iff.mpr
          ⟨rfl, mem_boardInterval_iff.mpr ⟨huB.2.2.1, huB.2.2.2⟩⟩⟩) v
        (Finset.mem_inter.mpr ⟨hv, mem_rowLine_iff.mpr
          ⟨h1.symm, mem_boardInterval_iff.mpr ⟨hvB.2.2.1, hvB.2.2.2⟩⟩⟩))
    · have hj : u.2 ∈ boardInterval n := mem_boardInterval_iff.mpr ⟨huB.2.2.1, huB.2.2.2⟩
      exact huv (Finset.card_le_one.mp (hcol u.2 hj) u
        (Finset.mem_inter.mpr ⟨hu, mem_colLine_iff.mpr
          ⟨mem_boardInterval_iff.mpr ⟨huB.1, huB.2.1⟩, rfl⟩⟩) v
        (Finset.mem_inter.mpr ⟨hv, mem_colLine_iff.mpr
          ⟨mem_boardInterval_iff.mpr ⟨hvB.1, hvB.2.1⟩, h2.symm⟩⟩))
    · have hk : u.2 - u.1 + (n : ℤ) ∈ boardInterval (2 * n - 1) := by
        rw [mem_boardInterval_iff]; omega
      exact huv (Finset.card_le_one.mp (hdm _ hk) u
        (Finset.mem_inter.mpr ⟨hu, mem_diagMinus_iff.mpr ⟨hsub hu, rfl⟩⟩) v
        (Finset.mem_inter.mpr ⟨hv, mem_diagMinus_iff.mpr ⟨hsub hv, by omega⟩⟩))
    · have hk : u.1 + u.2 - 1 ∈ boardInterval (2 * n - 1) := by
        rw [mem_boardInterval_iff]; omega
      exact huv (Finset.card_le_one.mp (hdp _ hk) u
        (Finset.mem_inter.mpr ⟨hu, mem_diagPlus_iff.mpr ⟨hsub hu, rfl⟩⟩) v
        (Finset.mem_inter.mpr ⟨hv, mem_diagPlus_iff.mpr ⟨hsub hv, by omega⟩⟩))
  · intro i _
    refine Finset.card_le_one.mpr fun u hu v hv ↦ by_contra fun huv ↦ ?_
    rw [Finset.mem_inter, mem_rowLine_iff] at hu hv
    exact hpair hu.1 hv.1 huv
      (queenAdj_iff_sub_or_add.mpr ⟨huv, Or.inl (hu.2.1.trans hv.2.1.symm)⟩)
  · intro j _
    refine Finset.card_le_one.mpr fun u hu v hv ↦ by_contra fun huv ↦ ?_
    rw [Finset.mem_inter, mem_colLine_iff] at hu hv
    exact hpair hu.1 hv.1 huv
      (queenAdj_iff_sub_or_add.mpr ⟨huv, Or.inr (Or.inl (hu.2.2.trans hv.2.2.symm))⟩)
  · intro k _
    refine Finset.card_le_one.mpr fun u hu v hv ↦ by_contra fun huv ↦ ?_
    rw [Finset.mem_inter, mem_diagMinus_iff] at hu hv
    exact hpair hu.1 hv.1 huv
      (queenAdj_iff_sub_or_add.mpr ⟨huv, Or.inr (Or.inr (Or.inl (by omega)))⟩)
  · intro k _
    refine Finset.card_le_one.mpr fun u hu v hv ↦ by_contra fun huv ↦ ?_
    rw [Finset.mem_inter, mem_diagPlus_iff] at hu hv
    exact hpair hu.1 hv.1 huv
      (queenAdj_iff_sub_or_add.mpr ⟨huv, Or.inr (Or.inr (Or.inr (by omega)))⟩)

/-- Characterization of `IsNQueensConfig n Q` as an $n$-element independent set in
`queenGraph (squareBoard n)`. -/
theorem isNQueensConfig_iff_isIndepSet_queenGraph {n : ℕ} {Q : Finset (ℤ × ℤ)} :
    IsNQueensConfig n Q ↔
      Q ⊆ boardGrid n ∧ Q.card = n ∧
        (queenGraph (squareBoard n)).IsIndepSet {v : squareBoard n | v.1 ∈ Q} := by
  rw [isNQueensConfig_iff_queenAdj]
  refine and_congr_right fun hsub ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hpair u hu v hv huv
    rw [queenGraph_adj]
    exact hpair hu hv (Subtype.coe_ne_coe.mpr huv)
  · intro hind u hu v hv huv
    have huB : u ∈ squareBoard n := by rw [← coe_boardGrid]; exact hsub hu
    have hvB : v ∈ squareBoard n := by rw [← coe_boardGrid]; exact hsub hv
    exact hind (x := ⟨u, huB⟩) (Finset.mem_coe.mp hu) (y := ⟨v, hvB⟩) (Finset.mem_coe.mp hv)
      (fun h ↦ huv (congrArg Subtype.val h))

/-- No two queens in an $n$-queens configuration attack each other. -/
theorem IsNQueensConfig.not_queenAdj {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q)
    {u v : ℤ × ℤ} (hu : u ∈ Q) (hv : v ∈ Q) : ¬ queenAdj u v := by
  by_cases huv : u = v
  · subst huv; exact queenAdj_irrefl u
  · exact (isNQueensConfig_iff_queenAdj.mp hQ).2.2 hu hv huv

/-- Two queens in an $n$-queens configuration with equal row coordinates coincide. -/
theorem IsNQueensConfig.eq_of_fst_eq {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q)
    {u v : ℤ × ℤ} (hu : u ∈ Q) (hv : v ∈ Q) (h : u.1 = v.1) : u = v := by
  by_contra huv
  exact hQ.not_queenAdj hu hv (queenAdj_iff_sub_or_add.mpr ⟨huv, Or.inl h⟩)

/-- Two queens in an $n$-queens configuration with equal column coordinates coincide. -/
theorem IsNQueensConfig.eq_of_snd_eq {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q)
    {u v : ℤ × ℤ} (hu : u ∈ Q) (hv : v ∈ Q) (h : u.2 = v.2) : u = v := by
  by_contra huv
  exact hQ.not_queenAdj hu hv (queenAdj_iff_sub_or_add.mpr ⟨huv, Or.inr (Or.inl h)⟩)

/-- Two queens in an $n$-queens configuration on the same diagonal ($u_1 - u_2 = v_1 - v_2$)
coincide. -/
theorem IsNQueensConfig.eq_of_sub_eq {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q)
    {u v : ℤ × ℤ} (hu : u ∈ Q) (hv : v ∈ Q) (h : u.1 - u.2 = v.1 - v.2) : u = v := by
  by_contra huv
  exact hQ.not_queenAdj hu hv (queenAdj_iff_sub_or_add.mpr ⟨huv, Or.inr (Or.inr (Or.inl h))⟩)

/-- Two queens in an $n$-queens configuration on the same anti-diagonal ($u_1 + u_2 = v_1 + v_2$)
coincide. -/
theorem IsNQueensConfig.eq_of_add_eq {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q)
    {u v : ℤ × ℤ} (hu : u ∈ Q) (hv : v ∈ Q) (h : u.1 + u.2 = v.1 + v.2) : u = v := by
  by_contra huv
  exact hQ.not_queenAdj hu hv (queenAdj_iff_sub_or_add.mpr ⟨huv, Or.inr (Or.inr (Or.inr h))⟩)

/-- Projecting an $n$-queens configuration onto row coordinates yields `boardInterval n`. -/
theorem IsNQueensConfig.image_fst {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q) :
    Q.image Prod.fst = boardInterval n := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro i hi
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    exact hQ.fst_mem_boardInterval hp
  · rw [Finset.card_image_of_injOn (fun u hu v hv h ↦ hQ.eq_of_fst_eq hu hv h),
      hQ.card_eq, card_boardInterval]

/-- Projecting an $n$-queens configuration onto column coordinates yields `boardInterval n`. -/
theorem IsNQueensConfig.image_snd {n : ℕ} {Q : Finset (ℤ × ℤ)} (hQ : IsNQueensConfig n Q) :
    Q.image Prod.snd = boardInterval n := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    exact hQ.snd_mem_boardInterval hp
  · rw [Finset.card_image_of_injOn (fun u hu v hv h ↦ hQ.eq_of_snd_eq hu hv h),
      hQ.card_eq, card_boardInterval]

/-- In an $n$-queens configuration, every row $i \in [n]$ contains a unique queen $(i, j)$ with
$j \in [n]$. -/
theorem IsNQueensConfig.existsUnique_mem_row {n : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsNQueensConfig n Q) :
    ∀ i ∈ boardInterval n, ∃! j, j ∈ boardInterval n ∧ (i, j) ∈ Q := by
  intro i hi
  rw [← hQ.image_fst, Finset.mem_image] at hi
  obtain ⟨⟨i', j⟩, hp, rfl⟩ := hi
  refine ⟨j, ⟨hQ.snd_mem_boardInterval hp, hp⟩, fun j' ⟨_, hp'⟩ ↦ ?_⟩
  exact congrArg Prod.snd (hQ.eq_of_fst_eq hp' hp rfl)

/-- In an $n$-queens configuration, every column $j \in [n]$ contains a unique queen $(i, j)$ with
$i \in [n]$. -/
theorem IsNQueensConfig.existsUnique_mem_col {n : ℕ} {Q : Finset (ℤ × ℤ)}
    (hQ : IsNQueensConfig n Q) :
    ∀ j ∈ boardInterval n, ∃! i, i ∈ boardInterval n ∧ (i, j) ∈ Q := by
  intro j hj
  rw [← hQ.image_snd, Finset.mem_image] at hj
  obtain ⟨⟨i, j'⟩, hp, rfl⟩ := hj
  refine ⟨i, ⟨hQ.fst_mem_boardInterval hp, hp⟩, fun i' ⟨_, hp'⟩ ↦ ?_⟩
  exact congrArg Prod.fst (hQ.eq_of_snd_eq hp' hp rfl)

/-- Given $S \subseteq [n] \times [n]$, a set $U \subseteq [n] \times [n]$ is a completion of $S$
if $S \cup U$ is an $n$-queens configuration and $S \cap U = \emptyset$. -/
def IsCompletion (n : ℕ) (S U : Finset (ℤ × ℤ)) : Prop :=
  S ⊆ boardGrid n ∧ U ⊆ boardGrid n ∧ IsNQueensConfig n (S ∪ U) ∧ Disjoint S U

lemma isCompletion_def (n : ℕ) (S U : Finset (ℤ × ℤ)) :
    IsCompletion n S U ↔
      S ⊆ boardGrid n ∧ U ⊆ boardGrid n ∧ IsNQueensConfig n (S ∪ U) ∧ Disjoint S U :=
  Iff.rfl

@[simp, grind =]
lemma isCompletion_iff {n : ℕ} {S U : Finset (ℤ × ℤ)} :
    IsCompletion n S U ↔ IsNQueensConfig n (S ∪ U) ∧ Disjoint S U := by
  rw [isCompletion_def]
  refine ⟨fun h ↦ ⟨h.2.2.1, h.2.2.2⟩, fun ⟨hSU, hdisj⟩ ↦
    ⟨Finset.subset_union_left.trans hSU.subset_boardGrid,
     Finset.subset_union_right.trans hSU.subset_boardGrid, hSU, hdisj⟩⟩

/-- Decidability of `IsCompletion n`. -/
instance instDecidableRelIsCompletion (n : ℕ) : DecidableRel (IsCompletion n) :=
  fun S U ↦ inferInstanceAs
    (Decidable (S ⊆ boardGrid n ∧ U ⊆ boardGrid n ∧ IsNQueensConfig n (S ∪ U) ∧ Disjoint S U))

/-- The finite set of all $n$-queens configurations on $[n] \times [n]$. -/
def nQueensConfigs (n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (boardGrid n).powerset.filter (IsNQueensConfig n)

lemma nQueensConfigs_def (n : ℕ) :
    nQueensConfigs n = (boardGrid n).powerset.filter (IsNQueensConfig n) := by rfl

@[simp, grind =]
lemma mem_nQueensConfigs_iff {n : ℕ} {Q : Finset (ℤ × ℤ)} :
    Q ∈ nQueensConfigs n ↔ IsNQueensConfig n Q := by
  rw [nQueensConfigs_def, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.subset_boardGrid, h⟩⟩

/-- The total number $Q(n)$ of distinct $n$-queens configurations on $[n] \times [n]$. -/
def queenCount (n : ℕ) : ℕ := (nQueensConfigs n).card

lemma queenCount_def (n : ℕ) : queenCount n = (nQueensConfigs n).card := by rfl

/-- The subtype of $n$-queens configurations on $[n] \times [n]$. -/
abbrev NQueensConfig (n : ℕ) : Type := {Q : Finset (ℤ × ℤ) // IsNQueensConfig n Q}

/-- Canonical `Fintype` structure on `NQueensConfig n` induced by `nQueensConfigs n`. -/
instance instFintypeNQueensConfig (n : ℕ) : Fintype (NQueensConfig n) :=
  Fintype.ofFinset (nQueensConfigs n) (p := {Q | IsNQueensConfig n Q}) fun _ ↦
    mem_nQueensConfigs_iff

/-- The cardinality of `NQueensConfig n` equals $Q(n)$. -/
theorem card_nQueensConfig (n : ℕ) : Fintype.card (NQueensConfig n) = queenCount n := by
  rw [queenCount_def]
  exact Fintype.card_ofFinset (nQueensConfigs n) (p := {Q | IsNQueensConfig n Q}) fun _ ↦
    mem_nQueensConfigs_iff

end ConfigurationsAndCounts

/-! ### 3. Involutive Fixed-Point-Free Parity -/

section Parity

/-- Any finite set admitting a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involutive_fixed_point_free {α : Type*} (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hfix : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  classical
  suffices ∀ m (T : Finset α), T.card = m →
      (∀ x ∈ T, f x ∈ T) → (∀ x ∈ T, f (f x) = x) → (∀ x ∈ T, f x ≠ x) → Even T.card from
    this S.card S rfl hmem hinv hfix
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T hcard hTmem hTinv hTfix
    rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · set y := f x
      have hy : y ∈ T := hTmem x hx
      have hyx : y ≠ x := hTfix x hx
      have hy_er : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
      set T' := (T.erase x).erase y
      have hcard' : T'.card + 2 = T.card := by
        have h1 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
        have h2 : T'.card + 1 = (T.erase x).card := Finset.card_erase_add_one hy_er
        omega
      have hlt : T'.card < m := by omega
      have hT' : Even T'.card := ih T'.card hlt T' rfl
        (fun z hz ↦ by
          have hz1 := Finset.mem_erase.mp hz
          have hz2 := Finset.mem_erase.mp hz1.2
          have hfzT : f z ∈ T := hTmem z hz2.2
          have hfz_ne_x : f z ≠ x := fun h ↦ hz1.1 (by rw [← hTinv z hz2.2, h])
          have hfz_ne_y : f z ≠ y := fun h ↦ hz2.1 (by rw [← hTinv z hz2.2, h, hTinv x hx])
          exact Finset.mem_erase.mpr ⟨hfz_ne_y, Finset.mem_erase.mpr ⟨hfz_ne_x, hfzT⟩⟩)
        (fun z hz ↦ hTinv z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
        (fun z hz ↦ hTfix z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)))
      rw [← hcard']
      exact hT'.add ⟨1, rfl⟩

end Parity

end Papers.arxiv_2601_05856
