module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prarthana Agrawal, Abdurrahman Hadi Erturk,
   Ard A. Louis, "Counting Connected and Disconnected Ways to Assemble a Jigsaw Puzzle",
   arXiv:2607.11923 (v1), https://arxiv.org/abs/2607.11923. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11923.Defs
public import PaperLib.Combinatorics.Grid.RectGrid
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Assembly Sequence Enumerations for the $3 \times 2$ Jigsaw Puzzle

This module formalizes the concrete $3 \times 2$ jigsaw puzzle example and all associated exact
enumerations from Sections 2, 4.1.1, 4.2.1, 4.3.1, and Supplementary Material Sections A.1–A.3 of
Prarthana Agrawal, Abdurrahman Hadi Erturk, and Ard A. Louis, *Counting Connected and Disconnected
Ways to Assemble a Jigsaw Puzzle* (`puzzle_paper_arxiv.tex`,
`arXiv:2607.11923v1`), proved under standard Lean axioms.

Representing the $3 \times 2$ puzzle as `Combinatorics.Grid.rectGridGraph 3 2` on
$\mathrm{Fin}\,3 \times \mathrm{Fin}\,2$ with pieces $a=(0,0)$, $b=(1,0)$, $c=(2,0)$, $d=(0,1)$,
$e=(1,1)$, and $f=(2,1)$, we verify the Section 2 example sequences, all 17 independent sets and
coefficients $a(I), b(I)$ in Table 1, $P_G(x) = 1 + \frac{5}{6}x + \frac{11}{90}x^2$ and its
derivatives at $x = -1$, $\tau(G, \{a,c,e\}) = \tau(G, \{b,d,f\}) = 36$, and Tables A1–A4
yielding $720 = 208 + 424 + 88$.

## Main declarations

- `Papers.arxiv_2607_11923.puzzle3x2Graph`, `Papers.arxiv_2607_11923.pieceA`..`pieceF`:
  The $3 \times 2$ rectangular grid graph and its six labeled pieces.
- `Papers.arxiv_2607_11923.exampleSuccessiveSeq`,
  `Papers.arxiv_2607_11923.exampleDisconnectedSeq`,
  `Papers.arxiv_2607_11923.exampleThreeSeedSeq`, `Papers.arxiv_2607_11923.exampleTwoBadSeq`:
  Concrete assembly sequences from Section 2 and their connectedness / bad-vertex properties.
- `Papers.arxiv_2607_11923.aCoeff_puzzle3x2_*`, `Papers.arxiv_2607_11923.bCoeff_puzzle3x2_*`:
  Exact $a(I)$ and $b(I)$ values for every independent-set symmetry class of Table 1.
- `Papers.arxiv_2607_11923.successiveOrderingPoly_puzzle3x2`:
  The successive ordering polynomial $P_G(x) = 1 + \frac{5}{6}x + \frac{11}{90}x^2$.
- `Papers.arxiv_2607_11923.tau_puzzle3x2_ace`, `Papers.arxiv_2607_11923.tau_puzzle3x2_bdf`:
  Multi-seed connected assembly counts $\tau(G, \{a,c,e\}) = \tau(G, \{b,d,f\}) = 36$.
- `Papers.arxiv_2607_11923.sigma_puzzle3x2`,
  `Papers.arxiv_2607_11923.multiComponentCount_puzzle3x2_zero`,
  `Papers.arxiv_2607_11923.multiComponentCount_puzzle3x2_one`,
  `Papers.arxiv_2607_11923.multiComponentCount_puzzle3x2_two`:
  Exact counts $A_0(G) = \sigma(G) = 208$, $A_1(G) = 424$, $A_2(G) = 88$, and
  $208 + 424 + 88 = 720$.

## Source correspondence

- `puzzle_paper_arxiv.tex`, Section 2, Section 4.1.1, Section 4.2.1, Section 4.3.1, and
  Supplementary Material
  Sections A.1–A.3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_11923

open Finset Polynomial SimpleGraph
open scoped Nat

section GraphAndPieces

/-- The $3 \times 2$ rectangular grid graph representing the six-piece jigsaw puzzle. -/
abbrev puzzle3x2Graph : SimpleGraph (Fin 3 × Fin 2) := Combinatorics.Grid.rectGridGraph 3 2

/-- Top-left corner piece $a = (0, 0)$. -/
def pieceA : Fin 3 × Fin 2 := (0, 0)
/-- Top-middle piece $b = (1, 0)$. -/
def pieceB : Fin 3 × Fin 2 := (1, 0)
/-- Top-right corner piece $c = (2, 0)$. -/
def pieceC : Fin 3 × Fin 2 := (2, 0)
/-- Bottom-left corner piece $d = (0, 1)$. -/
def pieceD : Fin 3 × Fin 2 := (0, 1)
/-- Bottom-middle piece $e = (1, 1)$. -/
def pieceE : Fin 3 × Fin 2 := (1, 1)
/-- Bottom-right corner piece $f = (2, 1)$. -/
def pieceF : Fin 3 × Fin 2 := (2, 1)

theorem pieceA_def : pieceA = (0, 0) := rfl
theorem pieceB_def : pieceB = (1, 0) := rfl
theorem pieceC_def : pieceC = (2, 0) := rfl
theorem pieceD_def : pieceD = (0, 1) := rfl
theorem pieceE_def : pieceE = (1, 1) := rfl
theorem pieceF_def : pieceF = (2, 1) := rfl

private theorem card_puzzle3x2_vertices : Fintype.card (Fin 3 × Fin 2) = 6 := rfl

/-- Horizontal reflection symmetry $(x, y) \mapsto (2 - x, y)$ of `puzzle3x2Graph`. -/
def horizRefl : puzzle3x2Graph ≃g puzzle3x2Graph where
  toFun p := (Fin.rev p.1, p.2); invFun p := (Fin.rev p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_rel_iff' := by decide

/-- Vertical reflection symmetry $(x, y) \mapsto (x, 1 - y)$ of `puzzle3x2Graph`. -/
def vertRefl : puzzle3x2Graph ≃g puzzle3x2Graph where
  toFun p := (p.1, Fin.rev p.2); invFun p := (p.1, Fin.rev p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_rel_iff' := by decide

/-- Diagonal $180^\circ$ rotation symmetry $(x, y) \mapsto (2 - x, 1 - y)$ of `puzzle3x2Graph`. -/
def diagRefl : puzzle3x2Graph ≃g puzzle3x2Graph := horizRefl.trans vertRefl

end GraphAndPieces

section ConcreteSequences

private instance instDecidableIsBadVertex3x2
    (π : VertexOrdering (Fin 3 × Fin 2)) (v : Fin 3 × Fin 2) :
    Decidable (IsBadVertex puzzle3x2Graph π v) :=
  decidable_of_iff
    (0 < (π.symm v : ℕ) ∧
      ∀ u : Fin 3 × Fin 2, (Combinatorics.Grid.rectGridGraph 3 2).Adj v u →
        π.symm v < π.symm u)
    Iff.rfl

private instance instDecidableIsMultiSeedConnected3x2
    (S : Finset (Fin 3 × Fin 2)) (π : VertexOrdering (Fin 3 × Fin 2)) :
    Decidable (IsMultiSeedConnected puzzle3x2Graph S π) :=
  decidable_of_iff
    ((∀ i : Fin (Fintype.card (Fin 3 × Fin 2)), (i : ℕ) < S.card → π i ∈ S) ∧
      (∀ i : Fin (Fintype.card (Fin 3 × Fin 2)), S.card ≤ (i : ℕ) →
        ∃ u : Fin 3 × Fin 2, (Combinatorics.Grid.rectGridGraph 3 2).Adj (π i) u ∧
          π.symm u < i))
    Iff.rfl

/-- The concrete single-seed connected ordering $(a \prec b \prec c \prec f \prec d \prec e)$. -/
def exampleSuccessiveSeq : VertexOrdering (Fin 3 × Fin 2) where
  toFun := fun | 0 => pieceA | 1 => pieceB | 2 => pieceC | 3 => pieceF | 4 => pieceD | 5 => pieceE
  invFun := fun | (0, 0) => 0 | (1, 0) => 1 | (2, 0) => 2 | (2, 1) => 3 | (0, 1) => 4 | (1, 1) => 5
  left_inv := by decide
  right_inv := by decide

/-- The concrete non-connected ordering $(a \prec d \prec c \prec f \prec b \prec e)$. -/
def exampleDisconnectedSeq : VertexOrdering (Fin 3 × Fin 2) where
  toFun := fun | 0 => pieceA | 1 => pieceD | 2 => pieceC | 3 => pieceF | 4 => pieceB | 5 => pieceE
  invFun := fun | (0, 0) => 0 | (0, 1) => 1 | (2, 0) => 2 | (2, 1) => 3 | (1, 0) => 4 | (1, 1) => 5
  left_inv := by decide
  right_inv := by decide

/-- The concrete three-seed connected ordering $(e \prec a \prec c \prec d \prec b \prec f)$
starting from $\{a, c, e\}$. -/
def exampleThreeSeedSeq : VertexOrdering (Fin 3 × Fin 2) where
  toFun := fun | 0 => pieceE | 1 => pieceA | 2 => pieceC | 3 => pieceD | 4 => pieceB | 5 => pieceF
  invFun := fun | (1, 1) => 0 | (0, 0) => 1 | (2, 0) => 2 | (0, 1) => 3 | (1, 0) => 4 | (2, 1) => 5
  left_inv := by decide
  right_inv := by decide

/-- The concrete multi-component ordering $(d \prec b \prec a \prec f \prec e \prec c)$
introducing two additional disconnected components at $b$ and $f$. -/
def exampleTwoBadSeq : VertexOrdering (Fin 3 × Fin 2) where
  toFun := fun | 0 => pieceD | 1 => pieceB | 2 => pieceA | 3 => pieceF | 4 => pieceE | 5 => pieceC
  invFun := fun | (0, 1) => 0 | (1, 0) => 1 | (0, 0) => 2 | (2, 1) => 3 | (1, 1) => 4 | (2, 0) => 5
  left_inv := by decide
  right_inv := by decide

/-- $(a \prec b \prec c \prec f \prec d \prec e)$ is a single-seed connected ordering. -/
theorem isSuccessiveOrdering_exampleSuccessiveSeq :
    IsSuccessiveOrdering puzzle3x2Graph exampleSuccessiveSeq :=
  (isSuccessiveOrdering_iff_no_badVertex puzzle3x2Graph exampleSuccessiveSeq).mpr (by decide)

/-- $(a \prec d \prec c \prec f \prec b \prec e)$ is not a single-seed connected ordering. -/
theorem not_isSuccessiveOrdering_exampleDisconnectedSeq :
    ¬IsSuccessiveOrdering puzzle3x2Graph exampleDisconnectedSeq :=
  (isSuccessiveOrdering_iff_no_badVertex puzzle3x2Graph exampleDisconnectedSeq).not.mpr (by decide)

/-- $(e \prec a \prec c \prec d \prec b \prec f)$ is multi-seed connected from $\{a, c, e\}$. -/
theorem isMultiSeedConnected_exampleThreeSeedSeq :
    IsMultiSeedConnected puzzle3x2Graph {pieceA, pieceC, pieceE} exampleThreeSeedSeq := by decide

/-- $(d \prec b \prec a \prec f \prec e \prec c)$ has bad vertices $\{b, f\}$. -/
theorem badVertices_exampleTwoBadSeq :
    badVertices puzzle3x2Graph exampleTwoBadSeq = {pieceB, pieceF} := by
  ext v; simp only [mem_badVertices]; revert v; decide

end ConcreteSequences

section Table1AndPolynomial

private theorem indepFinsets_puzzle3x2_eq :
    puzzle3x2Graph.indepFinsets =
      ({∅, {pieceA}, {pieceC}, {pieceD}, {pieceF}, {pieceB}, {pieceE},
        {pieceA, pieceE}, {pieceB, pieceD}, {pieceB, pieceF}, {pieceC, pieceE},
        {pieceA, pieceC}, {pieceD, pieceF}, {pieceA, pieceF}, {pieceC, pieceD},
        {pieceA, pieceC, pieceE}, {pieceB, pieceD, pieceF}} :
        Finset (Finset (Fin 3 × Fin 2))) := by
  ext I; rw [SimpleGraph.mem_indepFinsets]; revert I; decide

/-- The $3 \times 2$ puzzle graph has exactly $17$ independent sets. -/
theorem card_indepFinsets_puzzle3x2 : puzzle3x2Graph.indepFinsets.card = 17 := by
  rw [indepFinsets_puzzle3x2_eq]; decide

private theorem card_closedNhd_eq (I S : Finset (Fin 3 × Fin 2)) (n : ℕ)
    (h : ∀ u : Fin 3 × Fin 2, (u ∈ I ∨ ∃ v ∈ I, puzzle3x2Graph.Adj v u) ↔ u ∈ S)
    (hc : S.card = n) :
    (puzzle3x2Graph.finsetClosedNeighborFinset I).card = n := by
  have heq : puzzle3x2Graph.finsetClosedNeighborFinset I = S := by
    ext u; rw [puzzle3x2Graph.mem_finsetClosedNeighborFinset]; exact h u
  rw [heq, hc]

private theorem aCoeff_puzzle3x2_eq (I : Finset (Fin 3 × Fin 2)) :
    aCoeff puzzle3x2Graph I = 6 - (puzzle3x2Graph.finsetClosedNeighborFinset I).card := by
  rw [aCoeff_eq_card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; rfl

/-- Table 1, Row 1: $a(\emptyset) = 6$. -/
@[simp] theorem aCoeff_puzzle3x2_empty : aCoeff puzzle3x2Graph ∅ = 6 := by
  rw [aCoeff_puzzle3x2_eq, card_closedNhd_eq ∅ ∅ 0 (by decide) rfl]

/-- Table 1, Row 2: $a(\{v\}) = 3$ for every corner vertex $v \in \{a, c, d, f\}$. -/
theorem aCoeff_puzzle3x2_corner {I : Finset (Fin 3 × Fin 2)}
    (hI : I ∈ ({({pieceA} : Finset _), {pieceC}, {pieceD}, {pieceF}} : Finset _)) :
    aCoeff puzzle3x2Graph I = 3 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl <;> rw [aCoeff_puzzle3x2_eq]
  · rw [card_closedNhd_eq _ {pieceA, pieceB, pieceD} 3 (by decide) rfl]
  · rw [card_closedNhd_eq _ {pieceC, pieceB, pieceF} 3 (by decide) rfl]
  · rw [card_closedNhd_eq _ {pieceD, pieceA, pieceE} 3 (by decide) rfl]
  · rw [card_closedNhd_eq _ {pieceF, pieceC, pieceE} 3 (by decide) rfl]

/-- Table 1, Row 3: $a(\{v\}) = 2$ for every middle vertex $v \in \{b, e\}$. -/
theorem aCoeff_puzzle3x2_middle {I : Finset (Fin 3 × Fin 2)}
    (hI : I ∈ ({({pieceB} : Finset _), {pieceE}} : Finset _)) :
    aCoeff puzzle3x2Graph I = 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl <;> rw [aCoeff_puzzle3x2_eq]
  · rw [card_closedNhd_eq _ {pieceB, pieceA, pieceC, pieceE} 4 (by decide) rfl]
  · rw [card_closedNhd_eq _ {pieceE, pieceB, pieceD, pieceF} 4 (by decide) rfl]

/-- Table 1, Row 4: $a(I) = 1$ for $I \in \{\{a,e\}, \{b,d\}, \{b,f\}, \{c,e\}\}$. -/
theorem aCoeff_puzzle3x2_knight {I : Finset (Fin 3 × Fin 2)}
    (hI : I ∈ ({({pieceA, pieceE} : Finset _), {pieceB, pieceD},
      {pieceB, pieceF}, {pieceC, pieceE}} : Finset _)) :
    aCoeff puzzle3x2Graph I = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl <;> rw [aCoeff_puzzle3x2_eq]
  · rw [card_closedNhd_eq _ {pieceA, pieceB, pieceD, pieceE, pieceF} 5 (by decide) rfl]
  · rw [card_closedNhd_eq _ {pieceA, pieceB, pieceC, pieceD, pieceE} 5 (by decide) rfl]
  · rw [card_closedNhd_eq _ {pieceA, pieceB, pieceC, pieceE, pieceF} 5 (by decide) rfl]
  · rw [card_closedNhd_eq _ {pieceB, pieceC, pieceD, pieceE, pieceF} 5 (by decide) rfl]

/-- Table 1, Row 5: $a(I) = 1$ for $I \in \{\{a,c\}, \{d,f\}\}$. -/
theorem aCoeff_puzzle3x2_sameRow {I : Finset (Fin 3 × Fin 2)}
    (hI : I ∈ ({({pieceA, pieceC} : Finset _), {pieceD, pieceF}} : Finset _)) :
    aCoeff puzzle3x2Graph I = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl <;> rw [aCoeff_puzzle3x2_eq]
  · rw [card_closedNhd_eq _ {pieceA, pieceB, pieceC, pieceD, pieceF} 5 (by decide) rfl]
  · rw [card_closedNhd_eq _ {pieceA, pieceC, pieceD, pieceE, pieceF} 5 (by decide) rfl]

/-- Table 1, Row 6: $a(I) = 0$ for $I \in \{\{a,f\}, \{c,d\}\}$. -/
theorem aCoeff_puzzle3x2_oppCorner {I : Finset (Fin 3 × Fin 2)}
    (hI : I ∈ ({({pieceA, pieceF} : Finset _), {pieceC, pieceD}} : Finset _)) :
    aCoeff puzzle3x2Graph I = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl <;>
    rw [aCoeff_puzzle3x2_eq, card_closedNhd_eq _ Finset.univ 6 (by decide) rfl]

/-- Table 1, Row 7: $a(I) = 0$ for $I \in \{\{a,c,e\}, \{b,d,f\}\}$. -/
theorem aCoeff_puzzle3x2_triple {I : Finset (Fin 3 × Fin 2)}
    (hI : I ∈ ({({pieceA, pieceC, pieceE} : Finset _), {pieceB, pieceD, pieceF}} : Finset _)) :
    aCoeff puzzle3x2Graph I = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl <;>
    rw [aCoeff_puzzle3x2_eq, card_closedNhd_eq _ Finset.univ 6 (by decide) rfl]

private theorem bCoeff_single {v : Fin 3 × Fin 2} {S : Finset (Fin 3 × Fin 2)} (n : ℕ)
    (hN : ∀ u : Fin 3 × Fin 2,
      (u ∈ ({v} : Finset _) ∨ ∃ w ∈ ({v} : Finset _), puzzle3x2Graph.Adj w u) ↔ u ∈ S)
    (hc : S.card = n) : bCoeff puzzle3x2Graph {v} = 1 / (n : ℚ) := by
  rw [bCoeff_eq_of_nonempty _ (by simp), card_closedNhd_eq _ S n hN hc]; simp

private theorem bCoeff_a : bCoeff puzzle3x2Graph {pieceA} = 1 / 3 :=
  bCoeff_single 3 (S := {pieceA, pieceB, pieceD}) (by decide) rfl
private theorem bCoeff_c : bCoeff puzzle3x2Graph {pieceC} = 1 / 3 :=
  bCoeff_single 3 (S := {pieceC, pieceB, pieceF}) (by decide) rfl
private theorem bCoeff_d : bCoeff puzzle3x2Graph {pieceD} = 1 / 3 :=
  bCoeff_single 3 (S := {pieceD, pieceA, pieceE}) (by decide) rfl
private theorem bCoeff_f : bCoeff puzzle3x2Graph {pieceF} = 1 / 3 :=
  bCoeff_single 3 (S := {pieceF, pieceC, pieceE}) (by decide) rfl
private theorem bCoeff_b : bCoeff puzzle3x2Graph {pieceB} = 1 / 4 :=
  bCoeff_single 4 (S := {pieceB, pieceA, pieceC, pieceE}) (by decide) rfl
private theorem bCoeff_e : bCoeff puzzle3x2Graph {pieceE} = 1 / 4 :=
  bCoeff_single 4 (S := {pieceE, pieceB, pieceD, pieceF}) (by decide) rfl

private theorem bCoeff_pair {u v : Fin 3 × Fin 2} (huv : u ≠ v) {S : Finset (Fin 3 × Fin 2)} (n : ℕ)
    (hN : ∀ w : Fin 3 × Fin 2,
      (w ∈ ({u, v} : Finset _) ∨ ∃ x ∈ ({u, v} : Finset _), puzzle3x2Graph.Adj x w) ↔ w ∈ S)
    (hc : S.card = n) :
    bCoeff puzzle3x2Graph {u, v} =
      (1 / (n : ℚ)) * (bCoeff puzzle3x2Graph {v} + bCoeff puzzle3x2Graph {u}) := by
  rw [bCoeff_eq_of_nonempty _ (by simp), card_closedNhd_eq _ S n hN hc, Finset.sum_pair huv]
  have he1 : ({u, v} : Finset _).erase u = {v} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun h ↦ ⟨h ▸ huv.symm, Or.inr h⟩⟩
  have he2 : ({u, v} : Finset _).erase v = {u} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_right hne, fun h ↦ ⟨h ▸ huv, Or.inl h⟩⟩
  rw [he1, he2]

private theorem bCoeff_ae : bCoeff puzzle3x2Graph {pieceA, pieceE} = 7 / 60 := by
  rw [bCoeff_pair (by decide) 5 (S := {pieceA, pieceB, pieceD, pieceE, pieceF}) (by decide) rfl,
    bCoeff_e, bCoeff_a]; norm_num
private theorem bCoeff_bd : bCoeff puzzle3x2Graph {pieceB, pieceD} = 7 / 60 := by
  rw [bCoeff_pair (by decide) 5 (S := {pieceA, pieceB, pieceC, pieceD, pieceE}) (by decide) rfl,
    bCoeff_d, bCoeff_b]; norm_num
private theorem bCoeff_bf : bCoeff puzzle3x2Graph {pieceB, pieceF} = 7 / 60 := by
  rw [bCoeff_pair (by decide) 5 (S := {pieceA, pieceB, pieceC, pieceE, pieceF}) (by decide) rfl,
    bCoeff_f, bCoeff_b]; norm_num
private theorem bCoeff_ce : bCoeff puzzle3x2Graph {pieceC, pieceE} = 7 / 60 := by
  rw [bCoeff_pair (by decide) 5 (S := {pieceB, pieceC, pieceD, pieceE, pieceF}) (by decide) rfl,
    bCoeff_e, bCoeff_c]; norm_num
private theorem bCoeff_ac : bCoeff puzzle3x2Graph {pieceA, pieceC} = 2 / 15 := by
  rw [bCoeff_pair (by decide) 5 (S := {pieceA, pieceB, pieceC, pieceD, pieceF}) (by decide) rfl,
    bCoeff_c, bCoeff_a]; norm_num
private theorem bCoeff_df : bCoeff puzzle3x2Graph {pieceD, pieceF} = 2 / 15 := by
  rw [bCoeff_pair (by decide) 5 (S := {pieceA, pieceC, pieceD, pieceE, pieceF}) (by decide) rfl,
    bCoeff_f, bCoeff_d]; norm_num
private theorem bCoeff_af : bCoeff puzzle3x2Graph {pieceA, pieceF} = 1 / 9 := by
  rw [bCoeff_pair (by decide) 6 (S := Finset.univ) (by decide) rfl, bCoeff_f, bCoeff_a]; norm_num
private theorem bCoeff_cd : bCoeff puzzle3x2Graph {pieceC, pieceD} = 1 / 9 := by
  rw [bCoeff_pair (by decide) 6 (S := Finset.univ) (by decide) rfl, bCoeff_d, bCoeff_c]; norm_num

private theorem bCoeff_ace : bCoeff puzzle3x2Graph {pieceA, pieceC, pieceE} = 11 / 180 := by
  rw [bCoeff_eq_of_nonempty _ (by simp), card_closedNhd_eq _ Finset.univ 6 (by decide) rfl,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h1 : ({pieceA, pieceC, pieceE} : Finset _).erase pieceA = {pieceC, pieceE} := by decide
  have h2 : ({pieceA, pieceC, pieceE} : Finset _).erase pieceC = {pieceA, pieceE} := by decide
  have h3 : ({pieceA, pieceC, pieceE} : Finset _).erase pieceE = {pieceA, pieceC} := by decide
  rw [h1, h2, h3, bCoeff_ce, bCoeff_ae, bCoeff_ac]; norm_num

private theorem bCoeff_bdf : bCoeff puzzle3x2Graph {pieceB, pieceD, pieceF} = 11 / 180 := by
  rw [bCoeff_eq_of_nonempty _ (by simp), card_closedNhd_eq _ Finset.univ 6 (by decide) rfl,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have h1 : ({pieceB, pieceD, pieceF} : Finset _).erase pieceB = {pieceD, pieceF} := by decide
  have h2 : ({pieceB, pieceD, pieceF} : Finset _).erase pieceD = {pieceB, pieceF} := by decide
  have h3 : ({pieceB, pieceD, pieceF} : Finset _).erase pieceF = {pieceB, pieceD} := by decide
  rw [h1, h2, h3, bCoeff_df, bCoeff_bf, bCoeff_bd]; norm_num

/-- Table 1, Row 2: $b(\{v\}) = 1/3$ for every corner vertex $v \in \{a, c, d, f\}$. -/
theorem bCoeff_puzzle3x2_corner {I : Finset (Fin 3 × Fin 2)}
    (hI : I ∈ ({({pieceA} : Finset _), {pieceC}, {pieceD}, {pieceF}} : Finset _)) :
    bCoeff puzzle3x2Graph I = 1 / 3 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl <;>
    first | exact bCoeff_a | exact bCoeff_c | exact bCoeff_d | exact bCoeff_f

/-- Table 1, Row 3: $b(\{v\}) = 1/4$ for every middle vertex $v \in \{b, e\}$. -/
theorem bCoeff_puzzle3x2_middle {I : Finset (Fin 3 × Fin 2)}
    (hI : I ∈ ({({pieceB} : Finset _), {pieceE}} : Finset _)) :
    bCoeff puzzle3x2Graph I = 1 / 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl <;> first | exact bCoeff_b | exact bCoeff_e

/-- Table 1, Row 4: $b(I) = 7/60$ for $I \in \{\{a,e\}, \{b,d\}, \{b,f\}, \{c,e\}\}$. -/
theorem bCoeff_puzzle3x2_knight {I : Finset (Fin 3 × Fin 2)}
    (hI : I ∈ ({({pieceA, pieceE} : Finset _), {pieceB, pieceD},
      {pieceB, pieceF}, {pieceC, pieceE}} : Finset _)) :
    bCoeff puzzle3x2Graph I = 7 / 60 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl | rfl | rfl <;>
    first | exact bCoeff_ae | exact bCoeff_bd | exact bCoeff_bf | exact bCoeff_ce

/-- Table 1, Row 5: $b(I) = 2/15$ for $I \in \{\{a,c\}, \{d,f\}\}$. -/
theorem bCoeff_puzzle3x2_sameRow {I : Finset (Fin 3 × Fin 2)}
    (hI : I ∈ ({({pieceA, pieceC} : Finset _), {pieceD, pieceF}} : Finset _)) :
    bCoeff puzzle3x2Graph I = 2 / 15 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl <;> first | exact bCoeff_ac | exact bCoeff_df

/-- Table 1, Row 6: $b(I) = 1/9$ for $I \in \{\{a,f\}, \{c,d\}\}$. -/
theorem bCoeff_puzzle3x2_oppCorner {I : Finset (Fin 3 × Fin 2)}
    (hI : I ∈ ({({pieceA, pieceF} : Finset _), {pieceC, pieceD}} : Finset _)) :
    bCoeff puzzle3x2Graph I = 1 / 9 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl <;> first | exact bCoeff_af | exact bCoeff_cd

/-- Table 1, Row 7: $b(I) = 11/180$ for $I \in \{\{a,c,e\}, \{b,d,f\}\}$. -/
theorem bCoeff_puzzle3x2_triple {I : Finset (Fin 3 × Fin 2)}
    (hI : I ∈ ({({pieceA, pieceC, pieceE} : Finset _), {pieceB, pieceD, pieceF}} : Finset _)) :
    bCoeff puzzle3x2Graph I = 11 / 180 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hI
  rcases hI with rfl | rfl <;> first | exact bCoeff_ace | exact bCoeff_bdf

private theorem successiveOrderingPoly_puzzle3x2_def :
    successiveOrderingPoly puzzle3x2Graph =
      ∑ I ∈ puzzle3x2Graph.indepFinsets,
        Polynomial.C
          (((aCoeff puzzle3x2Graph I : ℚ) / (Fintype.card (Fin 3 × Fin 2) : ℚ)) *
            bCoeff puzzle3x2Graph I) * Polynomial.X ^ I.card := rfl

/-- Section 4.3.1: The successive ordering polynomial of the $3 \times 2$ puzzle graph is
$P_G(x) = 1 + \frac{5}{6}x + \frac{11}{90}x^2$. -/
theorem successiveOrderingPoly_puzzle3x2 :
    successiveOrderingPoly puzzle3x2Graph =
      Polynomial.C 1 + Polynomial.C (5 / 6 : ℚ) * Polynomial.X +
        Polynomial.C (11 / 90 : ℚ) * Polynomial.X ^ 2 := by
  rw [successiveOrderingPoly_puzzle3x2_def, indepFinsets_puzzle3x2_eq, card_puzzle3x2_vertices]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have ha3 : ∀ I ∈ ({({pieceA} : Finset _), {pieceC}, {pieceD}, {pieceF}} : Finset _),
      aCoeff puzzle3x2Graph I = 3 := fun _ h ↦ aCoeff_puzzle3x2_corner h
  have ha2 : ∀ I ∈ ({({pieceB} : Finset _), {pieceE}} : Finset _),
      aCoeff puzzle3x2Graph I = 2 := fun _ h ↦ aCoeff_puzzle3x2_middle h
  have ha1k : ∀ I ∈ ({({pieceA, pieceE} : Finset _), {pieceB, pieceD},
      {pieceB, pieceF}, {pieceC, pieceE}} : Finset _),
      aCoeff puzzle3x2Graph I = 1 := fun _ h ↦ aCoeff_puzzle3x2_knight h
  have ha1r : ∀ I ∈ ({({pieceA, pieceC} : Finset _), {pieceD, pieceF}} : Finset _),
      aCoeff puzzle3x2Graph I = 1 := fun _ h ↦ aCoeff_puzzle3x2_sameRow h
  have ha0o : ∀ I ∈ ({({pieceA, pieceF} : Finset _), {pieceC, pieceD}} : Finset _),
      aCoeff puzzle3x2Graph I = 0 := fun _ h ↦ aCoeff_puzzle3x2_oppCorner h
  have ha0t : ∀ I ∈ ({({pieceA, pieceC, pieceE} : Finset _), {pieceB, pieceD, pieceF}} : Finset _),
      aCoeff puzzle3x2Graph I = 0 := fun _ h ↦ aCoeff_puzzle3x2_triple h
  rw [aCoeff_puzzle3x2_empty, bCoeff_empty,
    ha3 _ (by decide), bCoeff_a, ha3 _ (by decide), bCoeff_c,
    ha3 _ (by decide), bCoeff_d, ha3 _ (by decide), bCoeff_f,
    ha2 _ (by decide), bCoeff_b, ha2 _ (by decide), bCoeff_e,
    ha1k _ (by decide), bCoeff_ae, ha1k _ (by decide), bCoeff_bd,
    ha1k _ (by decide), bCoeff_bf, ha1k _ (by decide), bCoeff_ce,
    ha1r _ (by decide), bCoeff_ac, ha1r _ (by decide), bCoeff_df,
    ha0o _ (by decide), bCoeff_af, ha0o _ (by decide), bCoeff_cd,
    ha0t _ (by decide), bCoeff_ace, ha0t _ (by decide), bCoeff_bdf]
  simp only [Finset.card_empty, Finset.card_singleton,
    Finset.card_pair (by decide : pieceA ≠ pieceE), Finset.card_pair (by decide : pieceB ≠ pieceD),
    Finset.card_pair (by decide : pieceB ≠ pieceF), Finset.card_pair (by decide : pieceC ≠ pieceE),
    Finset.card_pair (by decide : pieceA ≠ pieceC), Finset.card_pair (by decide : pieceD ≠ pieceF),
    Finset.card_pair (by decide : pieceA ≠ pieceF), Finset.card_pair (by decide : pieceC ≠ pieceD)]
  have hc3a : ({pieceA, pieceC, pieceE} : Finset (Fin 3 × Fin 2)).card = 3 := rfl
  have hc3b : ({pieceB, pieceD, pieceF} : Finset (Fin 3 × Fin 2)).card = 3 := rfl
  rw [hc3a, hc3b]
  simp only [pow_zero, pow_one, mul_one, Nat.cast_ofNat, ← Polynomial.C_add, ← add_mul,
    ← add_assoc]
  norm_num

/-- Polynomial scalar-multiplication form of `successiveOrderingPoly_puzzle3x2`. -/
theorem successiveOrderingPoly_puzzle3x2_smul :
    successiveOrderingPoly puzzle3x2Graph =
      1 + (5 / 6 : ℚ) • Polynomial.X + (11 / 90 : ℚ) • Polynomial.X ^ 2 := by
  rw [successiveOrderingPoly_puzzle3x2, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
    map_one]

/-- Section 4.3.1: Evaluating $6! P_G(-1) = 208$. -/
theorem eval_neg_one_successiveOrderingPoly_puzzle3x2 :
    ((6)! : ℚ) * (successiveOrderingPoly puzzle3x2Graph).eval (-1) = 208 := by
  rw [successiveOrderingPoly_puzzle3x2]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]; norm_num [Nat.factorial]

/-- Section 4.3.1: Evaluating $6! P_G'(-1) = 424$. -/
theorem eval_neg_one_derivative_successiveOrderingPoly_puzzle3x2 :
    ((6)! : ℚ) *
      (Polynomial.derivative (successiveOrderingPoly puzzle3x2Graph)).eval (-1) = 424 := by
  rw [successiveOrderingPoly_puzzle3x2]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, Nat.cast_ofNat, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  norm_num [Nat.factorial]

/-- Section 4.3.1: Evaluating $\frac{6!}{2} P_G''(-1) = 88$. -/
theorem eval_neg_one_second_derivative_successiveOrderingPoly_puzzle3x2 :
    (((6)! : ℚ) / 2) *
      (Polynomial.derivative (Polynomial.derivative
        (successiveOrderingPoly puzzle3x2Graph))).eval (-1) = 88 := by
  rw [successiveOrderingPoly_puzzle3x2]
  simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_C_mul,
    Polynomial.derivative_X, Polynomial.derivative_X_pow, Nat.cast_ofNat, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  norm_num [Nat.factorial]

end Table1AndPolynomial

section SymmetryAndSlices

private theorem sum_over_pieces (f : Fin 3 × Fin 2 → ℕ) :
    ∑ w : Fin 3 × Fin 2, f w =
      f pieceA + f pieceB + f pieceC + f pieceD + f pieceE + f pieceF := by
  have huniv : (Finset.univ : Finset (Fin 3 × Fin 2)) =
      {pieceA, pieceB, pieceC, pieceD, pieceE, pieceF} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; ring

/-- Number of linear vertex orderings of `puzzle3x2Graph` beginning with `v₀` and satisfying
`P`. -/
noncomputable def countFrom (v₀ : Fin 3 × Fin 2)
    (P : VertexOrdering (Fin 3 × Fin 2) → Prop) : ℕ :=
  let _ := Classical.propDecidable
  let _ : Fintype (VertexOrdering (Fin 3 × Fin 2)) := Equiv.instFintype
  (Finset.univ.filter fun π : VertexOrdering (Fin 3 × Fin 2) ↦ π 0 = v₀ ∧ P π).card

private theorem sum_countFrom (P : VertexOrdering (Fin 3 × Fin 2) → Prop) :
    let _ := Classical.propDecidable
    let _ : Fintype (VertexOrdering (Fin 3 × Fin 2)) := Equiv.instFintype
    (Finset.univ.filter P).card = ∑ v₀ : Fin 3 × Fin 2, countFrom v₀ P := by
  intro _ _; simp only [countFrom]; rw [← Finset.card_biUnion]
  · congr 1; ext π; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun hP ↦ ⟨π 0, rfl, hP⟩, fun ⟨_, _, hP⟩ ↦ hP⟩
  · intro v₀ _ v₁ _ hne; refine Finset.disjoint_left.mpr fun π h₀ h₁ ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at h₀ h₁; exact hne (h₀.1.symm.trans h₁.1)

private def conjOrdering (iso : puzzle3x2Graph ≃g puzzle3x2Graph)
    (π : VertexOrdering (Fin 3 × Fin 2)) : VertexOrdering (Fin 3 × Fin 2) :=
  π.trans iso.toEquiv

private theorem conjOrdering_apply (iso : puzzle3x2Graph ≃g puzzle3x2Graph)
    (π : VertexOrdering (Fin 3 × Fin 2)) (i : Fin (Fintype.card (Fin 3 × Fin 2))) :
    conjOrdering iso π i = iso (π i) := rfl

private theorem conjOrdering_symm_apply (iso : puzzle3x2Graph ≃g puzzle3x2Graph)
    (π : VertexOrdering (Fin 3 × Fin 2)) (v : Fin 3 × Fin 2) :
    (conjOrdering iso π).symm v = π.symm (iso.symm v) := rfl

private theorem badVertices_map_iso (iso : puzzle3x2Graph ≃g puzzle3x2Graph)
    (π : VertexOrdering (Fin 3 × Fin 2)) :
    badVertices puzzle3x2Graph (conjOrdering iso π) =
      (badVertices puzzle3x2Graph π).image iso := by
  ext w; rw [mem_badVertices, Finset.mem_image]; constructor
  · rintro ⟨hpos, hadj⟩
    refine ⟨iso.symm w, mem_badVertices.mpr ⟨by simpa [conjOrdering_symm_apply] using hpos, ?_⟩,
      iso.apply_symm_apply w⟩
    intro u hu
    have hu' : puzzle3x2Graph.Adj w (iso u) := by
      rw [← iso.apply_symm_apply w]; exact iso.map_rel_iff.mpr hu
    simpa [conjOrdering_symm_apply] using hadj (iso u) hu'
  · rintro ⟨v, hv, rfl⟩; rw [mem_badVertices] at hv
    refine ⟨by simpa [conjOrdering_symm_apply] using hv.1, fun u hu ↦ ?_⟩
    have hu' : puzzle3x2Graph.Adj v (iso.symm u) := iso.map_rel_iff.mp (by simpa using hu)
    simpa [conjOrdering_symm_apply] using hv.2 (iso.symm u) hu'

private theorem countFrom_iso (iso : puzzle3x2Graph ≃g puzzle3x2Graph)
    (v₀ : Fin 3 × Fin 2) (P Q : VertexOrdering (Fin 3 × Fin 2) → Prop)
    (hPQ : ∀ π, P (conjOrdering iso π) ↔ Q π) :
    countFrom (iso v₀) P = countFrom v₀ Q := by
  unfold countFrom; let _ := Classical.propDecidable
  let _ : Fintype (VertexOrdering (Fin 3 × Fin 2)) := Equiv.instFintype
  refine (Finset.card_bij (fun π _ ↦ conjOrdering iso π) ?_ ?_ ?_).symm
  · intro π hπ; simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    exact ⟨by rw [conjOrdering_apply, hπ.1], (hPQ π).mpr hπ.2⟩
  · intro π₁ _ π₂ _ h; refine Equiv.ext fun i ↦ iso.injective (Equiv.congr_fun h i)
  · intro π' hπ'; simp only [mem_filter, mem_univ, true_and] at hπ'
    refine ⟨conjOrdering iso.symm π', ?_, Equiv.ext fun i ↦ by simp [conjOrdering_apply]⟩
    simp only [mem_filter, mem_univ, true_and]
    have heq : conjOrdering iso (conjOrdering iso.symm π') = π' :=
      Equiv.ext fun i ↦ by simp [conjOrdering_apply]
    exact ⟨by rw [conjOrdering_apply, hπ'.1, iso.symm_apply_apply], (hPQ _).mp (heq.symm ▸ hπ'.2)⟩

private theorem countFrom_card_bad_iso (iso : puzzle3x2Graph ≃g puzzle3x2Graph)
    (v₀ : Fin 3 × Fin 2) (k : ℕ) :
    countFrom (iso v₀) (fun π ↦ (badVertices puzzle3x2Graph π).card = k) =
      countFrom v₀ (fun π ↦ (badVertices puzzle3x2Graph π).card = k) :=
  countFrom_iso iso v₀ _ _ (fun π ↦ by
    rw [badVertices_map_iso, Finset.card_image_of_injective _ iso.injective])

private theorem multiComponentCount_puzzle3x2_def (k : ℕ) :
    multiComponentCount puzzle3x2Graph k =
      let _ := Classical.decEq (Fin 3 × Fin 2)
      let _ := Classical.propDecidable
      let _ : Fintype (VertexOrdering (Fin 3 × Fin 2)) := Equiv.instFintype
      (Finset.univ.filter fun π : VertexOrdering (Fin 3 × Fin 2) ↦
        (badVertices puzzle3x2Graph π).card = k).card := rfl

private theorem multiComponentCount_puzzle3x2_eq_symmetry (k : ℕ) :
    multiComponentCount puzzle3x2Graph k =
      4 * countFrom pieceA (fun π ↦ (badVertices puzzle3x2Graph π).card = k) +
        2 * countFrom pieceB (fun π ↦ (badVertices puzzle3x2Graph π).card = k) := by
  rw [multiComponentCount_puzzle3x2_def, sum_countFrom, sum_over_pieces]
  have hc : horizRefl pieceA = pieceC := rfl
  have hd : vertRefl pieceA = pieceD := rfl
  have hf : diagRefl pieceA = pieceF := rfl
  have he : vertRefl pieceB = pieceE := rfl
  rw [← hc, countFrom_card_bad_iso horizRefl, ← hd, countFrom_card_bad_iso vertRefl,
    ← hf, countFrom_card_bad_iso diagRefl, ← he, countFrom_card_bad_iso vertRefl]; ring

private def allPiecesList : List (Fin 3 × Fin 2) :=
  [pieceA, pieceB, pieceC, pieceD, pieceE, pieceF]

private def permsOf5_0 : List (List (Fin 5)) :=
  [ [0,1,2,3,4], [0,1,2,4,3], [0,1,3,2,4], [0,1,3,4,2], [0,1,4,2,3], [0,1,4,3,2],
    [0,2,1,3,4], [0,2,1,4,3], [0,2,3,1,4], [0,2,3,4,1], [0,2,4,1,3], [0,2,4,3,1],
    [0,3,1,2,4], [0,3,1,4,2], [0,3,2,1,4], [0,3,2,4,1], [0,3,4,1,2], [0,3,4,2,1],
    [0,4,1,2,3], [0,4,1,3,2], [0,4,2,1,3], [0,4,2,3,1], [0,4,3,1,2], [0,4,3,2,1] ]
private def permsOf5_1 : List (List (Fin 5)) :=
  [ [1,0,2,3,4], [1,0,2,4,3], [1,0,3,2,4], [1,0,3,4,2], [1,0,4,2,3], [1,0,4,3,2],
    [1,2,0,3,4], [1,2,0,4,3], [1,2,3,0,4], [1,2,3,4,0], [1,2,4,0,3], [1,2,4,3,0],
    [1,3,0,2,4], [1,3,0,4,2], [1,3,2,0,4], [1,3,2,4,0], [1,3,4,0,2], [1,3,4,2,0],
    [1,4,0,2,3], [1,4,0,3,2], [1,4,2,0,3], [1,4,2,3,0], [1,4,3,0,2], [1,4,3,2,0] ]
private def permsOf5_2 : List (List (Fin 5)) :=
  [ [2,0,1,3,4], [2,0,1,4,3], [2,0,3,1,4], [2,0,3,4,1], [2,0,4,1,3], [2,0,4,3,1],
    [2,1,0,3,4], [2,1,0,4,3], [2,1,3,0,4], [2,1,3,4,0], [2,1,4,0,3], [2,1,4,3,0],
    [2,3,0,1,4], [2,3,0,4,1], [2,3,1,0,4], [2,3,1,4,0], [2,3,4,0,1], [2,3,4,1,0],
    [2,4,0,1,3], [2,4,0,3,1], [2,4,1,0,3], [2,4,1,3,0], [2,4,3,0,1], [2,4,3,1,0] ]
private def permsOf5_3 : List (List (Fin 5)) :=
  [ [3,0,1,2,4], [3,0,1,4,2], [3,0,2,1,4], [3,0,2,4,1], [3,0,4,1,2], [3,0,4,2,1],
    [3,1,0,2,4], [3,1,0,4,2], [3,1,2,0,4], [3,1,2,4,0], [3,1,4,0,2], [3,1,4,2,0],
    [3,2,0,1,4], [3,2,0,4,1], [3,2,1,0,4], [3,2,1,4,0], [3,2,4,0,1], [3,2,4,1,0],
    [3,4,0,1,2], [3,4,0,2,1], [3,4,1,0,2], [3,4,1,2,0], [3,4,2,0,1], [3,4,2,1,0] ]
private def permsOf5_4 : List (List (Fin 5)) :=
  [ [4,0,1,2,3], [4,0,1,3,2], [4,0,2,1,3], [4,0,2,3,1], [4,0,3,1,2], [4,0,3,2,1],
    [4,1,0,2,3], [4,1,0,3,2], [4,1,2,0,3], [4,1,2,3,0], [4,1,3,0,2], [4,1,3,2,0],
    [4,2,0,1,3], [4,2,0,3,1], [4,2,1,0,3], [4,2,1,3,0], [4,2,3,0,1], [4,2,3,1,0],
    [4,3,0,1,2], [4,3,0,2,1], [4,3,1,0,2], [4,3,1,2,0], [4,3,2,0,1], [4,3,2,1,0] ]

private def permsOf5 : List (List (Fin 5)) :=
  permsOf5_0 ++ permsOf5_1 ++ permsOf5_2 ++ permsOf5_3 ++ permsOf5_4

private def countPPerms (q : List (Fin 5) → Bool) : ℕ :=
  permsOf5_0.countP q + permsOf5_1.countP q + permsOf5_2.countP q +
    permsOf5_3.countP q + permsOf5_4.countP q

private theorem countPPerms_eq (q : List (Fin 5) → Bool) :
    permsOf5.countP q = countPPerms q := by
  simp only [permsOf5, countPPerms, List.countP_append, Nat.add_assoc]

private def seqList (v₀ : Fin 3 × Fin 2) (l : List (Fin 5)) : List (Fin 3 × Fin 2) :=
  let rest := allPiecesList.erase v₀
  v₀ :: l.map fun j ↦ rest.getD j.1 v₀

private theorem seqList_nodup (v₀ : Fin 3 × Fin 2) {l : List (Fin 5)} (hl : l ∈ permsOf5) :
    (seqList v₀ l).Nodup ∧ (seqList v₀ l).length = 6 ∧
      ∀ v : Fin 3 × Fin 2, v ∈ seqList v₀ l := by
  have h0 : ∀ w, ∀ m ∈ permsOf5_0, (seqList w m).Nodup ∧ (seqList w m).length = 6 ∧
      ∀ v, v ∈ seqList w m := by decide
  have h1 : ∀ w, ∀ m ∈ permsOf5_1, (seqList w m).Nodup ∧ (seqList w m).length = 6 ∧
      ∀ v, v ∈ seqList w m := by decide
  have h2 : ∀ w, ∀ m ∈ permsOf5_2, (seqList w m).Nodup ∧ (seqList w m).length = 6 ∧
      ∀ v, v ∈ seqList w m := by decide
  have h3 : ∀ w, ∀ m ∈ permsOf5_3, (seqList w m).Nodup ∧ (seqList w m).length = 6 ∧
      ∀ v, v ∈ seqList w m := by decide
  have h4 : ∀ w, ∀ m ∈ permsOf5_4, (seqList w m).Nodup ∧ (seqList w m).length = 6 ∧
      ∀ v, v ∈ seqList w m := by decide
  simp only [permsOf5, List.mem_append] at hl
  rcases hl with (((hm | hm) | hm) | hm) | hm
  · exact h0 v₀ l hm
  · exact h1 v₀ l hm
  · exact h2 v₀ l hm
  · exact h3 v₀ l hm
  · exact h4 v₀ l hm

private def listToOrdering (v₀ : Fin 3 × Fin 2) (l : List (Fin 5)) (hl : l ∈ permsOf5) :
    VertexOrdering (Fin 3 × Fin 2) where
  toFun i := (seqList v₀ l).getD i.1 v₀
  invFun v := ⟨(seqList v₀ l).idxOf v, by
    have h := (seqList_nodup v₀ hl).2
    rw [card_puzzle3x2_vertices, ← h.1]; exact List.idxOf_lt_length_of_mem (h.2 v)⟩
  left_inv i := by
    ext; have h := seqList_nodup v₀ hl; have hi : i.1 < (seqList v₀ l).length := h.2.1.symm ▸ i.isLt
    simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some,
      List.Nodup.idxOf_getElem h.1 i.1 hi]
  right_inv v := by
    have h := seqList_nodup v₀ hl
    have hv : (seqList v₀ l).idxOf v < (seqList v₀ l).length :=
      List.idxOf_lt_length_of_mem (h.2.2 v)
    simp only [List.getD, List.getElem?_eq_getElem hv, Option.getD_some, List.getElem_idxOf hv]

private theorem listToOrdering_apply (v₀ : Fin 3 × Fin 2) (l : List (Fin 5)) (hl : l ∈ permsOf5)
    (i : Fin 6) : listToOrdering v₀ l hl i = (seqList v₀ l).getD i.1 v₀ := rfl

private theorem listToOrdering_zero (v₀ : Fin 3 × Fin 2) (l : List (Fin 5)) (hl : l ∈ permsOf5) :
    listToOrdering v₀ l hl 0 = v₀ := rfl

private theorem listToOrdering_injective (v₀ : Fin 3 × Fin 2)
    {l₁ l₂ : List (Fin 5)} (hl₁ : l₁ ∈ permsOf5) (hl₂ : l₂ ∈ permsOf5)
    (h : listToOrdering v₀ l₁ hl₁ = listToOrdering v₀ l₂ hl₂) : l₁ = l₂ := by
  have h1 : ∀ l ∈ permsOf5, l.length = 5 := by
    simp only [permsOf5, List.mem_append]
    have c0 : ∀ l ∈ permsOf5_0, l.length = 5 := by decide
    have c1 : ∀ l ∈ permsOf5_1, l.length = 5 := by decide
    have c2 : ∀ l ∈ permsOf5_2, l.length = 5 := by decide
    have c3 : ∀ l ∈ permsOf5_3, l.length = 5 := by decide
    have c4 : ∀ l ∈ permsOf5_4, l.length = 5 := by decide
    rintro l ((((hl | hl) | hl) | hl) | hl)
    · exact c0 l hl
    · exact c1 l hl
    · exact c2 l hl
    · exact c3 l hl
    · exact c4 l hl
  have h2 : ∀ (v : Fin 3 × Fin 2) (a b : Fin 5),
      (allPiecesList.erase v).getD a.1 v = (allPiecesList.erase v).getD b.1 v → a = b := by decide
  have len1 := h1 l₁ hl₁; have len2 := h1 l₂ hl₂
  rcases l₁ with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, _ | _⟩⟩⟩⟩⟩ <;> simp at len1
  rcases l₂ with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, _ | _⟩⟩⟩⟩⟩ <;> simp at len2
  have e1 := h2 v₀ a₀ b₀ (Equiv.congr_fun h 1); have e2 := h2 v₀ a₁ b₁ (Equiv.congr_fun h 2)
  have e3 := h2 v₀ a₂ b₂ (Equiv.congr_fun h 3); have e4 := h2 v₀ a₃ b₃ (Equiv.congr_fun h 4)
  have e5 := h2 v₀ a₄ b₄ (Equiv.congr_fun h 5)
  subst e1; subst e2; subst e3; subst e4; subst e5; rfl

private theorem card_fiber_eq (v₀ : Fin 3 × Fin 2) : countFrom v₀ (fun _ ↦ True) = 120 := by
  have hsum : ∑ w : Fin 3 × Fin 2, countFrom w (fun _ ↦ True) = 720 := by
    rw [← sum_countFrom]; let _ := Classical.propDecidable
    let _ : Fintype (VertexOrdering (Fin 3 × Fin 2)) := Equiv.instFintype
    simp only [Finset.filter_true, Finset.card_univ, card_vertexOrdering]; rfl
  have hsym : ∀ w : Fin 3 × Fin 2,
      countFrom w (fun _ ↦ True) = countFrom v₀ (fun _ ↦ True) := by
    intro w; unfold countFrom; let _ := Classical.propDecidable
    let _ : Fintype (VertexOrdering (Fin 3 × Fin 2)) := Equiv.instFintype
    refine Finset.card_bij (fun π _ ↦ π.trans (Equiv.swap w v₀)) ?_ ?_ ?_
    · intro π hπ; simp only [mem_filter, mem_univ, true_and, and_true, Equiv.trans_apply] at hπ ⊢
      rw [hπ, Equiv.swap_apply_left]
    · intro π₁ _ π₂ _ h; exact Equiv.ext fun i ↦ (Equiv.swap w v₀).injective (Equiv.congr_fun h i)
    · intro π' hπ'; simp only [mem_filter, mem_univ, true_and, and_true] at hπ'
      refine ⟨π'.trans (Equiv.swap w v₀), ?_, Equiv.ext fun i ↦ by simp⟩
      simp only [mem_filter, mem_univ, and_true, Equiv.trans_apply, hπ', Equiv.swap_apply_right]
  rw [sum_over_pieces, hsym pieceA, hsym pieceB, hsym pieceC,
    hsym pieceD, hsym pieceE, hsym pieceF] at hsum; omega

private theorem permsOf5_nodup : permsOf5.Nodup := by
  simp only [permsOf5, List.nodup_append]
  refine ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩

private theorem countFrom_eq_countP (v₀ : Fin 3 × Fin 2)
    (P : VertexOrdering (Fin 3 × Fin 2) → Prop) (q : List (Fin 5) → Bool)
    (hq : ∀ (l : List (Fin 5)) (hl : l ∈ permsOf5),
      q l = true ↔ P (listToOrdering v₀ l hl)) :
    countFrom v₀ P = permsOf5.countP q := by
  have hnodup : permsOf5.Nodup := permsOf5_nodup
  have hlen : permsOf5.length = 120 := rfl
  have hfib := card_fiber_eq v₀; dsimp only [countFrom] at hfib ⊢
  let _ := Classical.propDecidable
  let _ : Fintype (VertexOrdering (Fin 3 × Fin 2)) := Equiv.instFintype
  let emb : {l : List (Fin 5) // l ∈ permsOf5} ↪ VertexOrdering (Fin 3 × Fin 2) :=
    ⟨fun x ↦ listToOrdering v₀ x.1 x.2, fun x y h ↦
      Subtype.ext (listToOrdering_injective v₀ x.2 y.2 h)⟩
  let imgFinset : Finset (VertexOrdering (Fin 3 × Fin 2)) := (permsOf5.attach.map emb).toFinset
  have himgEq : imgFinset =
      Finset.univ.filter (fun π : VertexOrdering (Fin 3 × Fin 2) ↦ π 0 = v₀) := by
    apply Finset.eq_of_subset_of_card_le
    · intro π hπ; simp only [imgFinset, List.mem_toFinset, List.mem_map, List.mem_attach, true_and,
        mem_filter, mem_univ] at hπ ⊢
      obtain ⟨⟨l, hl⟩, rfl⟩ := hπ; exact listToOrdering_zero v₀ l hl
    · have hcardImg : imgFinset.card = 120 := by
        rw [List.toFinset_card_of_nodup (hnodup.attach.map emb.injective)]; simp [hlen]
      have hfib' : (Finset.univ.filter
          (fun π : VertexOrdering (Fin 3 × Fin 2) ↦ π 0 = v₀)).card = 120 := by
        simpa [and_true] using hfib
      exact (hfib'.trans hcardImg.symm).le
  have hfiltEq : (Finset.univ.filter fun π : VertexOrdering (Fin 3 × Fin 2) ↦ π 0 = v₀ ∧ P π) =
      imgFinset.filter P := by ext π; rw [mem_filter, himgEq, mem_filter, mem_filter]; tauto
  rw [hfiltEq, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  refine (Finset.card_bij (fun l hl ↦ listToOrdering v₀ l
      (List.mem_filter.mp (List.mem_toFinset.mp hl)).1) ?_ ?_ ?_).symm
  · intro l hl; obtain ⟨hlp, hql⟩ := List.mem_filter.mp (List.mem_toFinset.mp hl)
    rw [mem_filter]; refine ⟨?_, (hq l hlp).mp hql⟩
    simp only [imgFinset, List.mem_toFinset, List.mem_map, List.mem_attach, true_and]
    exact ⟨⟨l, hlp⟩, rfl⟩
  · intro l₁ hl₁ l₂ hl₂ h
    exact listToOrdering_injective v₀ (List.mem_filter.mp (List.mem_toFinset.mp hl₁)).1
      (List.mem_filter.mp (List.mem_toFinset.mp hl₂)).1 h
  · intro π hπ; obtain ⟨himg, hP⟩ := mem_filter.mp hπ
    simp only [imgFinset, List.mem_toFinset, List.mem_map, List.mem_attach, true_and] at himg
    obtain ⟨⟨l, hlp⟩, rfl⟩ := himg
    refine ⟨l, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hlp, (hq l hlp).mpr hP⟩), rfl⟩

private def adjList : Fin 3 × Fin 2 → List (Fin 3 × Fin 2)
  | (0, 0) => [(1, 0), (0, 1)] | (1, 0) => [(0, 0), (2, 0), (1, 1)]
  | (2, 0) => [(1, 0), (2, 1)] | (0, 1) => [(0, 0), (1, 1)]
  | (1, 1) => [(1, 0), (0, 1), (2, 1)] | (2, 1) => [(2, 0), (1, 1)]

private theorem mem_adjList_iff (v u : Fin 3 × Fin 2) :
    u ∈ adjList v ↔ puzzle3x2Graph.Adj v u := by revert v u; decide

private theorem isBadVertex_puzzle3x2_iff (π : VertexOrdering (Fin 3 × Fin 2)) (v : Fin 3 × Fin 2) :
    IsBadVertex puzzle3x2Graph π v ↔
      0 < (π.symm v : ℕ) ∧ ∀ u : Fin 3 × Fin 2, puzzle3x2Graph.Adj v u → π.symm v < π.symm u :=
  Iff.rfl

private def isBadListBool (v₀ : Fin 3 × Fin 2) (l : List (Fin 5)) (v : Fin 3 × Fin 2) : Bool :=
  let s := seqList v₀ l; let posV := s.idxOf v
  decide (0 < posV) && (adjList v).all fun u ↦ decide (posV < s.idxOf u)

private theorem isBadListBool_eq_true_iff (v₀ : Fin 3 × Fin 2) (l : List (Fin 5))
    (hl : l ∈ permsOf5) (v : Fin 3 × Fin 2) :
    isBadListBool v₀ l v = true ↔ IsBadVertex puzzle3x2Graph (listToOrdering v₀ l hl) v := by
  simp only [isBadListBool, isBadVertex_puzzle3x2_iff, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, mem_adjList_iff]; rfl

private def badCountListBool (v₀ : Fin 3 × Fin 2) (l : List (Fin 5)) : ℕ :=
  allPiecesList.countP (isBadListBool v₀ l)

private theorem badCountListBool_eq (v₀ : Fin 3 × Fin 2) (l : List (Fin 5)) (hl : l ∈ permsOf5) :
    badCountListBool v₀ l = (badVertices puzzle3x2Graph (listToOrdering v₀ l hl)).card := by
  have hnodup : allPiecesList.Nodup := by decide
  have hmem : ∀ v : Fin 3 × Fin 2, v ∈ allPiecesList := by decide
  rw [badCountListBool, List.countP_eq_length_filter]
  have htoFinset : (allPiecesList.filter (isBadListBool v₀ l)).toFinset =
      badVertices puzzle3x2Graph (listToOrdering v₀ l hl) := by
    ext v; simp only [List.mem_toFinset, List.mem_filter, hmem v, true_and,
      isBadListBool_eq_true_iff v₀ l hl, mem_badVertices]
  rw [← htoFinset, List.toFinset_card_of_nodup (hnodup.filter _)]

private theorem isSuccessiveOrdering_listToOrdering_iff (v₀ : Fin 3 × Fin 2)
    (l : List (Fin 5)) (hl : l ∈ permsOf5) :
    IsSuccessiveOrdering puzzle3x2Graph (listToOrdering v₀ l hl) ↔
      badCountListBool v₀ l = 0 := by
  simp only [isSuccessiveOrdering_iff_no_badVertex, ← mem_badVertices,
    ← Finset.eq_empty_iff_forall_notMem, ← Finset.card_eq_zero, ← badCountListBool_eq v₀ l hl]

private theorem countFrom_check (v₀ : Fin 3 × Fin 2)
    (P : VertexOrdering (Fin 3 × Fin 2) → Prop) (q : List (Fin 5) → Bool)
    (hq : ∀ l hl, q l = true ↔ P (listToOrdering v₀ l hl)) (n : ℕ)
    (hcount : countPPerms q = n) : countFrom v₀ P = n :=
  ((countFrom_eq_countP v₀ P q hq).trans (countPPerms_eq q)).trans hcount

private theorem countFrom_badCard (v₀ : Fin 3 × Fin 2) (k n : ℕ)
    (h : countPPerms (fun l ↦ decide (badCountListBool v₀ l = k)) = n) :
    countFrom v₀ (fun π ↦ (badVertices puzzle3x2Graph π).card = k) = n :=
  countFrom_check v₀ _ _ (fun l hl ↦ by simp only [decide_eq_true_eq, badCountListBool_eq v₀ l hl])
    n h

private theorem countFrom_twoBad_pos (v₀ : Fin 3 × Fin 2) (k : Fin 6) (n : ℕ)
    (h : countPPerms (fun l ↦ decide (badCountListBool v₀ l = 2) &&
      decide ((seqList v₀ l).getD k.1 v₀ = pieceE)) = n) :
    countFrom v₀ (fun π ↦ (badVertices puzzle3x2Graph π).card = 2 ∧ π k = pieceE) = n :=
  countFrom_check v₀ _ _ (fun l hl ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq,
    badCountListBool_eq v₀ l hl, listToOrdering_apply]) n h

private theorem countFrom_oneBad_piece (v₀ v : Fin 3 × Fin 2) (n : ℕ)
    (h : countPPerms (fun l ↦ decide (badCountListBool v₀ l = 1) && isBadListBool v₀ l v) = n) :
    countFrom v₀ (fun π ↦ (badVertices puzzle3x2Graph π).card = 1 ∧
      v ∈ badVertices puzzle3x2Graph π) = n :=
  countFrom_check v₀ _ _ (fun l hl ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq,
    badCountListBool_eq v₀ l hl, isBadListBool_eq_true_iff v₀ l hl, mem_badVertices]) n h

private theorem countFrom_succ_two (v₀ v₁ v₂ : Fin 3 × Fin 2) (n : ℕ)
    (h : countPPerms (fun l ↦ decide (badCountListBool v₀ l = 0) &&
      decide ((seqList v₀ l).getD 1 v₀ = v₁) && decide ((seqList v₀ l).getD 2 v₀ = v₂)) = n) :
    countFrom v₀ (fun π ↦ IsSuccessiveOrdering puzzle3x2Graph π ∧ π 1 = v₁ ∧ π 2 = v₂) = n :=
  countFrom_check v₀ _ _ (fun l hl ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq,
    isSuccessiveOrdering_listToOrdering_iff v₀ l hl, and_assoc]; rfl) n h

private theorem countFrom_succ_one (v₀ v₁ : Fin 3 × Fin 2) (n : ℕ)
    (h : countPPerms (fun l ↦ decide (badCountListBool v₀ l = 0) &&
      decide ((seqList v₀ l).getD 1 v₀ = v₁)) = n) :
    countFrom v₀ (fun π ↦ IsSuccessiveOrdering puzzle3x2Graph π ∧ π 1 = v₁) = n :=
  countFrom_check v₀ _ _ (fun l hl ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq,
    isSuccessiveOrdering_listToOrdering_iff v₀ l hl]; rfl) n h

end SymmetryAndSlices

section SupplementaryMaterial

/-- Table A1, Row 1: Corner start $a$, $2$ bad vertices with $e$ in $2$nd position
($2 \times 4 = 8$). -/
theorem cornerStart_twoBad_e_second :
    countFrom pieceA (fun π ↦ (badVertices puzzle3x2Graph π).card = 2 ∧ π 1 = pieceE) = 8 :=
  countFrom_twoBad_pos pieceA 1 8 (by decide)

/-- Table A1, Row 2: Corner start $a$, $2$ bad vertices with $e$ in $3$rd position
($2 \times 3 = 6$). -/
theorem cornerStart_twoBad_e_third :
    countFrom pieceA (fun π ↦ (badVertices puzzle3x2Graph π).card = 2 ∧ π 2 = pieceE) = 6 :=
  countFrom_twoBad_pos pieceA 2 6 (by decide)

/-- Section A.1 (Corner start): $8 + 6 = 14$ orderings starting at $a$ with $2$ bad vertices. -/
theorem cornerStart_twoBad_count :
    countFrom pieceA (fun π ↦ (badVertices puzzle3x2Graph π).card = 2) = 14 :=
  countFrom_badCard pieceA 2 14 (by decide)

/-- Table A2, Row 1: Middle start $b$, $2$ bad vertices with $e$ in $4$th position
($2 \times 2 = 4$). -/
theorem middleStart_twoBad_e_fourth :
    countFrom pieceB (fun π ↦ (badVertices puzzle3x2Graph π).card = 2 ∧ π 3 = pieceE) = 4 :=
  countFrom_twoBad_pos pieceB 3 4 (by decide)

/-- Table A2, Row 2: Middle start $b$, $2$ bad vertices with $e$ in $5$th position ($3 + 3 = 6$). -/
theorem middleStart_twoBad_e_fifth :
    countFrom pieceB (fun π ↦ (badVertices puzzle3x2Graph π).card = 2 ∧ π 4 = pieceE) = 6 :=
  countFrom_twoBad_pos pieceB 4 6 (by decide)

/-- Table A2, Row 3: Middle start $b$, $2$ bad vertices with $e$ in $6$th position ($6$). -/
theorem middleStart_twoBad_e_sixth :
    countFrom pieceB (fun π ↦ (badVertices puzzle3x2Graph π).card = 2 ∧ π 5 = pieceE) = 6 :=
  countFrom_twoBad_pos pieceB 5 6 (by decide)

/-- Section A.1 (Middle start): $4 + 6 + 6 = 16$ orderings starting at $b$ with $2$ bad vertices. -/
theorem middleStart_twoBad_count :
    countFrom pieceB (fun π ↦ (badVertices puzzle3x2Graph π).card = 2) = 16 :=
  countFrom_badCard pieceB 2 16 (by decide)

/-- Section A.1 & Section 2.3: $A_2(G) = 4 \cdot 14 + 2 \cdot 16 = 56 + 32 = 88$. -/
theorem multiComponentCount_puzzle3x2_two : multiComponentCount puzzle3x2Graph 2 = 88 := by
  rw [multiComponentCount_puzzle3x2_eq_symmetry, cornerStart_twoBad_count, middleStart_twoBad_count]

/-- Table A3, Row 1: Corner start $a$, $c$ only bad ($40 - 14 = 26$). -/
theorem cornerStart_oneBad_c_only :
    countFrom pieceA (fun π ↦ (badVertices puzzle3x2Graph π).card = 1 ∧
      pieceC ∈ badVertices puzzle3x2Graph π) = 26 :=
  countFrom_oneBad_piece pieceA pieceC 26 (by decide)

/-- Table A3, Row 2: Corner start $a$, $e$ only bad ($30 - 14 = 16$). -/
theorem cornerStart_oneBad_e_only :
    countFrom pieceA (fun π ↦ (badVertices puzzle3x2Graph π).card = 1 ∧
      pieceE ∈ badVertices puzzle3x2Graph π) = 16 :=
  countFrom_oneBad_piece pieceA pieceE 16 (by decide)

/-- Table A3, Row 3: Corner start $a$, $f$ only bad ($40$). -/
theorem cornerStart_oneBad_f_only :
    countFrom pieceA (fun π ↦ (badVertices puzzle3x2Graph π).card = 1 ∧
      pieceF ∈ badVertices puzzle3x2Graph π) = 40 :=
  countFrom_oneBad_piece pieceA pieceF 40 (by decide)

/-- Section A.2 (Corner start): $26 + 16 + 40 = 82$ orderings starting at $a$ with $1$ bad
vertex. -/
theorem cornerStart_oneBad_count :
    countFrom pieceA (fun π ↦ (badVertices puzzle3x2Graph π).card = 1) = 82 :=
  countFrom_badCard pieceA 1 82 (by decide)

/-- Section A.2 (Middle start): $d$ only bad ($40 - 16 = 24$). -/
theorem middleStart_oneBad_d_only :
    countFrom pieceB (fun π ↦ (badVertices puzzle3x2Graph π).card = 1 ∧
      pieceD ∈ badVertices puzzle3x2Graph π) = 24 :=
  countFrom_oneBad_piece pieceB pieceD 24 (by decide)

/-- Section A.2 (Middle start): $f$ only bad ($40 - 16 = 24$). -/
theorem middleStart_oneBad_f_only :
    countFrom pieceB (fun π ↦ (badVertices puzzle3x2Graph π).card = 1 ∧
      pieceF ∈ badVertices puzzle3x2Graph π) = 24 :=
  countFrom_oneBad_piece pieceB pieceF 24 (by decide)

/-- Section A.2 (Middle start): $24 + 24 = 48$ orderings starting at $b$ with $1$ bad vertex. -/
theorem middleStart_oneBad_count :
    countFrom pieceB (fun π ↦ (badVertices puzzle3x2Graph π).card = 1) = 48 :=
  countFrom_badCard pieceB 1 48 (by decide)

/-- Section A.2 & Section 2.3: $A_1(G) = 4 \cdot 82 + 2 \cdot 48 = 328 + 96 = 424$. -/
theorem multiComponentCount_puzzle3x2_one : multiComponentCount puzzle3x2Graph 1 = 424 := by
  rw [multiComponentCount_puzzle3x2_eq_symmetry, cornerStart_oneBad_count, middleStart_oneBad_count]

/-- Table A4, Row 1: Connected orderings starting $a \prec b \prec c \prec \cdots$
($3 \times 2 = 6$). -/
theorem cornerStart_connected_bc :
    countFrom pieceA (fun π ↦ IsSuccessiveOrdering puzzle3x2Graph π ∧
      π 1 = pieceB ∧ π 2 = pieceC) = 6 :=
  countFrom_succ_two pieceA pieceB pieceC 6 (by decide)

/-- Table A4, Row 2: Connected orderings starting $a \prec b \prec d \prec \cdots$
($2 \times 2 = 4$). -/
theorem cornerStart_connected_bd :
    countFrom pieceA (fun π ↦ IsSuccessiveOrdering puzzle3x2Graph π ∧
      π 1 = pieceB ∧ π 2 = pieceD) = 4 :=
  countFrom_succ_two pieceA pieceB pieceD 4 (by decide)

/-- Table A4, Row 3: Connected orderings starting $a \prec b \prec e \prec \cdots$
($3 \times 2 = 6$). -/
theorem cornerStart_connected_be :
    countFrom pieceA (fun π ↦ IsSuccessiveOrdering puzzle3x2Graph π ∧
      π 1 = pieceB ∧ π 2 = pieceE) = 6 :=
  countFrom_succ_two pieceA pieceB pieceE 6 (by decide)

/-- Table A4, Row 4: Connected orderings starting $a \prec d \prec b \prec \cdots$
($2 \times 2 = 4$). -/
theorem cornerStart_connected_db :
    countFrom pieceA (fun π ↦ IsSuccessiveOrdering puzzle3x2Graph π ∧
      π 1 = pieceD ∧ π 2 = pieceB) = 4 :=
  countFrom_succ_two pieceA pieceD pieceB 4 (by decide)

/-- Table A4, Row 5: Connected orderings starting $a \prec d \prec e \prec \cdots$
($2 \times 2 = 4$). -/
theorem cornerStart_connected_de :
    countFrom pieceA (fun π ↦ IsSuccessiveOrdering puzzle3x2Graph π ∧
      π 1 = pieceD ∧ π 2 = pieceE) = 4 :=
  countFrom_succ_two pieceA pieceD pieceE 4 (by decide)

/-- Section A.3 & Section 2.1 (Corner start): $6 + 4 + 6 + 4 + 4 = 24$ connected sequences from
$a$. -/
theorem cornerStart_zeroBad_count :
    countFrom pieceA (fun π ↦ (badVertices puzzle3x2Graph π).card = 0) = 24 :=
  countFrom_badCard pieceA 0 24 (by decide)

/-- Section A.3 (Middle start, 2nd piece $a$): $16$ connected orderings starting $b \prec a$. -/
theorem middleStart_connected_a :
    countFrom pieceB (fun π ↦ IsSuccessiveOrdering puzzle3x2Graph π ∧ π 1 = pieceA) = 16 :=
  countFrom_succ_one pieceB pieceA 16 (by decide)

/-- Section A.3 (Middle start, 2nd piece $c$): $16$ connected orderings starting $b \prec c$. -/
theorem middleStart_connected_c :
    countFrom pieceB (fun π ↦ IsSuccessiveOrdering puzzle3x2Graph π ∧ π 1 = pieceC) = 16 :=
  countFrom_succ_one pieceB pieceC 16 (by decide)

/-- Section A.3 (Middle start, 2nd piece $e$): $24$ connected orderings starting $b \prec e$. -/
theorem middleStart_connected_e :
    countFrom pieceB (fun π ↦ IsSuccessiveOrdering puzzle3x2Graph π ∧ π 1 = pieceE) = 24 :=
  countFrom_succ_one pieceB pieceE 24 (by decide)

/-- Section A.3 & Section 2.1 (Middle start): $16 + 16 + 24 = 56$ connected sequences from $b$. -/
theorem middleStart_zeroBad_count :
    countFrom pieceB (fun π ↦ (badVertices puzzle3x2Graph π).card = 0) = 56 :=
  countFrom_badCard pieceB 0 56 (by decide)

/-- Section A.3 & Section 2.1: $A_0(G) = 4 \cdot 24 + 2 \cdot 56 = 96 + 112 = 208$. -/
theorem multiComponentCount_puzzle3x2_zero : multiComponentCount puzzle3x2Graph 0 = 208 := by
  rw [multiComponentCount_puzzle3x2_eq_symmetry, cornerStart_zeroBad_count,
    middleStart_zeroBad_count]

/-- Section 2.1: The single-seed connected assembly count is $\sigma(G) = 208$. -/
theorem sigma_puzzle3x2 : sigma puzzle3x2Graph = 208 := by
  rw [← multiComponentCount_zero_eq_sigma, multiComponentCount_puzzle3x2_zero]

/-- Section 2.3 & Supplementary Material summary: $208 + 424 + 88 = 720 = 6!$. -/
theorem partition_puzzle3x2_counts :
    multiComponentCount puzzle3x2Graph 0 +
      multiComponentCount puzzle3x2Graph 1 +
      multiComponentCount puzzle3x2Graph 2 = 720 := by
  rw [multiComponentCount_puzzle3x2_zero, multiComponentCount_puzzle3x2_one,
    multiComponentCount_puzzle3x2_two]

end SupplementaryMaterial

section MultiSeedThreeSeeds

private theorem isMultiSeedConnected_map_iso (iso : puzzle3x2Graph ≃g puzzle3x2Graph)
    (S : Finset (Fin 3 × Fin 2)) (π : VertexOrdering (Fin 3 × Fin 2)) :
    IsMultiSeedConnected puzzle3x2Graph (S.image iso) (conjOrdering iso π) ↔
      IsMultiSeedConnected puzzle3x2Graph S π := by
  have hcard : (S.image iso).card = S.card := Finset.card_image_of_injective S iso.injective
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (h1 i (hcard.symm ▸ hi))
      rwa [← iso.injective heq]
    · obtain ⟨w, hadj, hlt⟩ := h2 i (hcard.symm ▸ hi)
      have hadj' : puzzle3x2Graph.Adj (iso (π i)) w := hadj
      refine ⟨iso.symm w, iso.map_rel_iff.mp (by rw [iso.apply_symm_apply]; exact hadj'), ?_⟩
      simpa [conjOrdering_symm_apply] using hlt
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi ↦ Finset.mem_image_of_mem iso (h1 i (hcard ▸ hi)), fun i hi ↦ ?_⟩
    obtain ⟨u, hadj, hlt⟩ := h2 i (hcard ▸ hi)
    refine ⟨iso u, iso.map_rel_iff.mpr hadj, ?_⟩
    simpa [conjOrdering_symm_apply] using hlt

private theorem tau_puzzle3x2_def (S : Finset (Fin 3 × Fin 2)) :
    tau puzzle3x2Graph S =
      let _ := Classical.decEq (Fin 3 × Fin 2)
      let _ := Classical.propDecidable
      let _ : Fintype (VertexOrdering (Fin 3 × Fin 2)) := Equiv.instFintype
      (Finset.univ.filter (IsMultiSeedConnected puzzle3x2Graph S)).card := rfl

private theorem tau_image_iso (iso : puzzle3x2Graph ≃g puzzle3x2Graph)
    (S : Finset (Fin 3 × Fin 2)) :
    tau puzzle3x2Graph (S.image iso) = tau puzzle3x2Graph S := by
  rw [tau_puzzle3x2_def, tau_puzzle3x2_def]
  refine (Finset.card_bij (fun π _ ↦ conjOrdering iso π) ?_ ?_ ?_).symm
  · intro π hπ; simp only [mem_filter, mem_univ, true_and] at hπ ⊢
    exact (isMultiSeedConnected_map_iso iso S π).mpr hπ
  · intro π₁ _ π₂ _ h; refine Equiv.ext fun i ↦ iso.injective (Equiv.congr_fun h i)
  · intro π' hπ'; simp only [mem_filter, mem_univ, true_and] at hπ'
    refine ⟨conjOrdering iso.symm π', ?_, Equiv.ext fun i ↦ by simp [conjOrdering_apply]⟩
    simp only [mem_filter, mem_univ, true_and]
    have himg : (S.image iso).image iso.symm = S := by
      ext v; simp only [Finset.mem_image]; constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
      · intro hv; exact ⟨iso v, ⟨v, hv, rfl⟩, iso.symm_apply_apply v⟩
    have hback := (isMultiSeedConnected_map_iso iso.symm (S.image iso) π').mpr hπ'
    simpa only [himg] using hback

private def isACE (v : Fin 3 × Fin 2) : Bool := v == pieceA || v == pieceC || v == pieceE

private theorem isACE_eq_true_iff (v : Fin 3 × Fin 2) :
    isACE v = true ↔ v ∈ ({pieceA, pieceC, pieceE} : Finset (Fin 3 × Fin 2)) := by
  revert v; decide

private def isThreeSeedACEListBool (v₀ : Fin 3 × Fin 2) (l : List (Fin 5)) : Bool :=
  isACE v₀ && isACE ((seqList v₀ l).getD 1 v₀) && isACE ((seqList v₀ l).getD 2 v₀)

private theorem isThreeSeedACEListBool_eq_true_iff (v₀ : Fin 3 × Fin 2) (l : List (Fin 5))
    (hl : l ∈ permsOf5) :
    isThreeSeedACEListBool v₀ l = true ↔
      IsMultiSeedConnected puzzle3x2Graph {pieceA, pieceC, pieceE} (listToOrdering v₀ l hl) := by
  let S : Finset (Fin 3 × Fin 2) := {pieceA, pieceC, pieceE}
  have hcard : S.card = 3 := rfl
  have hv0 : (0 : Fin (Fintype.card (Fin 3 × Fin 2))).1 = 0 := rfl
  have hv1 : (1 : Fin (Fintype.card (Fin 3 × Fin 2))).1 = 1 := rfl
  have hv2 : (2 : Fin (Fintype.card (Fin 3 × Fin 2))).1 = 2 := rfl
  constructor
  · intro h; simp only [isThreeSeedACEListBool, Bool.and_eq_true, isACE_eq_true_iff] at h
    rcases h with ⟨⟨h0, h1⟩, h2⟩
    have hp0 : listToOrdering v₀ l hl 0 ∈ S := h0
    have hp1 : listToOrdering v₀ l hl 1 ∈ S := h1
    have hp2 : listToOrdering v₀ l hl 2 ∈ S := h2
    have hprefEq : ({listToOrdering v₀ l hl 0, listToOrdering v₀ l hl 1,
        listToOrdering v₀ l hl 2} : Finset (Fin 3 × Fin 2)) = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> first | exact hp0 | exact hp1 | exact hp2
      · rw [hcard]; repeat rw [Finset.card_insert_of_notMem]
        · rfl
        · simp only [mem_singleton]
          exact fun heq ↦
            absurd (congrArg Fin.val ((listToOrdering v₀ l hl).injective heq)) (by decide)
        · simp only [mem_insert, mem_singleton]; rintro (heq | heq) <;>
            exact absurd (congrArg Fin.val ((listToOrdering v₀ l hl).injective heq)) (by decide)
    refine ⟨?_, ?_⟩
    · intro i hi; rw [hcard] at hi
      have hmem : listToOrdering v₀ l hl i ∈ ({listToOrdering v₀ l hl 0,
          listToOrdering v₀ l hl 1, listToOrdering v₀ l hl 2} : Finset _) := by
        simp only [mem_insert, mem_singleton]; rcases i with ⟨_ | _ | _ | k, hik⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · dsimp at hi; omega
      rwa [hprefEq] at hmem
    · intro i hi; rw [hcard] at hi
      have hnotS : listToOrdering v₀ l hl i ∉ S := by
        rw [← hprefEq]; simp only [mem_insert, mem_singleton]; rintro (heq | heq | heq)
        · have hfin := congrArg Fin.val ((listToOrdering v₀ l hl).injective heq)
          rw [hv0] at hfin; omega
        · have hfin := congrArg Fin.val ((listToOrdering v₀ l hl).injective heq)
          rw [hv1] at hfin; omega
        · have hfin := congrArg Fin.val ((listToOrdering v₀ l hl).injective heq)
          rw [hv2] at hfin; omega
      have hadjS : ∀ v : Fin 3 × Fin 2, v ∉ S → ∃ u ∈ S, puzzle3x2Graph.Adj v u := by decide
      obtain ⟨u, huS, hadj⟩ := hadjS (listToOrdering v₀ l hl i) hnotS
      rw [← hprefEq] at huS; simp only [mem_insert, mem_singleton] at huS; refine ⟨u, hadj, ?_⟩
      rcases huS with hu0 | hu1 | hu2
      · rw [hu0, (listToOrdering v₀ l hl).symm_apply_apply, Fin.lt_def, hv0]; omega
      · rw [hu1, (listToOrdering v₀ l hl).symm_apply_apply, Fin.lt_def, hv1]; omega
      · rw [hu2, (listToOrdering v₀ l hl).symm_apply_apply, Fin.lt_def, hv2]; omega
  · rintro ⟨h1, _⟩; simp only [isThreeSeedACEListBool, Bool.and_eq_true, isACE_eq_true_iff]
    exact ⟨⟨h1 0 (by rw [hcard]; decide), h1 1 (by rw [hcard]; decide)⟩,
      h1 2 (by rw [hcard]; decide)⟩

/-- Section 2.2 & Section 4.2.1: $\tau(G, \{a, c, e\}) = 3! \times 3! = 36$. -/
theorem tau_puzzle3x2_ace : tau puzzle3x2Graph {pieceA, pieceC, pieceE} = 36 := by
  rw [tau_puzzle3x2_def, sum_countFrom, sum_over_pieces]
  rw [countFrom_check pieceA _ (isThreeSeedACEListBool pieceA)
      (isThreeSeedACEListBool_eq_true_iff pieceA) 12 (by decide),
    countFrom_check pieceB _ (isThreeSeedACEListBool pieceB)
      (isThreeSeedACEListBool_eq_true_iff pieceB) 0 (by decide),
    countFrom_check pieceC _ (isThreeSeedACEListBool pieceC)
      (isThreeSeedACEListBool_eq_true_iff pieceC) 12 (by decide),
    countFrom_check pieceD _ (isThreeSeedACEListBool pieceD)
      (isThreeSeedACEListBool_eq_true_iff pieceD) 0 (by decide),
    countFrom_check pieceE _ (isThreeSeedACEListBool pieceE)
      (isThreeSeedACEListBool_eq_true_iff pieceE) 12 (by decide),
    countFrom_check pieceF _ (isThreeSeedACEListBool pieceF)
      (isThreeSeedACEListBool_eq_true_iff pieceF) 0 (by decide)]

/-- Section 2.2 & Section 4.2.1: By vertical reflection symmetry, $\tau(G, \{b, d, f\}) = 36$. -/
theorem tau_puzzle3x2_bdf : tau puzzle3x2Graph {pieceB, pieceD, pieceF} = 36 := by
  have himg : ({pieceA, pieceC, pieceE} : Finset (Fin 3 × Fin 2)).image vertRefl =
      {pieceB, pieceD, pieceF} := by decide
  rw [← himg, tau_image_iso vertRefl, tau_puzzle3x2_ace]

/-- Section 2.2 & Section 4.2.1: Total three-seed connected assembly sequences is $36 + 36 = 72$. -/
theorem total_threeSeed_puzzle3x2 :
    tau puzzle3x2Graph {pieceA, pieceC, pieceE} +
      tau puzzle3x2Graph {pieceB, pieceD, pieceF} = 72 := by
  rw [tau_puzzle3x2_ace, tau_puzzle3x2_bdf]

end MultiSeedThreeSeeds

end Papers.arxiv_2607_11923

end
