module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Duchêne, Valentin Gledel, Miloš
   Stojaković, "Positional s-of-k games", arXiv:2603.05007 (v1),
   https://arxiv.org/abs/2603.05007v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_05007.Basic
public import Papers.arxiv_2603_05007.GameMaps
public import Papers.arxiv_2603_05007.HexagonalGrid
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6.3: Hexagonal Grid at $s = 4$ Non-Pairing Bound (Theorem 19) & Corollary 17

This module formalizes Theorem 19 and Corollary 17 from Section 6 of Duchêne, Gledel, and
Stojaković,
*"Positional $s$-of-$k$ games"* (`arXiv:2603.05007v1`):
$n / 6 \le \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 4)$ and, by Maker–Breaker duality
(`obs_one_exact_duality`), $\mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 3) \le 5 n / 6$.

The proof follows Figures 20–21 verbatim by combining:
1. The canonical $2 \times 2$ interior subgame `hexClusterIntGame` ($8$ interior vertices, $4$
   cropped hexagons of size $4$, threshold $3$), for which Maker wins as second player
   (`hexClusterIntGame_scoreBreakerFirst_ge_one`) via the $2 > 1$, $3 > 2$, $4 > 3$ candidate-set
   strategy of Figure 21.
2. The shared-pairs + disjoint-interior superadditivity combinator
   `PositionalGame.le_scoreBreakerFirst_of_sharedPairs_and_disjointSubgames`, instantiated along the
   $L_6 = \mathbb{Z}(0, 3) + \mathbb{Z}(2, -1)$ tiling of Figure 20 on both the toroidal hexagonal
   grid `toroidalHexagonalGridGame (6 * A) (3 * B)` (exact with zero boundary error) and the finite
   planar hexagonal grid `hexagonalGridGame R C` (up to $4 (R + C)$ boundary loss, together with the
   asymptotic corollary). All proofs use standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_05007.hexClusterIntBoard`, `Papers.arxiv_2603_05007.hexClusterIntSets`,
  `Papers.arxiv_2603_05007.hexClusterIntGame`
- `Papers.arxiv_2603_05007.hexClusterIntGame_scoreBreakerFirst_ge_one`
- `Papers.arxiv_2603_05007.thm_hex_s4_maker_torus`,
  `Papers.arxiv_2603_05007.cor_hex_s3_upper_torus`
- `Papers.arxiv_2603_05007.thm_hex_s4_maker_planar`,
  `Papers.arxiv_2603_05007.cor_hex_s3_upper_planar`,
  `Papers.arxiv_2603_05007.thm_hex_s4_s3_planar_asymp`

## Source correspondence

- `main_journal.tex`, Section 6.2 (lines 858–862, Corollary 17) and Section 6.3 (lines 928–958,
  Theorem 19, Figures 20–21).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

/-! ## Part 1: Canonical $2 \times 2$ Interior Subgame (`hexClusterIntGame`) -/

section ClusterInteriorGame

/-- The $8$-vertex interior board of a $2 \times 2$ hexagonal cluster after removing the $4$
boundary red pairs. -/
def hexClusterIntBoard : Finset (ℤ × ℤ) :=
  {(-1, 1), (0, 1), (1, 0), (1, 1), (2, 1), (2, 2), (3, 1), (4, 1)}

/-- Definitional unfolding of `hexClusterIntBoard`. -/
lemma hexClusterIntBoard_def :
    hexClusterIntBoard =
      {(-1, 1), (0, 1), (1, 0), (1, 1), (2, 1), (2, 2), (3, 1), (4, 1)} := by rfl

@[simp]
lemma mem_hexClusterIntBoard {v : ℤ × ℤ} :
    v ∈ hexClusterIntBoard ↔
      v = (-1, 1) ∨ v = (0, 1) ∨ v = (1, 0) ∨ v = (1, 1) ∨
      v = (2, 1) ∨ v = (2, 2) ∨ v = (3, 1) ∨ v = (4, 1) := by
  simp [hexClusterIntBoard]

/-- The $4$ cropped winning sets of the $2 \times 2$ cluster interior subgame: intersections of
`unitHexagon r c` ($(r, c) \in \{0, 1\}^2$) with `hexClusterIntBoard`. -/
def hexClusterIntSets : Finset (Finset (ℤ × ℤ)) :=
  {{(0, 1), (1, 0), (1, 1), (2, 1)},
   {(1, 0), (2, 1), (3, 1), (4, 1)},
   {(-1, 1), (0, 1), (1, 1), (2, 2)},
   {(1, 1), (2, 1), (2, 2), (3, 1)}}

/-- Definitional unfolding of `hexClusterIntSets`. -/
lemma hexClusterIntSets_def :
    hexClusterIntSets =
      {{(0, 1), (1, 0), (1, 1), (2, 1)},
       {(1, 0), (2, 1), (3, 1), (4, 1)},
       {(-1, 1), (0, 1), (1, 1), (2, 2)},
       {(1, 1), (2, 1), (2, 2), (3, 1)}} := by rfl

/-- The canonical $8$-vertex, $4$-edge interior subgame on a $2 \times 2$ hexagonal cluster. -/
def hexClusterIntGame : PositionalGame (ℤ × ℤ) where
  board := hexClusterIntBoard
  winningSets := hexClusterIntSets
  winningSets_subset_board e he := by
    simp only [hexClusterIntSets, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

@[simp]
lemma hexClusterIntGame_board : hexClusterIntGame.board = hexClusterIntBoard := by rfl

@[simp]
lemma hexClusterIntGame_winningSets :
    hexClusterIntGame.winningSets = hexClusterIntSets := by rfl

private lemma terminalScore_le_scoreFrom_pair {V : Type*} [DecidableEq V]
    (G : PositionalGame V) (s : ℕ) :
    ∀ (n : ℕ) (rem M : Finset V), rem.card = n →
      G.terminalScore s M ≤ G.makerScoreFrom s rem M ∧
      G.terminalScore s M ≤ G.breakerScoreFrom s rem M
  | 0, rem, M, hk => by
    have hEmp : rem = ∅ := Finset.card_eq_zero.mp hk
    subst hEmp
    simp
  | n + 1, rem, M, hk => by
    have hne : rem.Nonempty := Finset.card_pos.mp (by omega)
    have hStep : ∀ v ∈ rem, (rem.erase v).card = n := fun v hv ↦ by
      have := Finset.card_erase_add_one hv; omega
    constructor
    · obtain ⟨v, hv⟩ := hne
      exact (G.terminalScore_mono s (Finset.subset_insert v M)).trans
        (((terminalScore_le_scoreFrom_pair G s n (rem.erase v) (insert v M)
            (hStep v hv)).2).trans
          (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hv M))
    · rw [G.breakerScoreFrom_of_nonempty s hne M]
      exact Finset.le_inf' hne _ fun v hv ↦
        (terminalScore_le_scoreFrom_pair G s n (rem.erase v) M (hStep v hv)).1

private lemma terminalScore_le_breakerScoreFrom {V : Type*} [DecidableEq V]
    (G : PositionalGame V) (s : ℕ) (rem M : Finset V) :
    G.terminalScore s M ≤ G.breakerScoreFrom s rem M :=
  (terminalScore_le_scoreFrom_pair G s rem.card rem M rfl).2

private lemma one_le_breakerScoreFrom_of_cand {V : Type*} [DecidableEq V]
    (G : PositionalGame V) (s : ℕ) {rem M C : Finset V}
    (hCSub : C ⊆ rem) (hCCard : 2 ≤ C.card)
    (hScore : ∀ x ∈ C, 1 ≤ G.terminalScore s (insert x M)) :
    1 ≤ G.breakerScoreFrom s rem M := by
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hne : rem.Nonempty := hCne.mono hCSub
  rw [G.breakerScoreFrom_of_nonempty s hne M]
  refine Finset.le_inf' hne _ fun b _ ↦ ?_
  have hErCard : 1 ≤ (C.erase b).card := by
    have := Finset.pred_card_le_card_erase (s := C) (a := b); omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (C.erase b).card)
  have hxC : x ∈ C := Finset.mem_of_mem_erase hx
  have hxb : x ≠ b := Finset.ne_of_mem_erase hx
  have hxRem : x ∈ rem.erase b := Finset.mem_erase.mpr ⟨hxb, hCSub hxC⟩
  exact (hScore x hxC).trans
    ((terminalScore_le_breakerScoreFrom G s ((rem.erase b).erase x) (insert x M)).trans
      (G.breakerScoreFrom_erase_insert_le_makerScoreFrom s hxRem M))

private def clusterCand2 : Finset (ℤ × ℤ) := {(1, 1), (2, 1)}

private def clusterCand3 (m₁ : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  if m₁ = (1, 1) then {(0, 1), (2, 1), (2, 2)}
  else {(1, 1), (1, 0), (3, 1)}

private def clusterCand4 (m₁ m₂ : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  if m₁ = (1, 1) then
    if m₂ = (0, 1) then {(-1, 1), (1, 0), (2, 1), (2, 2)}
    else if m₂ = (2, 1) then {(0, 1), (1, 0), (2, 2), (3, 1)}
    else {(-1, 1), (0, 1), (2, 1), (3, 1)}
  else
    if m₂ = (1, 1) then {(0, 1), (1, 0), (2, 2), (3, 1)}
    else if m₂ = (1, 0) then {(0, 1), (1, 1), (3, 1), (4, 1)}
    else {(1, 0), (1, 1), (2, 2), (4, 1)}

private lemma clusterCand_specs :
    clusterCand2 ⊆ hexClusterIntBoard ∧ 2 ≤ clusterCand2.card ∧
    (∀ m₁ ∈ clusterCand2,
      clusterCand3 m₁ ⊆ hexClusterIntBoard ∧ m₁ ∉ clusterCand3 m₁ ∧
      3 ≤ (clusterCand3 m₁).card ∧
      ∀ m₂ ∈ clusterCand3 m₁,
        clusterCand4 m₁ m₂ ⊆ hexClusterIntBoard ∧
        m₁ ∉ clusterCand4 m₁ m₂ ∧ m₂ ∉ clusterCand4 m₁ m₂ ∧
        4 ≤ (clusterCand4 m₁ m₂).card ∧
        ∀ x ∈ clusterCand4 m₁ m₂,
          ∃ e ∈ hexClusterIntSets, 3 ≤ (e ∩ {x, m₂, m₁}).card) := by
  decide

/-- Maker guarantees at least $1$ scored cropped hexagon (at threshold $3$) as second player on
the $2 \times 2$ interior subgame `hexClusterIntGame` (Figure 21). -/
theorem hexClusterIntGame_scoreBreakerFirst_ge_one :
    1 ≤ hexClusterIntGame.scoreBreakerFirst 3 := by
  have hSpec := clusterCand_specs
  rw [PositionalGame.scoreBreakerFirst_def, hexClusterIntGame_board]
  have hBne : hexClusterIntBoard.Nonempty := ⟨(1, 1), by simp⟩
  rw [hexClusterIntGame.breakerScoreFrom_of_nonempty 3 hBne ∅]
  refine Finset.le_inf' hBne _ fun b₁ _ ↦ ?_
  have hC2Er : 1 ≤ (clusterCand2.erase b₁).card := by
    have := Finset.pred_card_le_card_erase (s := clusterCand2) (a := b₁); omega
  obtain ⟨m₁, hm₁Er⟩ := Finset.card_pos.mp (by omega : 0 < (clusterCand2.erase b₁).card)
  have hm₁C2 : m₁ ∈ clusterCand2 := Finset.mem_of_mem_erase hm₁Er
  have hm₁b₁ : m₁ ≠ b₁ := Finset.ne_of_mem_erase hm₁Er
  have hm₁Rem : m₁ ∈ hexClusterIntBoard.erase b₁ :=
    Finset.mem_erase.mpr ⟨hm₁b₁, hSpec.1 hm₁C2⟩
  refine le_trans ?_
    (hexClusterIntGame.breakerScoreFrom_erase_insert_le_makerScoreFrom 3 hm₁Rem ∅)
  obtain ⟨hC3Sub, hm₁NotC3, hC3Card, hC3All⟩ := hSpec.2.2 m₁ hm₁C2
  let rem₁ := (hexClusterIntBoard.erase b₁).erase m₁
  have hC3Er1 : 2 ≤ (clusterCand3 m₁ |>.erase b₁).card := by
    have := Finset.pred_card_le_card_erase (s := clusterCand3 m₁) (a := b₁); omega
  have hRem₁Ne : rem₁.Nonempty := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (clusterCand3 m₁ |>.erase b₁).card)
    have hwC3 := Finset.mem_of_mem_erase hw
    exact ⟨w, Finset.mem_erase.mpr ⟨fun hEq ↦ hm₁NotC3 (hEq ▸ hwC3),
      Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hw, hC3Sub hwC3⟩⟩⟩
  change 1 ≤ hexClusterIntGame.breakerScoreFrom 3 rem₁ {m₁}
  rw [hexClusterIntGame.breakerScoreFrom_of_nonempty 3 hRem₁Ne {m₁}]
  refine Finset.le_inf' hRem₁Ne _ fun b₂ _ ↦ ?_
  have hC3Er2 : 1 ≤ ((clusterCand3 m₁ |>.erase b₁).erase b₂).card := by
    have := Finset.pred_card_le_card_erase (s := (clusterCand3 m₁).erase b₁) (a := b₂); omega
  obtain ⟨m₂, hm₂Er2⟩ :=
    Finset.card_pos.mp (by omega : 0 < ((clusterCand3 m₁ |>.erase b₁).erase b₂).card)
  have hm₂b₂ : m₂ ≠ b₂ := Finset.ne_of_mem_erase hm₂Er2
  have hm₂Er1 : m₂ ∈ (clusterCand3 m₁).erase b₁ := Finset.mem_of_mem_erase hm₂Er2
  have hm₂b₁ : m₂ ≠ b₁ := Finset.ne_of_mem_erase hm₂Er1
  have hm₂C3 : m₂ ∈ clusterCand3 m₁ := Finset.mem_of_mem_erase hm₂Er1
  have hm₂m₁ : m₂ ≠ m₁ := fun hEq ↦ hm₁NotC3 (hEq ▸ hm₂C3)
  have hm₂Rem : m₂ ∈ rem₁.erase b₂ :=
    Finset.mem_erase.mpr ⟨hm₂b₂, Finset.mem_erase.mpr ⟨hm₂m₁,
      Finset.mem_erase.mpr ⟨hm₂b₁, hC3Sub hm₂C3⟩⟩⟩
  refine le_trans ?_
    (hexClusterIntGame.breakerScoreFrom_erase_insert_le_makerScoreFrom 3 hm₂Rem {m₁})
  obtain ⟨hC4Sub, hm₁NotC4, hm₂NotC4, hC4Card, hC4Score⟩ := hC3All m₂ hm₂C3
  let C := ((clusterCand4 m₁ m₂).erase b₁).erase b₂
  have hCCard : 2 ≤ C.card := by
    have h1 := Finset.pred_card_le_card_erase (s := clusterCand4 m₁ m₂) (a := b₁)
    have h2 := Finset.pred_card_le_card_erase (s := (clusterCand4 m₁ m₂).erase b₁) (a := b₂)
    dsimp only [C]; omega
  have hCSub : C ⊆ (rem₁.erase b₂).erase m₂ := by
    intro x hx
    have hxb₂ : x ≠ b₂ := Finset.ne_of_mem_erase hx
    have hx1 : x ∈ (clusterCand4 m₁ m₂).erase b₁ := Finset.mem_of_mem_erase hx
    have hxb₁ : x ≠ b₁ := Finset.ne_of_mem_erase hx1
    have hx4 : x ∈ clusterCand4 m₁ m₂ := Finset.mem_of_mem_erase hx1
    have hxm₂ : x ≠ m₂ := fun hEq ↦ hm₂NotC4 (hEq ▸ hx4)
    have hxm₁ : x ≠ m₁ := fun hEq ↦ hm₁NotC4 (hEq ▸ hx4)
    exact Finset.mem_erase.mpr ⟨hxm₂, Finset.mem_erase.mpr ⟨hxb₂,
      Finset.mem_erase.mpr ⟨hxm₁, Finset.mem_erase.mpr ⟨hxb₁, hC4Sub hx4⟩⟩⟩⟩
  refine one_le_breakerScoreFrom_of_cand hexClusterIntGame 3 hCSub hCCard fun x hx ↦ ?_
  have hx4 : x ∈ clusterCand4 m₁ m₂ :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  obtain ⟨e, he, hCard3⟩ := hC4Score x hx4
  rw [PositionalGame.terminalScore_def]
  exact Finset.card_pos.mpr ⟨e, PositionalGame.mem_goodWinningSets.mpr ⟨he, hCard3⟩⟩

/-! ### Offsets, Cropped Hexagons, Red Boundary Pairs, and Subtype Transport -/

private def hexClusterOffsets : Finset (ℤ × ℤ) := {(0, 0), (0, 1), (1, 0), (1, 1)}

private def hexIntSet (d : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  if d = (0, 0) then {(0, 1), (1, 0), (1, 1), (2, 1)}
  else if d = (0, 1) then {(1, 0), (2, 1), (3, 1), (4, 1)}
  else if d = (1, 0) then {(-1, 1), (0, 1), (1, 1), (2, 2)}
  else {(1, 1), (2, 1), (2, 2), (3, 1)}

private def hexRedRoot (d : ℤ × ℤ) : ℤ × ℤ :=
  if d = (0, 0) then (-1, 0)
  else if d = (0, 1) then (2, 0)
  else if d = (1, 0) then (0, 2)
  else (3, 2)

private def hexRedPair (d : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {hexRedRoot d, ((hexRedRoot d).1 + 1, (hexRedRoot d).2)}

private lemma hexClusterIntBoard_bounds :
    ∀ u ∈ hexClusterIntBoard,
      -1 ≤ u.1 ∧ u.1 ≤ 4 ∧ 0 ≤ u.2 ∧ u.2 ≤ 2 ∧
      (u.2 % 2 = 0 → (u.1 + u.2) % 6 = 1 ∨ (u.1 + u.2) % 6 = 4) := by
  decide

private lemma hexClusterIntBoard_even_cases {u : ℤ × ℤ} (hu : u ∈ hexClusterIntBoard) :
    (u.2 % 2 = 1 → u.2 = 1) ∧
    (u.2 % 2 = 0 → u = (1, 0) ∨ u = (2, 2)) := by
  simp only [mem_hexClusterIntBoard] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma hexClusterOffsets_props :
    hexClusterOffsets.image hexIntSet = hexClusterIntSets ∧
    (∀ d ∈ hexClusterOffsets, hexIntSet d ⊆ hexClusterIntBoard) ∧
    (∀ d ∈ hexClusterOffsets, hexIntSet d ⊆ unitHexagon d.1 d.2) ∧
    (∀ d ∈ hexClusterOffsets, hexRedPair d ⊆ unitHexagon d.1 d.2) ∧
    (∀ d ∈ hexClusterOffsets, (hexRedRoot d).2 % 2 = 0 ∧
      (((hexRedRoot d).1 + (hexRedRoot d).2) % 6 = 2 ∨
       ((hexRedRoot d).1 + (hexRedRoot d).2) % 6 = 5)) ∧
    (∀ u ∈ hexClusterIntBoard, ∃ d ∈ hexClusterOffsets, u ∈ unitHexagon d.1 d.2) := by
  decide

private def clusterRow (a : ℕ) : ℤ := 2 * (a : ℤ)

private def clusterCol (a b : ℕ) : ℤ :=
  3 * (b : ℤ) + (((3 - a % 3) % 3 : ℕ) : ℤ)

private lemma clusterShift_mod (a b : ℕ) :
    clusterRow a % 2 = 0 ∧ (2 * clusterCol a b + clusterRow a) % 6 = 0 := by
  dsimp only [clusterRow, clusterCol]
  omega

/-- Subtype version of `hexClusterIntGame` on `{u // u ∈ hexClusterIntBoard}`, allowing embedding
into finite toroidal boards where `torusHexProj` is injective on `hexClusterIntBoard`. -/
private def hexClusterIntSub (d : ℤ × ℤ) : Finset {u // u ∈ hexClusterIntBoard} :=
  hexClusterIntBoard.attach.filter (fun u ↦ u.1 ∈ hexIntSet d)

private def hexClusterIntGameSub : PositionalGame {u // u ∈ hexClusterIntBoard} where
  board := hexClusterIntBoard.attach
  winningSets := hexClusterOffsets.image hexClusterIntSub
  winningSets_subset_board e he := by
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.filter_subset _ _

private lemma hexClusterIntSub_map_subtype (d : ℤ × ℤ) (hd : d ∈ hexClusterOffsets) :
    (hexClusterIntSub d).map (Function.Embedding.subtype _) = hexIntSet d := by
  ext v
  simp only [hexClusterIntSub, Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
    Function.Embedding.coe_subtype, true_and, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨hexClusterOffsets_props.2.1 d hd hv, hv⟩⟩

private lemma hexClusterIntGameSub_scoreBreakerFirst_ge_one :
    1 ≤ hexClusterIntGameSub.scoreBreakerFirst 3 := by
  have hMapEq : hexClusterIntGameSub.map (Function.Embedding.subtype _) = hexClusterIntGame := by
    have hB : (hexClusterIntGameSub.map (Function.Embedding.subtype _)).board =
        hexClusterIntGame.board := by
      rw [PositionalGame.map_board, hexClusterIntGame_board]
      exact Finset.attach_map_val
    have hW : (hexClusterIntGameSub.map (Function.Embedding.subtype _)).winningSets =
        hexClusterIntGame.winningSets := by
      rw [PositionalGame.map_winningSets, hexClusterIntGame_winningSets,
        ← hexClusterOffsets_props.1]
      dsimp only [hexClusterIntGameSub]
      ext e
      simp only [Finset.mem_map, Finset.mem_image, PositionalGame.finsetEmb_apply]
      constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact ⟨d, hd, (hexClusterIntSub_map_subtype d hd).symm⟩
      · rintro ⟨d, hd, rfl⟩
        exact ⟨hexClusterIntSub d, ⟨d, hd, rfl⟩, hexClusterIntSub_map_subtype d hd⟩
    cases h1 : hexClusterIntGameSub.map (Function.Embedding.subtype _)
    cases h2 : hexClusterIntGame
    rw [h1, h2] at hB hW
    dsimp only at hB hW
    subst hB; subst hW; rfl
  rw [← hexClusterIntGameSub.scoreBreakerFirst_map (Function.Embedding.subtype _) 3, hMapEq]
  exact hexClusterIntGame_scoreBreakerFirst_ge_one

end ClusterInteriorGame

/-! ## Part 2: Toroidal Theorem 19 & Corollary 17 (`toroidalHexagonalGridGame (6 * A) (3 * B)`) -/

section ToroidalTheorem19

private lemma torusHexProj_mod_invariants {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (p : ℤ × ℤ) :
    let v := torusHexProj (6 * A) (3 * B) p
    (v.2.val : ℤ) % 2 = p.2 % 2 ∧
    ((v.1.val : ℤ) + (v.2.val : ℤ)) % 6 = (p.1 + p.2) % 6 := by
  dsimp only
  rw [torusHexProj_def]
  have hX := hexZModIntCastVal (N := 2 * (3 * B)) (by omega) p.1
  have hY := hexZModIntCastVal (N := 6 * A) (by omega) p.2
  rw [hX, hY]
  have hDivX := Int.mul_ediv_add_emod p.1 ((2 * (3 * B) : ℕ) : ℤ)
  have hDivY := Int.mul_ediv_add_emod p.2 ((6 * A : ℕ) : ℤ)
  have hX6 : p.1 % ((2 * (3 * B) : ℕ) : ℤ) % 6 = p.1 % 6 := by
    have : p.1 = 6 * ((B : ℤ) * (p.1 / ((2 * (3 * B) : ℕ) : ℤ))) +
        p.1 % ((2 * (3 * B) : ℕ) : ℤ) := by
      push_cast at hDivX ⊢; linarith
    omega
  have hY6 : p.2 % ((6 * A : ℕ) : ℤ) % 6 = p.2 % 6 := by
    have : p.2 = 6 * ((A : ℤ) * (p.2 / ((6 * A : ℕ) : ℤ))) +
        p.2 % ((6 * A : ℕ) : ℤ) := by
      push_cast at hDivY ⊢; linarith
    omega
  constructor <;> omega

private lemma torusZMod_add_one_mod_six {B : ℕ} (hB : 1 ≤ B) (x : ZMod (2 * (3 * B))) :
    ((x + 1).val : ℤ) % 6 = ((x.val : ℤ) + 1) % 6 := by
  have : NeZero (2 * (3 * B)) := ⟨by omega⟩
  have h1 : (x + 1).val = (x.val + 1) % (2 * (3 * B)) := by
    rw [ZMod.val_add, ZMod.val_one'']
    omega
  have hDiv := Nat.div_add_mod (x.val + 1) (2 * (3 * B))
  rw [h1]
  have hEq : x.val + 1 = 6 * (B * ((x.val + 1) / (2 * (3 * B)))) +
      (x.val + 1) % (2 * (3 * B)) := by linarith
  omega

private def torusClusterEmb (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) (q : ℕ × ℕ) :
    {u // u ∈ hexClusterIntBoard} ↪ ZMod (2 * (3 * B)) × ZMod (6 * A) where
  toFun u :=
    torusHexProj (6 * A) (3 * B) (u.1.1 + 2 * clusterCol q.1 q.2, u.1.2 + clusterRow q.1)
  inj' u₁ u₂ hEq := by
    dsimp only at hEq
    rw [torusHexProj_def, torusHexProj_def, Prod.mk.injEq] at hEq
    have b₁ := hexClusterIntBoard_bounds u₁.1 u₁.2
    have b₂ := hexClusterIntBoard_bounds u₂.1 u₂.2
    have hX := hexZModAddIntInj (N := 2 * (3 * B))
      (x := ((2 * clusterCol q.1 q.2 : ℤ) : ZMod (2 * (3 * B))))
      (a := u₁.1.1) (b := u₂.1.1) (by omega)
      (by simpa [add_comm, add_left_comm, add_assoc] using hEq.1)
    have hY := hexZModAddIntInj (N := 6 * A)
      (x := ((clusterRow q.1 : ℤ) : ZMod (6 * A)))
      (a := u₁.1.2) (b := u₂.1.2) (by omega)
      (by simpa [add_comm, add_left_comm, add_assoc] using hEq.2)
    exact Subtype.ext (Prod.ext hX hY)

private lemma torusCluster_cell_inj {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ < 3 * A) (hb₁ : b₁ < B) (ha₂ : a₂ < 3 * A) (hb₂ : b₂ < B)
    {d₁ d₂ : ℤ × ℤ} (hd₁ : d₁ ∈ hexClusterOffsets) (hd₂ : d₂ ∈ hexClusterOffsets)
    (hEq : torusHexagon (6 * A) (3 * B)
        ((clusterRow a₁ + d₁.1 : ℤ) : ZMod (6 * A))
        ((clusterCol a₁ b₁ + d₁.2 : ℤ) : ZMod (3 * B)) =
      torusHexagon (6 * A) (3 * B)
        ((clusterRow a₂ + d₂.1 : ℤ) : ZMod (6 * A))
        ((clusterCol a₂ b₂ + d₂.2 : ℤ) : ZMod (3 * B))) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by
  obtain ⟨hR, hC⟩ := (torusHexagon_inj (by omega) (by omega)).mp hEq
  have hd₁B : 0 ≤ d₁.1 ∧ d₁.1 ≤ 1 ∧ 0 ≤ d₁.2 ∧ d₁.2 ≤ 1 := by
    simp only [hexClusterOffsets, Finset.mem_insert, Finset.mem_singleton] at hd₁
    rcases hd₁ with rfl | rfl | rfl | rfl <;> omega
  have hd₂B : 0 ≤ d₂.1 ∧ d₂.1 ≤ 1 ∧ 0 ≤ d₂.2 ∧ d₂.2 ≤ 1 := by
    simp only [hexClusterOffsets, Finset.mem_insert, Finset.mem_singleton] at hd₂
    rcases hd₂ with rfl | rfl | rfl | rfl <;> omega
  have hRowEq : clusterRow a₁ + d₁.1 = clusterRow a₂ + d₂.1 := by
    have hZ := hexZModAddIntInj (N := 6 * A) (x := (0 : ZMod (6 * A)))
      (a := clusterRow a₁ + d₁.1) (b := clusterRow a₂ + d₂.1)
      (by dsimp only [clusterRow]; omega) (by simpa using hR)
    exact hZ
  have ha : a₁ = a₂ := by dsimp only [clusterRow] at hRowEq; omega
  have hd1 : d₁.1 = d₂.1 := by dsimp only [clusterRow] at hRowEq; omega
  subst ha
  have hColSub : (((3 * (b₁ : ℤ) + d₁.2 : ℤ) : ZMod (3 * B))) =
      (((3 * (b₂ : ℤ) + d₂.2 : ℤ) : ZMod (3 * B))) := by
    have hT : (clusterCol a₁ b₁ + d₁.2 : ℤ) =
        (((3 - a₁ % 3) % 3 : ℕ) : ℤ) + (3 * (b₁ : ℤ) + d₁.2) := by
      dsimp only [clusterCol]; ring
    have hT2 : (clusterCol a₁ b₂ + d₂.2 : ℤ) =
        (((3 - a₁ % 3) % 3 : ℕ) : ℤ) + (3 * (b₂ : ℤ) + d₂.2) := by
      dsimp only [clusterCol]; ring
    have hC' : (((((3 - a₁ % 3) % 3 : ℕ) : ℤ) : ZMod (3 * B))) +
          (((3 * (b₁ : ℤ) + d₁.2 : ℤ) : ZMod (3 * B))) =
        (((((3 - a₁ % 3) % 3 : ℕ) : ℤ) : ZMod (3 * B))) +
          (((3 * (b₂ : ℤ) + d₂.2 : ℤ) : ZMod (3 * B))) := by
      rw [← Int.cast_add, ← Int.cast_add, ← hT, ← hT2]; exact hC
    exact add_left_cancel hC'
  have hColEq : 3 * (b₁ : ℤ) + d₁.2 = 3 * (b₂ : ℤ) + d₂.2 :=
    hexZModAddIntInj (N := 3 * B) (x := (0 : ZMod (3 * B)))
      (a := 3 * (b₁ : ℤ) + d₁.2) (b := 3 * (b₂ : ℤ) + d₂.2)
      (by omega) (by simpa using hColSub)
  exact ⟨rfl, by omega, Prod.ext hd1 (by omega)⟩

/-- **Theorem 19 on the Toroidal Hexagonal Grid**:
for all $A, B \ge 1$ on `toroidalHexagonalGridGame (6 * A) (3 * B)` ($n = 18 A B$),
$|\mathcal{F}| \le 6 \cdot \mathrm{scoreBreakerFirst}(\mathcal{G}_{\mathrm{hex}}, 4)$,
$|\mathcal{F}| \le 6 \cdot \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 4)$, and
$n / 6 \le \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 4)$ with zero boundary error. -/
theorem thm_hex_s4_maker_torus (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    (toroidalHexagonalGridGame (6 * A) (3 * B)).numWinningSets ≤
      6 * (toroidalHexagonalGridGame (6 * A) (3 * B)).scoreBreakerFirst 4 ∧
    (toroidalHexagonalGridGame (6 * A) (3 * B)).numWinningSets ≤
      6 * (toroidalHexagonalGridGame (6 * A) (3 * B)).score 4 ∧
    ((toroidalHexagonalGridGame (6 * A) (3 * B)).numWinningSets : ℝ) / 6 ≤
      ((toroidalHexagonalGridGame (6 * A) (3 * B)).score 4 : ℝ) := by
  let G := toroidalHexagonalGridGame (6 * A) (3 * B)
  let I : Finset (ℕ × ℕ) := Finset.range (3 * A) ×ˢ Finset.range B
  let emb : ℕ × ℕ → {u // u ∈ hexClusterIntBoard} ↪ ZMod (2 * (3 * B)) × ZMod (6 * A) :=
    torusClusterEmb A B hA hB
  let sub : ℕ × ℕ → PositionalGame (ZMod (2 * (3 * B)) × ZMod (6 * A)) :=
    fun q ↦ hexClusterIntGameSub.map (emb q)
  let redRoots : Finset (ZMod (2 * (3 * B)) × ZMod (6 * A)) :=
    G.board.filter fun u ↦
      u.2.val % 2 = 0 ∧ ((u.1.val + u.2.val) % 6 = 2 ∨ (u.1.val + u.2.val) % 6 = 5)
  let Q : Finset (Finset (ZMod (2 * (3 * B)) × ZMod (6 * A))) :=
    redRoots.image fun u ↦ ({u, (u.1 + 1, u.2)} : Finset _)
  have hQSub : ∀ q ∈ Q, q ⊆ G.board := fun _ _ _ _ ↦
    mem_toroidalHexagonalGridGame_board (by omega) (by omega) _
  have hQCard : ∀ q ∈ Q, q.card = 2 := by
    intro q hq
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hq
    refine Finset.card_pair fun hEq ↦ ?_
    have hX := congrArg Prod.fst hEq
    dsimp only at hX
    have hMod := torusZMod_add_one_mod_six hB u.1
    rw [← hX] at hMod
    omega
  have hQDisj : (Q : Set (Finset (ZMod (2 * (3 * B)) × ZMod (6 * A)))).PairwiseDisjoint id := by
    intro q₁ hq₁ q₂ hq₂ hNe
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₁)
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq₂)
    have h1 := (Finset.mem_filter.mp hu₁).2
    have h2 := (Finset.mem_filter.mp hu₂).2
    dsimp only [Function.onFun, id_eq]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_insert.mp hv₁ with rfl | hv₁' <;>
      rcases Finset.mem_insert.mp hv₂ with hEq | hv₂'
    · exact hNe (by rw [hEq])
    · rw [Finset.mem_singleton.mp hv₂'] at h1
      have hM := torusZMod_add_one_mod_six hB u₂.1
      dsimp only at h1; omega
    · rw [Finset.mem_singleton.mp hv₁'] at hEq
      rw [← hEq] at h2
      have hM := torusZMod_add_one_mod_six hB u₁.1
      dsimp only at h2; omega
    · have hP : (u₁.1 + 1, u₁.2) = (u₂.1 + 1, u₂.2) :=
        (Finset.mem_singleton.mp hv₁').symm.trans (Finset.mem_singleton.mp hv₂')
      rw [Prod.mk.injEq] at hP
      have huEq : u₁ = u₂ := Prod.ext (add_right_cancel hP.1) hP.2
      exact hNe (by rw [huEq])
  have hBoard : ∀ i ∈ I, (sub i).board ⊆ G.board := fun _ _ _ _ ↦
    mem_toroidalHexagonalGridGame_board (by omega) (by omega) _
  have hBoardDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint (fun i ↦ (sub i).board) := by
    intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hNe
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
    dsimp only [Function.onFun, sub, PositionalGame.map_board, hexClusterIntGameSub]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_map.mp hv₁
    obtain ⟨u₂, _, hEq⟩ := Finset.mem_map.mp hv₂
    have hInv₁ := torusHexProj_mod_invariants hA hB
      (u₁.1.1 + 2 * clusterCol a₁ b₁, u₁.1.2 + clusterRow a₁)
    have hInv₂ := torusHexProj_mod_invariants hA hB
      (u₂.1.1 + 2 * clusterCol a₂ b₂, u₂.1.2 + clusterRow a₂)
    have hSh₁ := clusterShift_mod a₁ b₁
    have hSh₂ := clusterShift_mod a₂ b₂
    change torusHexProj (6 * A) (3 * B) (u₂.1.1 + 2 * clusterCol a₂ b₂, u₂.1.2 + clusterRow a₂) =
      torusHexProj (6 * A) (3 * B) (u₁.1.1 + 2 * clusterCol a₁ b₁, u₁.1.2 + clusterRow a₁) at hEq
    rw [hEq] at hInv₂
    have hParY : u₁.1.2 % 2 = u₂.1.2 % 2 := by omega
    have hMod6 : (u₁.1.1 + u₁.1.2) % 6 = (u₂.1.1 + u₂.1.2) % 6 := by omega
    have hU2Eq : u₁.1.2 = u₂.1.2 := by
      rcases Int.emod_two_eq_zero_or_one u₁.1.2 with h0 | h1p
      · rcases (hexClusterIntBoard_even_cases u₁.2).2 h0 with hU1 | hU1 <;>
          rcases (hexClusterIntBoard_even_cases u₂.2).2 (by omega) with hU2 | hU2 <;>
          rw [hU1, hU2] at hMod6 ⊢ <;> omega
      · rw [(hexClusterIntBoard_even_cases u₁.2).1 h1p,
            (hexClusterIntBoard_even_cases u₂.2).1 (by omega)]
    rw [torusHexProj_def, torusHexProj_def, Prod.mk.injEq] at hEq
    have hRowZ : ((2 * (a₁ : ℤ) : ℤ) : ZMod (6 * A)) = ((2 * (a₂ : ℤ) : ℤ) : ZMod (6 * A)) := by
      have hY := hEq.2
      dsimp only [clusterRow] at hY
      rw [hU2Eq, Int.cast_add, Int.cast_add] at hY
      exact add_left_cancel hY.symm
    have haEq : a₁ = a₂ := by
      have h2 := hexZModAddIntInj (N := 6 * A) (x := (0 : ZMod (6 * A)))
        (a := 2 * (a₁ : ℤ)) (b := 2 * (a₂ : ℤ)) (by omega) (by simpa using hRowZ)
      omega
    subst haEq
    have hColZ : ((u₁.1.1 + 6 * (b₁ : ℤ) : ℤ) : ZMod (2 * (3 * B))) =
        ((u₂.1.1 + 6 * (b₂ : ℤ) : ℤ) : ZMod (2 * (3 * B))) := by
      have hX := hEq.1
      have hT1 : u₁.1.1 + 2 * clusterCol a₁ b₁ =
          2 * (((3 - a₁ % 3) % 3 : ℕ) : ℤ) + (u₁.1.1 + 6 * (b₁ : ℤ)) := by
        dsimp only [clusterCol]; ring
      have hT2 : u₂.1.1 + 2 * clusterCol a₁ b₂ =
          2 * (((3 - a₁ % 3) % 3 : ℕ) : ℤ) + (u₂.1.1 + 6 * (b₂ : ℤ)) := by
        dsimp only [clusterCol]; ring
      have hX' : ((2 * (((3 - a₁ % 3) % 3 : ℕ) : ℤ) : ℤ) : ZMod (2 * (3 * B))) +
            ((u₁.1.1 + 6 * (b₁ : ℤ) : ℤ) : ZMod (2 * (3 * B))) =
          ((2 * (((3 - a₁ % 3) % 3 : ℕ) : ℤ) : ℤ) : ZMod (2 * (3 * B))) +
            ((u₂.1.1 + 6 * (b₂ : ℤ) : ℤ) : ZMod (2 * (3 * B))) := by
        rw [← Int.cast_add, ← Int.cast_add, ← hT1, ← hT2]; exact hX.symm
      exact add_left_cancel hX'
    have hDvd : ((2 * (3 * B) : ℕ) : ℤ) ∣
        (u₁.1.1 + 6 * (b₁ : ℤ)) - (u₂.1.1 + 6 * (b₂ : ℤ)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hColZ.symm
    obtain ⟨k, hk⟩ := hDvd
    push_cast at hk
    have hb₁B := hexClusterIntBoard_bounds u₁.1 u₁.2
    have hb₂B := hexClusterIntBoard_bounds u₂.1 u₂.2
    have h6 : u₁.1.1 - u₂.1.1 = 6 * ((B : ℤ) * k + (b₂ : ℤ) - (b₁ : ℤ)) := by linarith
    have hU1Eq : u₁.1.1 = u₂.1.1 := by omega
    have hbEq : b₁ = b₂ := by
      have hkEq : (b₁ : ℤ) - (b₂ : ℤ) = (B : ℤ) * k := by linarith
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hkEq
      omega
    exact hNe (Prod.ext rfl hbEq)
  have hQDisjSub : ∀ q ∈ Q, ∀ i ∈ I, Disjoint q (sub i).board := by
    intro q hq ⟨a, b⟩ _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    have hwF := (Finset.mem_filter.mp hw).2
    rw [Finset.disjoint_left]
    intro v hvq hvSub
    dsimp only [sub, PositionalGame.map_board, hexClusterIntGameSub] at hvSub
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hvSub
    have hInv := torusHexProj_mod_invariants hA hB
      (u.1.1 + 2 * clusterCol a b, u.1.2 + clusterRow a)
    have hSh := clusterShift_mod a b
    have hBnd := hexClusterIntBoard_bounds u.1 u.2
    change torusHexProj (6 * A) (3 * B) (u.1.1 + 2 * clusterCol a b, u.1.2 + clusterRow a) ∈
      ({w, (w.1 + 1, w.2)} : Finset _) at hvq
    rcases Finset.mem_insert.mp hvq with hEq | hvq'
    · rw [hEq] at hInv
      have hEv : u.1.2 % 2 = 0 := by omega
      have h14 := hBnd.2.2.2.2 hEv
      omega
    · rw [Finset.mem_singleton.mp hvq'] at hInv
      have hM := torusZMod_add_one_mod_six hB w.1
      dsimp only at hInv
      have hEv : u.1.2 % 2 = 0 := by omega
      have h14 := hBnd.2.2.2.2 hEv
      omega
  let cellOf : ℕ × ℕ → ℤ × ℤ → Finset (ZMod (2 * (3 * B)) × ZMod (6 * A)) :=
    fun q d ↦ torusHexagon (6 * A) (3 * B)
      ((clusterRow q.1 + d.1 : ℤ) : ZMod (6 * A))
      ((clusterCol q.1 q.2 + d.2 : ℤ) : ZMod (3 * B))
  let W : ℕ × ℕ → Finset (Finset (ZMod (2 * (3 * B)) × ZMod (6 * A))) :=
    fun q ↦ hexClusterOffsets.image (cellOf q)
  have hWDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint W := by
    intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hNe
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
    dsimp only [Function.onFun, W]
    rw [Finset.disjoint_left]
    intro _ he₁ he₂
    obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨d₂, hd₂, hEq⟩ := Finset.mem_image.mp he₂
    obtain ⟨ha, hb, _⟩ := torusCluster_cell_inj hA hB h1.1 h1.2 h2.1 h2.2 hd₁ hd₂ hEq.symm
    exact hNe (Prod.ext ha hb)
  have hTerm : ∀ M : Finset (ZMod (2 * (3 * B)) × ZMod (6 * A)),
      (∀ q ∈ Q, (q ∩ M).Nonempty) →
      ∑ i ∈ I, (sub i).terminalScore 3 (M ∩ (sub i).board) ≤ G.terminalScore 4 M := by
    intro M hQM
    have hPerI : ∀ i ∈ I,
        (sub i).terminalScore 3 (M ∩ (sub i).board) ≤
          ((W i).filter (fun H ↦ 4 ≤ (H ∩ M).card)).card := by
      intro ⟨a, b⟩ hi
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hi
      let D := hexClusterOffsets.filter fun d ↦
        3 ≤ ((hexClusterIntSub d).map (emb (a, b)) ∩ (M ∩ (sub (a, b)).board)).card
      have hLhs : (sub (a, b)).goodWinningSets 3 (M ∩ (sub (a, b)).board) ⊆
          D.image (fun d ↦ (hexClusterIntSub d).map (emb (a, b))) := by
        intro e he
        rw [PositionalGame.mem_goodWinningSets] at he
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he.1
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he₀
        exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, he.2⟩, rfl⟩
      have hCardLhs : (sub (a, b)).terminalScore 3 (M ∩ (sub (a, b)).board) ≤ D.card := by
        rw [PositionalGame.terminalScore_def]
        exact (Finset.card_le_card hLhs).trans Finset.card_image_le
      have hCellInj : Set.InjOn (cellOf (a, b)) ↑D := fun d₁ hd₁ d₂ hd₂ hEq ↦
        (torusCluster_cell_inj hA hB hi.1 hi.2 hi.1 hi.2
          (Finset.mem_filter.mp hd₁).1 (Finset.mem_filter.mp hd₂).1 hEq).2.2
      have hImgSub : D.image (cellOf (a, b)) ⊆ (W (a, b)).filter (fun H ↦ 4 ≤ (H ∩ M).card) := by
        intro H hH
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hH
        obtain ⟨hdOff, hCard3⟩ := Finset.mem_filter.mp hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hdOff, ?_⟩
        let r₀ := clusterRow a
        let c₀ := clusterCol a b
        let uRoot := torusHexProj (6 * A) (3 * B)
          ((hexRedRoot d).1 + 2 * c₀, (hexRedRoot d).2 + r₀)
        have hRootMem : uRoot ∈ redRoots := by
          refine Finset.mem_filter.mpr
            ⟨mem_toroidalHexagonalGridGame_board (by omega) (by omega) _, ?_⟩
          have hInv := torusHexProj_mod_invariants hA hB
            ((hexRedRoot d).1 + 2 * c₀, (hexRedRoot d).2 + r₀)
          have hSh := clusterShift_mod a b
          have hRed := hexClusterOffsets_props.2.2.2.2.1 d hdOff
          dsimp only [uRoot, r₀, c₀] at hInv ⊢
          omega
        let qPair : Finset (ZMod (2 * (3 * B)) × ZMod (6 * A)) := {uRoot, (uRoot.1 + 1, uRoot.2)}
        have hqInQ : qPair ∈ Q := Finset.mem_image.mpr ⟨uRoot, hRootMem, rfl⟩
        obtain ⟨w, hw⟩ := hQM qPair hqInQ
        have hwPair : w ∈ qPair := (Finset.mem_inter.mp hw).1
        have hwM : w ∈ M := (Finset.mem_inter.mp hw).2
        have hwNotSub : w ∉ (sub (a, b)).board :=
          Finset.disjoint_left.mp (hQDisjSub qPair hqInQ (a, b)
            (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi.1, Finset.mem_range.mpr hi.2⟩))
            hwPair
        have hIntSubCell : (hexClusterIntSub d).map (emb (a, b)) ⊆ cellOf (a, b) d := by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
          have huInt : u.1 ∈ hexIntSet d := (Finset.mem_filter.mp hu).2
          have huHex : u.1 ∈ unitHexagon d.1 d.2 := hexClusterOffsets_props.2.2.1 d hdOff huInt
          have hShHex : (u.1.1 + 2 * c₀, u.1.2 + r₀) ∈ unitHexagon (r₀ + d.1) (c₀ + d.2) := by
            rw [add_comm r₀ d.1, add_comm c₀ d.2, ← shiftFinset_unitHexagon]
            exact Finset.mem_image.mpr ⟨u.1, huHex, rfl⟩
          exact torusHexProj_mem_torusHexagon (by omega) hShHex
        have hwInCell : w ∈ cellOf (a, b) d := by
          have hRedSub := hexClusterOffsets_props.2.2.2.1 d hdOff
          rcases Finset.mem_insert.mp hwPair with rfl | hw2
          · have hMem0 : hexRedRoot d ∈ unitHexagon d.1 d.2 :=
              hRedSub (Finset.mem_insert_self _ _)
            have hSh0 : ((hexRedRoot d).1 + 2 * c₀, (hexRedRoot d).2 + r₀) ∈
                unitHexagon (r₀ + d.1) (c₀ + d.2) := by
              rw [add_comm r₀ d.1, add_comm c₀ d.2, ← shiftFinset_unitHexagon]
              exact Finset.mem_image.mpr ⟨hexRedRoot d, hMem0, rfl⟩
            exact torusHexProj_mem_torusHexagon (by omega) hSh0
          · rw [Finset.mem_singleton.mp hw2]
            have hMem1 : ((hexRedRoot d).1 + 1, (hexRedRoot d).2) ∈ unitHexagon d.1 d.2 :=
              hRedSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            have hSh1 : (((hexRedRoot d).1 + 1) + 2 * c₀, (hexRedRoot d).2 + r₀) ∈
                unitHexagon (r₀ + d.1) (c₀ + d.2) := by
              rw [add_comm r₀ d.1, add_comm c₀ d.2, ← shiftFinset_unitHexagon]
              exact Finset.mem_image.mpr ⟨((hexRedRoot d).1 + 1, (hexRedRoot d).2), hMem1, rfl⟩
            have hEq1 : (uRoot.1 + 1, uRoot.2) =
                torusHexProj (6 * A) (3 * B)
                  (((hexRedRoot d).1 + 1) + 2 * c₀, (hexRedRoot d).2 + r₀) := by
              dsimp only [uRoot]
              rw [torusHexProj_def, torusHexProj_def]
              ext <;> push_cast <;> ring
            rw [hEq1]
            exact torusHexProj_mem_torusHexagon (by omega) hSh1
        let S := (hexClusterIntSub d).map (emb (a, b)) ∩ (M ∩ (sub (a, b)).board)
        have hwNotS : w ∉ S := fun hwS ↦
          hwNotSub (Finset.mem_inter.mp (Finset.mem_inter.mp hwS).2).2
        have hInsSub : insert w S ⊆ cellOf (a, b) d ∩ M := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact Finset.mem_inter.mpr ⟨hwInCell, hwM⟩
          · exact Finset.mem_inter.mpr
              ⟨hIntSubCell (Finset.mem_inter.mp hxS).1,
               (Finset.mem_inter.mp (Finset.mem_inter.mp hxS).2).1⟩
        have hCardIns : S.card + 1 ≤ (cellOf (a, b) d ∩ M).card := by
          rw [← Finset.card_insert_of_notMem hwNotS]
          exact Finset.card_le_card hInsSub
        dsimp only [S] at hCardIns
        omega
      calc (sub (a, b)).terminalScore 3 (M ∩ (sub (a, b)).board)
          ≤ D.card := hCardLhs
        _ = (D.image (cellOf (a, b))).card := (Finset.card_image_of_injOn hCellInj).symm
        _ ≤ ((W (a, b)).filter (fun H ↦ 4 ≤ (H ∩ M).card)).card := Finset.card_le_card hImgSub
    have hDisjF : (I : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun i ↦ (W i).filter (fun H ↦ 4 ≤ (H ∩ M).card)) :=
      fun _ h1 _ h2 hNe ↦ (hWDisj h1 h2 hNe).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
    have hBiSub : I.biUnion (fun i ↦ (W i).filter (fun H ↦ 4 ≤ (H ∩ M).card)) ⊆
        G.goodWinningSets 4 M := by
      intro H hH
      obtain ⟨i, _, hHi⟩ := Finset.mem_biUnion.mp hH
      obtain ⟨hHW, hCard4⟩ := Finset.mem_filter.mp hHi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hHW
      exact PositionalGame.mem_goodWinningSets.mpr
        ⟨torusHexagon_mem_winningSets (by omega) (by omega) _ _, hCard4⟩
    calc ∑ i ∈ I, (sub i).terminalScore 3 (M ∩ (sub i).board)
        ≤ ∑ i ∈ I, ((W i).filter (fun H ↦ 4 ≤ (H ∩ M).card)).card := Finset.sum_le_sum hPerI
      _ = (I.biUnion (fun i ↦ (W i).filter (fun H ↦ 4 ≤ (H ∩ M).card))).card :=
          (Finset.card_biUnion hDisjF).symm
      _ ≤ (G.goodWinningSets 4 M).card := Finset.card_le_card hBiSub
      _ = G.terminalScore 4 M := rfl
  have hMain := G.le_scoreBreakerFirst_of_sharedPairs_and_disjointSubgames I sub 3 4 Q
    hQSub hQCard hQDisj hBoard hBoardDisj hQDisjSub hTerm
  have hSubGe : ∀ i ∈ I, 1 ≤ (sub i).scoreBreakerFirst 3 := fun i _ ↦ by
    dsimp only [sub]
    rw [hexClusterIntGameSub.scoreBreakerFirst_map]
    exact hexClusterIntGameSub_scoreBreakerFirst_ge_one
  have hCardI : I.card ≤ G.scoreBreakerFirst 4 := by
    have h1 : I.card ≤ ∑ i ∈ I, (sub i).scoreBreakerFirst 3 := by
      simpa using Finset.sum_le_sum hSubGe
    exact h1.trans hMain
  have hIVal : I.card = 3 * A * B := by simp [I, Finset.card_product]
  have hNum : G.numWinningSets = 6 * (3 * A * B) := by
    dsimp only [G]
    rw [toroidalHexagonalGridGame_numWinningSets (by omega) (by omega)]
    ring
  have hBF : G.numWinningSets ≤ 6 * G.scoreBreakerFirst 4 := by
    rw [hNum]; rw [hIVal] at hCardI; omega
  have hScore : G.numWinningSets ≤ 6 * G.score 4 :=
    hBF.trans (Nat.mul_le_mul_left 6 (G.scoreBreakerFirst_le_score 4))
  refine ⟨hBF, hScore, ?_⟩
  have hR : (G.numWinningSets : ℝ) ≤ 6 * (G.score 4 : ℝ) := by exact_mod_cast hScore
  linarith

/-- **Corollary 17 on the Toroidal Hexagonal Grid**:
for all $A, B \ge 1$ on `toroidalHexagonalGridGame (6 * A) (3 * B)`,
$6 \cdot \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 3) \le 5 |\mathcal{F}|$ and
$\mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 3) \le \frac{5}{6} n$ with zero boundary error. -/
theorem cor_hex_s3_upper_torus (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    6 * (toroidalHexagonalGridGame (6 * A) (3 * B)).score 3 ≤
      5 * (toroidalHexagonalGridGame (6 * A) (3 * B)).numWinningSets ∧
    ((toroidalHexagonalGridGame (6 * A) (3 * B)).score 3 : ℝ) ≤
      5 / 6 * ((toroidalHexagonalGridGame (6 * A) (3 * B)).numWinningSets : ℝ) := by
  let G := toroidalHexagonalGridGame (6 * A) (3 * B)
  have hUnif : G.IsUniform 6 := toroidalHexagonalGridGame_isUniform (by omega) (by omega)
  have hDual := G.obs_one_exact_duality hUnif (by omega : 3 ≤ 6 + 1)
  change G.score 3 + G.scoreBreakerFirst 4 = G.numWinningSets at hDual
  have hBF : G.numWinningSets ≤ 6 * G.scoreBreakerFirst 4 :=
    (thm_hex_s4_maker_torus A B hA hB).1
  have hNat : 6 * G.score 3 ≤ 5 * G.numWinningSets := by omega
  refine ⟨hNat, ?_⟩
  have hR : 6 * (G.score 3 : ℝ) ≤ 5 * (G.numWinningSets : ℝ) := by exact_mod_cast hNat
  linarith

end ToroidalTheorem19

/-! ## Part 3: Planar Theorem 19 & Corollary 17 (`hexagonalGridGame R C`) -/

section PlanarTheorem19

private def shiftPtEmb (dx dy : ℤ) : (ℤ × ℤ) ↪ (ℤ × ℤ) where
  toFun := shiftPt dx dy
  inj' := shiftPt_injective dx dy

private lemma planarCluster_cell_inj {a₁ b₁ a₂ b₂ : ℕ} {d₁ d₂ : ℤ × ℤ}
    (hd₁ : d₁ ∈ hexClusterOffsets) (hd₂ : d₂ ∈ hexClusterOffsets)
    (hEq : unitHexagon (clusterRow a₁ + d₁.1) (clusterCol a₁ b₁ + d₁.2) =
      unitHexagon (clusterRow a₂ + d₂.1) (clusterCol a₂ b₂ + d₂.2)) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by
  obtain ⟨hR, hC⟩ := unitHexagon_inj.mp hEq
  have hd₁B : 0 ≤ d₁.1 ∧ d₁.1 ≤ 1 ∧ 0 ≤ d₁.2 ∧ d₁.2 ≤ 1 := by
    simp only [hexClusterOffsets, Finset.mem_insert, Finset.mem_singleton] at hd₁
    rcases hd₁ with rfl | rfl | rfl | rfl <;> omega
  have hd₂B : 0 ≤ d₂.1 ∧ d₂.1 ≤ 1 ∧ 0 ≤ d₂.2 ∧ d₂.2 ≤ 1 := by
    simp only [hexClusterOffsets, Finset.mem_insert, Finset.mem_singleton] at hd₂
    rcases hd₂ with rfl | rfl | rfl | rfl <;> omega
  have ha : a₁ = a₂ := by dsimp only [clusterRow] at hR; omega
  have hd1 : d₁.1 = d₂.1 := by dsimp only [clusterRow] at hR; omega
  subst ha
  dsimp only [clusterCol] at hC
  exact ⟨rfl, by omega, Prod.ext hd1 (by omega)⟩

/-- **Theorem 19 on the Finite Planar Hexagonal Grid**:
for all $R, C \in \mathbb{N}$ on `hexagonalGridGame R C` ($n = R \cdot C$),
$|\mathcal{F}| \le 6 \cdot \mathrm{scoreBreakerFirst}(\mathcal{G}_{\mathrm{hex}}, 4) + 4 (R + C)$
and $|\mathcal{F}| \le 6 \cdot \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 4) + 4 (R + C)$. -/
theorem thm_hex_s4_maker_planar (R C : ℕ) :
    (hexagonalGridGame R C).numWinningSets ≤
      6 * (hexagonalGridGame R C).scoreBreakerFirst 4 + 4 * (R + C) ∧
    (hexagonalGridGame R C).numWinningSets ≤
      6 * (hexagonalGridGame R C).score 4 + 4 * (R + C) := by
  let G := hexagonalGridGame R C
  suffices hBF : G.numWinningSets ≤ 6 * G.scoreBreakerFirst 4 + 4 * (R + C) from
    ⟨hBF, hBF.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 6 (G.scoreBreakerFirst_le_score 4)) _)⟩
  rw [hexagonalGridGame_numWinningSets]
  by_cases hSmall : R < 2 ∨ C < 4
  · rcases hSmall with hR | hC <;> nlinarith
  push Not at hSmall
  obtain ⟨hR2, hC4⟩ := hSmall
  let A := R / 2
  let K := (C - 1) / 3
  let I : Finset (ℕ × ℕ) := Finset.range A ×ˢ Finset.range K
  let emb : ℕ × ℕ → (ℤ × ℤ) ↪ (ℤ × ℤ) :=
    fun q ↦ shiftPtEmb (2 * clusterCol q.1 q.2) (clusterRow q.1)
  let sub : ℕ × ℕ → PositionalGame (ℤ × ℤ) := fun q ↦ hexClusterIntGame.map (emb q)
  let cellOf : ℕ × ℕ → ℤ × ℤ → Finset (ℤ × ℤ) :=
    fun q d ↦ unitHexagon (clusterRow q.1 + d.1) (clusterCol q.1 q.2 + d.2)
  have hCellInG : ∀ q ∈ I, ∀ d ∈ hexClusterOffsets, cellOf q d ∈ G.winningSets := by
    intro ⟨a, b⟩ hq d hd
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    have hdB : 0 ≤ d.1 ∧ d.1 ≤ 1 ∧ 0 ≤ d.2 ∧ d.2 ≤ 1 := by
      simp only [hexClusterOffsets, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> omega
    have hrNN : 0 ≤ clusterRow a + d.1 := by dsimp only [clusterRow]; omega
    have hcNN : 0 ≤ clusterCol a b + d.2 := by dsimp only [clusterCol]; omega
    have hrLt : (clusterRow a + d.1).toNat < R := by dsimp only [clusterRow, A] at hq ⊢; omega
    have hcLt : (clusterCol a b + d.2).toNat < C := by dsimp only [clusterCol, K] at hq ⊢; omega
    have hMem := unitHexagon_mem_hexagonalGridGame hrLt hcLt
    rwa [Int.toNat_of_nonneg hrNN, Int.toNat_of_nonneg hcNN] at hMem
  let redPairOf : ℕ × ℕ → ℤ × ℤ → Finset (ℤ × ℤ) :=
    fun q d ↦ shiftFinset (2 * clusterCol q.1 q.2) (clusterRow q.1) (hexRedPair d)
  let Q : Finset (Finset (ℤ × ℤ)) :=
    I.biUnion fun q ↦ hexClusterOffsets.image (redPairOf q)
  have hRedPairForm : ∀ q d,
      redPairOf q d =
        {shiftPt (2 * clusterCol q.1 q.2) (clusterRow q.1) (hexRedRoot d),
         ((shiftPt (2 * clusterCol q.1 q.2) (clusterRow q.1) (hexRedRoot d)).1 + 1,
          (shiftPt (2 * clusterCol q.1 q.2) (clusterRow q.1) (hexRedRoot d)).2)} := by
    intro q d
    ext v
    simp only [redPairOf, hexRedPair, shiftFinset_def, shiftPt_def, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨u, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Prod.ext (by ring) rfl)
    · rintro (rfl | rfl)
      · exact ⟨hexRedRoot d, Or.inl rfl, rfl⟩
      · exact ⟨((hexRedRoot d).1 + 1, (hexRedRoot d).2), Or.inr rfl, Prod.ext (by ring) rfl⟩
  have hQSub : ∀ p ∈ Q, p ⊆ G.board := by
    intro p hp v hv
    obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hpq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have huHex : u ∈ unitHexagon d.1 d.2 := hexClusterOffsets_props.2.2.2.1 d hd hu
    have hSh : shiftPt (2 * clusterCol q.1 q.2) (clusterRow q.1) u ∈ cellOf q d := by
      dsimp only [cellOf]
      rw [add_comm (clusterRow q.1) d.1, add_comm (clusterCol q.1 q.2) d.2,
        ← shiftFinset_unitHexagon]
      exact Finset.mem_image_of_mem _ huHex
    exact G.winningSets_subset_board _ (hCellInG q hq d hd) hSh
  have hQCard : ∀ p ∈ Q, p.card = 2 := by
    intro p hp
    obtain ⟨q, _, hpq⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hpq
    rw [hRedPairForm]
    exact Finset.card_pair fun hEq ↦ by rw [Prod.mk.injEq] at hEq; omega
  have hQDisj : (Q : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id := by
    intro p₁ hp₁ p₂ hp₂ hNe
    obtain ⟨q₁, _, hpq₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hp₁)
    obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hpq₁
    obtain ⟨q₂, _, hpq₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hp₂)
    obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_image.mp hpq₂
    let u₁ := shiftPt (2 * clusterCol q₁.1 q₁.2) (clusterRow q₁.1) (hexRedRoot d₁)
    let u₂ := shiftPt (2 * clusterCol q₂.1 q₂.2) (clusterRow q₂.1) (hexRedRoot d₂)
    have hEq1 : redPairOf q₁ d₁ = {u₁, (u₁.1 + 1, u₁.2)} := hRedPairForm q₁ d₁
    have hEq2 : redPairOf q₂ d₂ = {u₂, (u₂.1 + 1, u₂.2)} := hRedPairForm q₂ d₂
    have hSh₁ := clusterShift_mod q₁.1 q₁.2
    have hSh₂ := clusterShift_mod q₂.1 q₂.2
    have hR₁ := hexClusterOffsets_props.2.2.2.2.1 d₁ hd₁
    have hR₂ := hexClusterOffsets_props.2.2.2.2.1 d₂ hd₂
    have hM₁ : (u₁.1 + u₁.2) % 6 = 2 ∨ (u₁.1 + u₁.2) % 6 = 5 := by
      dsimp only [u₁]; rw [shiftPt_def]; omega
    have hM₂ : (u₂.1 + u₂.2) % 6 = 2 ∨ (u₂.1 + u₂.2) % 6 = 5 := by
      dsimp only [u₂]; rw [shiftPt_def]; omega
    dsimp only [Function.onFun, id_eq]
    rw [hEq1, hEq2] at hNe ⊢
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_insert.mp hv₁ with rfl | hv₁' <;>
      rcases Finset.mem_insert.mp hv₂ with hEq | hv₂'
    · exact hNe (by rw [hEq])
    · rw [Finset.mem_singleton.mp hv₂'] at hM₁; dsimp only at hM₁; omega
    · rw [Finset.mem_singleton.mp hv₁'] at hEq; rw [← hEq] at hM₂; dsimp only at hM₂; omega
    · have hP : (u₁.1 + 1, u₁.2) = (u₂.1 + 1, u₂.2) :=
        (Finset.mem_singleton.mp hv₁').symm.trans (Finset.mem_singleton.mp hv₂')
      rw [Prod.mk.injEq] at hP
      have huEq : u₁ = u₂ := Prod.ext (by omega) hP.2
      exact hNe (by rw [huEq])
  have hBoard : ∀ i ∈ I, (sub i).board ⊆ G.board := by
    intro q hq v hv
    dsimp only [sub, PositionalGame.map_board, hexClusterIntGame_board] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨d, hd, huHex⟩ := hexClusterOffsets_props.2.2.2.2.2 u hu
    have hSh : emb q u ∈ cellOf q d := by
      dsimp only [emb, shiftPtEmb, Function.Embedding.coeFn_mk, cellOf]
      rw [add_comm (clusterRow q.1) d.1, add_comm (clusterCol q.1 q.2) d.2,
        ← shiftFinset_unitHexagon]
      exact Finset.mem_image_of_mem _ huHex
    exact G.winningSets_subset_board _ (hCellInG q hq d hd) hSh
  have hBoardDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint (fun i ↦ (sub i).board) := by
    intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hNe
    dsimp only [Function.onFun, sub, PositionalGame.map_board, hexClusterIntGame_board]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hv₁
    obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_map.mp hv₂
    dsimp only [emb, shiftPtEmb, Function.Embedding.coeFn_mk] at hEq
    rw [shiftPt_def, shiftPt_def, Prod.mk.injEq] at hEq
    have hSh₁ := clusterShift_mod a₁ b₁
    have hSh₂ := clusterShift_mod a₂ b₂
    have hParY : u₁.2 % 2 = u₂.2 % 2 := by omega
    have hMod6 : (u₁.1 + u₁.2) % 6 = (u₂.1 + u₂.2) % 6 := by omega
    have hU2Eq : u₁.2 = u₂.2 := by
      rcases Int.emod_two_eq_zero_or_one u₁.2 with h0 | h1p
      · rcases (hexClusterIntBoard_even_cases hu₁).2 h0 with rfl | rfl <;>
          rcases (hexClusterIntBoard_even_cases hu₂).2 (by omega) with rfl | rfl <;> omega
      · rw [(hexClusterIntBoard_even_cases hu₁).1 h1p,
            (hexClusterIntBoard_even_cases hu₂).1 (by omega)]
    have haEq : a₁ = a₂ := by dsimp only [clusterRow] at hEq; omega
    subst haEq
    have hb₁B := hexClusterIntBoard_bounds u₁ hu₁
    have hb₂B := hexClusterIntBoard_bounds u₂ hu₂
    have hbEq : b₁ = b₂ := by dsimp only [clusterCol] at hEq; omega
    exact hNe (Prod.ext rfl hbEq)
  have hQDisjSub : ∀ p ∈ Q, ∀ i ∈ I, Disjoint p (sub i).board := by
    intro p hp ⟨a, b⟩ _
    obtain ⟨q, _, hpq⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hpq
    rw [hRedPairForm, Finset.disjoint_left]
    intro v hvp hvSub
    dsimp only [sub, PositionalGame.map_board, hexClusterIntGame_board] at hvSub
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hvSub
    dsimp only [emb, shiftPtEmb, Function.Embedding.coeFn_mk] at hvp
    rw [shiftPt_def, shiftPt_def] at hvp
    have hSh₁ := clusterShift_mod a b
    have hSh₂ := clusterShift_mod q.1 q.2
    have hR := hexClusterOffsets_props.2.2.2.2.1 d hd
    have hBnd := hexClusterIntBoard_bounds u hu
    rcases Finset.mem_insert.mp hvp with hEq | hvp'
    · rw [Prod.mk.injEq] at hEq
      have hEv : u.2 % 2 = 0 := by omega
      have h14 := hBnd.2.2.2.2 hEv
      omega
    · have hEq := Finset.mem_singleton.mp hvp'
      rw [Prod.mk.injEq] at hEq
      have hEv : u.2 % 2 = 0 := by omega
      have h14 := hBnd.2.2.2.2 hEv
      omega
  let W : ℕ × ℕ → Finset (Finset (ℤ × ℤ)) := fun q ↦ hexClusterOffsets.image (cellOf q)
  have hWDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint W := by
    intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hNe
    dsimp only [Function.onFun, W]
    rw [Finset.disjoint_left]
    intro _ he₁ he₂
    obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨d₂, hd₂, hEq⟩ := Finset.mem_image.mp he₂
    obtain ⟨ha, hb, _⟩ := planarCluster_cell_inj hd₁ hd₂ hEq.symm
    exact hNe (Prod.ext ha hb)
  have hTerm : ∀ M : Finset (ℤ × ℤ), (∀ p ∈ Q, (p ∩ M).Nonempty) →
      ∑ i ∈ I, (sub i).terminalScore 3 (M ∩ (sub i).board) ≤ G.terminalScore 4 M := by
    intro M hQM
    have hPerI : ∀ i ∈ I,
        (sub i).terminalScore 3 (M ∩ (sub i).board) ≤
          ((W i).filter (fun H ↦ 4 ≤ (H ∩ M).card)).card := by
      intro q hq
      let D := hexClusterOffsets.filter fun d ↦
        3 ≤ ((hexIntSet d).map (emb q) ∩ (M ∩ (sub q).board)).card
      have hLhs : (sub q).goodWinningSets 3 (M ∩ (sub q).board) ⊆
          D.image (fun d ↦ (hexIntSet d).map (emb q)) := by
        intro e he
        rw [PositionalGame.mem_goodWinningSets] at he
        obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he.1
        rw [hexClusterIntGame_winningSets, ← hexClusterOffsets_props.1] at he₀
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he₀
        exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, he.2⟩, rfl⟩
      have hCardLhs : (sub q).terminalScore 3 (M ∩ (sub q).board) ≤ D.card := by
        rw [PositionalGame.terminalScore_def]
        exact (Finset.card_le_card hLhs).trans Finset.card_image_le
      have hCellInj : Set.InjOn (cellOf q) ↑D := fun d₁ hd₁ d₂ hd₂ hEq ↦
        (planarCluster_cell_inj (Finset.mem_filter.mp hd₁).1
          (Finset.mem_filter.mp hd₂).1 hEq).2.2
      have hImgSub : D.image (cellOf q) ⊆ (W q).filter (fun H ↦ 4 ≤ (H ∩ M).card) := by
        intro H hH
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hH
        obtain ⟨hdOff, hCard3⟩ := Finset.mem_filter.mp hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hdOff, ?_⟩
        have hqInQ : redPairOf q d ∈ Q :=
          Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image_of_mem _ hdOff⟩
        obtain ⟨w, hw⟩ := hQM (redPairOf q d) hqInQ
        have hwPair : w ∈ redPairOf q d := (Finset.mem_inter.mp hw).1
        have hwM : w ∈ M := (Finset.mem_inter.mp hw).2
        have hwNotSub : w ∉ (sub q).board :=
          Finset.disjoint_left.mp (hQDisjSub (redPairOf q d) hqInQ q hq) hwPair
        have hIntSubCell : (hexIntSet d).map (emb q) ⊆ cellOf q d := by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
          have huHex : u ∈ unitHexagon d.1 d.2 := hexClusterOffsets_props.2.2.1 d hdOff hu
          dsimp only [emb, shiftPtEmb, Function.Embedding.coeFn_mk, cellOf]
          rw [add_comm (clusterRow q.1) d.1, add_comm (clusterCol q.1 q.2) d.2,
            ← shiftFinset_unitHexagon]
          exact Finset.mem_image_of_mem _ huHex
        have hwInCell : w ∈ cellOf q d := by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hwPair
          have huHex : u ∈ unitHexagon d.1 d.2 := hexClusterOffsets_props.2.2.2.1 d hdOff hu
          dsimp only [cellOf]
          rw [add_comm (clusterRow q.1) d.1, add_comm (clusterCol q.1 q.2) d.2,
            ← shiftFinset_unitHexagon]
          exact Finset.mem_image_of_mem _ huHex
        let S := (hexIntSet d).map (emb q) ∩ (M ∩ (sub q).board)
        have hwNotS : w ∉ S := fun hwS ↦
          hwNotSub (Finset.mem_inter.mp (Finset.mem_inter.mp hwS).2).2
        have hInsSub : insert w S ⊆ cellOf q d ∩ M := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact Finset.mem_inter.mpr ⟨hwInCell, hwM⟩
          · exact Finset.mem_inter.mpr
              ⟨hIntSubCell (Finset.mem_inter.mp hxS).1,
               (Finset.mem_inter.mp (Finset.mem_inter.mp hxS).2).1⟩
        have hCardIns : S.card + 1 ≤ (cellOf q d ∩ M).card := by
          rw [← Finset.card_insert_of_notMem hwNotS]
          exact Finset.card_le_card hInsSub
        dsimp only [S] at hCardIns
        omega
      calc (sub q).terminalScore 3 (M ∩ (sub q).board)
          ≤ D.card := hCardLhs
        _ = (D.image (cellOf q)).card := (Finset.card_image_of_injOn hCellInj).symm
        _ ≤ ((W q).filter (fun H ↦ 4 ≤ (H ∩ M).card)).card := Finset.card_le_card hImgSub
    have hDisjF : (I : Set (ℕ × ℕ)).PairwiseDisjoint
        (fun i ↦ (W i).filter (fun H ↦ 4 ≤ (H ∩ M).card)) :=
      fun _ h1 _ h2 hNe ↦ (hWDisj h1 h2 hNe).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
    have hBiSub : I.biUnion (fun i ↦ (W i).filter (fun H ↦ 4 ≤ (H ∩ M).card)) ⊆
        G.goodWinningSets 4 M := by
      intro H hH
      obtain ⟨q, hq, hHq⟩ := Finset.mem_biUnion.mp hH
      obtain ⟨hHW, hCard4⟩ := Finset.mem_filter.mp hHq
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hHW
      exact PositionalGame.mem_goodWinningSets.mpr ⟨hCellInG q hq d hd, hCard4⟩
    calc ∑ i ∈ I, (sub i).terminalScore 3 (M ∩ (sub i).board)
        ≤ ∑ i ∈ I, ((W i).filter (fun H ↦ 4 ≤ (H ∩ M).card)).card := Finset.sum_le_sum hPerI
      _ = (I.biUnion (fun i ↦ (W i).filter (fun H ↦ 4 ≤ (H ∩ M).card))).card :=
          (Finset.card_biUnion hDisjF).symm
      _ ≤ (G.goodWinningSets 4 M).card := Finset.card_le_card hBiSub
      _ = G.terminalScore 4 M := rfl
  have hMain := G.le_scoreBreakerFirst_of_sharedPairs_and_disjointSubgames I sub 3 4 Q
    hQSub hQCard hQDisj hBoard hBoardDisj hQDisjSub hTerm
  have hSubGe : ∀ i ∈ I, 1 ≤ (sub i).scoreBreakerFirst 3 := fun i _ ↦ by
    dsimp only [sub]
    rw [hexClusterIntGame.scoreBreakerFirst_map]
    exact hexClusterIntGame_scoreBreakerFirst_ge_one
  have hCardI : A * K ≤ G.scoreBreakerFirst 4 := by
    have h1 : I.card ≤ ∑ i ∈ I, (sub i).scoreBreakerFirst 3 := by
      simpa using Finset.sum_le_sum hSubGe
    have hICard : I.card = A * K := by simp [I, Finset.card_product]
    exact (hICard ▸ h1).trans hMain
  have hRA : R ≤ 2 * A + 1 := by dsimp only [A]; omega
  have hCK : C ≤ 3 * K + 3 := by dsimp only [K]; omega
  have h2A : 2 * A ≤ R := by dsimp only [A]; omega
  have h3K : 3 * K ≤ C := by dsimp only [K]; omega
  have hProd : R * C ≤ 6 * (A * K) + 4 * (R + C) := by nlinarith
  omega

/-- **Corollary 17 on the Finite Planar Hexagonal Grid**:
for all $R, C \in \mathbb{N}$ on `hexagonalGridGame R C` ($n = R \cdot C$),
$6 \cdot \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 3) \le 5 |\mathcal{F}| + 4 (R + C)$. -/
theorem cor_hex_s3_upper_planar (R C : ℕ) :
    6 * (hexagonalGridGame R C).score 3 ≤
      5 * (hexagonalGridGame R C).numWinningSets + 4 * (R + C) := by
  let G := hexagonalGridGame R C
  have hUnif : G.IsUniform 6 := hexagonalGridGame_isUniform R C
  have hDual := G.obs_one_exact_duality hUnif (by omega : 3 ≤ 6 + 1)
  change G.score 3 + G.scoreBreakerFirst 4 = G.numWinningSets at hDual
  have hBF : G.numWinningSets ≤ 6 * G.scoreBreakerFirst 4 + 4 * (R + C) :=
    (thm_hex_s4_maker_planar R C).1
  change 6 * G.score 3 ≤ 5 * G.numWinningSets + 4 * (R + C)
  omega

/-- **Theorem 19 & Corollary 17 (Asymptotic Finite Planar Form)**:
for every $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $R, C \ge N_0$ on
`hexagonalGridGame R C`,
$(1 / 6 - \varepsilon) \cdot n \le \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 4)$ and
$\mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 3) \le (5 / 6 + \varepsilon) \cdot n$. -/
theorem thm_hex_s4_s3_planar_asymp :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ R C : ℕ, N₀ ≤ R → N₀ ≤ C →
      (1 / 6 - ε) * ((hexagonalGridGame R C).numWinningSets : ℝ) ≤
        ((hexagonalGridGame R C).score 4 : ℝ) ∧
      ((hexagonalGridGame R C).score 3 : ℝ) ≤
        (5 / 6 + ε) * ((hexagonalGridGame R C).numWinningSets : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((4 : ℝ) / (3 * ε))
  refine ⟨N₀, fun R C hR hC ↦ ?_⟩
  have hK : ∀ n : ℕ, N₀ ≤ n → (4 : ℝ) ≤ 3 * ε * (n : ℝ) := fun n hn ↦ by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ε)).mp
      (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn))
    linarith
  have h1 := mul_le_mul_of_nonneg_right (hK C hC) (by positivity : (0 : ℝ) ≤ R)
  have h2 := mul_le_mul_of_nonneg_right (hK R hR) (by positivity : (0 : ℝ) ≤ C)
  have hErr : (4 : ℝ) * ((R : ℝ) + (C : ℝ)) ≤
      6 * ε * ((hexagonalGridGame R C).numWinningSets : ℝ) := by
    rw [hexagonalGridGame_numWinningSets]
    push_cast
    linarith
  constructor
  · refine le_of_mul_le_mul_right ?_ (by norm_num : (0 : ℝ) < 6)
    have hCast : ((hexagonalGridGame R C).numWinningSets : ℝ) ≤
        6 * ((hexagonalGridGame R C).score 4 : ℝ) + 4 * ((R : ℝ) + (C : ℝ)) := by
      exact_mod_cast (thm_hex_s4_maker_planar R C).2
    have hMul : ((1 / 6 - ε) * ((hexagonalGridGame R C).numWinningSets : ℝ)) * 6 =
        (1 - 6 * ε) * ((hexagonalGridGame R C).numWinningSets : ℝ) := by ring
    rw [hMul]
    linarith
  · refine le_of_mul_le_mul_right ?_ (by norm_num : (0 : ℝ) < 6)
    have hCast : 6 * ((hexagonalGridGame R C).score 3 : ℝ) ≤
        5 * ((hexagonalGridGame R C).numWinningSets : ℝ) + 4 * ((R : ℝ) + (C : ℝ)) := by
      exact_mod_cast cor_hex_s3_upper_planar R C
    have hMul : ((5 / 6 + ε) * ((hexagonalGridGame R C).numWinningSets : ℝ)) * 6 =
        (5 + 6 * ε) * ((hexagonalGridGame R C).numWinningSets : ℝ) := by ring
    rw [hMul]
    linarith

end PlanarTheorem19

end Papers.arxiv_2603_05007
