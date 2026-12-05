module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.WangTiling
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2606_24693.QuadBasic

/-!
# Wang Tiles with Stripes, Quadrilateral Encodings, Matrix Encodings, and Stripe Densities

This module formalizes sets of Wang tiles equipped with horizontal and vertical stripes, their
four-part stripe partition $(\mathcal{T}_\square, \mathcal{T}_\boxminus, \mathcal{T}_\boxbar,
\mathcal{T}_\boxplus)$, row and column stripe constancy in valid tilings, Cartesian-box count
factorizations linking stripe frequencies to the bilinear quadrilateral map `quadEval`,
quadrilateral determination via edge-label vector encodings, the $(n + 1) \times 4$ matrix encoding
of striped Wang tiles, and symmetric-square tile/stripe densities including rationality on
doubly-periodic configurations.

## Main declarations

* `StripeType`, `StripeType.equivFin4`, `quadVertex`:
  four-element stripe-class type `square | boxminus | boxbar | boxplus`, canonical equivalence with
  `Fin 4`, and vertex selector into `(A, B, C, D)`.
* `StripedWangSet`, `StripedWangSet.ofSets`,
  `StripedWangSet.part`, `StripedWangSet.vertStriped`,
  `StripedWangSet.horizStriped`, `StripedWangSet.stripeTypeOf`:
  Wang tile sets with horizontal and vertical stripe partitions, their four disjoint stripe parts,
  and tile-to-stripe classification.
* `StripedWangSet.horizStriped_iff_row`, `StripedWangSet.vertStriped_iff_col`,
  `StripedWangSet.card_filter_prod_square`,
  `StripedWangSet.card_filter_prod_boxminus`,
  `StripedWangSet.card_filter_prod_boxbar`,
  `StripedWangSet.card_filter_prod_boxplus`,
  `StripedWangSet.inv_card_smul_sum_part_quadVertex_eq_quadEval`:
  row/column constancy of stripes in valid tilings, product factorization of stripe-part counts on
  any finite box `X ×ˢ Y`, and evaluation of the normalized vertex sum via `quadEval`.
* `StripedWangSet.DeterminesQuadWith`, `StripedWangSet.DeterminesQuad`:
  when edge encodings `vv : I → ℝ × ℝ` and `hh : J → ℝ × ℝ` determine a planar quadrilateral
  $ABDC$.
* `StripedWangSet.tileMatrix`, `dropFirstRow`, `edgeSignVec`,
  `StripedWangSet.tileMatrix_col0_eq_shift_col2`,
  `StripedWangSet.tileMatrix_col1_eq_shift_col3`:
  $(n + 1) \times 4$ matrix encoding of striped Wang tiles, first-row characterizations of the four
  stripe parts, linear recovery of `vv t.east + hh t.north - vv t.west - hh t.south`, and column
  matching across lattice shifts in admissible Wang configurations.
* `symmBox`, `periodBox`, `tileBoxDensity`, `HasTileDensity`,
  `StripedWangSet.HasVertStripeDensity`, `StripedWangSet.HasHorizStripeDensity`,
  `hasTileDensity_of_pos_axis_periods`:
  symmetric windows $[-K, K]^2$, period boxes $[0, p)^2$, asymptotic tile/stripe densities, and
  convergence to exact rational `[0, p)²` ratios on configurations with positive axis periods.

## Source correspondence

* `main.tex`:
  - : `StripeType`, `StripedWangSet`,
    `StripedWangSet.ofSets`, `StripedWangSet.square`,
    `StripedWangSet.boxbar`, `StripedWangSet.boxminus`,
    `StripedWangSet.boxplus`, `StripedWangSet.tiles_eq_union`,
    `StripedWangSet.iUnion_part`, `StripedWangSet.pairwise_disjoint_part`.
  - , :
    `quadVertex`, `StripedWangSet.DeterminesQuadWith`,
    `StripedWangSet.DeterminesQuad`.
  - ,
    , :
    `StripedWangSet.horizStriped_iff_row`, `StripedWangSet.vertStriped_iff_col`,
    `StripedWangSet.card_filter_prod_square`,
    `StripedWangSet.card_filter_prod_boxminus`,
    `StripedWangSet.card_filter_prod_boxbar`,
    `StripedWangSet.card_filter_prod_boxplus`,
    `StripedWangSet.inv_card_smul_sum_part_quadVertex_eq_quadEval`,
    `StripedWangSet.inv_card_smul_sum_prod_eq_quadEval`.
  - ,
    ,
    :
    `StripedWangSet.tileMatrix`,
    `StripedWangSet.mem_square_iff_tileMatrix_row_zero`,
    `StripedWangSet.mem_boxbar_iff_tileMatrix_row_zero`,
    `StripedWangSet.mem_boxminus_iff_tileMatrix_row_zero`,
    `StripedWangSet.mem_boxplus_iff_tileMatrix_row_zero`,
    `dropFirstRow`, `edgeSignVec`,
    `StripedWangSet.dropFirstRow_mul_tileMatrix_mulVec_edgeSignVec`,
    `StripedWangSet.dropFirstRow_two_mul_tileMatrix_mulVec_edgeSignVec`,
    `StripedWangSet.tileMatrix_col0_eq_shift_col2`,
    `StripedWangSet.tileMatrix_col1_eq_shift_col3`,
    `StripedWangSet.tileMatrix_mulVec_e0_eq_shift_e2`,
    `StripedWangSet.tileMatrix_mulVec_e1_eq_shift_e3`.
  -  (stripe-type column ordering `{\square, \boxminus, \boxbar,
    \boxplus}`): `StripeType.equivFin4`.
  - ,
    , and doubly-periodic density step in
    :
    `symmBox`, `periodBox`, `tileBoxDensity`, `HasTileDensity`,
    `StripedWangSet.HasVertStripeDensity`, `StripedWangSet.HasHorizStripeDensity`,
    `hasTileDensity_of_pos_axis_periods`,
    `exists_rat_hasTileDensity_of_hasIndependentPeriods`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set SymbolicDynamics.FullShift
open scoped Topology

namespace Papers.arxiv_2606_24693

open Dynamics

/-! ### Stripe types and quadrilateral vertex selection -/

/-- The four stripe classes of a Wang tile with horizontal and vertical stripe partitions:
`square` ($\square$, no stripe), `boxminus` ($\boxminus$, horizontal stripe only),
`boxbar` ($\boxbar$, vertical stripe only), and `boxplus` ($\boxplus$, both stripes). -/
inductive StripeType
  | square
  | boxminus
  | boxbar
  | boxplus
  deriving DecidableEq, Repr, Inhabited

namespace StripeType

/-- Canonical equivalence `StripeType ≃ Fin 4` sending
`(square, boxminus, boxbar, boxplus) ↦ (0, 1, 2, 3)`. -/
def equivFin4 : StripeType ≃ Fin 4 where
  toFun
    | .square => 0
    | .boxminus => 1
    | .boxbar => 2
    | .boxplus => 3
  invFun
    | ⟨0, _⟩ => .square
    | ⟨1, _⟩ => .boxminus
    | ⟨2, _⟩ => .boxbar
    | ⟨3, _⟩ => .boxplus
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical `Fintype` structure on `StripeType` induced by `StripeType.equivFin4`. -/
instance instFintype : Fintype StripeType :=
  Fintype.ofEquiv (Fin 4) equivFin4.symm

theorem equivFin4_def (s : StripeType) :
    equivFin4 s = match s with
      | .square => 0 | .boxminus => 1 | .boxbar => 2 | .boxplus => 3 := rfl

@[simp, grind =] theorem equivFin4_square : equivFin4 .square = 0 := rfl
@[simp, grind =] theorem equivFin4_boxminus : equivFin4 .boxminus = 1 := rfl
@[simp, grind =] theorem equivFin4_boxbar : equivFin4 .boxbar = 2 := rfl
@[simp, grind =] theorem equivFin4_boxplus : equivFin4 .boxplus = 3 := rfl

@[simp, grind =] theorem equivFin4_symm_zero : equivFin4.symm 0 = .square := rfl
@[simp, grind =] theorem equivFin4_symm_one : equivFin4.symm 1 = .boxminus := rfl
@[simp, grind =] theorem equivFin4_symm_two : equivFin4.symm 2 = .boxbar := rfl
@[simp, grind =] theorem equivFin4_symm_three : equivFin4.symm 3 = .boxplus := rfl

@[simp] theorem card : Fintype.card StripeType = 4 :=
  Fintype.card_congr equivFin4 |>.trans (Fintype.card_fin 4)

/-- Explicit expansion of a finite sum indexed by `StripeType`. -/
theorem sum_univ {M : Type*} [AddCommMonoid M] (f : StripeType → M) :
    ∑ s : StripeType, f s = f .square + f .boxminus + f .boxbar + f .boxplus := by
  rw [← equivFin4.symm.sum_comp]
  simp [Fin.sum_univ_four, add_assoc]

end StripeType

/-- Selects among four values `A, B, C, D` according to `StripeType`
(`square ↦ A`, `boxminus ↦ B`, `boxbar ↦ C`, `boxplus ↦ D`). -/
def quadVertex {α : Type*} (A B C D : α) : StripeType → α
  | .square => A
  | .boxminus => B
  | .boxbar => C
  | .boxplus => D

theorem quadVertex_def {α : Type*} (A B C D : α) (s : StripeType) :
    quadVertex A B C D s = match s with
      | .square => A | .boxminus => B | .boxbar => C | .boxplus => D := rfl

@[simp, grind =] theorem quadVertex_square {α : Type*} (A B C D : α) :
    quadVertex A B C D .square = A := rfl

@[simp, grind =] theorem quadVertex_boxminus {α : Type*} (A B C D : α) :
    quadVertex A B C D .boxminus = B := rfl

@[simp, grind =] theorem quadVertex_boxbar {α : Type*} (A B C D : α) :
    quadVertex A B C D .boxbar = C := rfl

@[simp, grind =] theorem quadVertex_boxplus {α : Type*} (A B C D : α) :
    quadVertex A B C D .boxplus = D := rfl

/-! ### Wang tile sets with horizontal and vertical stripes -/

/-- A **striped Wang tile set** over East/West color set `I` and North/South color set `J`,
equipped with partitions `I = hZeros ∪ hOnes` and `J = vZeros ∪ vOnes` such that every tile in
`tiles` preserves horizontal stripe membership across its East/West edges and vertical stripe
membership across its North/South edges. -/
@[ext]
structure StripedWangSet (I J : Type*) where
  /-- Allowed Wang tiles in the set. -/
  tiles : Set (WangTile I J)
  /-- East/West colors without a horizontal stripe ($I_0$). -/
  hZeros : Set I
  /-- East/West colors carrying a horizontal stripe ($I_1$). -/
  hOnes : Set I
  /-- Disjointness of `hZeros` and `hOnes`. -/
  hDisjoint : Disjoint hZeros hOnes
  /-- Exhaustiveness of `hZeros ∪ hOnes = univ`. -/
  hUnion : hZeros ∪ hOnes = Set.univ
  /-- North/South colors without a vertical stripe ($J_0$). -/
  vZeros : Set J
  /-- North/South colors carrying a vertical stripe ($J_1$). -/
  vOnes : Set J
  /-- Disjointness of `vZeros` and `vOnes`. -/
  vDisjoint : Disjoint vZeros vOnes
  /-- Exhaustiveness of `vZeros ∪ vOnes = univ`. -/
  vUnion : vZeros ∪ vOnes = Set.univ
  /-- Every tile has both East and West colors in `hZeros` or both in `hOnes`. -/
  hasHorizStripes :
    ∀ t ∈ tiles, (t.east ∈ hZeros ∧ t.west ∈ hZeros) ∨ (t.east ∈ hOnes ∧ t.west ∈ hOnes)
  /-- Every tile has both North and South colors in `vZeros` or both in `vOnes`. -/
  hasVertStripes :
    ∀ t ∈ tiles, (t.north ∈ vZeros ∧ t.south ∈ vZeros) ∨ (t.north ∈ vOnes ∧ t.south ∈ vOnes)

namespace StripedWangSet

section Partition

variable {I J : Type*} (S : StripedWangSet I J)

/-- Construct a `StripedWangSet` from stripe-one color sets `hOnes ⊆ I` and `vOnes ⊆ J`, setting
`hZeros := hOnesᶜ` and `vZeros := vOnesᶜ`. -/
def ofSets (tiles : Set (WangTile I J)) (hOnes : Set I) (vOnes : Set J)
    (hh : ∀ t ∈ tiles, t.east ∈ hOnes ↔ t.west ∈ hOnes)
    (hv : ∀ t ∈ tiles, t.north ∈ vOnes ↔ t.south ∈ vOnes) : StripedWangSet I J where
  tiles := tiles
  hZeros := hOnesᶜ
  hOnes := hOnes
  hDisjoint := disjoint_compl_left
  hUnion := compl_union_self hOnes
  vZeros := vOnesᶜ
  vOnes := vOnes
  vDisjoint := disjoint_compl_left
  vUnion := compl_union_self vOnes
  hasHorizStripes t ht := by
    by_cases he : t.east ∈ hOnes
    · exact Or.inr ⟨he, (hh t ht).mp he⟩
    · exact Or.inl ⟨he, mt (hh t ht).mpr he⟩
  hasVertStripes t ht := by
    by_cases hn : t.north ∈ vOnes
    · exact Or.inr ⟨hn, (hv t ht).mp hn⟩
    · exact Or.inl ⟨hn, mt (hv t ht).mpr hn⟩

theorem ofSets_def (tiles : Set (WangTile I J)) (hOnes : Set I) (vOnes : Set J)
    (hh : ∀ t ∈ tiles, t.east ∈ hOnes ↔ t.west ∈ hOnes)
    (hv : ∀ t ∈ tiles, t.north ∈ vOnes ↔ t.south ∈ vOnes) :
    (ofSets tiles hOnes vOnes hh hv).tiles = tiles ∧
      (ofSets tiles hOnes vOnes hh hv).hZeros = hOnesᶜ ∧
      (ofSets tiles hOnes vOnes hh hv).hOnes = hOnes ∧
      (ofSets tiles hOnes vOnes hh hv).vZeros = vOnesᶜ ∧
      (ofSets tiles hOnes vOnes hh hv).vOnes = vOnes :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

@[simp, grind =] theorem ofSets_tiles (tiles : Set (WangTile I J)) (hOnes : Set I) (vOnes : Set J)
    (hh : ∀ t ∈ tiles, t.east ∈ hOnes ↔ t.west ∈ hOnes)
    (hv : ∀ t ∈ tiles, t.north ∈ vOnes ↔ t.south ∈ vOnes) :
    (ofSets tiles hOnes vOnes hh hv).tiles = tiles := rfl

@[simp, grind =] theorem ofSets_hZeros (tiles : Set (WangTile I J)) (hOnes : Set I) (vOnes : Set J)
    (hh : ∀ t ∈ tiles, t.east ∈ hOnes ↔ t.west ∈ hOnes)
    (hv : ∀ t ∈ tiles, t.north ∈ vOnes ↔ t.south ∈ vOnes) :
    (ofSets tiles hOnes vOnes hh hv).hZeros = hOnesᶜ := rfl

@[simp, grind =] theorem ofSets_hOnes (tiles : Set (WangTile I J)) (hOnes : Set I) (vOnes : Set J)
    (hh : ∀ t ∈ tiles, t.east ∈ hOnes ↔ t.west ∈ hOnes)
    (hv : ∀ t ∈ tiles, t.north ∈ vOnes ↔ t.south ∈ vOnes) :
    (ofSets tiles hOnes vOnes hh hv).hOnes = hOnes := rfl

@[simp, grind =] theorem ofSets_vZeros (tiles : Set (WangTile I J)) (hOnes : Set I) (vOnes : Set J)
    (hh : ∀ t ∈ tiles, t.east ∈ hOnes ↔ t.west ∈ hOnes)
    (hv : ∀ t ∈ tiles, t.north ∈ vOnes ↔ t.south ∈ vOnes) :
    (ofSets tiles hOnes vOnes hh hv).vZeros = vOnesᶜ := rfl

@[simp, grind =] theorem ofSets_vOnes (tiles : Set (WangTile I J)) (hOnes : Set I) (vOnes : Set J)
    (hh : ∀ t ∈ tiles, t.east ∈ hOnes ↔ t.west ∈ hOnes)
    (hv : ∀ t ∈ tiles, t.north ∈ vOnes ↔ t.south ∈ vOnes) :
    (ofSets tiles hOnes vOnes hh hv).vOnes = vOnes := rfl

/-- Membership in `S.hZeros` is equivalent to non-membership in `S.hOnes`. -/
theorem mem_hZeros_iff_not_mem_hOnes {x : I} : x ∈ S.hZeros ↔ x ∉ S.hOnes := by
  refine ⟨fun hx0 hx1 ↦ S.hDisjoint.le_bot ⟨hx0, hx1⟩, fun hx1 ↦ ?_⟩
  have hx : x ∈ S.hZeros ∪ S.hOnes := S.hUnion ▸ mem_univ x
  exact hx.resolve_right hx1

/-- Membership in `S.vZeros` is equivalent to non-membership in `S.vOnes`. -/
theorem mem_vZeros_iff_not_mem_vOnes {y : J} : y ∈ S.vZeros ↔ y ∉ S.vOnes := by
  refine ⟨fun hy0 hy1 ↦ S.vDisjoint.le_bot ⟨hy0, hy1⟩, fun hy1 ↦ ?_⟩
  have hy : y ∈ S.vZeros ∪ S.vOnes := S.vUnion ▸ mem_univ y
  exact hy.resolve_right hy1

/-- For any tile in `S.tiles`, East carries a horizontal stripe iff West does. -/
theorem east_mem_hOnes_iff_west_mem_hOnes {t : WangTile I J} (ht : t ∈ S.tiles) :
    t.east ∈ S.hOnes ↔ t.west ∈ S.hOnes := by
  rcases S.hasHorizStripes t ht with ⟨he0, hw0⟩ | ⟨he1, hw1⟩
  · exact ⟨fun he1 ↦ (S.mem_hZeros_iff_not_mem_hOnes.mp he0 he1).elim,
      fun hw1 ↦ (S.mem_hZeros_iff_not_mem_hOnes.mp hw0 hw1).elim⟩
  · exact ⟨fun _ ↦ hw1, fun _ ↦ he1⟩

/-- For any tile in `S.tiles`, North carries a vertical stripe iff South does. -/
theorem north_mem_vOnes_iff_south_mem_vOnes {t : WangTile I J} (ht : t ∈ S.tiles) :
    t.north ∈ S.vOnes ↔ t.south ∈ S.vOnes := by
  rcases S.hasVertStripes t ht with ⟨hn0, hs0⟩ | ⟨hn1, hs1⟩
  · exact ⟨fun hn1 ↦ (S.mem_vZeros_iff_not_mem_vOnes.mp hn0 hn1).elim,
      fun hs1 ↦ (S.mem_vZeros_iff_not_mem_vOnes.mp hs0 hs1).elim⟩
  · exact ⟨fun _ ↦ hs1, fun _ ↦ hn1⟩

/-- Unstriped tiles
$\mathcal{T}_\square = \mathcal{T} \cap (I_0 \times J_0 \times I_0 \times J_0)$. -/
def square : Set (WangTile I J) :=
  {t ∈ S.tiles | t.east ∈ S.hZeros ∧ t.north ∈ S.vZeros ∧ t.west ∈ S.hZeros ∧ t.south ∈ S.vZeros}

/-- Vertically striped tiles
$\mathcal{T}_\boxbar = \mathcal{T} \cap (I_0 \times J_1 \times I_0 \times J_1)$. -/
def boxbar : Set (WangTile I J) :=
  {t ∈ S.tiles | t.east ∈ S.hZeros ∧ t.north ∈ S.vOnes ∧ t.west ∈ S.hZeros ∧ t.south ∈ S.vOnes}

/-- Horizontally striped tiles
$\mathcal{T}_\boxminus = \mathcal{T} \cap (I_1 \times J_0 \times I_1 \times J_0)$. -/
def boxminus : Set (WangTile I J) :=
  {t ∈ S.tiles | t.east ∈ S.hOnes ∧ t.north ∈ S.vZeros ∧ t.west ∈ S.hOnes ∧ t.south ∈ S.vZeros}

/-- Doubly striped tiles
$\mathcal{T}_\boxplus = \mathcal{T} \cap (I_1 \times J_1 \times I_1 \times J_1)$. -/
def boxplus : Set (WangTile I J) :=
  {t ∈ S.tiles | t.east ∈ S.hOnes ∧ t.north ∈ S.vOnes ∧ t.west ∈ S.hOnes ∧ t.south ∈ S.vOnes}

theorem square_def :
    S.square = {t ∈ S.tiles |
      t.east ∈ S.hZeros ∧ t.north ∈ S.vZeros ∧ t.west ∈ S.hZeros ∧ t.south ∈ S.vZeros} := rfl

theorem boxbar_def :
    S.boxbar = {t ∈ S.tiles |
      t.east ∈ S.hZeros ∧ t.north ∈ S.vOnes ∧ t.west ∈ S.hZeros ∧ t.south ∈ S.vOnes} := rfl

theorem boxminus_def :
    S.boxminus = {t ∈ S.tiles |
      t.east ∈ S.hOnes ∧ t.north ∈ S.vZeros ∧ t.west ∈ S.hOnes ∧ t.south ∈ S.vZeros} := rfl

theorem boxplus_def :
    S.boxplus = {t ∈ S.tiles |
      t.east ∈ S.hOnes ∧ t.north ∈ S.vOnes ∧ t.west ∈ S.hOnes ∧ t.south ∈ S.vOnes} := rfl

/-- Characterization of `S.square` via `S.hOnes` and `S.vOnes` on East and North edges. -/
theorem mem_square_iff_east_north {t : WangTile I J} :
    t ∈ S.square ↔ t ∈ S.tiles ∧ t.east ∉ S.hOnes ∧ t.north ∉ S.vOnes := by
  simp only [square_def, Set.mem_ofPred, S.mem_hZeros_iff_not_mem_hOnes,
    S.mem_vZeros_iff_not_mem_vOnes]
  refine ⟨fun ⟨ht, he, hn, _, _⟩ ↦ ⟨ht, he, hn⟩, fun ⟨ht, he, hn⟩ ↦ ⟨ht, he, hn,
    mt (S.east_mem_hOnes_iff_west_mem_hOnes ht).mpr he,
    mt (S.north_mem_vOnes_iff_south_mem_vOnes ht).mpr hn⟩⟩

/-- Characterization of `S.boxbar` via `S.hOnes` and `S.vOnes` on East and North edges. -/
theorem mem_boxbar_iff_east_north {t : WangTile I J} :
    t ∈ S.boxbar ↔ t ∈ S.tiles ∧ t.east ∉ S.hOnes ∧ t.north ∈ S.vOnes := by
  simp only [boxbar_def, Set.mem_ofPred, S.mem_hZeros_iff_not_mem_hOnes]
  refine ⟨fun ⟨ht, he, hn, _, _⟩ ↦ ⟨ht, he, hn⟩, fun ⟨ht, he, hn⟩ ↦ ⟨ht, he, hn,
    mt (S.east_mem_hOnes_iff_west_mem_hOnes ht).mpr he,
    (S.north_mem_vOnes_iff_south_mem_vOnes ht).mp hn⟩⟩

/-- Characterization of `S.boxminus` via `S.hOnes` and `S.vOnes` on East and North edges. -/
theorem mem_boxminus_iff_east_north {t : WangTile I J} :
    t ∈ S.boxminus ↔ t ∈ S.tiles ∧ t.east ∈ S.hOnes ∧ t.north ∉ S.vOnes := by
  simp only [boxminus_def, Set.mem_ofPred, S.mem_vZeros_iff_not_mem_vOnes]
  refine ⟨fun ⟨ht, he, hn, _, _⟩ ↦ ⟨ht, he, hn⟩, fun ⟨ht, he, hn⟩ ↦ ⟨ht, he, hn,
    (S.east_mem_hOnes_iff_west_mem_hOnes ht).mp he,
    mt (S.north_mem_vOnes_iff_south_mem_vOnes ht).mpr hn⟩⟩

/-- Characterization of `S.boxplus` via `S.hOnes` and `S.vOnes` on East and North edges. -/
theorem mem_boxplus_iff_east_north {t : WangTile I J} :
    t ∈ S.boxplus ↔ t ∈ S.tiles ∧ t.east ∈ S.hOnes ∧ t.north ∈ S.vOnes := by
  simp only [boxplus_def, Set.mem_ofPred]
  refine ⟨fun ⟨ht, he, hn, _, _⟩ ↦ ⟨ht, he, hn⟩, fun ⟨ht, he, hn⟩ ↦ ⟨ht, he, hn,
    (S.east_mem_hOnes_iff_west_mem_hOnes ht).mp he,
    (S.north_mem_vOnes_iff_south_mem_vOnes ht).mp hn⟩⟩

/-- Partition piece of `S.tiles` indexed by `StripeType`. -/
def part : StripeType → Set (WangTile I J)
  | .square => S.square
  | .boxminus => S.boxminus
  | .boxbar => S.boxbar
  | .boxplus => S.boxplus

theorem part_def (s : StripeType) :
    S.part s = match s with
      | .square => S.square
      | .boxminus => S.boxminus
      | .boxbar => S.boxbar
      | .boxplus => S.boxplus := rfl

@[simp, grind =] theorem part_square : S.part .square = S.square := rfl
@[simp, grind =] theorem part_boxminus : S.part .boxminus = S.boxminus := rfl
@[simp, grind =] theorem part_boxbar : S.part .boxbar = S.boxbar := rfl
@[simp, grind =] theorem part_boxplus : S.part .boxplus = S.boxplus := rfl

/-- Every stripe part is contained in `S.tiles`. -/
theorem part_subset_tiles (s : StripeType) : S.part s ⊆ S.tiles := by
  cases s <;> exact fun _ h ↦ h.1

/-- Tiles carrying a vertical stripe ($\mathcal{T}_\boxbar \cup \mathcal{T}_\boxplus$). -/
def vertStriped : Set (WangTile I J) :=
  S.boxbar ∪ S.boxplus

theorem vertStriped_def : S.vertStriped = S.boxbar ∪ S.boxplus := rfl

/-- Tiles carrying a horizontal stripe ($\mathcal{T}_\boxminus \cup \mathcal{T}_\boxplus$). -/
def horizStriped : Set (WangTile I J) :=
  S.boxminus ∪ S.boxplus

theorem horizStriped_def : S.horizStriped = S.boxminus ∪ S.boxplus := rfl

/-- `S.tiles` decomposes as `S.square ∪ S.boxbar ∪ S.boxminus ∪ S.boxplus`. -/
theorem tiles_eq_union : S.tiles = S.square ∪ S.boxbar ∪ S.boxminus ∪ S.boxplus := by
  ext t
  simp only [mem_union, S.mem_square_iff_east_north, S.mem_boxbar_iff_east_north,
    S.mem_boxminus_iff_east_north, S.mem_boxplus_iff_east_north]
  by_cases he : t.east ∈ S.hOnes <;> by_cases hn : t.north ∈ S.vOnes <;> tauto

/-- The indexed union of `S.part s` over `StripeType` equals `S.tiles`. -/
theorem iUnion_part : (⋃ s : StripeType, S.part s) = S.tiles := by
  ext t
  rw [mem_iUnion, S.tiles_eq_union]
  simp only [mem_union]
  constructor
  · rintro ⟨s, hs⟩
    cases s <;> simp_all
  · rintro (((h | h) | h) | h)
    · exact ⟨.square, h⟩
    · exact ⟨.boxbar, h⟩
    · exact ⟨.boxminus, h⟩
    · exact ⟨.boxplus, h⟩

/-- The four stripe parts `S.part s` are pairwise disjoint. -/
theorem pairwise_disjoint_part : Pairwise (fun s₁ s₂ ↦ Disjoint (S.part s₁) (S.part s₂)) := by
  intro s₁ s₂ hne
  rw [disjoint_left]
  intro t h₁ h₂
  cases s₁ <;> cases s₂ <;>
    simp_all [S.mem_square_iff_east_north, S.mem_boxbar_iff_east_north,
      S.mem_boxminus_iff_east_north, S.mem_boxplus_iff_east_north]

/-- A tile belongs to `S.vertStriped` iff it belongs to `S.tiles` and its North edge lies in
`S.vOnes`. -/
theorem mem_vertStriped_iff {t : WangTile I J} :
    t ∈ S.vertStriped ↔ t ∈ S.tiles ∧ t.north ∈ S.vOnes := by
  rw [vertStriped_def, mem_union, S.mem_boxbar_iff_east_north, S.mem_boxplus_iff_east_north]
  by_cases he : t.east ∈ S.hOnes <;> tauto

/-- A tile belongs to `S.horizStriped` iff it belongs to `S.tiles` and its East edge lies in
`S.hOnes`. -/
theorem mem_horizStriped_iff {t : WangTile I J} :
    t ∈ S.horizStriped ↔ t ∈ S.tiles ∧ t.east ∈ S.hOnes := by
  rw [horizStriped_def, mem_union, S.mem_boxminus_iff_east_north, S.mem_boxplus_iff_east_north]
  by_cases hn : t.north ∈ S.vOnes <;> tauto

/-- Classifies any Wang tile into `StripeType` according to whether its East edge lies in `S.hOnes`
and its North edge lies in `S.vOnes`. -/
noncomputable def stripeTypeOf (t : WangTile I J) : StripeType := by
  classical
  exact if t.east ∈ S.hOnes then
    if t.north ∈ S.vOnes then .boxplus else .boxminus
  else
    if t.north ∈ S.vOnes then .boxbar else .square

theorem stripeTypeOf_def (t : WangTile I J)
    [Decidable (t.east ∈ S.hOnes)] [Decidable (t.north ∈ S.vOnes)] :
    S.stripeTypeOf t =
      if t.east ∈ S.hOnes then
        if t.north ∈ S.vOnes then .boxplus else .boxminus
      else
        if t.north ∈ S.vOnes then .boxbar else .square := by
  dsimp only [stripeTypeOf]
  by_cases he : t.east ∈ S.hOnes <;> by_cases hn : t.north ∈ S.vOnes <;> simp [he, hn]

@[simp, grind =] theorem mem_part_iff_stripeTypeOf {t : WangTile I J} (ht : t ∈ S.tiles)
    (s : StripeType) : t ∈ S.part s ↔ S.stripeTypeOf t = s := by
  classical
  rw [S.stripeTypeOf_def]
  cases s <;>
    by_cases he : t.east ∈ S.hOnes <;>
    by_cases hn : t.north ∈ S.vOnes <;>
    simp [ht, he, hn, S.mem_square_iff_east_north, S.mem_boxbar_iff_east_north,
      S.mem_boxminus_iff_east_north, S.mem_boxplus_iff_east_north]

/-- Every tile `t ∈ S.tiles` lies in `S.part (S.stripeTypeOf t)`. -/
theorem mem_part_stripeTypeOf {t : WangTile I J} (ht : t ∈ S.tiles) :
    t ∈ S.part (S.stripeTypeOf t) :=
  (S.mem_part_iff_stripeTypeOf ht _).mpr rfl

/-! ### Row/column stripe constancy and Cartesian box factorization -/

private lemma horizStriped_step {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w)
    (i j : ℤ) : w (i, j) ∈ S.horizStriped ↔ w (i + 1, j) ∈ S.horizStriped := by
  have hew : (w (i, j)).east = (w (i + 1, j)).west :=
    (isWangConfig_iff_int.mp hw.isWangConfig i j).1
  rw [S.mem_horizStriped_iff, S.mem_horizStriped_iff, and_iff_right (hw.mem (i, j)),
    and_iff_right (hw.mem (i + 1, j)), hew,
    (S.east_mem_hOnes_iff_west_mem_hOnes (hw.mem (i + 1, j))).symm]

private lemma vertStriped_step {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w)
    (i j : ℤ) : w (i, j) ∈ S.vertStriped ↔ w (i, j + 1) ∈ S.vertStriped := by
  have hns : (w (i, j)).north = (w (i, j + 1)).south :=
    (isWangConfig_iff_int.mp hw.isWangConfig i j).2
  rw [S.mem_vertStriped_iff, S.mem_vertStriped_iff, and_iff_right (hw.mem (i, j)),
    and_iff_right (hw.mem (i, j + 1)), hns,
    (S.north_mem_vOnes_iff_south_mem_vOnes (hw.mem (i, j + 1))).symm]

/-- In any valid `S.tiles`-tiling `w`, horizontal stripe presence is constant along each row `j`. -/
theorem horizStriped_iff_row {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w)
    (i j : ℤ) : w (i, j) ∈ S.horizStriped ↔ w (0, j) ∈ S.horizStriped := by
  induction i using Int.induction_on with
  | zero => exact Iff.rfl
  | succ k ih => exact (S.horizStriped_step hw k j).symm.trans ih
  | pred k ih =>
    have hstep := S.horizStriped_step hw (-(k : ℤ) - 1) j
    rw [sub_add_cancel] at hstep
    exact hstep.trans ih

/-- In any valid `S.tiles`-tiling `w`, vertical stripe presence is constant along each column
`i`. -/
theorem vertStriped_iff_col {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w)
    (i j : ℤ) : w (i, j) ∈ S.vertStriped ↔ w (i, 0) ∈ S.vertStriped := by
  induction j using Int.induction_on with
  | zero => exact Iff.rfl
  | succ k ih => exact (S.vertStriped_step hw i k).symm.trans ih
  | pred k ih =>
    have hstep := S.vertStriped_step hw i (-(k : ℤ) - 1)
    rw [sub_add_cancel] at hstep
    exact hstep.trans ih

private lemma card_filter_prod_pred (w : ℤ × ℤ → WangTile I J)
    (X Y : Finset ℤ) (P : ℤ → Prop) [DecidablePred P]
    (Q : ℤ → Prop) [DecidablePred Q] (R : WangTile I J → Prop) [DecidablePred R]
    (hR : ∀ i ∈ X, ∀ j ∈ Y, (R (w (i, j)) ↔ P i ∧ Q j)) :
    ((X ×ˢ Y).filter (fun n ↦ R (w n))).card = (X.filter P).card * (Y.filter Q).card := by
  have heq : (X ×ˢ Y).filter (fun n ↦ R (w n)) = (X.filter P) ×ˢ (Y.filter Q) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨⟨hi, hj⟩, hr⟩ ↦ ⟨⟨hi, ((hR i hi j hj).mp hr).1⟩, ⟨hj, ((hR i hi j hj).mp hr).2⟩⟩,
      fun ⟨⟨hi, hp⟩, ⟨hj, hq⟩⟩ ↦ ⟨⟨hi, hj⟩, (hR i hi j hj).mpr ⟨hp, hq⟩⟩⟩
  rw [heq, Finset.card_product]

/-- Count of vertically striped tiles of a valid tiling `w` on `X ×ˢ Y` as a product of column and
row counts. -/
theorem card_filter_prod_vertStriped {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w)
    (X Y : Finset ℤ) [DecidablePred (· ∈ S.vertStriped)] :
    ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.vertStriped)).card =
      (X.filter (fun i ↦ w (i, 0) ∈ S.vertStriped)).card * Y.card := by
  rw [show Y.card = (Y.filter (fun _ ↦ True)).card by simp]
  exact card_filter_prod_pred w X Y (fun i ↦ w (i, 0) ∈ S.vertStriped) (fun _ ↦ True)
    (· ∈ S.vertStriped) fun i _ j _ ↦ by simp [S.vertStriped_iff_col hw i j]

/-- Count of horizontally striped tiles of a valid tiling `w` on `X ×ˢ Y` as a product of column
and row counts. -/
theorem card_filter_prod_horizStriped {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w)
    (X Y : Finset ℤ) [DecidablePred (· ∈ S.horizStriped)] :
    ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.horizStriped)).card =
      X.card * (Y.filter (fun j ↦ w (0, j) ∈ S.horizStriped)).card := by
  rw [show X.card = (X.filter (fun _ ↦ True)).card by simp]
  exact card_filter_prod_pred w X Y (fun _ ↦ True) (fun j ↦ w (0, j) ∈ S.horizStriped)
    (· ∈ S.horizStriped) fun i _ j _ ↦ by simp [S.horizStriped_iff_row hw i j]

/-- Product factorization of `#((X ×ˢ Y).filter (w · ∈ S.square))` in a valid tiling `w`. -/
theorem card_filter_prod_square {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w)
    (X Y : Finset ℤ) [DecidablePred (· ∈ S.square)] [DecidablePred (· ∈ S.vertStriped)]
    [DecidablePred (· ∈ S.horizStriped)] :
    ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.square)).card =
      (X.filter (fun i ↦ w (i, 0) ∉ S.vertStriped)).card *
        (Y.filter (fun j ↦ w (0, j) ∉ S.horizStriped)).card := by
  refine card_filter_prod_pred w X Y (fun i ↦ w (i, 0) ∉ S.vertStriped)
    (fun j ↦ w (0, j) ∉ S.horizStriped) (· ∈ S.square) fun i _ j _ ↦ ?_
  rw [← S.vertStriped_iff_col hw i j, ← S.horizStriped_iff_row hw i j,
    S.mem_square_iff_east_north, S.mem_vertStriped_iff, S.mem_horizStriped_iff]
  have hmem := hw.mem (i, j)
  tauto

/-- Product factorization of `#((X ×ˢ Y).filter (w · ∈ S.boxminus))` in a valid tiling `w`. -/
theorem card_filter_prod_boxminus {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w)
    (X Y : Finset ℤ) [DecidablePred (· ∈ S.boxminus)] [DecidablePred (· ∈ S.vertStriped)]
    [DecidablePred (· ∈ S.horizStriped)] :
    ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.boxminus)).card =
      (X.filter (fun i ↦ w (i, 0) ∉ S.vertStriped)).card *
        (Y.filter (fun j ↦ w (0, j) ∈ S.horizStriped)).card := by
  refine card_filter_prod_pred w X Y (fun i ↦ w (i, 0) ∉ S.vertStriped)
    (fun j ↦ w (0, j) ∈ S.horizStriped) (· ∈ S.boxminus) fun i _ j _ ↦ ?_
  rw [← S.vertStriped_iff_col hw i j, ← S.horizStriped_iff_row hw i j,
    S.mem_boxminus_iff_east_north, S.mem_vertStriped_iff, S.mem_horizStriped_iff]
  have hmem := hw.mem (i, j)
  tauto

/-- Product factorization of `#((X ×ˢ Y).filter (w · ∈ S.boxbar))` in a valid tiling `w`. -/
theorem card_filter_prod_boxbar {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w)
    (X Y : Finset ℤ) [DecidablePred (· ∈ S.boxbar)] [DecidablePred (· ∈ S.vertStriped)]
    [DecidablePred (· ∈ S.horizStriped)] :
    ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.boxbar)).card =
      (X.filter (fun i ↦ w (i, 0) ∈ S.vertStriped)).card *
        (Y.filter (fun j ↦ w (0, j) ∉ S.horizStriped)).card := by
  refine card_filter_prod_pred w X Y (fun i ↦ w (i, 0) ∈ S.vertStriped)
    (fun j ↦ w (0, j) ∉ S.horizStriped) (· ∈ S.boxbar) fun i _ j _ ↦ ?_
  rw [← S.vertStriped_iff_col hw i j, ← S.horizStriped_iff_row hw i j,
    S.mem_boxbar_iff_east_north, S.mem_vertStriped_iff, S.mem_horizStriped_iff]
  have hmem := hw.mem (i, j)
  tauto

/-- Product factorization of `#((X ×ˢ Y).filter (w · ∈ S.boxplus))` in a valid tiling `w`. -/
theorem card_filter_prod_boxplus {w : ℤ × ℤ → WangTile I J} (hw : IsWangTiling S.tiles w)
    (X Y : Finset ℤ) [DecidablePred (· ∈ S.boxplus)] [DecidablePred (· ∈ S.vertStriped)]
    [DecidablePred (· ∈ S.horizStriped)] :
    ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.boxplus)).card =
      (X.filter (fun i ↦ w (i, 0) ∈ S.vertStriped)).card *
        (Y.filter (fun j ↦ w (0, j) ∈ S.horizStriped)).card := by
  refine card_filter_prod_pred w X Y (fun i ↦ w (i, 0) ∈ S.vertStriped)
    (fun j ↦ w (0, j) ∈ S.horizStriped) (· ∈ S.boxplus) fun i _ j _ ↦ ?_
  rw [← S.vertStriped_iff_col hw i j, ← S.horizStriped_iff_row hw i j,
    S.mem_boxplus_iff_east_north, S.mem_vertStriped_iff, S.mem_horizStriped_iff]
  have hmem := hw.mem (i, j)
  tauto

/-- On any nonempty Cartesian box `X ×ˢ Y`, the normalized weighted sum of `quadVertex A B C D s`
weighted by the stripe-part counts of a valid tiling `w` equals `quadEval A B C D α_XY β_XY`, where
`α_XY` and `β_XY` are the vertical and horizontal stripe frequencies on `X ×ˢ Y`. -/
theorem inv_card_smul_sum_part_quadVertex_eq_quadEval {w : ℤ × ℤ → WangTile I J}
    (hw : IsWangTiling S.tiles w) {X Y : Finset ℤ} (hX : X.Nonempty) (hY : Y.Nonempty)
    (A B C D : ℝ × ℝ) [instPart : ∀ s, DecidablePred (· ∈ S.part s)]
    [DecidablePred (· ∈ S.vertStriped)] [DecidablePred (· ∈ S.horizStriped)] :
    (((X ×ˢ Y).card : ℝ))⁻¹ •
        ∑ s : StripeType,
          (((X ×ˢ Y).filter (fun n ↦ w n ∈ S.part s)).card : ℝ) • quadVertex A B C D s =
      quadEval A B C D
        ((((X ×ˢ Y).filter (fun n ↦ w n ∈ S.vertStriped)).card : ℝ) / ((X ×ˢ Y).card : ℝ))
        ((((X ×ˢ Y).filter (fun n ↦ w n ∈ S.horizStriped)).card : ℝ) / ((X ×ˢ Y).card : ℝ)) := by
  have : DecidablePred (· ∈ S.square) := instPart .square
  have : DecidablePred (· ∈ S.boxminus) := instPart .boxminus
  have : DecidablePred (· ∈ S.boxbar) := instPart .boxbar
  have : DecidablePred (· ∈ S.boxplus) := instPart .boxplus
  have hXc : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hX.card_pos.ne'
  have hYc : (Y.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hY.card_pos.ne'
  let x₁ : ℝ := ((X.filter (fun i ↦ w (i, 0) ∈ S.vertStriped)).card : ℝ)
  let x₀ : ℝ := ((X.filter (fun i ↦ w (i, 0) ∉ S.vertStriped)).card : ℝ)
  let y₁ : ℝ := ((Y.filter (fun j ↦ w (0, j) ∈ S.horizStriped)).card : ℝ)
  let y₀ : ℝ := ((Y.filter (fun j ↦ w (0, j) ∉ S.horizStriped)).card : ℝ)
  have hx_sum : x₁ + x₀ = (X.card : ℝ) := by
    dsimp only [x₁, x₀]
    exact_mod_cast X.card_filter_add_card_filter_not (fun i ↦ w (i, 0) ∈ S.vertStriped)
  have hy_sum : y₁ + y₀ = (Y.card : ℝ) := by
    dsimp only [y₁, y₀]
    exact_mod_cast Y.card_filter_add_card_filter_not (fun j ↦ w (0, j) ∈ S.horizStriped)
  have hα : ((((X ×ˢ Y).filter (fun n ↦ w n ∈ S.vertStriped)).card : ℝ) / ((X ×ˢ Y).card : ℝ)) =
      x₁ / (X.card : ℝ) := by
    rw [S.card_filter_prod_vertStriped hw X Y, Finset.card_product, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_right _ _ hYc]
  have hβ : ((((X ×ˢ Y).filter (fun n ↦ w n ∈ S.horizStriped)).card : ℝ) / ((X ×ˢ Y).card : ℝ)) =
      y₁ / (Y.card : ℝ) := by
    rw [S.card_filter_prod_horizStriped hw X Y, Finset.card_product, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_left _ _ hXc]
  have h1α : 1 - x₁ / (X.card : ℝ) = x₀ / (X.card : ℝ) := by
    rw [one_sub_div hXc, ← hx_sum, add_sub_cancel_left]
  have h1β : 1 - y₁ / (Y.card : ℝ) = y₀ / (Y.card : ℝ) := by
    rw [one_sub_div hYc, ← hy_sum, add_sub_cancel_left]
  have hsq : ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.part .square)).card =
      ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.square)).card :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
  have hbm : ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.part .boxminus)).card =
      ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.boxminus)).card :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
  have hbb : ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.part .boxbar)).card =
      ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.boxbar)).card :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
  have hbp : ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.part .boxplus)).card =
      ((X ×ˢ Y).filter (fun n ↦ w n ∈ S.boxplus)).card :=
    congrArg Finset.card (Finset.filter_congr fun _ _ ↦ Iff.rfl)
  rw [StripeType.sum_univ, hα, hβ, hsq, hbm, hbb, hbp, quadVertex_square, quadVertex_boxminus,
    quadVertex_boxbar, quadVertex_boxplus, S.card_filter_prod_square hw X Y,
    S.card_filter_prod_boxminus hw X Y, S.card_filter_prod_boxbar hw X Y,
    S.card_filter_prod_boxplus hw X Y, Finset.card_product]
  simp only [Nat.cast_mul]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    quadEval_fst, quadEval_snd, h1α, h1β] <;>
    (field_simp; ring)

/-! ### Quadrilateral determination by edge encodings -/

/-- `S` **determines the quadrilateral** $ABDC$ via the edge-label encodings
`vv : I → ℝ × ℝ` and `hh : J → ℝ × ℝ` if for every stripe type `s` and every tile `t ∈ S.part s`,
`vv t.east + hh t.north - vv t.west - hh t.south = quadVertex A B C D s`. -/
def DeterminesQuadWith (vv : I → ℝ × ℝ) (hh : J → ℝ × ℝ) (A B C D : ℝ × ℝ) : Prop :=
  ∀ s : StripeType, ∀ t ∈ S.part s,
    vv t.east + hh t.north - vv t.west - hh t.south = quadVertex A B C D s

theorem determinesQuadWith_def (vv : I → ℝ × ℝ) (hh : J → ℝ × ℝ) (A B C D : ℝ × ℝ) :
    S.DeterminesQuadWith vv hh A B C D =
      ∀ s : StripeType, ∀ t ∈ S.part s,
        vv t.east + hh t.north - vv t.west - hh t.south = quadVertex A B C D s := rfl

/-- Equivalence of `S.DeterminesQuadWith vv hh A B C D` with the four explicit clauses on
`S.square`, `S.boxminus`, `S.boxbar`, and `S.boxplus`. -/
theorem determinesQuadWith_iff_four {vv : I → ℝ × ℝ} {hh : J → ℝ × ℝ} {A B C D : ℝ × ℝ} :
    S.DeterminesQuadWith vv hh A B C D ↔
      (∀ t ∈ S.square, vv t.east + hh t.north - vv t.west - hh t.south = A) ∧
      (∀ t ∈ S.boxminus, vv t.east + hh t.north - vv t.west - hh t.south = B) ∧
      (∀ t ∈ S.boxbar, vv t.east + hh t.north - vv t.west - hh t.south = C) ∧
      (∀ t ∈ S.boxplus, vv t.east + hh t.north - vv t.west - hh t.south = D) := by
  refine ⟨fun h ↦ ⟨h .square, h .boxminus, h .boxbar, h .boxplus⟩, fun ⟨h1, h2, h3, h4⟩ s ↦ ?_⟩
  cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

/-- If `S.DeterminesQuadWith vv hh A B C D`, then every tile `t ∈ S.tiles` satisfies
`vv t.east + hh t.north - vv t.west - hh t.south = quadVertex A B C D (S.stripeTypeOf t)`. -/
theorem DeterminesQuadWith.eq_quadVertex_stripeTypeOf {S : StripedWangSet I J}
    {vv : I → ℝ × ℝ} {hh : J → ℝ × ℝ} {A B C D : ℝ × ℝ}
    (hd : S.DeterminesQuadWith vv hh A B C D) {t : WangTile I J} (ht : t ∈ S.tiles) :
    vv t.east + hh t.north - vv t.west - hh t.south = quadVertex A B C D (S.stripeTypeOf t) :=
  hd (S.stripeTypeOf t) t (S.mem_part_stripeTypeOf ht)

/-- When `S.DeterminesQuadWith vv hh A B C D`, the normalized sum of edge-label differences of a
valid tiling `w` over any nonempty box `X ×ˢ Y` equals `quadEval A B C D α_XY β_XY`. -/
theorem inv_card_smul_sum_prod_eq_quadEval {vv : I → ℝ × ℝ} {hh : J → ℝ × ℝ} {A B C D : ℝ × ℝ}
    (hd : S.DeterminesQuadWith vv hh A B C D) {w : ℤ × ℤ → WangTile I J}
    (hw : IsWangTiling S.tiles w) {X Y : Finset ℤ} (hX : X.Nonempty) (hY : Y.Nonempty)
    [DecidablePred (· ∈ S.vertStriped)] [DecidablePred (· ∈ S.horizStriped)] :
    (((X ×ˢ Y).card : ℝ))⁻¹ •
        ∑ n ∈ X ×ˢ Y, (vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south) =
      quadEval A B C D
        ((((X ×ˢ Y).filter (fun n ↦ w n ∈ S.vertStriped)).card : ℝ) / ((X ×ˢ Y).card : ℝ))
        ((((X ×ˢ Y).filter (fun n ↦ w n ∈ S.horizStriped)).card : ℝ) / ((X ×ˢ Y).card : ℝ)) := by
  let hv_inst := ‹DecidablePred (· ∈ S.vertStriped)›
  let hh_inst := ‹DecidablePred (· ∈ S.horizStriped)›
  classical
  have hsum : ∑ n ∈ X ×ˢ Y, (vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south) =
      ∑ s : StripeType,
        (((X ×ˢ Y).filter (fun n ↦ w n ∈ S.part s)).card : ℝ) • quadVertex A B C D s := by
    have hrew : ∑ n ∈ X ×ˢ Y, (vv (w n).east + hh (w n).north - vv (w n).west - hh (w n).south) =
        ∑ n ∈ X ×ˢ Y, quadVertex A B C D (S.stripeTypeOf (w n)) :=
      Finset.sum_congr rfl fun n _ ↦ hd.eq_quadVertex_stripeTypeOf (hw.mem n)
    rw [hrew, ← Finset.sum_fiberwise_of_maps_to
      (g := fun n ↦ S.stripeTypeOf (w n)) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hfilt : (X ×ˢ Y).filter (fun n ↦ S.stripeTypeOf (w n) = s) =
        (X ×ˢ Y).filter (fun n ↦ w n ∈ S.part s) :=
      Finset.filter_congr fun n _ ↦ (S.mem_part_iff_stripeTypeOf (hw.mem n) s).symm
    rw [Finset.sum_congr rfl (fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]), hfilt,
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  have hv_eq : @Finset.filter _ (fun n ↦ w n ∈ S.vertStriped) (fun n ↦ hv_inst (w n)) (X ×ˢ Y) =
      (X ×ˢ Y).filter (fun n ↦ w n ∈ S.vertStriped) :=
    Finset.filter_congr_decidable _ _ _
  have hh_eq : @Finset.filter _ (fun n ↦ w n ∈ S.horizStriped) (fun n ↦ hh_inst (w n)) (X ×ˢ Y) =
      (X ×ˢ Y).filter (fun n ↦ w n ∈ S.horizStriped) :=
    Finset.filter_congr_decidable _ _ _
  rw [hsum, hv_eq, hh_eq, S.inv_card_smul_sum_part_quadVertex_eq_quadEval hw hX hY A B C D]

/-- `S` **determines the quadrilateral** $ABDC$ if there exist edge-label encodings
`vv : I → ℝ × ℝ` and `hh : J → ℝ × ℝ` satisfying `S.DeterminesQuadWith vv hh A B C D`. -/
def DeterminesQuad (A B C D : ℝ × ℝ) : Prop :=
  ∃ (vv : I → ℝ × ℝ) (hh : J → ℝ × ℝ), S.DeterminesQuadWith vv hh A B C D

theorem determinesQuad_def (A B C D : ℝ × ℝ) :
    S.DeterminesQuad A B C D =
      ∃ (vv : I → ℝ × ℝ) (hh : J → ℝ × ℝ), S.DeterminesQuadWith vv hh A B C D := rfl

@[simp, grind =] theorem determinesQuad_iff {A B C D : ℝ × ℝ} :
    S.DeterminesQuad A B C D ↔
      ∃ (vv : I → ℝ × ℝ) (hh : J → ℝ × ℝ), S.DeterminesQuadWith vv hh A B C D := Iff.rfl

end Partition

end StripedWangSet

/-! ### Matrix encoding of striped Wang tiles -/

/-- The $n \times (n + 1)$ projection matrix `(0 | I_n)` dropping row `0`. For `n = 2`, this is
$\begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$. -/
def dropFirstRow (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ if j = i.succ then 1 else 0

theorem dropFirstRow_def (n : ℕ) :
    dropFirstRow n = Matrix.of fun i j ↦ if j = i.succ then 1 else 0 := rfl

@[simp, grind =] theorem dropFirstRow_apply (n : ℕ) (i : Fin n) (j : Fin (n + 1)) :
    dropFirstRow n i j = if j = i.succ then 1 else 0 := rfl

/-- The signed edge-sum vector $(1, 1, -1, -1)^T \in \mathbb{R}^4$. -/
def edgeSignVec : Fin 4 → ℝ :=
  ![1, 1, -1, -1]

theorem edgeSignVec_def : edgeSignVec = ![1, 1, -1, -1] := rfl

namespace StripedWangSet

section MatrixEncoding

variable {I J : Type*} (S : StripedWangSet I J)

/-- Encodes a Wang tile `t : WangTile I J` as an `(n + 1) × 4` real matrix whose row `0` records
the stripe indicators `(𝕀_{hOnes}(east), 𝕀_{vOnes}(north), 𝕀_{hOnes}(west), 𝕀_{vOnes}(south))` and
whose remaining `n` rows have columns `(vv east, hh north, vv west, hh south)`. -/
noncomputable def tileMatrix {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    (t : WangTile I J) : Matrix (Fin (n + 1)) (Fin 4) ℝ := by
  classical
  exact Matrix.of (Fin.cases
    ![if t.east ∈ S.hOnes then 1 else 0,
      if t.north ∈ S.vOnes then 1 else 0,
      if t.west ∈ S.hOnes then 1 else 0,
      if t.south ∈ S.vOnes then 1 else 0]
    (fun i ↦ ![vv t.east i, hh t.north i, vv t.west i, hh t.south i]))

theorem tileMatrix_def {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ) (t : WangTile I J) :
    S.tileMatrix vv hh t = Matrix.of (Fin.cases
      ![S.hOnes.indicator 1 t.east,
        S.vOnes.indicator 1 t.north,
        S.hOnes.indicator 1 t.west,
        S.vOnes.indicator 1 t.south]
      (fun i ↦ ![vv t.east i, hh t.north i, vv t.west i, hh t.south i])) := by
  classical
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> fin_cases j <;> simp [tileMatrix, Set.indicator_apply]

@[simp, grind =] theorem tileMatrix_zero_zero {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    (t : WangTile I J) :
    S.tileMatrix vv hh t 0 0 = S.hOnes.indicator 1 t.east := by
  simp [tileMatrix_def]

@[simp, grind =] theorem tileMatrix_zero_one {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    (t : WangTile I J) :
    S.tileMatrix vv hh t 0 1 = S.vOnes.indicator 1 t.north := by
  simp [tileMatrix_def]

@[simp, grind =] theorem tileMatrix_zero_two {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    (t : WangTile I J) :
    S.tileMatrix vv hh t 0 2 = S.hOnes.indicator 1 t.west := by
  simp [tileMatrix_def]

@[simp, grind =] theorem tileMatrix_zero_three {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    (t : WangTile I J) :
    S.tileMatrix vv hh t 0 3 = S.vOnes.indicator 1 t.south := by
  simp [tileMatrix_def]

@[simp, grind =] theorem tileMatrix_succ_zero {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    (t : WangTile I J) (i : Fin n) :
    S.tileMatrix vv hh t i.succ 0 = vv t.east i := by
  simp [tileMatrix_def]

@[simp, grind =] theorem tileMatrix_succ_one {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    (t : WangTile I J) (i : Fin n) :
    S.tileMatrix vv hh t i.succ 1 = hh t.north i := by
  simp [tileMatrix_def]

@[simp, grind =] theorem tileMatrix_succ_two {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    (t : WangTile I J) (i : Fin n) :
    S.tileMatrix vv hh t i.succ 2 = vv t.west i := by
  simp [tileMatrix_def]

@[simp, grind =] theorem tileMatrix_succ_three {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    (t : WangTile I J) (i : Fin n) :
    S.tileMatrix vv hh t i.succ 3 = hh t.south i := by
  simp [tileMatrix_def]

private lemma indicator_one_eq_zero_iff {α : Type*} (A : Set α) (x : α) :
    A.indicator (1 : α → ℝ) x = 0 ↔ x ∉ A := by
  classical
  simp [Set.indicator_apply]

private lemma indicator_one_eq_one_iff {α : Type*} (A : Set α) (x : α) :
    A.indicator (1 : α → ℝ) x = 1 ↔ x ∈ A := by
  classical
  simp [Set.indicator_apply]

private lemma tileMatrix_row_zero_eq_iff {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    (t : WangTile I J) (b₀ b₁ b₂ b₃ : ℝ) :
    S.tileMatrix vv hh t 0 = ![b₀, b₁, b₂, b₃] ↔
      S.hOnes.indicator 1 t.east = b₀ ∧
        S.vOnes.indicator 1 t.north = b₁ ∧
        S.hOnes.indicator 1 t.west = b₂ ∧
        S.vOnes.indicator 1 t.south = b₃ := by
  constructor
  · intro hrow
    have c0 := congrFun hrow 0
    have c1 := congrFun hrow 1
    have c2 := congrFun hrow 2
    have c3 := congrFun hrow 3
    simpa using ⟨c0, c1, c2, c3⟩
  · rintro ⟨c0, c1, c2, c3⟩
    ext j
    fin_cases j <;> simpa using ‹_›

/-- First-row characterization of `S.square`: row `0` of `S.tileMatrix` is `(0, 0, 0, 0)`. -/
theorem mem_square_iff_tileMatrix_row_zero {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    {t : WangTile I J} :
    t ∈ S.square ↔ t ∈ S.tiles ∧ S.tileMatrix vv hh t 0 = ![0, 0, 0, 0] := by
  simp only [S.square_def, Set.mem_ofPred, S.mem_hZeros_iff_not_mem_hOnes,
    S.mem_vZeros_iff_not_mem_vOnes, S.tileMatrix_row_zero_eq_iff, indicator_one_eq_zero_iff]

/-- First-row characterization of `S.boxbar`: row `0` of `S.tileMatrix` is `(0, 1, 0, 1)`. -/
theorem mem_boxbar_iff_tileMatrix_row_zero {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    {t : WangTile I J} :
    t ∈ S.boxbar ↔ t ∈ S.tiles ∧ S.tileMatrix vv hh t 0 = ![0, 1, 0, 1] := by
  simp only [S.boxbar_def, Set.mem_ofPred, S.mem_hZeros_iff_not_mem_hOnes,
    S.tileMatrix_row_zero_eq_iff, indicator_one_eq_zero_iff, indicator_one_eq_one_iff]

/-- First-row characterization of `S.boxminus`: row `0` of `S.tileMatrix` is `(1, 0, 1, 0)`. -/
theorem mem_boxminus_iff_tileMatrix_row_zero {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    {t : WangTile I J} :
    t ∈ S.boxminus ↔ t ∈ S.tiles ∧ S.tileMatrix vv hh t 0 = ![1, 0, 1, 0] := by
  simp only [S.boxminus_def, Set.mem_ofPred, S.mem_vZeros_iff_not_mem_vOnes,
    S.tileMatrix_row_zero_eq_iff, indicator_one_eq_zero_iff, indicator_one_eq_one_iff]

/-- First-row characterization of `S.boxplus`: row `0` of `S.tileMatrix` is `(1, 1, 1, 1)`. -/
theorem mem_boxplus_iff_tileMatrix_row_zero {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    {t : WangTile I J} :
    t ∈ S.boxplus ↔ t ∈ S.tiles ∧ S.tileMatrix vv hh t 0 = ![1, 1, 1, 1] := by
  simp only [S.boxplus_def, Set.mem_ofPred, S.tileMatrix_row_zero_eq_iff,
    indicator_one_eq_one_iff]

/-- Multiplying `dropFirstRow n * S.tileMatrix vv hh t` on the right by `(1, 1, -1, -1)^T` recovers
`vv t.east + hh t.north - vv t.west - hh t.south`. -/
theorem dropFirstRow_mul_tileMatrix_mulVec_edgeSignVec {n : ℕ} (vv : I → Fin n → ℝ)
    (hh : J → Fin n → ℝ) (t : WangTile I J) :
    (dropFirstRow n * S.tileMatrix vv hh t).mulVec edgeSignVec =
      vv t.east + hh t.north - vv t.west - hh t.south := by
  ext i
  have hmul (c : Fin 4) : (dropFirstRow n * S.tileMatrix vv hh t) i c =
      S.tileMatrix vv hh t i.succ c := by
    simp [Matrix.mul_apply, dropFirstRow_apply]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hmul, edgeSignVec_def,
    tileMatrix_succ_zero, tileMatrix_succ_one, tileMatrix_succ_two, tileMatrix_succ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, Pi.add_apply]
  ring

/-- Planar (`n = 2`) specialization of `dropFirstRow_mul_tileMatrix_mulVec_edgeSignVec` for
`vv : I → ℝ × ℝ` and `hh : J → ℝ × ℝ`. -/
theorem dropFirstRow_two_mul_tileMatrix_mulVec_edgeSignVec (vv : I → ℝ × ℝ) (hh : J → ℝ × ℝ)
    (t : WangTile I J) :
    (dropFirstRow 2 * S.tileMatrix (fun a ↦ ![(vv a).1, (vv a).2])
      (fun b ↦ ![(hh b).1, (hh b).2]) t).mulVec edgeSignVec =
      ![(vv t.east + hh t.north - vv t.west - hh t.south).1,
        (vv t.east + hh t.north - vv t.west - hh t.south).2] := by
  rw [S.dropFirstRow_mul_tileMatrix_mulVec_edgeSignVec]
  ext i
  fin_cases i <;> simp

/-- For any admissible Wang configuration `w`, column `0` (East) of `S.tileMatrix` at `p` equals
column `2` (West) of `S.tileMatrix` at `p + (1, 0)`. -/
theorem tileMatrix_col0_eq_shift_col2 {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangConfig w) (p : ℤ × ℤ) (i : Fin (n + 1)) :
    S.tileMatrix vv hh (w p) i 0 = S.tileMatrix vv hh (w (p + (1, 0))) i 2 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [hw.east_eq_west p]
  · simp [hw.east_eq_west p]

/-- For any admissible Wang configuration `w`, column `1` (North) of `S.tileMatrix` at `p` equals
column `3` (South) of `S.tileMatrix` at `p + (0, 1)`. -/
theorem tileMatrix_col1_eq_shift_col3 {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangConfig w) (p : ℤ × ℤ) (i : Fin (n + 1)) :
    S.tileMatrix vv hh (w p) i 1 = S.tileMatrix vv hh (w (p + (0, 1))) i 3 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [hw.north_eq_south p]
  · simp [hw.north_eq_south p]

/-- Matrix-vector form of horizontal matching in an admissible Wang configuration:
`M(w_p) (1, 0, 0, 0)^T = M(w_{p + (1, 0)}) (0, 0, 1, 0)^T`. -/
theorem tileMatrix_mulVec_e0_eq_shift_e2 {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangConfig w) (p : ℤ × ℤ) :
    (S.tileMatrix vv hh (w p)).mulVec ![1, 0, 0, 0] =
      (S.tileMatrix vv hh (w (p + (1, 0)))).mulVec ![0, 0, 1, 0] := by
  ext i
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
    S.tileMatrix_col0_eq_shift_col2 vv hh hw p i

/-- Matrix-vector form of vertical matching in an admissible Wang configuration:
`M(w_p) (0, 1, 0, 0)^T = M(w_{p + (0, 1)}) (0, 0, 0, 1)^T`. -/
theorem tileMatrix_mulVec_e1_eq_shift_e3 {n : ℕ} (vv : I → Fin n → ℝ) (hh : J → Fin n → ℝ)
    {w : ℤ × ℤ → WangTile I J} (hw : IsWangConfig w) (p : ℤ × ℤ) :
    (S.tileMatrix vv hh (w p)).mulVec ![0, 1, 0, 0] =
      (S.tileMatrix vv hh (w (p + (0, 1)))).mulVec ![0, 0, 0, 1] := by
  ext i
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using
    S.tileMatrix_col1_eq_shift_col3 vv hh hw p i

end MatrixEncoding

end StripedWangSet

/-! ### Symmetric square windows, period boxes, and asymptotic tile densities -/

/-- The symmetric square lattice window $S_K = [-K, K]^2 \subset \mathbb{Z} \times \mathbb{Z}$. -/
def symmBox (K : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)

theorem symmBox_def (K : ℕ) :
    symmBox K = Finset.Icc (-(K : ℤ)) (K : ℤ) ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ) := rfl

@[simp, grind =] theorem mem_symmBox_iff {K : ℕ} {n : ℤ × ℤ} :
    n ∈ symmBox K ↔ (-(K : ℤ) ≤ n.1 ∧ n.1 ≤ (K : ℤ)) ∧ (-(K : ℤ) ≤ n.2 ∧ n.2 ≤ (K : ℤ)) := by
  simp [symmBox_def]

@[simp] theorem card_symmBox (K : ℕ) : (symmBox K).card = (2 * K + 1) ^ 2 := by
  have h1 : (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  rw [symmBox_def, Finset.card_product, h1, sq]

/-- `symmBox K` always has strictly positive cardinality. -/
theorem card_symmBox_pos (K : ℕ) : 0 < (symmBox K).card := by
  rw [card_symmBox]
  positivity

/-- `symmBox K` is nonempty (containing `(0, 0)`). -/
theorem symmBox_nonempty (K : ℕ) : (symmBox K).Nonempty :=
  ⟨(0, 0), by simp⟩

/-- The fundamental period square $[0, p)^2 \subset \mathbb{Z} \times \mathbb{Z}$. -/
def periodBox (p : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) (p : ℤ) ×ˢ Finset.Ico (0 : ℤ) (p : ℤ)

theorem periodBox_def (p : ℕ) :
    periodBox p = Finset.Ico (0 : ℤ) (p : ℤ) ×ˢ Finset.Ico (0 : ℤ) (p : ℤ) := rfl

@[simp, grind =] theorem mem_periodBox_iff {p : ℕ} {n : ℤ × ℤ} :
    n ∈ periodBox p ↔ (0 ≤ n.1 ∧ n.1 < (p : ℤ)) ∧ (0 ≤ n.2 ∧ n.2 < (p : ℤ)) := by
  simp [periodBox_def]

@[simp] theorem card_periodBox (p : ℕ) : (periodBox p).card = p ^ 2 := by
  have h1 : (Finset.Ico (0 : ℤ) (p : ℤ)).card = p := by
    rw [Int.card_Ico]
    omega
  rw [periodBox_def, Finset.card_product, h1, sq]

/-- Empirical density of `U` in configuration `w` inside `symmBox K`. -/
noncomputable def tileBoxDensity {A : Type*} (w : ℤ × ℤ → A) (U : Set A) (K : ℕ) : ℝ := by
  classical
  exact (((symmBox K).filter (fun n ↦ w n ∈ U)).card : ℝ) / ((2 * (K : ℝ) + 1) ^ 2)

theorem tileBoxDensity_def {A : Type*} (w : ℤ × ℤ → A) (U : Set A) [DecidablePred (· ∈ U)]
    (K : ℕ) :
    tileBoxDensity w U K =
      (((symmBox K).filter (fun n ↦ w n ∈ U)).card : ℝ) / ((2 * (K : ℝ) + 1) ^ 2) := by
  dsimp only [tileBoxDensity]
  congr 3
  exact Finset.filter_congr_decidable _ _ _

/-- `tileBoxDensity w U K` is nonnegative. -/
theorem tileBoxDensity_nonneg {A : Type*} (w : ℤ × ℤ → A) (U : Set A) (K : ℕ) :
    0 ≤ tileBoxDensity w U K := by
  classical
  rw [tileBoxDensity_def]
  positivity

/-- `tileBoxDensity w U K` is bounded above by `1`. -/
theorem tileBoxDensity_le_one {A : Type*} (w : ℤ × ℤ → A) (U : Set A) (K : ℕ) :
    tileBoxDensity w U K ≤ 1 := by
  classical
  rw [tileBoxDensity_def, div_le_one (by positivity)]
  have hle : ((symmBox K).filter (fun n ↦ w n ∈ U)).card ≤ (2 * K + 1) ^ 2 :=
    (Finset.card_filter_le _ _).trans_eq (card_symmBox K)
  exact_mod_cast hle

/-- Configuration `w` has **asymptotic tile density** `d` on `U` if `tileBoxDensity w U K → d` as
`K → ∞`. -/
def HasTileDensity {A : Type*} (w : ℤ × ℤ → A) (U : Set A) (d : ℝ) : Prop :=
  Filter.Tendsto (tileBoxDensity w U) Filter.atTop (nhds d)

theorem hasTileDensity_def {A : Type*} (w : ℤ × ℤ → A) (U : Set A) (d : ℝ) :
    HasTileDensity w U d = Filter.Tendsto (tileBoxDensity w U) Filter.atTop (nhds d) := rfl

@[simp, grind =] theorem hasTileDensity_iff {A : Type*} {w : ℤ × ℤ → A} {U : Set A} {d : ℝ} :
    HasTileDensity w U d ↔ Filter.Tendsto (tileBoxDensity w U) Filter.atTop (nhds d) := Iff.rfl

/-- Uniqueness of asymptotic tile density in `ℝ`. -/
theorem HasTileDensity.unique {A : Type*} {w : ℤ × ℤ → A} {U : Set A} {d₁ d₂ : ℝ}
    (h₁ : HasTileDensity w U d₁) (h₂ : HasTileDensity w U d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Every asymptotic tile density lies in `[0, 1]`. -/
theorem HasTileDensity.mem_Icc {A : Type*} {w : ℤ × ℤ → A} {U : Set A} {d : ℝ}
    (hd : HasTileDensity w U d) : d ∈ Set.Icc 0 1 :=
  ⟨ge_of_tendsto' hd (tileBoxDensity_nonneg w U), le_of_tendsto' hd (tileBoxDensity_le_one w U)⟩

namespace StripedWangSet

/-- `w` has **vertical stripe density** `α` with respect to `S` if `S.vertStriped` has asymptotic
tile density `α` in `w`. -/
def HasVertStripeDensity {I J : Type*} (S : StripedWangSet I J) (w : ℤ × ℤ → WangTile I J)
    (α : ℝ) : Prop :=
  HasTileDensity w S.vertStriped α

theorem hasVertStripeDensity_def {I J : Type*} (S : StripedWangSet I J)
    (w : ℤ × ℤ → WangTile I J) (α : ℝ) :
    S.HasVertStripeDensity w α = HasTileDensity w S.vertStriped α := rfl

@[simp, grind =] theorem hasVertStripeDensity_iff {I J : Type*} {S : StripedWangSet I J}
    {w : ℤ × ℤ → WangTile I J} {α : ℝ} :
    S.HasVertStripeDensity w α ↔ HasTileDensity w S.vertStriped α := Iff.rfl

/-- `w` has **horizontal stripe density** `β` with respect to `S` if `S.horizStriped` has
asymptotic tile density `β` in `w`. -/
def HasHorizStripeDensity {I J : Type*} (S : StripedWangSet I J) (w : ℤ × ℤ → WangTile I J)
    (β : ℝ) : Prop :=
  HasTileDensity w S.horizStriped β

theorem hasHorizStripeDensity_def {I J : Type*} (S : StripedWangSet I J)
    (w : ℤ × ℤ → WangTile I J) (β : ℝ) :
    S.HasHorizStripeDensity w β = HasTileDensity w S.horizStriped β := rfl

@[simp, grind =] theorem hasHorizStripeDensity_iff {I J : Type*} {S : StripedWangSet I J}
    {w : ℤ × ℤ → WangTile I J} {β : ℝ} :
    S.HasHorizStripeDensity w β ↔ HasTileDensity w S.horizStriped β := Iff.rfl

end StripedWangSet

/-! ### Rational densities on doubly-periodic configurations -/

private def scaledPeriodBox (p N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (-(N : ℤ) * (p : ℤ)) ((N : ℤ) * (p : ℤ)) ×ˢ
    Finset.Ico (-(N : ℤ) * (p : ℤ)) ((N : ℤ) * (p : ℤ))

private lemma apply_add_period_mul {A : Type*} {w : ℤ × ℤ → A} {p : ℕ}
    (hpx : shift ((p : ℤ), (0 : ℤ)) w = w) (hpy : shift ((0 : ℤ), (p : ℤ)) w = w)
    (k₁ k₂ r s : ℤ) :
    w (k₁ * (p : ℤ) + r, k₂ * (p : ℤ) + s) = w (r, s) := by
  have hx := congrFun (shift_zsmul_eq hpx k₁) (r, k₂ * (p : ℤ) + s)
  have hy := congrFun (shift_zsmul_eq hpy k₂) (r, s)
  simp only [shift_apply, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add] at hx hy
  exact hx.trans hy

private lemma card_filter_scaledPeriodBox {A : Type*} {w : ℤ × ℤ → A} {p : ℕ} (hp : 0 < p)
    (hpx : shift ((p : ℤ), (0 : ℤ)) w = w) (hpy : shift ((0 : ℤ), (p : ℤ)) w = w)
    (U : Set A) [DecidablePred (· ∈ U)] (N : ℕ) :
    (((scaledPeriodBox p N).filter (fun n ↦ w n ∈ U)).card) =
      (2 * N) ^ 2 * ((periodBox p).filter (fun n ↦ w n ∈ U)).card := by
  let grid : Finset (ℕ × ℕ) := Finset.range (2 * N) ×ˢ Finset.range (2 * N)
  let base : Finset (ℤ × ℤ) := (periodBox p).filter (fun n ↦ w n ∈ U)
  have hcard : (grid ×ˢ base).card = (2 * N) ^ 2 * base.card := by
    simp [grid, sq]
  rw [← hcard]
  symm
  refine Finset.card_bij
    (fun q _ ↦ (((q.1.1 : ℤ) - (N : ℤ)) * (p : ℤ) + q.2.1,
      ((q.1.2 : ℤ) - (N : ℤ)) * (p : ℤ) + q.2.2)) ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨r, s⟩⟩ hq
    simp only [grid, base, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
      mem_periodBox_iff] at hq
    rcases hq with ⟨⟨ha, hb⟩, ⟨⟨hr0, hrp⟩, ⟨hs0, hsp⟩⟩, hwrs⟩
    simp only [scaledPeriodBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩
    rwa [apply_add_period_mul hpx hpy ((a : ℤ) - (N : ℤ)) ((b : ℤ) - (N : ℤ)) r s]
  · rintro ⟨⟨a₁, b₁⟩, ⟨r₁, s₁⟩⟩ hq₁ ⟨⟨a₂, b₂⟩, ⟨r₂, s₂⟩⟩ hq₂ heq
    simp only [grid, base, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
      mem_periodBox_iff] at hq₁ hq₂
    rcases hq₁ with ⟨_, ⟨⟨hr₁0, hr₁p⟩, ⟨hs₁0, hs₁p⟩⟩, _⟩
    rcases hq₂ with ⟨_, ⟨⟨hr₂0, hr₂p⟩, ⟨hs₂0, hs₂p⟩⟩, _⟩
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    dsimp only at hx hy
    have ha : a₁ = a₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    have hb : b₁ = b₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    subst ha hb
    ext <;> simp <;> linarith
  · rintro ⟨x, y⟩ hz
    simp only [scaledPeriodBox, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hz
    rcases hz with ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hwxy⟩
    let nx : ℕ := (x + (N : ℤ) * (p : ℤ)).toNat
    let ny : ℕ := (y + (N : ℤ) * (p : ℤ)).toNat
    have hnx : (nx : ℤ) = x + (N : ℤ) * (p : ℤ) := Int.toNat_of_nonneg (by linarith)
    have hny : (ny : ℤ) = y + (N : ℤ) * (p : ℤ) := Int.toNat_of_nonneg (by linarith)
    let a : ℕ := nx / p
    let b : ℕ := ny / p
    let r : ℤ := ((nx % p : ℕ) : ℤ)
    let s : ℤ := ((ny % p : ℕ) : ℤ)
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hrp : r < (p : ℤ) := Nat.cast_lt.mpr (Nat.mod_lt nx hp)
    have hs0 : 0 ≤ s := Nat.cast_nonneg _
    have hsp : s < (p : ℤ) := Nat.cast_lt.mpr (Nat.mod_lt ny hp)
    have hx_div : (p : ℤ) * (a : ℤ) + r = x + (N : ℤ) * (p : ℤ) := by
      rw [← hnx]
      dsimp only [a, r]
      exact_mod_cast Nat.div_add_mod nx p
    have hy_div : (p : ℤ) * (b : ℤ) + s = y + (N : ℤ) * (p : ℤ) := by
      rw [← hny]
      dsimp only [b, s]
      exact_mod_cast Nat.div_add_mod ny p
    have hx_eq : ((a : ℤ) - (N : ℤ)) * (p : ℤ) + r = x := by linarith
    have hy_eq : ((b : ℤ) - (N : ℤ)) * (p : ℤ) + s = y := by linarith
    have ha_lt : a < 2 * N := by
      have hx_lt : (nx : ℤ) < (2 * (N : ℤ)) * (p : ℤ) := by linarith
      nlinarith
    have hb_lt : b < 2 * N := by
      have hy_lt : (ny : ℤ) < (2 * (N : ℤ)) * (p : ℤ) := by linarith
      nlinarith
    have hwrs : w (r, s) ∈ U := by
      have hper := apply_add_period_mul hpx hpy ((a : ℤ) - (N : ℤ)) ((b : ℤ) - (N : ℤ)) r s
      rw [hx_eq, hy_eq] at hper
      exact hper ▸ hwxy
    refine ⟨((a, b), (r, s)), ?_, Prod.ext hx_eq hy_eq⟩
    simp only [grid, base, Finset.mem_product, Finset.mem_range, Finset.mem_filter,
      mem_periodBox_iff]
    exact ⟨⟨ha_lt, hb_lt⟩, ⟨⟨hr0, hrp⟩, ⟨hs0, hsp⟩⟩, hwrs⟩

private lemma tendsto_const_div_two_mul_add_one (C : ℝ) :
    Tendsto (fun K : ℕ ↦ C / (2 * (K : ℝ) + 1)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (|C| / ε)
  refine ⟨N, fun K hK ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (K : ℝ) + 1),
    div_lt_iff₀ (by positivity)]
  have hKN : (N : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hK
  have hlt : |C| / ε < 2 * (K : ℝ) + 1 := hN.trans_le (by linarith)
  linarith [(div_lt_iff₀ hε).mp hlt]

private lemma tendsto_two_mul_div_ratio {p : ℕ} (hp : 0 < p) (offset : ℕ) :
    Tendsto (fun K : ℕ ↦ (2 * ((K / p + offset : ℕ) : ℝ)) / (2 * (K : ℝ) + 1))
      atTop (nhds (1 / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hzero := tendsto_const_div_two_mul_add_one
    (((2 * p + 2 * offset * p + 1 : ℕ) : ℝ) / (p : ℝ))
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hzero ε hε
  refine ⟨N, fun K hK ↦ ?_⟩
  have hmod := Nat.div_add_mod K p
  have hrem : K % p < p := Nat.mod_lt K hp
  have h2K1 : (0 : ℝ) < 2 * (K : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  have hdiff : |(2 * ((K / p + offset : ℕ) : ℝ)) / (2 * (K : ℝ) + 1) - 1 / (p : ℝ)| ≤
      (((2 * p + 2 * offset * p + 1 : ℕ) : ℝ) / (p : ℝ)) / (2 * (K : ℝ) + 1) := by
    have hnum_id : (2 * ((K / p + offset : ℕ) : ℝ)) / (2 * (K : ℝ) + 1) - 1 / (p : ℝ) =
        (2 * (p : ℝ) * ((K / p + offset : ℕ) : ℝ) - (2 * (K : ℝ) + 1)) /
          ((p : ℝ) * (2 * (K : ℝ) + 1)) := by
      field_simp
    rw [hnum_id, div_div, abs_div, abs_of_pos (mul_pos hp_pos h2K1)]
    refine div_le_div_of_nonneg_right ?_ (mul_pos hp_pos h2K1).le
    have hK_real : (K : ℝ) = (p : ℝ) * ((K / p : ℕ) : ℝ) + ((K % p : ℕ) : ℝ) := by
      exact_mod_cast hmod.symm
    have hrem_real : ((K % p : ℕ) : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hrem
    have hrem_nn : (0 : ℝ) ≤ ((K % p : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast
    rw [abs_le]
    constructor <;> nlinarith
  have hNK := hN K hK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (by positivity : (0 : ℝ) ≤ (((2 * p + 2 * offset * p + 1 : ℕ) : ℝ) / (p : ℝ)) /
      (2 * (K : ℝ) + 1))] at hNK
  exact hdiff.trans_lt hNK

/-- If `w : ℤ × ℤ → A` has positive horizontal and vertical period `p > 0`, then for every subset
`U ⊆ A`, `w` has asymptotic tile density `#((periodBox p).filter (w · ∈ U)) / p ^ 2`. -/
theorem hasTileDensity_of_pos_axis_periods {A : Type*} {w : ℤ × ℤ → A} {p : ℕ} (hp : 0 < p)
    (hpx : SymbolicDynamics.FullShift.shift ((p : ℤ), (0 : ℤ)) w = w)
    (hpy : SymbolicDynamics.FullShift.shift ((0 : ℤ), (p : ℤ)) w = w) (U : Set A)
    [DecidablePred (· ∈ U)] :
    HasTileDensity w U ((((periodBox p).filter (fun n ↦ w n ∈ U)).card : ℝ) / ((p : ℝ) ^ 2)) := by
  let c : ℝ := (((periodBox p).filter (fun n ↦ w n ∈ U)).card : ℝ)
  let lower : ℕ → ℝ := fun K ↦ ((2 * ((K / p : ℕ) : ℝ)) / (2 * (K : ℝ) + 1)) ^ 2 * c
  let upper : ℕ → ℝ := fun K ↦ ((2 * ((K / p + 1 : ℕ) : ℝ)) / (2 * (K : ℝ) + 1)) ^ 2 * c
  have hlim_eq : (1 / (p : ℝ)) ^ 2 * c = c / ((p : ℝ) ^ 2) := by ring
  have hlow_lim : Tendsto lower atTop (nhds (c / ((p : ℝ) ^ 2))) := by
    rw [← hlim_eq]
    simpa [lower] using ((tendsto_two_mul_div_ratio hp 0).pow 2).mul_const c
  have hupp_lim : Tendsto upper atTop (nhds (c / ((p : ℝ) ^ 2))) := by
    rw [← hlim_eq]
    simpa [upper] using ((tendsto_two_mul_div_ratio hp 1).pow 2).mul_const c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hupp_lim (fun K ↦ ?_) (fun K ↦ ?_)
  · have hsub : scaledPeriodBox p (K / p) ⊆ symmBox K := by
      rintro ⟨x, y⟩ hxy
      simp only [scaledPeriodBox, Finset.mem_product, Finset.mem_Ico] at hxy
      have hmul : (K / p) * p ≤ K := Nat.div_mul_le_self K p
      have hmul_z : ((K / p : ℕ) : ℤ) * (p : ℤ) ≤ (K : ℤ) := by exact_mod_cast hmul
      rw [mem_symmBox_iff]
      exact ⟨⟨by linarith [hxy.1.1], by linarith [hxy.1.2]⟩,
        ⟨by linarith [hxy.2.1], by linarith [hxy.2.2]⟩⟩
    have hcard_le : ((scaledPeriodBox p (K / p)).filter (fun n ↦ w n ∈ U)).card ≤
        ((symmBox K).filter (fun n ↦ w n ∈ U)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    rw [card_filter_scaledPeriodBox hp hpx hpy U (K / p)] at hcard_le
    have hreal : (2 * ((K / p : ℕ) : ℝ)) ^ 2 * c ≤
        (((symmBox K).filter (fun n ↦ w n ∈ U)).card : ℝ) := by
      dsimp only [c]
      have hcast : (((2 * (K / p)) ^ 2 *
          ((periodBox p).filter (fun n ↦ w n ∈ U)).card : ℕ) : ℝ) ≤
          (((symmBox K).filter (fun n ↦ w n ∈ U)).card : ℝ) := Nat.cast_le.mpr hcard_le
      simpa [Nat.cast_mul, Nat.cast_pow] using hcast
    rw [tileBoxDensity_def]
    dsimp only [lower]
    rw [div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hreal (by positivity)
  · have hsub : symmBox K ⊆ scaledPeriodBox p (K / p + 1) := by
      rintro ⟨x, y⟩ hxy
      rw [mem_symmBox_iff] at hxy
      have hlt : K < (K / p + 1) * p := by
        have hmod := Nat.div_add_mod K p
        have hrem := Nat.mod_lt K hp
        nlinarith
      have hlt_z : (K : ℤ) < ((K / p + 1 : ℕ) : ℤ) * (p : ℤ) := by exact_mod_cast hlt
      simp only [scaledPeriodBox, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨by linarith [hxy.1.1], by linarith [hxy.1.2]⟩,
        ⟨by linarith [hxy.2.1], by linarith [hxy.2.2]⟩⟩
    have hcard_le : ((symmBox K).filter (fun n ↦ w n ∈ U)).card ≤
        ((scaledPeriodBox p (K / p + 1)).filter (fun n ↦ w n ∈ U)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    rw [card_filter_scaledPeriodBox hp hpx hpy U (K / p + 1)] at hcard_le
    have hreal : (((symmBox K).filter (fun n ↦ w n ∈ U)).card : ℝ) ≤
        (2 * ((K / p + 1 : ℕ) : ℝ)) ^ 2 * c := by
      dsimp only [c]
      have hcast : (((symmBox K).filter (fun n ↦ w n ∈ U)).card : ℝ) ≤
          (((2 * (K / p + 1)) ^ 2 *
            ((periodBox p).filter (fun n ↦ w n ∈ U)).card : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
      simpa [Nat.cast_mul, Nat.cast_pow] using hcast
    rw [tileBoxDensity_def]
    dsimp only [upper]
    rw [div_pow, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hreal (by positivity)

/-- Every configuration `w : ℤ × ℤ → A` with two linearly independent periods has a well-defined
rational asymptotic tile density on every subset `U ⊆ A`. -/
theorem exists_rat_hasTileDensity_of_hasIndependentPeriods {A : Type*} {w : ℤ × ℤ → A}
    (hw : HasIndependentPeriods w) (U : Set A) :
    ∃ q : ℚ, HasTileDensity w U (q : ℝ) := by
  classical
  obtain ⟨p, hp, hpx, hpy⟩ := hasIndependentPeriods_iff_exists_pos_axis_periods.mp hw
  refine ⟨(((periodBox p).filter (fun n ↦ w n ∈ U)).card : ℚ) / ((p : ℚ) ^ 2), ?_⟩
  simpa using hasTileDensity_of_pos_axis_periods hp hpx hpy U

end Papers.arxiv_2606_24693
