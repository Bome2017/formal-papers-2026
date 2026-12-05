module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Luc Baril, José L. Ramírez, Samuel
   Ramírez, "Fibonacci Polyominoes: Refined Enumeration and Dyck-Path Bijections",
   arXiv:2609.30097, https://arxiv.org/abs/2609.30097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30097.Defs

/-!
# Fibonacci Polyominoes: Boundary Semiperimeters, Prepending, Enumerations, and Statistics

This module develops the exposed-boundary area and semiperimeter formulas, the first-column
prepend decomposition, finite enumerations, and column-height statistics on
`Papers.arxiv_2609_30097.FibonacciPolyomino` (`arXiv:2609.30097`), connecting
`Combinatorics.Grid.horizBoundary`, `Combinatorics.Grid.vertBoundary`, and
`Combinatorics.Grid.polyominoPerimeter` to explicit column-height formulas.

## Main declarations
- `Papers.arxiv_2609_30097.FibonacciPolyomino.area`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.xper`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.yper`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.sper`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.yper_eq_heights`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.intCast_yper_eq_heights`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.sper_eq_xper_add_yper`: area, exposed-boundary
  semiperimeters, and the vertical-semiperimeter height formula.
- `Papers.arxiv_2609_30097.FibonacciPolyomino.singleCol`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.prependCol`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.prependEquiv`: single-column constructor, left
  column prepending, and multi-column bijection.
- `Papers.arxiv_2609_30097.fibPolysBounded`, `Papers.arxiv_2609_30097.fibPolysOfArea`,
  `Papers.arxiv_2609_30097.fibPolysOfAreaFirstCol`, `Papers.arxiv_2609_30097.fibPolysOfPerim`,
  `Papers.arxiv_2609_30097.fibPolysOfAreaPerim`: finite enumerations by box, area, first-column
  height, and semiperimeters.
- `Papers.arxiv_2609_30097.FibonacciPolyomino.des`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.lmin`,
  `Papers.arxiv_2609_30097.FibonacciPolyomino.lev`: descent, left-to-right minimum, and level
  statistics.
- `Papers.arxiv_2609_30097.ex1Polyomino`, `Papers.arxiv_2609_30097.fibPolysOfArea_five_card`,
  `Papers.arxiv_2609_30097.fibPolysOfPerim_three_four_card`,
  `Papers.arxiv_2609_30097.fibPolysOfPerim_four_four_card`: concrete lattice checks.

## Source correspondence
- `main-2.tex`:
  - Section 1: `ex1Polyomino`.
  - Section 2:
    `area`, `xper`, `yper`, `sper`, `singleCol`, `prependCol`, `prependEquiv`, finite sets, and
    concrete enumeration checks.
  - Section 3: `yper_eq_heights`, `intCast_yper_eq_heights`.
  - Section 4: `des`, `lmin`, `lev`.

## Formalization Notes
None.
-/

@[expose] public section

open Combinatorics.Grid

namespace Papers.arxiv_2609_30097

private lemma list_getD_eq_getElem :
    ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length), l.getD k 0 = l[k]
  | _ :: _, 0, _ => rfl
  | _ :: t, k + 1, hk => list_getD_eq_getElem t k (by simpa using hk)

private lemma list_getD_eq_default :
    ∀ (l : List ℕ) (k : ℕ), l.length ≤ k → l.getD k 0 = 0
  | [], _, _ => by simp
  | _ :: t, k + 1, hk => list_getD_eq_default t k (by simpa using hk)

section AreaAndPerimeter

/-- The area of a Fibonacci polyomino `P`, defined as the cardinality of its cell set `P.cells`. -/
def FibonacciPolyomino.area (P : FibonacciPolyomino) : ℕ := P.cells.card

/-- Definitional unfolding of `FibonacciPolyomino.area`. -/
lemma FibonacciPolyomino.area_def (P : FibonacciPolyomino) : P.area = P.cells.card := rfl

/-- Every Fibonacci polyomino has positive area. -/
lemma FibonacciPolyomino.area_pos (P : FibonacciPolyomino) : 0 < P.area :=
  Finset.card_pos.mpr P.normalized.1.nonempty

/-- The area of `P` equals the sum of its column heights over `Finset.range P.numCols`. -/
lemma FibonacciPolyomino.area_eq_sum_colHeight (P : FibonacciPolyomino) :
    P.area = ∑ k ∈ Finset.range P.numCols, P.colHeight k := by
  have hfib : P.cells = (Finset.range P.numCols).biUnion
      fun k ↦ P.cells.filter fun u ↦ u.1 = (k : ℤ) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hu
      have hx : u.1 ∈ projX P.cells := mem_projX.mpr ⟨u.2, hu⟩
      rw [P.projX_cells] at hx
      obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hx
      exact ⟨k, Finset.mem_range.mp hk, hu, hkx.symm⟩
    · rintro ⟨_, _, hu, _⟩; exact hu
  have hdisj : ((Finset.range P.numCols : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k ↦ P.cells.filter fun u ↦ u.1 = (k : ℤ) := by
    intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hu₁).2; have h2 := (Finset.mem_filter.mp hu₂).2; omega
  rw [area_def, hfib, Finset.card_biUnion hdisj]
  simp only [FibonacciPolyomino.colHeight_def]

private lemma list_sum_ofFn : ∀ (m : ℕ) (f : ℕ → ℕ),
    (List.ofFn fun k : Fin m ↦ f k.1).sum = ∑ k ∈ Finset.range m, f k
  | 0, _ => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, List.sum_cons, Finset.sum_range_succ']
    have hfun : (fun i : Fin m ↦ f i.succ.1) = fun i : Fin m ↦ f (i.1 + 1) := rfl
    rw [hfun, list_sum_ofFn m (fun k ↦ f (k + 1))]
    simp only [Fin.val_zero]; omega

/-- The area of `P` equals the sum of its column-height list `P.heights`. -/
lemma FibonacciPolyomino.area_eq_sum_heights (P : FibonacciPolyomino) :
    P.area = P.heights.sum := by
  rw [P.area_eq_sum_colHeight, heights_def, list_sum_ofFn]

/-- The area of `ofHeights h hh` equals `h.sum`. -/
@[simp, grind =] lemma FibonacciPolyomino.area_ofHeights (h : List ℕ) (hh : IsFibHeights h) :
    (ofHeights h hh).area = h.sum := by rw [area_eq_sum_heights, heights_ofHeights]

/-- Every column height `P.colHeight k` is bounded above by `P.area`. -/
lemma FibonacciPolyomino.colHeight_le_area (P : FibonacciPolyomino) (k : ℕ) :
    P.colHeight k ≤ P.area := by
  rw [colHeight_def, area_def]; exact Finset.card_filter_le _ _

/-- Every entry in `P.heights` is bounded above by `P.area`. -/
lemma FibonacciPolyomino.heights_le_area (P : FibonacciPolyomino) {a : ℕ} (ha : a ∈ P.heights) :
    a ≤ P.area := by
  rw [List.mem_iff_getElem] at ha; obtain ⟨k, hk, rfl⟩ := ha
  rw [P.getElem_heights hk]; exact P.colHeight_le_area k

/-- Every $m$-column Fibonacci polyomino has area at least $2m - 1$. -/
theorem FibonacciPolyomino.two_mul_numCols_sub_one_le_area (P : FibonacciPolyomino) :
    2 * P.numCols - 1 ≤ P.area := by
  have hm := P.one_le_numCols
  have hsum : P.area = (∑ i ∈ Finset.range (P.numCols - 1), P.colHeight i) +
      P.colHeight (P.numCols - 1) := by
    rw [P.area_eq_sum_colHeight]
    conv_lhs => rw [show P.numCols = (P.numCols - 1) + 1 from by omega, Finset.sum_range_succ]
  have hnonlast : ∑ _ ∈ Finset.range (P.numCols - 1), 2 ≤
      ∑ i ∈ Finset.range (P.numCols - 1), P.colHeight i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; exact P.two_le_colHeight (by omega)
  have hlast : 1 ≤ P.colHeight (P.numCols - 1) := P.one_le_colHeight (by omega)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hnonlast; omega

/-- The horizontal semiperimeter $\mathrm{xper}(P)$, defined directly as half the cardinality of
the vertical exposed boundary `Combinatorics.Grid.vertBoundary` of `P.cells`. -/
def FibonacciPolyomino.xper (P : FibonacciPolyomino) : ℕ := (vertBoundary P.cells).card / 2

/-- Definitional unfolding of `FibonacciPolyomino.xper`. -/
lemma FibonacciPolyomino.xper_def (P : FibonacciPolyomino) :
    P.xper = (vertBoundary P.cells).card / 2 := rfl

private lemma card_vertBoundary_filter_eq (P : FibonacciPolyomino) (f : ℕ → ℤ) (δ : ℤ)
    (hf : ∀ k < P.numCols, ((k : ℤ), f k) ∈ P.cells ∧ ((k : ℤ), f k + δ) ∉ P.cells ∧
      gridGraphZ2.Adj ((k : ℤ), f k) ((k : ℤ), f k + δ))
    (hf_uniq : ∀ k < P.numCols, ∀ y : ℤ, ((k : ℤ), y) ∈ P.cells →
      ((k : ℤ), y + δ) ∉ P.cells → y = f k) :
    ((vertBoundary P.cells).filter fun e ↦ e.2.2 = e.1.2 + δ).card = P.numCols := by
  symm; rw [← Finset.card_range P.numCols]
  refine Finset.card_bij (fun k _ ↦ (((k : ℤ), f k), ((k : ℤ), f k + δ))) ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk; obtain ⟨h1, h2, h3⟩ := hf k hk
    simp only [vertBoundary_def, Finset.mem_filter, mem_exposedBoundary]
    exact ⟨⟨⟨h1, h2, h3⟩, trivial⟩, trivial⟩
  · intro a _ b _ h; have hx := congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) ↦ z.1.1) h
    dsimp only at hx; omega
  · rintro ⟨⟨x, y⟩, ⟨x', y'⟩⟩ he
    simp only [vertBoundary_def, Finset.mem_filter, mem_exposedBoundary] at he
    obtain ⟨⟨⟨hmem, hnot, _⟩, hxx⟩, hyy⟩ := he
    have hx : x ∈ projX P.cells := mem_projX.mpr ⟨y, hmem⟩
    rw [P.projX_cells] at hx
    obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hx; rw [Finset.mem_range] at hk
    have hmem' : ((k : ℤ), y) ∈ P.cells := (Prod.ext hkx rfl : ((k : ℤ), y) = (x, y)) ▸ hmem
    have hnot' : ((k : ℤ), y + δ) ∉ P.cells := by
      rwa [show ((k : ℤ), y + δ) = (x', y') from Prod.ext (by omega) (by omega)]
    have hy_eq : y = f k := hf_uniq k hk y hmem' hnot'
    refine ⟨k, Finset.mem_range.mpr hk, ?_⟩
    simp only [Prod.mk.injEq]; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma card_vertBoundary_eq (P : FibonacciPolyomino) :
    (vertBoundary P.cells).card = 2 * P.numCols := by
  let V := vertBoundary P.cells
  let Vbot := V.filter fun e ↦ e.2.2 = e.1.2 + (-1)
  let Vtop := V.filter fun e ↦ e.2.2 = e.1.2 + 1
  have hV_part : Vtop = V.filter fun e ↦ ¬ e.2.2 = e.1.2 + (-1) := by
    refine Finset.filter_congr fun e he ↦ ?_
    dsimp only [V] at he; rw [vertBoundary_def] at he
    obtain ⟨heB, he1⟩ := Finset.mem_filter.mp he
    have hadj := (mem_exposedBoundary.mp heB).2.2; rw [gridGraphZ2_adj_iff] at hadj; omega
  have hsplit : (vertBoundary P.cells).card = Vbot.card + Vtop.card := by
    change V.card = Vbot.card + Vtop.card
    rw [hV_part, Finset.card_filter_add_card_filter_not]
  have hbot_card : Vbot.card = P.numCols := by
    refine card_vertBoundary_filter_eq P (fun k ↦ (k : ℤ)) (-1) ?_ ?_
    · intro k hk
      refine ⟨P.staircase_mem hk, fun hm ↦ by have hle := P.staircase_le hk hm; omega, ?_⟩
      simp [sub_eq_add_neg]
    · intro k hk y hy hnot; have hcoord := P.mem_cells_coord_iff.mp hy
      by_contra hne; exact hnot (P.mem_cells_coord_iff.mpr ⟨hk, by omega, by omega⟩)
  have htop_card : Vtop.card = P.numCols := by
    refine card_vertBoundary_filter_eq P (fun k ↦ (k : ℤ) + P.colHeight k - 1) 1 ?_ ?_
    · intro k hk; have h1 := P.one_le_colHeight hk
      refine ⟨P.mem_cells_coord_iff.mpr ⟨hk, by omega, by omega⟩,
        fun hm ↦ by have hlt := (P.mem_cells_coord_iff.mp hm).2.2; omega, ?_⟩
      rw [gridGraphZ2_adj]; omega
    · intro k hk y hy hnot; have hcoord := P.mem_cells_coord_iff.mp hy
      by_contra hne; exact hnot (P.mem_cells_coord_iff.mpr ⟨hk, by omega, by omega⟩)
  omega

/-- Twice `xper` equals the cardinality of the vertical exposed boundary `vertBoundary P.cells`. -/
lemma FibonacciPolyomino.two_mul_xper (P : FibonacciPolyomino) :
    2 * P.xper = (vertBoundary P.cells).card := by rw [xper_def, card_vertBoundary_eq]; omega

/-- The horizontal semiperimeter `xper` of a Fibonacci polyomino equals its number of columns. -/
@[simp, grind =] theorem FibonacciPolyomino.xper_eq_numCols (P : FibonacciPolyomino) :
    P.xper = P.numCols := by rw [xper_def, card_vertBoundary_eq]; omega

/-- Every Fibonacci polyomino has horizontal semiperimeter at least `1`. -/
lemma FibonacciPolyomino.one_le_xper (P : FibonacciPolyomino) : 1 ≤ P.xper := by
  rw [xper_eq_numCols]; exact P.one_le_numCols

/-- The vertical semiperimeter $\mathrm{yper}(P)$, defined directly as half the cardinality of
the horizontal exposed boundary `Combinatorics.Grid.horizBoundary` of `P.cells`. -/
def FibonacciPolyomino.yper (P : FibonacciPolyomino) : ℕ := (horizBoundary P.cells).card / 2

/-- Definitional unfolding of `FibonacciPolyomino.yper`. -/
lemma FibonacciPolyomino.yper_def (P : FibonacciPolyomino) :
    P.yper = (horizBoundary P.cells).card / 2 := rfl

private lemma card_filter_sub_one_notMem_eq_add_one_notMem (Q : Finset (ℤ × ℤ)) :
    (Q.filter fun u ↦ (u.1 - 1, u.2) ∉ Q).card =
      (Q.filter fun u ↦ (u.1 + 1, u.2) ∉ Q).card := by
  let shift : ℤ × ℤ → ℤ × ℤ := fun u ↦ (u.1 + 1, u.2)
  have hshift_inj : Function.Injective shift := fun a b hab ↦ by
    obtain ⟨h1, h2⟩ := Prod.mk.inj hab; exact Prod.ext (by omega) h2
  let Q' := Q.image shift
  have hcard_eq : Q.card = Q'.card := (Finset.card_image_of_injective Q hshift_inj).symm
  have hleft : Q \ Q' = Q.filter fun u ↦ (u.1 - 1, u.2) ∉ Q := by
    ext u
    simp only [Q', shift, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Prod.ext_iff]
    constructor
    · rintro ⟨huQ, hnot⟩
      exact ⟨huQ, fun hsub ↦ hnot ⟨(u.1 - 1, u.2), hsub, sub_add_cancel u.1 1, rfl⟩⟩
    · rintro ⟨huQ, hnot⟩; refine ⟨huQ, fun ⟨v, hvQ, hv1, hv2⟩ ↦ hnot ?_⟩
      exact (Prod.ext (by omega) hv2 : v = (u.1 - 1, u.2)) ▸ hvQ
  have hright : Q' \ Q = (Q.filter fun u ↦ (u.1 + 1, u.2) ∉ Q).image shift := by
    ext w
    simp only [Q', shift, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Prod.ext_iff]
    constructor
    · rintro ⟨⟨u, huQ, hu1, hu2⟩, hwQ⟩
      exact ⟨u, ⟨huQ, (Prod.ext hu1 hu2 : (u.1 + 1, u.2) = w) ▸ hwQ⟩, hu1, hu2⟩
    · rintro ⟨u, ⟨huQ, hu1Q⟩, hu1, hu2⟩
      exact ⟨⟨u, huQ, hu1, hu2⟩, (Prod.ext hu1 hu2 : (u.1 + 1, u.2) = w).symm ▸ hu1Q⟩
  have h1 := Finset.card_sdiff_add_card_inter Q Q'
  have h2 := Finset.card_sdiff_add_card_inter Q' Q; rw [Finset.inter_comm Q' Q] at h2
  have hsdiff_card : (Q \ Q').card = (Q' \ Q).card := by omega
  rwa [hleft, hright, Finset.card_image_of_injective _ hshift_inj] at hsdiff_card

private lemma card_horizBoundary_filter_eq (Q : Finset (ℤ × ℤ)) (δ : ℤ)
    (hadj : ∀ x y : ℤ, gridGraphZ2.Adj (x, y) (x + δ, y)) :
    ((horizBoundary Q).filter fun e ↦ e.2.1 = e.1.1 + δ).card =
      (Q.filter fun u ↦ (u.1 + δ, u.2) ∉ Q).card := by
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro e he
    simp only [horizBoundary_def, Finset.mem_filter, mem_exposedBoundary] at he ⊢
    obtain ⟨⟨⟨huQ, hwQ, _⟩, hy⟩, hx⟩ := he
    exact ⟨huQ, (Prod.ext hx hy.symm : e.2 = (e.1.1 + δ, e.1.2)) ▸ hwQ⟩
  · intro e₁ he₁ e₂ he₂ heq
    simp only [horizBoundary_def, Finset.mem_filter] at he₁ he₂
    have hf := congrArg Prod.fst heq; have hs := congrArg Prod.snd heq
    have hy₁ := he₁.1.2; have hx₁ := he₁.2; have hy₂ := he₂.1.2; have hx₂ := he₂.2
    exact Prod.ext heq (Prod.ext (by omega) (by omega))
  · intro u hu; obtain ⟨huQ, hnot⟩ := Finset.mem_filter.mp hu
    refine ⟨(u, (u.1 + δ, u.2)), ?_, rfl⟩
    simp only [horizBoundary_def, Finset.mem_filter, mem_exposedBoundary]
    exact ⟨⟨⟨huQ, hnot, hadj u.1 u.2⟩, trivial⟩, trivial⟩

private lemma card_horizBoundary_eq_two_mul_rightExposed (Q : Finset (ℤ × ℤ)) :
    (horizBoundary Q).card = 2 * (Q.filter fun u ↦ (u.1 + 1, u.2) ∉ Q).card := by
  let H := horizBoundary Q
  let Hleft := H.filter fun e ↦ e.2.1 = e.1.1 + (-1)
  let Hright := H.filter fun e ↦ e.2.1 = e.1.1 + 1
  have hH_part : Hright = H.filter fun e ↦ ¬ e.2.1 = e.1.1 + (-1) := by
    refine Finset.filter_congr fun e he ↦ ?_
    dsimp only [H] at he; rw [horizBoundary_def] at he
    obtain ⟨heB, he2⟩ := Finset.mem_filter.mp he
    have hadj := (mem_exposedBoundary.mp heB).2.2; rw [gridGraphZ2_adj_iff] at hadj; omega
  have hsplit : (horizBoundary Q).card = Hleft.card + Hright.card := by
    change H.card = Hleft.card + Hright.card
    rw [hH_part, Finset.card_filter_add_card_filter_not]
  have hL : Hleft.card = (Q.filter fun u ↦ (u.1 - 1, u.2) ∉ Q).card := by
    simpa [sub_eq_add_neg] using
      card_horizBoundary_filter_eq Q (-1) (fun x y ↦ by rw [gridGraphZ2_adj]; omega)
  have hR : Hright.card = (Q.filter fun u ↦ (u.1 + 1, u.2) ∉ Q).card :=
    card_horizBoundary_filter_eq Q 1 gridGraphZ2_adj_add_one_fst
  rw [hsplit, hL, hR, card_filter_sub_one_notMem_eq_add_one_notMem]; omega

/-- Twice `yper` equals the cardinality of the horizontal exposed boundary
`horizBoundary P.cells`. -/
lemma FibonacciPolyomino.two_mul_yper (P : FibonacciPolyomino) :
    2 * P.yper = (horizBoundary P.cells).card := by
  rw [yper_def, card_horizBoundary_eq_two_mul_rightExposed]; omega

private lemma yper_eq_card_rightExposed (P : FibonacciPolyomino) :
    P.yper = (P.cells.filter fun u ↦ (u.1 + 1, u.2) ∉ P.cells).card := by
  rw [FibonacciPolyomino.yper_def, card_horizBoundary_eq_two_mul_rightExposed]; omega

/-- **Vertical Semiperimeter Height Formula**: the vertical semiperimeter of a Fibonacci polyomino
with $m$ columns and heights $(h_0, \dots, h_{m-1})$ satisfies
$\mathrm{yper}(P) = (m - 1) + h_{m-1} + \sum_{i=0}^{m-2} (h_i - h_{i+1} - 1)$ in $\mathbb{N}$. -/
theorem FibonacciPolyomino.yper_eq_heights (P : FibonacciPolyomino) :
    P.yper = P.numCols - 1 + P.colHeight (P.numCols - 1) +
      ∑ i ∈ Finset.range (P.numCols - 1), (P.colHeight i - P.colHeight (i + 1) - 1) := by
  let R := P.cells.filter fun u ↦ (u.1 + 1, u.2) ∉ P.cells
  have hy : P.yper = R.card := yper_eq_card_rightExposed P
  have hfib : R = (Finset.range P.numCols).biUnion fun k ↦ R.filter fun u ↦ u.1 = (k : ℤ) := by
    ext u; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hu; have hx : u.1 ∈ projX P.cells := mem_projX.mpr ⟨u.2, (Finset.mem_filter.mp hu).1⟩
      rw [P.projX_cells] at hx; obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hx
      exact ⟨k, Finset.mem_range.mp hk, hu, hkx.symm⟩
    · rintro ⟨_, _, hu, _⟩; exact hu
  have hdisj : ((Finset.range P.numCols : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun k ↦ R.filter fun u ↦ u.1 = (k : ℤ) := fun _ _ _ _ _ ↦ Finset.disjoint_left.mpr
        fun u hu₁ hu₂ ↦ by
          have h1 := (Finset.mem_filter.mp hu₁).2
          have h2 := (Finset.mem_filter.mp hu₂).2; omega
  rw [hy, hfib, Finset.card_biUnion hdisj]
  have hm := P.one_le_numCols
  conv_lhs => rw [show P.numCols = (P.numCols - 1) + 1 from by omega, Finset.sum_range_succ]
  have hlast : (R.filter fun u ↦ u.1 = ((P.numCols - 1 : ℕ) : ℤ)).card =
      P.colHeight (P.numCols - 1) := by
    rw [FibonacciPolyomino.colHeight_def]; congr 1; ext u; simp only [R, Finset.mem_filter]
    refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨huP, hux⟩ ↦ ⟨⟨huP, fun hnext ↦ ?_⟩, hux⟩⟩
    have heq : (((P.numCols : ℕ) : ℤ), u.2) = (u.1 + 1, u.2) := Prod.ext (by omega) rfl
    have hx : ((P.numCols : ℕ) : ℤ) ∈ projX P.cells := mem_projX.mpr ⟨u.2, heq ▸ hnext⟩
    rw [P.projX_cells] at hx; obtain ⟨j, hj, _⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hj; omega
  have hmid : ∀ i ∈ Finset.range (P.numCols - 1),
      (R.filter fun u ↦ u.1 = (i : ℤ)).card = 1 + (P.colHeight i - P.colHeight (i + 1) - 1) := by
    intro i hi; rw [Finset.mem_range] at hi; have hi_lt : i < P.numCols := by omega
    let S_i := insert 0 (Finset.Ico (P.colHeight (i + 1) + 1) (P.colHeight i))
    have h0not : 0 ∉ Finset.Ico (P.colHeight (i + 1) + 1) (P.colHeight i) := by
      simp [Finset.mem_Ico]
    have hcard_S : S_i.card = 1 + (P.colHeight i - P.colHeight (i + 1) - 1) := by
      simp only [S_i, Finset.card_insert_of_notMem h0not, Nat.card_Ico]; omega
    rw [← hcard_S]; refine Finset.card_bij (fun u _ ↦ (u.2 - (i : ℤ)).toNat) ?_ ?_ ?_
    · intro u hu; simp only [R, Finset.mem_filter] at hu; obtain ⟨⟨huP, hnot⟩, hx⟩ := hu
      have hcoord := P.mem_cells_coord_iff.mp ((Prod.ext hx.symm rfl : ((i : ℤ), u.2) = u) ▸ huP)
      have hnot' : ¬ (((i + 1 : ℕ) : ℤ), u.2) ∈ P.cells := by
        simpa [Nat.cast_add, Nat.cast_one, hx] using hnot
      rw [P.mem_cells_coord_iff] at hnot'; simp only [S_i, Finset.mem_insert, Finset.mem_Ico]; omega
    · intro u₁ hu₁ u₂ hu₂ heq; simp only [R, Finset.mem_filter] at hu₁ hu₂
      obtain ⟨⟨hu₁P, _⟩, hx₁⟩ := hu₁; obtain ⟨⟨hu₂P, _⟩, hx₂⟩ := hu₂
      have hc₁ := P.mem_cells_coord_iff.mp ((Prod.ext hx₁.symm rfl : ((i : ℤ), u₁.2) = u₁) ▸ hu₁P)
      have hc₂ := P.mem_cells_coord_iff.mp ((Prod.ext hx₂.symm rfl : ((i : ℤ), u₂.2) = u₂) ▸ hu₂P)
      exact Prod.ext (by omega) (by omega)
    · intro d hd; refine ⟨((i : ℤ), (i : ℤ) + (d : ℤ)), ?_, by omega⟩
      simp only [S_i, Finset.mem_insert, Finset.mem_Ico] at hd
      have h1i : 1 ≤ P.colHeight i := P.one_le_colHeight hi_lt; simp only [R, Finset.mem_filter]
      refine ⟨⟨P.mem_cells_coord_iff.mpr ⟨hi_lt, by omega, by omega⟩, fun hm ↦ ?_⟩, trivial⟩
      have hcm := P.mem_cells_coord_iff.mp (by simpa [Nat.cast_add, Nat.cast_one] using hm :
        (((i + 1 : ℕ) : ℤ), (i : ℤ) + (d : ℤ)) ∈ P.cells); omega
  rw [hlast, Finset.sum_congr rfl hmid, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul, mul_one]; omega

/-- Integer `max`-form of `FibonacciPolyomino.yper_eq_heights`:
$\mathrm{yper}(P) = m - 1 + h_{m-1} + \sum_{i=0}^{m-2} \max(h_i - h_{i+1} - 1, 0)$. -/
theorem FibonacciPolyomino.intCast_yper_eq_heights (P : FibonacciPolyomino) :
    (P.yper : ℤ) = (P.numCols : ℤ) - 1 + (P.colHeight (P.numCols - 1) : ℤ) +
      ∑ i ∈ Finset.range (P.numCols - 1),
        max ((P.colHeight i : ℤ) - (P.colHeight (i + 1) : ℤ) - 1) 0 := by
  have h := congrArg (Nat.cast : ℕ → ℤ) P.yper_eq_heights
  have hm := P.one_le_numCols; push_cast [Nat.cast_sub hm] at h; rw [h]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_or_ge (P.colHeight i) (P.colHeight (i + 1) + 1) with hlt | hle
  · rw [show P.colHeight i - P.colHeight (i + 1) - 1 = 0 by omega, Nat.cast_zero]; omega
  · rw [show P.colHeight i - P.colHeight (i + 1) - 1 =
      P.colHeight i - (P.colHeight (i + 1) + 1) by omega, Nat.cast_sub hle]; push_cast; omega

@[simp, grind =] lemma FibonacciPolyomino.yper_ofHeights (h : List ℕ) (hh : IsFibHeights h) :
    (ofHeights h hh).yper = h.length - 1 + h.getD (h.length - 1) 0 +
      ∑ i ∈ Finset.range (h.length - 1), (h.getD i 0 - h.getD (i + 1) 0 - 1) := by
  rw [yper_eq_heights, numCols_ofHeights]; simp only [colHeight_ofHeights]

/-- The number of occupied rows `(projY P.cells).card` is at most `P.yper`. -/
lemma FibonacciPolyomino.card_projY_le_yper (P : FibonacciPolyomino) :
    (projY P.cells).card ≤ P.yper := by
  have h1 := two_mul_card_projY_le_card_horizBoundary P.cells; have h2 := P.two_mul_yper; omega

/-- Every column height of `P` is at most `P.yper`. -/
lemma FibonacciPolyomino.colHeight_le_yper (P : FibonacciPolyomino) (k : ℕ) :
    P.colHeight k ≤ P.yper := by
  rw [FibonacciPolyomino.colHeight_def]
  refine (Finset.card_le_card_of_injOn Prod.snd
    (fun u hu ↦ mem_projY.mpr ⟨u.1, (Finset.mem_filter.mp hu).1⟩)
    fun u₁ hu₁ u₂ hu₂ heq ↦ Prod.ext
      ((Finset.mem_filter.mp hu₁).2.trans (Finset.mem_filter.mp hu₂).2.symm) heq).trans
    P.card_projY_le_yper

/-- For every Fibonacci polyomino, the horizontal semiperimeter is at most the vertical
semiperimeter: `P.xper ≤ P.yper`. -/
theorem FibonacciPolyomino.xper_le_yper (P : FibonacciPolyomino) : P.xper ≤ P.yper := by
  have hy := P.yper_eq_heights; have hm := P.one_le_numCols
  have hlast : 1 ≤ P.colHeight (P.numCols - 1) := P.one_le_colHeight (by omega)
  rw [P.xper_eq_numCols]; omega

/-- Every Fibonacci polyomino has vertical semiperimeter at least `1`. -/
lemma FibonacciPolyomino.one_le_yper (P : FibonacciPolyomino) : 1 ≤ P.yper :=
  P.one_le_xper.trans P.xper_le_yper

/-- The semiperimeter $\mathrm{sper}(P)$, defined directly as half the exposed boundary perimeter
`Combinatorics.Grid.polyominoPerimeter P.cells`. -/
def FibonacciPolyomino.sper (P : FibonacciPolyomino) : ℕ := polyominoPerimeter P.cells / 2

/-- Definitional unfolding of `FibonacciPolyomino.sper`. -/
lemma FibonacciPolyomino.sper_def (P : FibonacciPolyomino) :
    P.sper = polyominoPerimeter P.cells / 2 := rfl

lemma FibonacciPolyomino.two_mul_sper (P : FibonacciPolyomino) :
    2 * P.sper = polyominoPerimeter P.cells := by
  rw [sper_def, polyominoPerimeter_eq_horizBoundary_add_vertBoundary,
    ← P.two_mul_yper, ← P.two_mul_xper]; omega

/-- The semiperimeter splits as the sum of horizontal and vertical semiperimeters:
$\mathrm{sper}(P) = \mathrm{xper}(P) + \mathrm{yper}(P)$. -/
theorem FibonacciPolyomino.sper_eq_xper_add_yper (P : FibonacciPolyomino) :
    P.sper = P.xper + P.yper := by
  have h1 := P.two_mul_sper; have h2 := P.two_mul_xper; have h3 := P.two_mul_yper
  have h4 := polyominoPerimeter_eq_horizBoundary_add_vertBoundary P.cells; omega

end AreaAndPerimeter

section PrependDecomposition

/-- A singleton height list `[h]` with `1 ≤ h` satisfies `IsFibHeights`. -/
lemma isFibHeights_singleton {h : ℕ} (hh : 1 ≤ h) : IsFibHeights [h] :=
  isFibHeights_iff.mpr
    ⟨by simp, fun i hi ↦ by simp at hi, fun a ha ↦ by simp only [List.mem_singleton] at ha; omega⟩

/-- The single-column Fibonacci polyomino of height `h ≥ 1`. -/
def FibonacciPolyomino.singleCol (h : ℕ) (hh : 1 ≤ h) : FibonacciPolyomino :=
  ofHeights [h] (isFibHeights_singleton hh)

/-- Definitional unfolding of `FibonacciPolyomino.singleCol`. -/
lemma FibonacciPolyomino.singleCol_def (h : ℕ) (hh : 1 ≤ h) :
    singleCol h hh = ofHeights [h] (isFibHeights_singleton hh) := rfl

@[simp, grind =] lemma FibonacciPolyomino.heights_singleCol (h : ℕ) (hh : 1 ≤ h) :
    (singleCol h hh).heights = [h] := by rw [singleCol_def, heights_ofHeights]

@[simp, grind =] lemma FibonacciPolyomino.numCols_singleCol (h : ℕ) (hh : 1 ≤ h) :
    (singleCol h hh).numCols = 1 := by rw [singleCol_def, numCols_ofHeights, List.length_singleton]

@[simp, grind =] lemma FibonacciPolyomino.colHeight_zero_singleCol (h : ℕ) (hh : 1 ≤ h) :
    (singleCol h hh).colHeight 0 = h := by rw [singleCol_def, colHeight_ofHeights]; rfl

@[simp, grind =] lemma FibonacciPolyomino.area_singleCol (h : ℕ) (hh : 1 ≤ h) :
    (singleCol h hh).area = h := by rw [singleCol_def, area_ofHeights]; simp

@[grind =] lemma FibonacciPolyomino.xper_singleCol (h : ℕ) (hh : 1 ≤ h) :
    (singleCol h hh).xper = 1 := by rw [xper_eq_numCols, numCols_singleCol]

@[simp, grind =] lemma FibonacciPolyomino.yper_singleCol (h : ℕ) (hh : 1 ≤ h) :
    (singleCol h hh).yper = h := by rw [singleCol_def, yper_ofHeights]; simp

/-- Prepending `i ≥ 2` to `P.heights` preserves `IsFibHeights`. -/
lemma isFibHeights_cons {i : ℕ} (hi : 2 ≤ i) (P : FibonacciPolyomino) :
    IsFibHeights (i :: P.heights) := by
  have hhP := isFibHeights_iff.mp P.isFibHeights_heights
  refine isFibHeights_iff.mpr ⟨List.cons_ne_nil i P.heights, ?_, ?_⟩
  · rintro (_ | k) hj
    · simpa using hi
    · simpa using hhP.2.1 k (by simpa using hj)
  · intro a ha; rcases List.mem_cons.mp ha with rfl | ha'
    · omega
    · exact hhP.2.2 a ha'

/-- Prepends a new first column of height `i ≥ 2` on the left of `P` (shifting `P` up-right by
`(1, 1)` so that the staircase lower boundary is preserved). -/
def FibonacciPolyomino.prependCol (i : ℕ) (hi : 2 ≤ i) (P : FibonacciPolyomino) :
    FibonacciPolyomino :=
  ofHeights (i :: P.heights) (isFibHeights_cons hi P)

/-- Definitional unfolding of `FibonacciPolyomino.prependCol`. -/
lemma FibonacciPolyomino.prependCol_def (i : ℕ) (hi : 2 ≤ i) (P : FibonacciPolyomino) :
    prependCol i hi P = ofHeights (i :: P.heights) (isFibHeights_cons hi P) := rfl

@[simp, grind =] lemma FibonacciPolyomino.heights_prependCol (i : ℕ) (hi : 2 ≤ i)
    (P : FibonacciPolyomino) : (prependCol i hi P).heights = i :: P.heights := by
  rw [prependCol_def, heights_ofHeights]

@[simp, grind =] lemma FibonacciPolyomino.numCols_prependCol (i : ℕ) (hi : 2 ≤ i)
    (P : FibonacciPolyomino) : (prependCol i hi P).numCols = P.numCols + 1 := by
  rw [prependCol_def, numCols_ofHeights, List.length_cons, P.length_heights]

@[simp, grind =] lemma FibonacciPolyomino.colHeight_zero_prependCol (i : ℕ) (hi : 2 ≤ i)
    (P : FibonacciPolyomino) : (prependCol i hi P).colHeight 0 = i := by
  rw [prependCol_def, colHeight_ofHeights]; rfl

@[simp, grind =] lemma FibonacciPolyomino.colHeight_succ_prependCol (i : ℕ) (hi : 2 ≤ i)
    (P : FibonacciPolyomino) (k : ℕ) : (prependCol i hi P).colHeight (k + 1) = P.colHeight k := by
  rw [prependCol_def, colHeight_ofHeights, List.getD_cons_succ]
  by_cases hk : k < P.numCols
  · rw [list_getD_eq_getElem _ _ (by simpa using hk), P.getElem_heights (by simpa using hk)]
  · rw [list_getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hk),
      P.colHeight_eq_zero_of_le (Nat.le_of_not_lt hk)]

@[simp, grind =] lemma FibonacciPolyomino.area_prependCol (i : ℕ) (hi : 2 ≤ i)
    (P : FibonacciPolyomino) : (prependCol i hi P).area = i + P.area := by
  rw [prependCol_def, area_ofHeights, List.sum_cons, ← P.area_eq_sum_heights]

@[grind =] lemma FibonacciPolyomino.xper_prependCol (i : ℕ) (hi : 2 ≤ i)
    (P : FibonacciPolyomino) : (prependCol i hi P).xper = P.xper + 1 := by
  rw [xper_eq_numCols, numCols_prependCol, P.xper_eq_numCols]

@[simp, grind =] lemma FibonacciPolyomino.yper_prependCol (i : ℕ) (hi : 2 ≤ i)
    (P : FibonacciPolyomino) :
    (prependCol i hi P).yper = P.yper + 1 + (i - P.colHeight 0 - 1) := by
  have hm := P.one_le_numCols
  rw [yper_eq_heights, numCols_prependCol, Nat.add_sub_cancel,
    show P.numCols = (P.numCols - 1) + 1 from by omega, colHeight_succ_prependCol,
    Finset.sum_range_succ', colHeight_zero_prependCol, zero_add, colHeight_succ_prependCol]
  have hsum : (∑ x ∈ Finset.range (P.numCols - 1),
        ((prependCol i hi P).colHeight (x + 1) - (prependCol i hi P).colHeight (x + 1 + 1) - 1)) =
      ∑ x ∈ Finset.range (P.numCols - 1), (P.colHeight x - P.colHeight (x + 1) - 1) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [colHeight_succ_prependCol, colHeight_succ_prependCol]
  rw [hsum, P.yper_eq_heights]; omega

/-- Removing the first entry of `P.heights` when `2 ≤ P.numCols` preserves
`IsFibHeights`. -/
lemma FibonacciPolyomino.isFibHeights_tail {P : FibonacciPolyomino} (hP : 2 ≤ P.numCols) :
    IsFibHeights P.heights.tail := by
  have hhP := isFibHeights_iff.mp P.isFibHeights_heights
  have hlen : 2 ≤ P.heights.length := by simpa using hP
  refine isFibHeights_iff.mpr ⟨List.ne_nil_of_length_pos (by rw [List.length_tail]; omega), ?_, ?_⟩
  · intro j hj; rw [List.getElem_tail]
    exact hhP.2.1 (j + 1) (by rw [List.length_tail] at hj; omega)
  · intro a ha; exact hhP.2.2 a (List.mem_of_mem_tail ha)

/-- Structural bijection decomposing multi-column Fibonacci polyominoes into a first-column
height `i ≥ 2` and the remaining suffix Fibonacci polyomino `P`. -/
def FibonacciPolyomino.prependEquiv :
    ({ i : ℕ // 2 ≤ i } × FibonacciPolyomino) ≃ { P : FibonacciPolyomino // 2 ≤ P.numCols } where
  toFun p := ⟨prependCol p.1.1 p.1.2 p.2, by simp [p.2.one_le_numCols]⟩
  invFun q := ⟨⟨q.1.colHeight 0, q.1.two_le_colHeight (by omega)⟩,
    ofHeights q.1.heights.tail (isFibHeights_tail q.2)⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦
    Prod.ext (Subtype.ext (by simp)) (FibonacciPolyomino.heights_injective (by simp))
  right_inv q := by
    apply Subtype.ext; apply FibonacciPolyomino.heights_injective
    cases h : q.1.heights with
    | nil => exact absurd h q.1.heights_ne_nil
    | cons a t =>
      have hg := q.1.getElem_heights (by simp [h] : 0 < q.1.heights.length)
      simp only [h, List.getElem_cons_zero] at hg; simp [h, hg]

@[simp, grind =] lemma FibonacciPolyomino.prependEquiv_apply
    (p : { i : ℕ // 2 ≤ i } × FibonacciPolyomino) :
    (FibonacciPolyomino.prependEquiv p).1 = prependCol p.1.1 p.1.2 p.2 := rfl

@[simp, grind =] lemma FibonacciPolyomino.fst_prependEquiv_symm
    (q : { P : FibonacciPolyomino // 2 ≤ P.numCols }) :
    ((FibonacciPolyomino.prependEquiv.symm q).1 : ℕ) = q.1.colHeight 0 := rfl

@[simp, grind =] lemma FibonacciPolyomino.heights_snd_prependEquiv_symm
    (q : { P : FibonacciPolyomino // 2 ≤ P.numCols }) :
    (FibonacciPolyomino.prependEquiv.symm q).2.heights = q.1.heights.tail := by
  simp [prependEquiv]

end PrependDecomposition

section FiniteEnumerations

/-- Finite set of all lists of length `n` with entries in `[1, H]`. -/
def fibListsOfLen (H : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (Finset.Icc 1 H).biUnion fun a ↦ (fibListsOfLen H n).image (a :: ·)

/-- Base case `fibListsOfLen H 0 = {[]}`. -/
lemma fibListsOfLen_zero (H : ℕ) : fibListsOfLen H 0 = {[]} := rfl

/-- Inductive step for `fibListsOfLen H (n + 1)`. -/
lemma fibListsOfLen_succ (H n : ℕ) :
    fibListsOfLen H (n + 1) = (Finset.Icc 1 H).biUnion fun a ↦ (fibListsOfLen H n).image (a :: ·) :=
  rfl

private lemma mem_fibListsOfLen {H n : ℕ} {h : List ℕ} :
    h ∈ fibListsOfLen H n ↔ h.length = n ∧ ∀ a ∈ h, 1 ≤ a ∧ a ≤ H := by
  induction n generalizing h with
  | zero =>
    simp only [fibListsOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; exact ⟨rfl, by simp⟩, by rintro ⟨rfl, _⟩; rfl⟩
  | succ n ih =>
    simp only [fibListsOfLen, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨ha1, haH⟩, t, ht, rfl⟩; obtain ⟨ht_len, ht_mem⟩ := ih.mp ht
      refine ⟨by simp [ht_len], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'; exacts [⟨ha1, haH⟩, ht_mem x hx']
    · rintro ⟨hlen, hmem⟩; cases h with
      | nil => simp at hlen
      | cons a t =>
        exact ⟨a, hmem a List.mem_cons_self, t, ih.mpr ⟨by simpa using hlen, fun x hx ↦
          hmem x (List.mem_cons_of_mem a hx)⟩, rfl⟩

/-- Finite set of valid Fibonacci column-height lists of length ≤ `M` and entries ≤ `H`. -/
def boundedFibLists (M H : ℕ) : Finset (List ℕ) :=
  ((Finset.Icc 1 M).biUnion (fibListsOfLen H)).filter IsFibHeights

/-- Definitional unfolding of `boundedFibLists`. -/
lemma boundedFibLists_def (M H : ℕ) :
    boundedFibLists M H = ((Finset.Icc 1 M).biUnion (fibListsOfLen H)).filter IsFibHeights := rfl

private lemma mem_boundedFibLists {M H : ℕ} {h : List ℕ} :
    h ∈ boundedFibLists M H ↔ IsFibHeights h ∧ h.length ≤ M ∧ ∀ a ∈ h, a ≤ H := by
  simp only [boundedFibLists, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc,
    mem_fibListsOfLen]
  exact ⟨fun ⟨⟨_, ⟨_, hmM⟩, hlen, hmem⟩, hh⟩ ↦ ⟨hh, by omega, fun a ha ↦ (hmem a ha).2⟩,
    fun ⟨hh, hlen, hH⟩ ↦ ⟨⟨h.length, ⟨List.length_pos_of_ne_nil (isFibHeights_iff.mp hh).1, hlen⟩,
      rfl, fun a ha ↦ ⟨(isFibHeights_iff.mp hh).2.2 a ha, hH a ha⟩⟩, hh⟩⟩

/-- The finite set of all normalized Fibonacci polyominoes with at most `M` columns and every
column height at most `H`. -/
def fibPolysBounded (M H : ℕ) : Finset FibonacciPolyomino :=
  (boundedFibLists M H).attach.image
    fun h ↦ FibonacciPolyomino.ofHeights h.1 (Finset.mem_filter.mp h.2).2

/-- Definitional unfolding of `fibPolysBounded`. -/
lemma fibPolysBounded_def (M H : ℕ) :
    fibPolysBounded M H = (boundedFibLists M H).attach.image
      fun h ↦ FibonacciPolyomino.ofHeights h.1 (Finset.mem_filter.mp h.2).2 := rfl

lemma mem_fibPolysBounded {M H : ℕ} {P : FibonacciPolyomino} :
    P ∈ fibPolysBounded M H ↔ P.xper ≤ M ∧ ∀ k < P.numCols, P.colHeight k ≤ H := by
  simp only [fibPolysBounded, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨h, hh, rfl⟩; obtain ⟨hh_valid, hlen, hH⟩ := mem_boundedFibLists.mp hh
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [FibonacciPolyomino.xper_eq_numCols, FibonacciPolyomino.numCols_ofHeights]; exact hlen
    · rw [FibonacciPolyomino.numCols_ofHeights] at hk
      rw [FibonacciPolyomino.colHeight_ofHeights_of_lt hh_valid hk]
      exact hH h[k] (List.getElem_mem hk)
  · rintro ⟨hx, hH⟩
    refine ⟨P.heights, mem_boundedFibLists.mpr ⟨P.isFibHeights_heights,
      by rwa [P.length_heights, ← P.xper_eq_numCols], fun a ha ↦ ?_⟩, P.ofHeights_heights⟩
    rw [List.mem_iff_getElem] at ha; obtain ⟨k, hk, rfl⟩ := ha
    rw [P.getElem_heights hk]; exact hH k (by simpa using hk)

/-- The finite set of all normalized Fibonacci polyominoes of area `n`. -/
def fibPolysOfArea (n : ℕ) : Finset FibonacciPolyomino :=
  (fibPolysBounded n n).filter fun P ↦ P.area = n

/-- Definitional unfolding of `fibPolysOfArea`. -/
lemma fibPolysOfArea_def (n : ℕ) :
    fibPolysOfArea n = (fibPolysBounded n n).filter fun P ↦ P.area = n := rfl

lemma mem_fibPolysOfArea {n : ℕ} {P : FibonacciPolyomino} :
    P ∈ fibPolysOfArea n ↔ P.area = n := by
  simp only [fibPolysOfArea, Finset.mem_filter, mem_fibPolysBounded]
  refine ⟨fun h ↦ h.2, fun harea ↦ ⟨⟨?_, fun k _ ↦ (P.colHeight_le_area k).trans_eq harea⟩, harea⟩⟩
  have hm := P.two_mul_numCols_sub_one_le_area; have hpos := P.one_le_numCols
  rw [P.xper_eq_numCols]; omega

/-- The finite set of all normalized Fibonacci polyominoes of area `n` with first column height
`h`. -/
def fibPolysOfAreaFirstCol (n h : ℕ) : Finset FibonacciPolyomino :=
  (fibPolysOfArea n).filter fun P ↦ P.colHeight 0 = h

/-- Definitional unfolding of `fibPolysOfAreaFirstCol`. -/
lemma fibPolysOfAreaFirstCol_def (n h : ℕ) :
    fibPolysOfAreaFirstCol n h = (fibPolysOfArea n).filter fun P ↦ P.colHeight 0 = h := rfl

lemma mem_fibPolysOfAreaFirstCol {n h : ℕ} {P : FibonacciPolyomino} :
    P ∈ fibPolysOfAreaFirstCol n h ↔ P.area = n ∧ P.colHeight 0 = h := by
  simp [fibPolysOfAreaFirstCol, mem_fibPolysOfArea]

/-- The finite set $\mathcal{F}_{m, n}$ of all normalized Fibonacci polyominoes with horizontal
semiperimeter `m` and vertical semiperimeter `n`. -/
def fibPolysOfPerim (m n : ℕ) : Finset FibonacciPolyomino :=
  (fibPolysBounded m n).filter fun P ↦ P.xper = m ∧ P.yper = n

/-- Definitional unfolding of `fibPolysOfPerim`. -/
lemma fibPolysOfPerim_def (m n : ℕ) :
    fibPolysOfPerim m n = (fibPolysBounded m n).filter fun P ↦ P.xper = m ∧ P.yper = n := rfl

lemma mem_fibPolysOfPerim {m n : ℕ} {P : FibonacciPolyomino} :
    P ∈ fibPolysOfPerim m n ↔ P.xper = m ∧ P.yper = n := by
  simp only [fibPolysOfPerim, Finset.mem_filter, mem_fibPolysBounded]
  exact ⟨fun h ↦ h.2,
    fun ⟨hx, hy⟩ ↦ ⟨⟨hx.le, fun k _ ↦ (P.colHeight_le_yper k).trans_eq hy⟩, hx, hy⟩⟩

/-- When `m = 1` and `1 ≤ n`, $\mathcal{F}_{1, n}$ consists solely of `singleCol n hn`. -/
lemma fibPolysOfPerim_one_left {n : ℕ} (hn : 1 ≤ n) :
    fibPolysOfPerim 1 n = {FibonacciPolyomino.singleCol n hn} := by
  ext P; rw [mem_fibPolysOfPerim, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hy⟩
    have hcols : P.numCols = 1 := by simpa [P.xper_eq_numCols] using hx
    have hcol0 : P.colHeight 0 = n := by
      have hye := P.yper_eq_heights; rw [hcols] at hye
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero, zero_add] at hye
      omega
    apply FibonacciPolyomino.heights_injective
    have hlen : P.heights.length = 1 := by simp [hcols]
    obtain ⟨a, heq⟩ : ∃ a, P.heights = [a] := by
      rcases heq : P.heights with _ | ⟨a, _ | ⟨b, t⟩⟩ <;>
        first | (simp [heq] at hlen; done) | exact ⟨a, rfl⟩
    have ha0 := P.getElem_heights (by simp [heq] : 0 < P.heights.length)
    simp only [heq, List.getElem_cons_zero] at ha0; simp [heq, ha0, hcol0]
  · rintro rfl; simp

/-- Whenever `n < m`, the set $\mathcal{F}_{m, n}$ is empty. -/
lemma fibPolysOfPerim_eq_empty_of_lt {m n : ℕ} (h : n < m) : fibPolysOfPerim m n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro P hP
  obtain ⟨hx, _⟩ := mem_fibPolysOfPerim.mp hP; have hle := P.xper_le_yper; omega

/-- The finite set $\mathcal{F}_{m, n, k}$ of all normalized Fibonacci polyominoes with
horizontal semiperimeter `m`, vertical semiperimeter `n`, and area `k`. -/
def fibPolysOfAreaPerim (m n k : ℕ) : Finset FibonacciPolyomino :=
  (fibPolysOfPerim m n).filter fun P ↦ P.area = k

/-- Definitional unfolding of `fibPolysOfAreaPerim`. -/
lemma fibPolysOfAreaPerim_def (m n k : ℕ) :
    fibPolysOfAreaPerim m n k = (fibPolysOfPerim m n).filter fun P ↦ P.area = k := rfl

lemma mem_fibPolysOfAreaPerim {m n k : ℕ} {P : FibonacciPolyomino} :
    P ∈ fibPolysOfAreaPerim m n k ↔ P.xper = m ∧ P.yper = n ∧ P.area = k := by
  simp [fibPolysOfAreaPerim, mem_fibPolysOfPerim, and_assoc]

end FiniteEnumerations

section Statistics

/-- The number of descents of `P`: indices `i` with `i + 1 < P.numCols` and
`P.colHeight (i + 1) < P.colHeight i`. -/
def FibonacciPolyomino.des (P : FibonacciPolyomino) : ℕ :=
  ((Finset.range (P.numCols - 1)).filter fun i ↦ P.colHeight (i + 1) < P.colHeight i).card

/-- Definitional unfolding of `FibonacciPolyomino.des`. -/
lemma FibonacciPolyomino.des_def (P : FibonacciPolyomino) :
    P.des = ((Finset.range (P.numCols - 1)).filter
      fun i ↦ P.colHeight (i + 1) < P.colHeight i).card := rfl

/-- The number of left-to-right minima of `P`: column `0` is counted by convention, and every
later column `i` is counted when `P.colHeight i < P.colHeight j` for all `j < i`. -/
def FibonacciPolyomino.lmin (P : FibonacciPolyomino) : ℕ :=
  ((Finset.range P.numCols).filter fun i ↦ ∀ j < i, P.colHeight i < P.colHeight j).card

/-- Definitional unfolding of `FibonacciPolyomino.lmin`. -/
lemma FibonacciPolyomino.lmin_def (P : FibonacciPolyomino) :
    P.lmin = ((Finset.range P.numCols).filter
      fun i ↦ ∀ j < i, P.colHeight i < P.colHeight j).card := rfl

/-- Every Fibonacci polyomino has at least one left-to-right minimum (namely column `0`). -/
lemma FibonacciPolyomino.lmin_pos (P : FibonacciPolyomino) : 0 < P.lmin :=
  Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr P.numCols_pos, fun _ hj ↦ by omega⟩⟩

/-- Splitting off the first column `0` from `lmin`. -/
lemma FibonacciPolyomino.lmin_eq_one_add (P : FibonacciPolyomino) :
    P.lmin = 1 +
      ((Finset.Ico 1 P.numCols).filter fun i ↦ ∀ j < i, P.colHeight i < P.colHeight j).card := by
  let S := (Finset.range P.numCols).filter fun i ↦ ∀ j < i, P.colHeight i < P.colHeight j
  let T := (Finset.Ico 1 P.numCols).filter fun i ↦ ∀ j < i, P.colHeight i < P.colHeight j
  have hS : S = insert 0 T := by
    ext i; simp only [S, T, Finset.mem_insert, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨hi, hmin⟩; rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      exacts [Or.inl rfl, Or.inr ⟨⟨hi_pos, hi⟩, hmin⟩]
    · rintro (rfl | ⟨⟨_, hi⟩, hmin⟩); exacts [⟨P.numCols_pos, fun _ h ↦ by omega⟩, ⟨hi, hmin⟩]
  rw [lmin_def, show ((Finset.range P.numCols).filter _) = S from rfl, hS,
    Finset.card_insert_of_notMem (by simp [T]), add_comm]

/-- The number of levels of `P`: indices `i` with `i + 1 < P.numCols` and
`P.colHeight i = P.colHeight (i + 1)`. -/
def FibonacciPolyomino.lev (P : FibonacciPolyomino) : ℕ :=
  ((Finset.range (P.numCols - 1)).filter fun i ↦ P.colHeight i = P.colHeight (i + 1)).card

/-- Definitional unfolding of `FibonacciPolyomino.lev`. -/
lemma FibonacciPolyomino.lev_def (P : FibonacciPolyomino) :
    P.lev = ((Finset.range (P.numCols - 1)).filter
      fun i ↦ P.colHeight i = P.colHeight (i + 1)).card := rfl

end Statistics

section Benchmarks

/-- Validity proof for the benchmark column-height list `[5, 2, 4, 5, 2]`. -/
lemma isFibHeights_ex1 : IsFibHeights [5, 2, 4, 5, 2] := by decide

/-- The five-column Fibonacci polyomino with column heights `[5, 2, 4, 5, 2]`. -/
def ex1Polyomino : FibonacciPolyomino :=
  FibonacciPolyomino.ofHeights [5, 2, 4, 5, 2] isFibHeights_ex1

/-- The area of `ex1Polyomino` equals `18`. -/
theorem ex1Polyomino_area : ex1Polyomino.area = 18 := by
  rw [ex1Polyomino, FibonacciPolyomino.area_ofHeights]; decide

/-- The horizontal semiperimeter of `ex1Polyomino` equals `5`. -/
theorem ex1Polyomino_xper : ex1Polyomino.xper = 5 := by
  rw [ex1Polyomino, FibonacciPolyomino.xper_eq_numCols, FibonacciPolyomino.numCols_ofHeights]
  decide

/-- The vertical semiperimeter of `ex1Polyomino` equals `10`. -/
theorem ex1Polyomino_yper : ex1Polyomino.yper = 10 := by
  rw [ex1Polyomino, FibonacciPolyomino.yper_ofHeights]; decide

/-- The semiperimeter of `ex1Polyomino` equals `15`. -/
theorem ex1Polyomino_sper : ex1Polyomino.sper = 15 := by
  rw [FibonacciPolyomino.sper_eq_xper_add_yper, ex1Polyomino_xper, ex1Polyomino_yper]

private lemma card_eq_card_of_heights_eq {S : Finset FibonacciPolyomino} {L : Finset (List ℕ)}
    (h1 : ∀ P ∈ S, P.heights ∈ L)
    (h2 : ∀ h ∈ L, ∃ hh : IsFibHeights h, FibonacciPolyomino.ofHeights h hh ∈ S) :
    S.card = L.card := by
  rw [← Finset.card_image_of_injective S FibonacciPolyomino.heights_injective]
  congr 1; ext h; simp only [Finset.mem_image]
  constructor
  · rintro ⟨P, hP, rfl⟩; exact h1 P hP
  · intro hL; obtain ⟨hh, hmem⟩ := h2 h hL
    exact ⟨_, hmem, FibonacciPolyomino.heights_ofHeights h hh⟩

/-- There are exactly `5` Fibonacci polyominoes of area `5`. -/
theorem fibPolysOfArea_five_card : (fibPolysOfArea 5).card = 5 := by
  let L : Finset (List ℕ) := {[5], [4, 1], [3, 2], [2, 3], [2, 2, 1]}
  have hL_ok : ∀ h ∈ L, IsFibHeights h ∧ h.sum = 5 := by decide
  rw [card_eq_card_of_heights_eq (S := fibPolysOfArea 5) (L := L)]
  · decide
  · intro P hP; rw [mem_fibPolysOfArea] at hP
    have hlen : P.heights.length ≤ 3 := by
      have h2 := P.two_mul_numCols_sub_one_le_area; rw [P.length_heights]; omega
    have hsum : P.heights.sum = 5 := by rw [← P.area_eq_sum_heights, hP]
    have hh := isFibHeights_iff.mp P.isFibHeights_heights
    rcases heq : P.heights with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    · exact absurd heq P.heights_ne_nil
    · simp only [heq, List.sum_cons, List.sum_nil, add_zero] at hsum; subst hsum; simp [L]
    · simp only [heq, List.sum_cons, List.sum_nil, add_zero] at hsum
      have ha : 2 ≤ a := by simpa [heq] using hh.2.1 0 (by simp [heq])
      have hb : 1 ≤ b := hh.2.2 b (by simp [heq])
      rcases (by omega : a = 4 ∧ b = 1 ∨ a = 3 ∧ b = 2 ∨ a = 2 ∧ b = 3) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [L]
    · simp only [heq, List.sum_cons, List.sum_nil, add_zero] at hsum
      have ha : 2 ≤ a := by simpa [heq] using hh.2.1 0 (by simp [heq])
      have hb : 2 ≤ b := by simpa [heq] using hh.2.1 1 (by simp [heq])
      have hc : 1 ≤ c := hh.2.2 c (by simp [heq])
      obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ b = 2 ∧ c = 1 := by omega
      simp [L]
    · simp only [heq, List.length_cons] at hlen; omega
  · intro h hL; obtain ⟨hh, hsum⟩ := hL_ok h hL
    exact ⟨hh, mem_fibPolysOfArea.mpr (by rw [FibonacciPolyomino.area_ofHeights, hsum])⟩

/-- There are exactly `9` Fibonacci polyominoes with horizontal semiperimeter `3` and vertical
semiperimeter `4`. -/
theorem fibPolysOfPerim_three_four_card : (fibPolysOfPerim 3 4).card = 9 := by
  let L : Finset (List ℕ) :=
    ((Finset.Icc 2 4 ×ˢ (Finset.Icc 2 3 ×ˢ Finset.Icc 1 2)).image
      fun t ↦ [t.1, t.2.1, t.2.2]).filter fun h ↦
        2 + h.getD 2 0 + (h.getD 0 0 - h.getD 1 0 - 1) + (h.getD 1 0 - h.getD 2 0 - 1) = 4
  have hL_ok : ∀ h ∈ L, IsFibHeights h ∧ h.length = 3 ∧
      h.length - 1 + h.getD (h.length - 1) 0 +
        ∑ i ∈ Finset.range (h.length - 1), (h.getD i 0 - h.getD (i + 1) 0 - 1) = 4 := by
    decide
  rw [card_eq_card_of_heights_eq (S := fibPolysOfPerim 3 4) (L := L)]
  · decide
  · intro P hP; obtain ⟨hx, hy⟩ := mem_fibPolysOfPerim.mp hP
    have hcols : P.numCols = 3 := by rw [← P.xper_eq_numCols, hx]
    have hlen : P.heights.length = 3 := by rw [P.length_heights, hcols]
    have hh := isFibHeights_iff.mp P.isFibHeights_heights
    obtain ⟨a, b, c, heq⟩ : ∃ a b c, P.heights = [a, b, c] := by
      rcases heq : P.heights with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;>
        first | (simp [heq] at hlen; done) | exact ⟨a, b, c, rfl⟩
    have hy' := P.yper_eq_heights; rw [hcols, hy] at hy'
    have hcol : ∀ k (hk : k < P.heights.length), P.colHeight k = P.heights[k] :=
      fun k hk ↦ (P.getElem_heights hk).symm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hcol 0 (by omega), hcol 1 (by omega), hcol 2 (by omega), heq, List.getElem_cons_zero,
      List.getElem_cons_succ] at hy'
    have ha : 2 ≤ a := by simpa [heq] using hh.2.1 0 (by simp [heq])
    have hb : 2 ≤ b := by simpa [heq] using hh.2.1 1 (by simp [heq])
    have hc : 1 ≤ c := hh.2.2 c (by simp [heq])
    have hc2 : c ≤ 2 := (by omega)
    have hb3 : b ≤ 3 := (by omega)
    have ha4 : a ≤ 4 := (by omega)
    simp only [L, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    rw [heq]; refine ⟨⟨(a, b, c), ⟨⟨ha, ha4⟩, ⟨hb, hb3⟩, ⟨hc, hc2⟩⟩, rfl⟩, ?_⟩
    change 2 + c + (a - b - 1) + (b - c - 1) = 4; omega
  · intro h hL; obtain ⟨hh, hlen, hy⟩ := hL_ok h hL
    refine ⟨hh, mem_fibPolysOfPerim.mpr ⟨?_, ?_⟩⟩
    · rw [FibonacciPolyomino.xper_eq_numCols, FibonacciPolyomino.numCols_ofHeights, hlen]
    · rw [FibonacciPolyomino.yper_ofHeights, hy]

/-- There are exactly `5` Fibonacci polyominoes with horizontal semiperimeter `4` and vertical
semiperimeter `4`. -/
theorem fibPolysOfPerim_four_four_card : (fibPolysOfPerim 4 4).card = 5 := by
  let L : Finset (List ℕ) :=
    ((Finset.Icc 2 4 ×ˢ Finset.Icc 2 3).image fun t ↦ [t.1, t.2, 2, 1]).filter fun h ↦
      3 + h.getD 3 0 + (h.getD 0 0 - h.getD 1 0 - 1) + (h.getD 1 0 - h.getD 2 0 - 1) +
        (h.getD 2 0 - h.getD 3 0 - 1) = 4
  have hL_ok : ∀ h ∈ L, IsFibHeights h ∧ h.length = 4 ∧
      h.length - 1 + h.getD (h.length - 1) 0 +
        ∑ i ∈ Finset.range (h.length - 1), (h.getD i 0 - h.getD (i + 1) 0 - 1) = 4 := by
    decide
  rw [card_eq_card_of_heights_eq (S := fibPolysOfPerim 4 4) (L := L)]
  · decide
  · intro P hP; obtain ⟨hx, hy⟩ := mem_fibPolysOfPerim.mp hP
    have hcols : P.numCols = 4 := by rw [← P.xper_eq_numCols, hx]
    have hlen : P.heights.length = 4 := by rw [P.length_heights, hcols]
    have hh := isFibHeights_iff.mp P.isFibHeights_heights
    obtain ⟨a, b, c, d, heq⟩ : ∃ a b c d, P.heights = [a, b, c, d] := by
      rcases heq : P.heights with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ <;>
        first | (simp [heq] at hlen; done) | exact ⟨a, b, c, d, rfl⟩
    have hy' := P.yper_eq_heights; rw [hcols, hy] at hy'
    have hcol : ∀ k (hk : k < P.heights.length), P.colHeight k = P.heights[k] :=
      fun k hk ↦ (P.getElem_heights hk).symm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hcol 0 (by omega), hcol 1 (by omega), hcol 2 (by omega), hcol 3 (by omega), heq,
      List.getElem_cons_zero, List.getElem_cons_succ] at hy'
    have ha : 2 ≤ a := by simpa [heq] using hh.2.1 0 (by simp [heq])
    have hb : 2 ≤ b := by simpa [heq] using hh.2.1 1 (by simp [heq])
    have hc : 2 ≤ c := by simpa [heq] using hh.2.1 2 (by simp [heq])
    have hd : 1 ≤ d := hh.2.2 d (by simp [heq])
    obtain ⟨rfl, rfl⟩ : d = 1 ∧ c = 2 := by omega
    have hb3 : b ≤ 3 := (by omega)
    have ha4 : a ≤ 4 := (by omega)
    simp only [L, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
    rw [heq]; refine ⟨⟨(a, b), ⟨⟨ha, ha4⟩, ⟨hb, hb3⟩⟩, rfl⟩, ?_⟩
    change 3 + 1 + (a - b - 1) + (b - 2 - 1) + (2 - 1 - 1) = 4; omega
  · intro h hL; obtain ⟨hh, hlen, hy⟩ := hL_ok h hL
    refine ⟨hh, mem_fibPolysOfPerim.mpr ⟨?_, ?_⟩⟩
    · rw [FibonacciPolyomino.xper_eq_numCols, FibonacciPolyomino.numCols_ofHeights, hlen]
    · rw [FibonacciPolyomino.yper_ofHeights, hy]

end Benchmarks

end Papers.arxiv_2609_30097
