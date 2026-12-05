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
public import Papers.arxiv_2603_05007.Basic
import Mathlib.Tactic.Linarith

/-!
# Triangular Grid $s$-of-$3$ Games

This module formalizes Section 3 (`\label{sec:triangle}`, "Triangular grid, triangle, $k=3$") of
Duchêne, Gledel, and Stojaković (`arXiv:2603.05007v1`):

- Canonical planar lattice carrier `ℤ × ℤ` for the triangular grid $\mathcal{G}_\triangle$, with
  upward-pointing unit triangles `upTriangle` and downward-pointing unit triangles `downTriangle`,
  finite $R \times C$ triangular grid games `triangularGridGame`, $3$-uniformity
  `triangularGridGame_isUniform`, exact hyperedge count `triangularGridGame_numWinningSets`
  ($n = 2RC$), and maximum degree bound `triangularGridGame_maxDegree_le` ($\Delta \le 6$).
- Section 3.2 strategy-stealing bounds for $s = 2$ (`triangularGrid_score_s2_bounds`), specializing
  Lemma 5: $n \le 2 \cdot \mathrm{SC}(\mathcal{G}_\triangle, 2) \le n + 6$.
- Section 3.1, Theorem 3 (`\label{thm:scrp-trig-s1}`, Figure 1): fundamental $8$-triangle block
  `trigS1Block` and $2$-edge green pairing `trigS1BlockPairing` guaranteeing at least $6$ of $8$
  triangles at threshold $s = 1$ (`six_le_trigS1Block_pairingGuaranteedScore`), yielding
  $3n / 4 \le \mathrm{SC}_2(\mathcal{G}_\triangle, 1)$ (`thm_scrp_trig_s1`,
  `thm_scrp_trig_s1_real`).
- Section 3.2, Theorem 4 (`\label{thm:scrp-trig-s2}`, Figure 2): matched colored triangle lemma
  (`matched_triangles_score_s2`), average-$1.5$ uncolored strip triangle counting lemma
  (`uncolored_triangles_score_s2`), fundamental $8$-triangle block `trigS2Block` and pairing
  `trigS2BlockPairing` guaranteeing at least $3$ of $8$ triangles at threshold $s = 2$
  (`three_le_trigS2Block_pairingGuaranteedScore`), yielding
  $3n / 8 \le \mathrm{SC}_2(\mathcal{G}_\triangle, 2)$ (`thm_scrp_trig_s2`,
  `thm_scrp_trig_s2_real`).
- Section 3.3, Theorem 5 (`\label{thm:Maker-s3}`, Figure 3): $7$-vertex unit hexagon pairing lemma
  (`hexagon_scores_s3_of_center`), $28$-triangle double-hexagon block `trigS3Block` and $7$-pair
  pairing `trigS3BlockPairing` guaranteeing at least $1$ of $28$ triangles at threshold $s = 3$
  (`one_le_trigS3Block_pairingGuaranteedScore`), yielding
  $n / 28 \le \mathrm{SC}_2(\mathcal{G}_\triangle, 3)$ (`thm_Maker_s3`, `thm_Maker_s3_real`) and, by
  Observation 1 duality,
  $\mathrm{SC}(\mathcal{G}_\triangle, 1) \le 27n / 28$ (`thm_Maker_s1_upper`,
  `thm_Maker_s1_upper_real`).

## Main declarations

- `Papers.arxiv_2603_05007.upTriangle`, `Papers.arxiv_2603_05007.downTriangle`,
  `Papers.arxiv_2603_05007.triangularGridGame`
- `Papers.arxiv_2603_05007.triangularGrid_score_s2_bounds`
- `Papers.arxiv_2603_05007.trigS1Block`, `Papers.arxiv_2603_05007.thm_scrp_trig_s1`
- `Papers.arxiv_2603_05007.matched_triangles_score_s2`,
  `Papers.arxiv_2603_05007.uncolored_triangles_score_s2`,
  `Papers.arxiv_2603_05007.trigS2Block`, `Papers.arxiv_2603_05007.thm_scrp_trig_s2`
- `Papers.arxiv_2603_05007.trigS3Block`, `Papers.arxiv_2603_05007.thm_Maker_s3`,
  `Papers.arxiv_2603_05007.thm_Maker_s1_upper`

## Source correspondence

- `main_journal.tex`, Section 3 (`\label{sec:triangle}`,
  lines 335–454) and Figures 1–3 (`figures/triangles-s1-pairing-new.pdf`,
  `figures/triangle-s2-pairing-new.pdf`, `figures/triangles-s2-yellow-new.pdf`,
  `figures/triangles-s3-pairing-new.pdf`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2603_05007

/-! ### Part 1: Canonical Triangular Grid Carrier on `ℤ × ℤ` -/

/-- The upward-pointing unit triangle at lattice coordinates `(x, y) : ℤ × ℤ` on the triangular
grid, consisting of vertices `(x, y)`, `(x + 1, y)`, and `(x, y + 1)`. -/
def upTriangle (x y : ℤ) : Finset (ℤ × ℤ) :=
  {(x, y), (x + 1, y), (x, y + 1)}

/-- Definitional unfolding of `upTriangle`. -/
lemma upTriangle_def (x y : ℤ) :
    upTriangle x y = {(x, y), (x + 1, y), (x, y + 1)} := rfl

@[simp, grind =]
lemma mem_upTriangle {x y : ℤ} {p : ℤ × ℤ} :
    p ∈ upTriangle x y ↔ p = (x, y) ∨ p = (x + 1, y) ∨ p = (x, y + 1) := by
  simp [upTriangle]

/-- The downward-pointing unit triangle at lattice coordinates `(x, y) : ℤ × ℤ` on the triangular
grid, consisting of vertices `(x + 1, y)`, `(x, y + 1)`, and `(x + 1, y + 1)`. -/
def downTriangle (x y : ℤ) : Finset (ℤ × ℤ) :=
  {(x + 1, y), (x, y + 1), (x + 1, y + 1)}

/-- Definitional unfolding of `downTriangle`. -/
lemma downTriangle_def (x y : ℤ) :
    downTriangle x y = {(x + 1, y), (x, y + 1), (x + 1, y + 1)} := rfl

@[simp, grind =]
lemma mem_downTriangle {x y : ℤ} {p : ℤ × ℤ} :
    p ∈ downTriangle x y ↔ p = (x + 1, y) ∨ p = (x, y + 1) ∨ p = (x + 1, y + 1) := by
  simp [downTriangle]

/-- Every upward-pointing unit triangle has cardinality `3`. -/
@[simp]
theorem card_upTriangle (x y : ℤ) : (upTriangle x y).card = 3 := by
  rw [upTriangle_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [Prod.ext_iff]
  · simp [Prod.ext_iff]

/-- Every downward-pointing unit triangle has cardinality `3`. -/
@[simp]
theorem card_downTriangle (x y : ℤ) : (downTriangle x y).card = 3 := by
  rw [downTriangle_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [Prod.ext_iff]
  · simp [Prod.ext_iff]

private lemma le_of_mem_upTriangle {x y : ℤ} {p : ℤ × ℤ} (hp : p ∈ upTriangle x y) :
    x ≤ p.1 ∧ y ≤ p.2 := by
  rcases mem_upTriangle.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private lemma le_of_mem_downTriangle {x y : ℤ} {p : ℤ × ℤ} (hp : p ∈ downTriangle x y) :
    p.1 ≤ x + 1 ∧ p.2 ≤ y + 1 := by
  rcases mem_downTriangle.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Two upward-pointing unit triangles are equal if and only if their base coordinates coincide. -/
@[simp]
theorem upTriangle_eq_upTriangle_iff (x y x' y' : ℤ) :
    upTriangle x y = upTriangle x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have h1 : (x, y) ∈ upTriangle x' y' := h ▸ mem_upTriangle.mpr (Or.inl rfl)
  have h2 : (x', y') ∈ upTriangle x y := h.symm ▸ mem_upTriangle.mpr (Or.inl rfl)
  have hle1 := le_of_mem_upTriangle h1
  have hle2 := le_of_mem_upTriangle h2
  dsimp at hle1 hle2
  omega

/-- Two downward-pointing unit triangles are equal if and only if their base coordinates
coincide. -/
@[simp]
theorem downTriangle_eq_downTriangle_iff (x y x' y' : ℤ) :
    downTriangle x y = downTriangle x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have h1 : (x + 1, y + 1) ∈ downTriangle x' y' :=
    h ▸ mem_downTriangle.mpr (Or.inr (Or.inr rfl))
  have h2 : (x' + 1, y' + 1) ∈ downTriangle x y :=
    h.symm ▸ mem_downTriangle.mpr (Or.inr (Or.inr rfl))
  have hle1 := le_of_mem_downTriangle h1
  have hle2 := le_of_mem_downTriangle h2
  dsimp at hle1 hle2
  omega

/-- An upward-pointing unit triangle is never equal to a downward-pointing unit triangle. -/
theorem upTriangle_ne_downTriangle (x y x' y' : ℤ) :
    upTriangle x y ≠ downTriangle x' y' := by
  intro h
  have h1 : (x, y) ∈ downTriangle x' y' := h ▸ mem_upTriangle.mpr (Or.inl rfl)
  have h2 : (x + 1, y) ∈ downTriangle x' y' := h ▸ mem_upTriangle.mpr (Or.inr (Or.inl rfl))
  have h3 : (x, y + 1) ∈ downTriangle x' y' := h ▸ mem_upTriangle.mpr (Or.inr (Or.inr rfl))
  rcases mem_downTriangle.mp h1 with h1 | h1 | h1 <;>
    rcases mem_downTriangle.mp h2 with h2 | h2 | h2 <;>
    rcases mem_downTriangle.mp h3 with h3 | h3 | h3 <;>
    simp only [Prod.ext_iff] at h1 h2 h3 <;> omega

@[simp]
lemma upTriangle_eq_downTriangle_iff (x y x' y' : ℤ) :
    upTriangle x y = downTriangle x' y' ↔ False :=
  iff_false_intro (upTriangle_ne_downTriangle x y x' y')

@[simp]
lemma downTriangle_eq_upTriangle_iff (x y x' y' : ℤ) :
    downTriangle x y = upTriangle x' y' ↔ False :=
  iff_false_intro (upTriangle_ne_downTriangle x' y' x y).symm

attribute [irreducible] upTriangle downTriangle

/-- The $6$ unit triangles incident to a lattice vertex `(u, v) : ℤ × ℤ` in the infinite
triangular grid. -/
def incidentUnitTriangles (u v : ℤ) : Finset (Finset (ℤ × ℤ)) :=
  {upTriangle u v, upTriangle (u - 1) v, upTriangle u (v - 1),
   downTriangle (u - 1) v, downTriangle u (v - 1), downTriangle (u - 1) (v - 1)}

/-- Definitional unfolding of `incidentUnitTriangles`. -/
lemma incidentUnitTriangles_def (u v : ℤ) :
    incidentUnitTriangles u v =
      {upTriangle u v, upTriangle (u - 1) v, upTriangle u (v - 1),
       downTriangle (u - 1) v, downTriangle u (v - 1), downTriangle (u - 1) (v - 1)} := rfl

/-- Every unit triangle containing `(u, v)` belongs to `incidentUnitTriangles u v`. -/
lemma mem_incidentUnitTriangles_of_upTriangle {u v x y : ℤ} (h : (u, v) ∈ upTriangle x y) :
    upTriangle x y ∈ incidentUnitTriangles u v := by
  simp only [incidentUnitTriangles, Finset.mem_insert, Finset.mem_singleton,
    upTriangle_eq_upTriangle_iff]
  rcases mem_upTriangle.mp h with h1 | h1 | h1 <;>
    simp only [Prod.ext_iff] at h1 <;> omega

/-- Every downward unit triangle containing `(u, v)` belongs to `incidentUnitTriangles u v`. -/
lemma mem_incidentUnitTriangles_of_downTriangle {u v x y : ℤ} (h : (u, v) ∈ downTriangle x y) :
    downTriangle x y ∈ incidentUnitTriangles u v := by
  simp only [incidentUnitTriangles, Finset.mem_insert, Finset.mem_singleton,
    downTriangle_eq_downTriangle_iff]
  rcases mem_downTriangle.mp h with h1 | h1 | h1 <;>
    simp only [Prod.ext_iff] at h1 <;> omega

/-- The family `incidentUnitTriangles u v` has cardinality at most `6`. -/
lemma card_incidentUnitTriangles_le (u v : ℤ) :
    (incidentUnitTriangles u v).card ≤ 6 := by
  unfold incidentUnitTriangles
  exact (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
            (Nat.add_le_add_right (Finset.card_singleton _).le 1)) 1)) 1)) 1)) 1)

/-- The finite board of vertices for an $R \times C$ triangular grid game, consisting of all lattice
points `(x, y)` with `0 ≤ x ≤ R` and `0 ≤ y ≤ C`. -/
def triangularGridBoard (R C : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range (R + 1) ×ˢ Finset.range (C + 1)).image (fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ)))

/-- Definitional unfolding of `triangularGridBoard`. -/
lemma triangularGridBoard_def (R C : ℕ) :
    triangularGridBoard R C =
      (Finset.range (R + 1) ×ˢ Finset.range (C + 1)).image
        (fun p : ℕ × ℕ ↦ ((p.1 : ℤ), (p.2 : ℤ))) := rfl

/-- The upward-pointing unit triangles in an $R \times C$ grid of cells. -/
def triangularGridUpTriangles (R C : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (Finset.range R ×ˢ Finset.range C).image (fun p : ℕ × ℕ ↦ upTriangle p.1 p.2)

/-- The downward-pointing unit triangles in an $R \times C$ grid of cells. -/
def triangularGridDownTriangles (R C : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (Finset.range R ×ˢ Finset.range C).image (fun p : ℕ × ℕ ↦ downTriangle p.1 p.2)

/-- The family of all $2RC$ unit triangles in an $R \times C$ triangular grid. -/
def triangularGridWinningSets (R C : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  triangularGridUpTriangles R C ∪ triangularGridDownTriangles R C

private lemma mem_triangularGridBoard_of_lt {R C a b : ℕ} (ha : a < R + 1) (hb : b < C + 1) :
    ((a : ℤ), (b : ℤ)) ∈ triangularGridBoard R C := by
  rw [triangularGridBoard, Finset.mem_image]
  exact ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩, rfl⟩

/-- The finite positional game $\mathcal{G}_\triangle$ on an $R \times C$ triangular grid of cells
(`0 ≤ x < R`, `0 ≤ y < C`), whose winning sets are all upward and downward unit triangles in the
grid. -/
def triangularGridGame (R C : ℕ) : PositionalGame (ℤ × ℤ) where
  board := triangularGridBoard R C
  winningSets := triangularGridWinningSets R C
  winningSets_subset_board e he v hv := by
    rw [triangularGridWinningSets, Finset.mem_union] at he
    rcases he with hUp | hDown
    · rw [triangularGridUpTriangles, Finset.mem_image] at hUp
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hUp
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      rw [Finset.mem_range] at hx hy
      rcases mem_upTriangle.mp hv with rfl | rfl | rfl
      · exact mem_triangularGridBoard_of_lt (by omega) (by omega)
      · exact_mod_cast mem_triangularGridBoard_of_lt (a := x + 1) (b := y) (by omega) (by omega)
      · exact_mod_cast mem_triangularGridBoard_of_lt (a := x) (b := y + 1) (by omega) (by omega)
    · rw [triangularGridDownTriangles, Finset.mem_image] at hDown
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hDown
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      rw [Finset.mem_range] at hx hy
      rcases mem_downTriangle.mp hv with rfl | rfl | rfl
      · exact_mod_cast mem_triangularGridBoard_of_lt (a := x + 1) (b := y) (by omega) (by omega)
      · exact_mod_cast mem_triangularGridBoard_of_lt (a := x) (b := y + 1) (by omega) (by omega)
      · exact_mod_cast mem_triangularGridBoard_of_lt (a := x + 1) (b := y + 1) (by omega) (by omega)

/-- The triangular grid game `triangularGridGame R C` is $3$-uniform. -/
theorem triangularGridGame_isUniform (R C : ℕ) :
    (triangularGridGame R C).IsUniform 3 := by
  intro e he
  change e ∈ triangularGridWinningSets R C at he
  rw [triangularGridWinningSets, Finset.mem_union] at he
  rcases he with hUp | hDown
  · rw [triangularGridUpTriangles, Finset.mem_image] at hUp
    obtain ⟨p, _, rfl⟩ := hUp
    exact card_upTriangle p.1 p.2
  · rw [triangularGridDownTriangles, Finset.mem_image] at hDown
    obtain ⟨p, _, rfl⟩ := hDown
    exact card_downTriangle p.1 p.2

/-- The number of winning sets in `triangularGridGame R C` is $2RC$. -/
theorem triangularGridGame_numWinningSets (R C : ℕ) :
    (triangularGridGame R C).numWinningSets = 2 * (R * C) := by
  change (triangularGridWinningSets R C).card = 2 * (R * C)
  rw [triangularGridWinningSets, Finset.card_union_of_disjoint]
  · have hUpInj : Function.Injective (fun p : ℕ × ℕ ↦ upTriangle p.1 p.2) := by
      intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      rw [upTriangle_eq_upTriangle_iff] at h
      ext <;> omega
    have hDownInj : Function.Injective (fun p : ℕ × ℕ ↦ downTriangle p.1 p.2) := by
      intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      rw [downTriangle_eq_downTriangle_iff] at h
      ext <;> omega
    rw [triangularGridUpTriangles, triangularGridDownTriangles,
      Finset.card_image_of_injective _ hUpInj, Finset.card_image_of_injective _ hDownInj,
      Finset.card_product, Finset.card_range, Finset.card_range]
    omega
  · rw [Finset.disjoint_left]
    intro e hUp hDown
    rw [triangularGridUpTriangles, Finset.mem_image] at hUp
    rw [triangularGridDownTriangles, Finset.mem_image] at hDown
    obtain ⟨p, _, rfl⟩ := hUp
    obtain ⟨q, _, hEq⟩ := hDown
    exact upTriangle_ne_downTriangle p.1 p.2 q.1 q.2 hEq.symm

/-- Every vertex in `triangularGridGame R C` belongs to at most $6$ unit triangles. -/
lemma triangularGridGame_degree_le (R C : ℕ) (v : ℤ × ℤ) :
    (triangularGridGame R C).degree v ≤ 6 := by
  have hSub : (triangularGridGame R C).incWinningSets v ⊆ incidentUnitTriangles v.1 v.2 := by
    intro e he
    rw [PositionalGame.mem_incWinningSets] at he
    obtain ⟨heWin, hvMem⟩ := he
    change e ∈ triangularGridWinningSets R C at heWin
    rw [triangularGridWinningSets, Finset.mem_union] at heWin
    rcases heWin with hUp | hDown
    · rw [triangularGridUpTriangles, Finset.mem_image] at hUp
      obtain ⟨p, _, rfl⟩ := hUp
      exact mem_incidentUnitTriangles_of_upTriangle hvMem
    · rw [triangularGridDownTriangles, Finset.mem_image] at hDown
      obtain ⟨p, _, rfl⟩ := hDown
      exact mem_incidentUnitTriangles_of_downTriangle hvMem
  exact (Finset.card_le_card hSub).trans (card_incidentUnitTriangles_le v.1 v.2)

/-- The maximum vertex degree $\Delta(\mathcal{G}_\triangle)$ of `triangularGridGame R C` is at most
$6$. -/
theorem triangularGridGame_maxDegree_le (R C : ℕ) :
    (triangularGridGame R C).maxDegree ≤ 6 := by
  rw [PositionalGame.maxDegree_def]
  exact Finset.sup_le fun v _ ↦ triangularGridGame_degree_le R C v

/-! ### Part 2: Strategy-Stealing Bounds for $s = 2$ on the Triangular Grid -/

/-- Two-sided strategy-stealing bounds for Maker's optimal score at threshold $s = 2$ on the
$R \times C$ triangular grid game:
$|\mathcal{F}| \le 2 \cdot \mathrm{SC}(\mathcal{G}_\triangle, 2) \le |\mathcal{F}| + 6$. -/
theorem triangularGrid_score_s2_bounds (R C : ℕ) :
    (triangularGridGame R C).numWinningSets ≤ 2 * (triangularGridGame R C).score 2 ∧
      2 * (triangularGridGame R C).score 2 ≤ (triangularGridGame R C).numWinningSets + 6 := by
  have hOdd : Odd 3 := ⟨1, rfl⟩
  have hBounds := (triangularGridGame R C).lem_kodd_bounds (triangularGridGame_isUniform R C) hOdd
  have hDeg := triangularGridGame_maxDegree_le R C
  exact ⟨hBounds.1, hBounds.2.trans (Nat.add_le_add_left hDeg _)⟩

/-! ### General Block-Game and Pairing Builders on `ℤ × ℤ` -/

/-- Construct a `PositionalGame` whose board is the union of all vertices appearing in its
winning-set family `W`. -/
def ofWinningSets (W : Finset (Finset (ℤ × ℤ))) : PositionalGame (ℤ × ℤ) where
  board := W.biUnion id
  winningSets := W
  winningSets_subset_board e he _ hx := Finset.mem_biUnion.mpr ⟨e, he, hx⟩

lemma ofWinningSets_board (W : Finset (Finset (ℤ × ℤ))) :
    (ofWinningSets W).board = W.biUnion id := rfl

@[simp]
lemma ofWinningSets_winningSets (W : Finset (Finset (ℤ × ℤ))) :
    (ofWinningSets W).winningSets = W := rfl

lemma PositionalGame.mem_board_of_mem_winningSets (G : PositionalGame (ℤ × ℤ))
    {T : Finset (ℤ × ℤ)} (hT : T ∈ G.winningSets) {v : ℤ × ℤ} (hv : v ∈ T) :
    v ∈ G.board :=
  G.winningSets_subset_board T hT hv

/-- Add a single disjoint $2$-element pair `{u, v}` to an existing pairing `P : Pairing B`. -/
def Pairing.insertPair {V : Type*} [DecidableEq V] {B : Finset V} (P : Pairing B) (u v : V)
    (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v)
    (hDisj : ∀ p ∈ P.pairs, u ∉ p ∧ v ∉ p) : Pairing B where
  pairs := insert ({u, v} : Finset V) P.pairs
  subset_board p hp := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · exact (Finset.mem_singleton.mp hx) ▸ hv
    · exact P.subset_board p hp
  card_eq_two p hp := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finset.card_pair huv
    · exact P.card_eq_two p hp
  pairwiseDisjoint := by
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨P.pairwiseDisjoint, fun p hp _ ↦ ?_⟩
    obtain ⟨huNot, hvNot⟩ := hDisj p hp
    change Disjoint ({u, v} : Finset V) p
    rw [Finset.disjoint_left]
    intro x hxuv hxp
    rcases Finset.mem_insert.mp hxuv with rfl | hxuv
    · exact huNot hxp
    · exact hvNot ((Finset.mem_singleton.mp hxuv) ▸ hxp)

@[simp]
lemma Pairing.empty_pairs {V : Type*} (B : Finset V) :
    (Pairing.empty B).pairs = ∅ := rfl

@[simp]
lemma Pairing.insertPair_pairs {V : Type*} [DecidableEq V] {B : Finset V} (P : Pairing B) (u v : V)
    (hu : u ∈ B) (hv : v ∈ B) (huv : u ≠ v) (hDisj : ∀ p ∈ P.pairs, u ∉ p ∧ v ∉ p) :
    (P.insertPair u v hu hv huv hDisj).pairs = insert ({u, v} : Finset V) P.pairs := rfl

/-- Convert a list of vertex pairs into a finset of $2$-element vertex sets. -/
def pairsOfList {V : Type*} [DecidableEq V] : List (V × V) → Finset (Finset V)
  | [] => ∅
  | (u, v) :: L => insert ({u, v} : Finset V) (pairsOfList L)

@[simp]
lemma pairsOfList_nil {V : Type*} [DecidableEq V] :
    pairsOfList ([] : List (V × V)) = ∅ := rfl

@[simp]
lemma pairsOfList_cons {V : Type*} [DecidableEq V] (q : V × V) (L : List (V × V)) :
    pairsOfList (q :: L) = insert ({q.1, q.2} : Finset V) (pairsOfList L) := rfl

lemma mem_flatMap_of_mem_pairsOfList {V : Type*} [DecidableEq V]
    {L : List (V × V)} {p : Finset V} (hp : p ∈ pairsOfList L) {x : V} (hx : x ∈ p) :
    x ∈ L.flatMap (fun q ↦ [q.1, q.2]) := by
  induction L with
  | nil => exact False.elim (Finset.notMem_empty _ hp)
  | cons q L ih =>
    simp only [pairsOfList_cons, Finset.mem_insert] at hp
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons]
    rcases hp with rfl | hp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ih hp))

/-- Construct a `Pairing B` together with `P.pairs = pairsOfList L` from a duplicate-free list of
vertex pairs in `B`. -/
def Pairing.ofNodupPairsAux {V : Type*} [DecidableEq V] (B : Finset V) :
    (L : List (V × V)) →
    (∀ q ∈ L, q.1 ∈ B ∧ q.2 ∈ B) →
    (L.flatMap (fun q ↦ [q.1, q.2])).Nodup →
    { P : Pairing B // P.pairs = pairsOfList L }
  | [], _, _ => ⟨Pairing.empty B, rfl⟩
  | (u, v) :: L, hSub, hNodup =>
    have h1 : u ∉ v :: L.flatMap (fun q ↦ [q.1, q.2]) ∧
        (v :: L.flatMap (fun q ↦ [q.1, q.2])).Nodup :=
      List.nodup_cons.mp hNodup
    have h2 : v ∉ L.flatMap (fun q ↦ [q.1, q.2]) ∧
        (L.flatMap (fun q ↦ [q.1, q.2])).Nodup :=
      List.nodup_cons.mp h1.2
    let ⟨P', hP'⟩ := Pairing.ofNodupPairsAux B L
      (fun q hq ↦ hSub q (List.mem_cons_of_mem _ hq)) h2.2
    ⟨P'.insertPair u v
      (hSub (u, v) List.mem_cons_self).1
      (hSub (u, v) List.mem_cons_self).2
      (fun h ↦ h1.1 (h ▸ List.mem_cons_self))
      (fun p hp ↦ by
        rw [hP'] at hp
        exact ⟨fun hu ↦ h1.1 (List.mem_cons_of_mem _ (mem_flatMap_of_mem_pairsOfList hp hu)),
          fun hv ↦ h2.1 (mem_flatMap_of_mem_pairsOfList hp hv)⟩),
     by simp [hP']⟩

/-- Construct a `Pairing B` from a duplicate-free list of vertex pairs in `B`. -/
def Pairing.ofNodupPairs {V : Type*} [DecidableEq V] (B : Finset V) (L : List (V × V))
    (hSub : ∀ q ∈ L, q.1 ∈ B ∧ q.2 ∈ B)
    (hNodup : (L.flatMap (fun q ↦ [q.1, q.2])).Nodup) : Pairing B :=
  (Pairing.ofNodupPairsAux B L hSub hNodup).1

@[simp]
lemma Pairing.ofNodupPairs_pairs {V : Type*} [DecidableEq V] (B : Finset V) (L : List (V × V))
    (hSub : ∀ q ∈ L, q.1 ∈ B ∧ q.2 ∈ B)
    (hNodup : (L.flatMap (fun q ↦ [q.1, q.2])).Nodup) :
    (Pairing.ofNodupPairs B L hSub hNodup).pairs = pairsOfList L :=
  (Pairing.ofNodupPairsAux B L hSub hNodup).2

/-- Translate a lattice point `p : ℤ × ℤ` by `(bx, by_)`. -/
def translatePt (bx by_ : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (bx + p.1, by_ + p.2)

lemma translatePt_injective (bx by_ : ℤ) : Function.Injective (translatePt bx by_) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  simp only [translatePt, Prod.mk.injEq] at h
  ext <;> omega

lemma nodup_of_map_translatePt (bx by_ : ℤ) {L₀ L : List (ℤ × ℤ)}
    (hEq : L = L₀.map (translatePt bx by_)) (hNodup : L₀.Nodup) : L.Nodup := by
  rw [hEq]
  exact hNodup.map (translatePt_injective bx by_)

private lemma mem_or_mem_of_isTransversal {V : Type*} [DecidableEq V] {B : Finset V}
    {P : Pairing B} {M : Finset V} (hM : P.IsTransversal M) {u v : V}
    (hp : ({u, v} : Finset V) ∈ P.pairs) : u ∈ M ∨ v ∈ M := by
  obtain ⟨w, hw⟩ := hM {u, v} hp
  obtain ⟨hwuv, hwM⟩ := Finset.mem_inter.mp hw
  rcases Finset.mem_insert.mp hwuv with rfl | hwv
  · exact Or.inl hwM
  · exact Or.inr ((Finset.mem_singleton.mp hwv) ▸ hwM)

private lemma card_four_up_four_down {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℤ × ℤ}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha14 : a₁ ≠ a₄)
    (ha23 : a₂ ≠ a₃) (ha24 : a₂ ≠ a₄) (ha34 : a₃ ≠ a₄)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb14 : b₁ ≠ b₄)
    (hb23 : b₂ ≠ b₃) (hb24 : b₂ ≠ b₄) (hb34 : b₃ ≠ b₄) :
    ({upTriangle a₁.1 a₁.2, upTriangle a₂.1 a₂.2, upTriangle a₃.1 a₃.2, upTriangle a₄.1 a₄.2,
      downTriangle b₁.1 b₁.2, downTriangle b₂.1 b₂.2, downTriangle b₃.1 b₃.2,
      downTriangle b₄.1 b₄.2} : Finset (Finset (ℤ × ℤ))).card = 8 := by
  have h1 : ∀ x y : ℤ × ℤ, x ≠ y → upTriangle x.1 x.2 ≠ upTriangle y.1 y.2 := by
    intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hne hEq
    rw [upTriangle_eq_upTriangle_iff] at hEq
    exact hne (Prod.ext hEq.1 hEq.2)
  have h2 : ∀ x y : ℤ × ℤ, x ≠ y → downTriangle x.1 x.2 ≠ downTriangle y.1 y.2 := by
    intro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hne hEq
    rw [downTriangle_eq_downTriangle_iff] at hEq
    exact hne (Prod.ext hEq.1 hEq.2)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h2 b₃ b₄ hb34]
  · simp [h2 b₂ b₃ hb23, h2 b₂ b₄ hb24]
  · simp [h2 b₁ b₂ hb12, h2 b₁ b₃ hb13, h2 b₁ b₄ hb14]
  · simp [upTriangle_ne_downTriangle]
  · simp [h1 a₃ a₄ ha34, upTriangle_ne_downTriangle]
  · simp [h1 a₂ a₃ ha23, h1 a₂ a₄ ha24, upTriangle_ne_downTriangle]
  · simp [h1 a₁ a₂ ha12, h1 a₁ a₃ ha13, h1 a₁ a₄ ha14, upTriangle_ne_downTriangle]

/-- General tiling superadditivity deduction: if a positional game `G` has its winning sets
partitioned into pairwise board-disjoint $k$-uniform blocks `block p.1 p.2` ($p \in I$) of size
`m`, each equipped with a pairing guaranteeing at least `c` winning sets at threshold `s`, then
$c \cdot |\mathcal{F}| \le m \cdot \mathrm{SC}_2(G, s)$. -/
theorem mul_numWinningSets_le_mul_pairingScore_of_tiling
    (G : PositionalGame (ℤ × ℤ)) (I : Finset (ℤ × ℤ))
    (block : ℤ → ℤ → PositionalGame (ℤ × ℤ))
    (P : ∀ p : ℤ × ℤ, Pairing (block p.1 p.2).board)
    {k s m c : ℕ} (hk : 0 < k)
    (hUnif : ∀ p ∈ I, (block p.1 p.2).IsUniform k)
    (hCard : ∀ p ∈ I, (block p.1 p.2).numWinningSets = m)
    (hGuar : ∀ p ∈ I, c ≤ (block p.1 p.2).pairingGuaranteedScore s (P p))
    (hBoard : ∀ p ∈ I, (block p.1 p.2).board ⊆ G.board)
    (hBoardDisj : (I : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ (block p.1 p.2).board))
    (hWin : G.winningSets = I.biUnion (fun p ↦ (block p.1 p.2).winningSets)) :
    c * G.numWinningSets ≤ m * G.pairingScore s := by
  have hWinSub : ∀ p ∈ I, (block p.1 p.2).winningSets ⊆ G.winningSets := by
    intro p hp e he; rw [hWin]; exact Finset.mem_biUnion.mpr ⟨p, hp, he⟩
  have hWinDisj : (I : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ (block p.1 p.2).winningSets) := by
    intro p hp q hq hpq
    change Disjoint (block p.1 p.2).winningSets (block q.1 q.2).winningSets
    rw [Finset.disjoint_left]; intro e hep heq
    have hCardE : e.card = k := hUnif p hp e hep
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (hCardE.symm ▸ hk)
    exact Finset.disjoint_left.mp (hBoardDisj hp hq hpq)
      ((block p.1 p.2).winningSets_subset_board e hep hv)
      ((block q.1 q.2).winningSets_subset_board e heq hv)
  have hNum : G.numWinningSets = I.card * m := by
    rw [PositionalGame.numWinningSets_def, hWin, Finset.card_biUnion hWinDisj]
    have hSum : ∑ p ∈ I, (block p.1 p.2).winningSets.card = ∑ _p ∈ I, m :=
      Finset.sum_congr rfl fun p hp ↦ hCard p hp
    rw [hSum, Finset.sum_const, smul_eq_mul]
  have hScore : I.card * c ≤ G.pairingScore s := by
    have h1 : I.card * c = ∑ _p ∈ I, c := by rw [Finset.sum_const, smul_eq_mul]
    rw [h1]
    exact (Finset.sum_le_sum hGuar).trans
      (G.sum_pairingGuaranteedScore_le_pairingScore I (fun p ↦ block p.1 p.2) s P
        hBoard hBoardDisj hWinSub hWinDisj)
  rw [hNum]
  calc
    c * (I.card * m) = m * (I.card * c) := by ac_rfl
    _ ≤ m * G.pairingScore s := Nat.mul_le_mul_left m hScore

/-! ### Part 3: Section 3.1, Theorem 3 ($3n/4 \le \mathrm{SC}_2(\mathcal{G}_\triangle, 1)$) -/

/-- The $8$ unit triangles of the fundamental block for $s = 1$: $4$ red triangles containing one of
the two green horizontal paired edges `p₁ = {(bx, by_ + 1), (bx + 1, by_ + 1)}` and
`p₂ = {(bx + 1, by_), (bx + 2, by_)}`, and $4$ black triangles in the yellow block between them. -/
def trigS1BlockWinningSets (bx by_ : ℤ) : Finset (Finset (ℤ × ℤ)) :=
  {upTriangle bx by_, upTriangle (bx + 1) by_, upTriangle (bx + 2) by_, upTriangle bx (by_ + 1),
   downTriangle (bx - 1) by_, downTriangle bx by_, downTriangle (bx + 1) by_,
   downTriangle (bx + 1) (by_ - 1)}

/-- Definitional unfolding of `trigS1BlockWinningSets`. -/
lemma trigS1BlockWinningSets_def (bx by_ : ℤ) :
    trigS1BlockWinningSets bx by_ =
      {upTriangle bx by_, upTriangle (bx + 1) by_, upTriangle (bx + 2) by_,
       upTriangle bx (by_ + 1), downTriangle (bx - 1) by_, downTriangle bx by_,
       downTriangle (bx + 1) by_, downTriangle (bx + 1) (by_ - 1)} := rfl

/-- The fundamental $8$-triangle positional game block for $s = 1$ at base coordinates
`(bx, by_)`. -/
def trigS1Block (bx by_ : ℤ) : PositionalGame (ℤ × ℤ) :=
  ofWinningSets (trigS1BlockWinningSets bx by_)

/-- The fundamental block `trigS1Block bx by_` is $3$-uniform. -/
theorem trigS1Block_isUniform (bx by_ : ℤ) :
    (trigS1Block bx by_).IsUniform 3 := by
  intro e he
  change e ∈ trigS1BlockWinningSets bx by_ at he
  simp only [trigS1BlockWinningSets, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [card_upTriangle, card_downTriangle]

/-- The fundamental block `trigS1Block bx by_` has exactly $8$ winning triangles. -/
theorem trigS1Block_numWinningSets (bx by_ : ℤ) :
    (trigS1Block bx by_).numWinningSets = 8 := by
  change (trigS1BlockWinningSets bx by_).card = 8
  unfold trigS1BlockWinningSets
  exact card_four_up_four_down
    (a₁ := (bx, by_)) (a₂ := (bx + 1, by_)) (a₃ := (bx + 2, by_)) (a₄ := (bx, by_ + 1))
    (b₁ := (bx - 1, by_)) (b₂ := (bx, by_)) (b₃ := (bx + 1, by_)) (b₄ := (bx + 1, by_ - 1))
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]; omega) (by simp [Prod.ext_iff]; omega)
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]; omega)

/-- The two-edge green pairing `p₁ = {(bx, by_ + 1), (bx + 1, by_ + 1)}` and
`p₂ = {(bx + 1, by_), (bx + 2, by_)}` on `trigS1Block bx by_`. -/
def trigS1BlockPairing (bx by_ : ℤ) : Pairing (trigS1Block bx by_).board :=
  ((Pairing.empty (trigS1Block bx by_).board).insertPair (bx, by_ + 1) (bx + 1, by_ + 1)
    ((trigS1Block bx by_).mem_board_of_mem_winningSets (T := upTriangle bx (by_ + 1))
      (by simp [trigS1Block, trigS1BlockWinningSets]) (by simp))
    ((trigS1Block bx by_).mem_board_of_mem_winningSets (T := upTriangle bx (by_ + 1))
      (by simp [trigS1Block, trigS1BlockWinningSets]) (by simp))
    (by simp [Prod.ext_iff])
    (fun _ hp ↦ False.elim (Finset.notMem_empty _ hp))).insertPair (bx + 1, by_) (bx + 2, by_)
    ((trigS1Block bx by_).mem_board_of_mem_winningSets (T := upTriangle (bx + 1) by_)
      (by simp [trigS1Block, trigS1BlockWinningSets]) (by simp))
    ((trigS1Block bx by_).mem_board_of_mem_winningSets (T := upTriangle (bx + 1) by_)
      (by simp [trigS1Block, trigS1BlockWinningSets]) (by simp [Prod.ext_iff]; omega))
    (by simp [Prod.ext_iff])
    (by
      simp only [Pairing.insertPair_pairs, Pairing.empty_pairs, Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, or_false, forall_eq, Prod.ext_iff]
      omega)

@[simp]
lemma trigS1BlockPairing_pairs (bx by_ : ℤ) :
    (trigS1BlockPairing bx by_).pairs =
      {{(bx + 1, by_), (bx + 2, by_)}, {(bx, by_ + 1), (bx + 1, by_ + 1)}} := by
  simp [trigS1BlockPairing]

private lemma mem_goodWinningSets_one_of_mem {G : PositionalGame (ℤ × ℤ)} {M T : Finset (ℤ × ℤ)}
    (hT : T ∈ G.winningSets) {v : ℤ × ℤ} (hvT : v ∈ T) (hvM : v ∈ M) :
    T ∈ G.goodWinningSets 1 M :=
  PositionalGame.mem_goodWinningSets.mpr
    ⟨hT, Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hvT, hvM⟩⟩⟩

private lemma six_le_card_of_subset_insert_two {α : Type*} [DecidableEq α]
    {W G : Finset α} (hCard : W.card = 8) (a b : α)
    (hSub : W ⊆ insert a (insert b G)) : 6 ≤ G.card := by
  have h1 : W.card ≤ (insert a (insert b G)).card := Finset.card_le_card hSub
  have h2 : (insert a (insert b G)).card ≤ (insert b G).card + 1 := Finset.card_insert_le a _
  have h3 : (insert b G).card ≤ G.card + 1 := Finset.card_insert_le b G
  omega

/-- Every transversal of `trigS1BlockPairing bx by_` touches all $4$ red triangles and at least $2$
of the $4$ black triangles, guaranteeing at least $6$ of the $8$ triangles at threshold $s = 1$. -/
theorem six_le_trigS1Block_pairingGuaranteedScore (bx by_ : ℤ) :
    6 ≤ (trigS1Block bx by_).pairingGuaranteedScore 1 (trigS1BlockPairing bx by_) := by
  refine (trigS1Block bx by_).le_pairingGuaranteedScore 1 (trigS1BlockPairing bx by_)
    fun M _ hM ↦ ?_
  have hp1 : ({(bx, by_ + 1), (bx + 1, by_ + 1)} : Finset (ℤ × ℤ)) ∈
      (trigS1BlockPairing bx by_).pairs := by simp
  have hp2 : ({(bx + 1, by_), (bx + 2, by_)} : Finset (ℤ × ℤ)) ∈
      (trigS1BlockPairing bx by_).pairs := by simp
  have hHit1 := mem_or_mem_of_isTransversal hM hp1
  have hHit2 := mem_or_mem_of_isTransversal hM hp2
  rw [PositionalGame.terminalScore_def]
  have hCard8 : (trigS1Block bx by_).winningSets.card = 8 := trigS1Block_numWinningSets bx by_
  rcases hHit1 with h1a | h1b
  · refine six_le_card_of_subset_insert_two hCard8
      (downTriangle (bx + 1) by_) (upTriangle (bx + 2) by_) fun T hT ↦ ?_
    have hTWin : T ∈ (trigS1Block bx by_).winningSets := hT
    change T ∈ trigS1BlockWinningSets bx by_ at hT
    simp only [trigS1BlockWinningSets, Finset.mem_insert, Finset.mem_singleton] at hT ⊢
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h1a))
    · rcases hHit2 with h2a | h2b
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h2a))
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin
          (by simp [Prod.ext_iff]; omega) h2b))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h1a))
    · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h1a))
    · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h1a))
    · exact Or.inl rfl
    · rcases hHit2 with h2a | h2b
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp [Prod.ext_iff]) h2a))
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin
          (by simp [Prod.ext_iff]; omega) h2b))
  · rcases hHit2 with h2a | h2b
    · refine six_le_card_of_subset_insert_two hCard8
        (downTriangle (bx - 1) by_) (upTriangle (bx + 2) by_) fun T hT ↦ ?_
      have hTWin : T ∈ (trigS1Block bx by_).winningSets := hT
      change T ∈ trigS1BlockWinningSets bx by_ at hT
      simp only [trigS1BlockWinningSets, Finset.mem_insert, Finset.mem_singleton] at hT ⊢
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h2a))
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h2a))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h1b))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h1b))
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h1b))
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp [Prod.ext_iff]) h2a))
    · refine six_le_card_of_subset_insert_two hCard8
        (downTriangle (bx - 1) by_) (upTriangle bx by_) fun T hT ↦ ?_
      have hTWin : T ∈ (trigS1Block bx by_).winningSets := hT
      change T ∈ trigS1BlockWinningSets bx by_ at hT
      simp only [trigS1BlockWinningSets, Finset.mem_insert, Finset.mem_singleton] at hT ⊢
      rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin
          (by simp [Prod.ext_iff]; omega) h2b))
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h2b))
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h1b))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h1b))
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin (by simp) h1b))
      · exact Or.inr (Or.inr (mem_goodWinningSets_one_of_mem hTWin
          (by simp [Prod.ext_iff]; omega) h2b))

/-- Pairing score lower bound for $s = 1$ on any triangular grid game `G` tiled by disjoint
fundamental $8$-triangle blocks `trigS1Block`:
$3 \cdot |\mathcal{F}| \le 4 \cdot \mathrm{SC}_2(\mathcal{G}_\triangle, 1)$. -/
theorem thm_scrp_trig_s1 (G : PositionalGame (ℤ × ℤ)) (I : Finset (ℤ × ℤ))
    (hBoard : ∀ p ∈ I, (trigS1Block p.1 p.2).board ⊆ G.board)
    (hBoardDisj : (I : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ (trigS1Block p.1 p.2).board))
    (hWin : G.winningSets = I.biUnion (fun p ↦ (trigS1Block p.1 p.2).winningSets)) :
    3 * G.numWinningSets ≤ 4 * G.pairingScore 1 := by
  have h := mul_numWinningSets_le_mul_pairingScore_of_tiling G I trigS1Block
    (fun p ↦ trigS1BlockPairing p.1 p.2) (by omega : 0 < 3)
    (fun p _ ↦ trigS1Block_isUniform p.1 p.2)
    (fun p _ ↦ trigS1Block_numWinningSets p.1 p.2)
    (fun p _ ↦ six_le_trigS1Block_pairingGuaranteedScore p.1 p.2)
    hBoard hBoardDisj hWin
  omega

/-- Real-division form of the pairing score lower bound for $s = 1$ on the triangular grid:
$3n / 4 \le \mathrm{SC}_2(\mathcal{G}_\triangle, 1)$. -/
theorem thm_scrp_trig_s1_real (G : PositionalGame (ℤ × ℤ)) (I : Finset (ℤ × ℤ))
    (hBoard : ∀ p ∈ I, (trigS1Block p.1 p.2).board ⊆ G.board)
    (hBoardDisj : (I : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ (trigS1Block p.1 p.2).board))
    (hWin : G.winningSets = I.biUnion (fun p ↦ (trigS1Block p.1 p.2).winningSets)) :
    3 * (G.numWinningSets : ℝ) / 4 ≤ (G.pairingScore 1 : ℝ) := by
  have h : ((3 * G.numWinningSets : ℕ) : ℝ) ≤ ((4 * G.pairingScore 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_scrp_trig_s1 G I hBoard hBoardDisj hWin)
  push_cast at h
  linarith

/-! ### Part 4: Section 3.2, Theorem 4 ($3n/8 \le \mathrm{SC}_2(\mathcal{G}_\triangle, 2)$) -/

private lemma two_le_card_inter_of_mem_of_mem {V : Type*} [DecidableEq V]
    {T M : Finset V} {u v : V} (huv : u ≠ v) (huT : u ∈ T) (hvT : v ∈ T)
    (huM : u ∈ M) (hvM : v ∈ M) :
    2 ≤ (T ∩ M).card := by
  have hSub : ({u, v} : Finset V) ⊆ T ∩ M := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_inter.mpr ⟨huT, huM⟩
    · obtain rfl := Finset.mem_singleton.mp hx
      exact Finset.mem_inter.mpr ⟨hvT, hvM⟩
  have hCard : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
  exact hCard ▸ Finset.card_le_card hSub

/-- Matched colored triangles lemma: if `T₁` contains paired vertices `{a₁, a₂}` together with a
third vertex `b₁`, and `T₂` contains paired vertices `{c₁, c₂}` together with a third vertex `b₂`
such that `{b₁, b₂}` is also a pair in `P`, then every transversal `M` of `P` claims at least $2$
vertices in `T₁` or at least $2$ vertices in `T₂`. -/
theorem matched_triangles_score_s2 {V : Type*} [DecidableEq V] {B : Finset V}
    (P : Pairing B) {T₁ T₂ M : Finset V} (hM : P.IsTransversal M)
    {a₁ a₂ b₁ c₁ c₂ b₂ : V}
    (hpA : ({a₁, a₂} : Finset V) ∈ P.pairs)
    (hpC : ({c₁, c₂} : Finset V) ∈ P.pairs)
    (hpB : ({b₁, b₂} : Finset V) ∈ P.pairs)
    (ha₁T : a₁ ∈ T₁) (ha₂T : a₂ ∈ T₁) (hb₁T : b₁ ∈ T₁)
    (hc₁T : c₁ ∈ T₂) (hc₂T : c₂ ∈ T₂) (hb₂T : b₂ ∈ T₂)
    (hab₁ : a₁ ≠ b₁) (ha₂b₁ : a₂ ≠ b₁)
    (hcb₂ : c₁ ≠ b₂) (hc₂b₂ : c₂ ≠ b₂) :
    2 ≤ (T₁ ∩ M).card ∨ 2 ≤ (T₂ ∩ M).card := by
  rcases mem_or_mem_of_isTransversal hM hpB with hb₁M | hb₂M
  · left
    rcases mem_or_mem_of_isTransversal hM hpA with ha₁M | ha₂M
    · exact two_le_card_inter_of_mem_of_mem hab₁ ha₁T hb₁T ha₁M hb₁M
    · exact two_le_card_inter_of_mem_of_mem ha₂b₁ ha₂T hb₁T ha₂M hb₁M
  · right
    rcases mem_or_mem_of_isTransversal hM hpC with hc₁M | hc₂M
    · exact two_le_card_inter_of_mem_of_mem hcb₂ hc₁T hb₂T hc₁M hb₂M
    · exact two_le_card_inter_of_mem_of_mem hc₂b₂ hc₂T hb₂T hc₂M hb₂M

/-- Uncolored strip triangles counting lemma: if `U` is a finite family of $3$-element triangles and
`M` is a set of Maker vertices whose average number of vertices per triangle in `U` is at least
$3/2$ (`3 * U.card ≤ 2 * ∑ T ∈ U, (T ∩ M).card`), then since every scored triangle has at most $3$
Maker vertices and every unscored triangle has at most $1$ Maker vertex, at least $1/4$ of the
triangles in `U` are scored at threshold $s = 2$. -/
theorem uncolored_triangles_score_s2 {V : Type*} [DecidableEq V]
    (U : Finset (Finset V)) (M : Finset V)
    (hUnif : ∀ T ∈ U, T.card = 3)
    (hAvg : 3 * U.card ≤ 2 * ∑ T ∈ U, (T ∩ M).card) :
    U.card ≤ 4 * (U.filter (fun T ↦ 2 ≤ (T ∩ M).card)).card := by
  let good := U.filter (fun T ↦ 2 ≤ (T ∩ M).card)
  let bad := U.filter (fun T ↦ ¬ 2 ≤ (T ∩ M).card)
  have hPartCard : good.card + bad.card = U.card :=
    Finset.card_filter_add_card_filter_not _
  have hPartSum : (∑ T ∈ good, (T ∩ M).card) + (∑ T ∈ bad, (T ∩ M).card) =
      ∑ T ∈ U, (T ∩ M).card :=
    Finset.sum_filter_add_sum_filter_not U (fun T ↦ 2 ≤ (T ∩ M).card) (fun T ↦ (T ∩ M).card)
  have hGoodLe : ∑ T ∈ good, (T ∩ M).card ≤ 3 * good.card := by
    calc
      ∑ T ∈ good, (T ∩ M).card ≤ ∑ _T ∈ good, 3 := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        have hTU : T ∈ U := (Finset.mem_filter.mp hT).1
        exact (Finset.card_le_card Finset.inter_subset_left).trans (hUnif T hTU).le
      _ = 3 * good.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hBadLe : ∑ T ∈ bad, (T ∩ M).card ≤ bad.card := by
    calc
      ∑ T ∈ bad, (T ∩ M).card ≤ ∑ _T ∈ bad, 1 := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        have hNot : ¬ 2 ≤ (T ∩ M).card := (Finset.mem_filter.mp hT).2
        omega
      _ = bad.card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_one]
  dsimp only [good, bad] at hPartCard hPartSum hGoodLe hBadLe
  omega

/-- The $8$ unit triangles of the fundamental block for $s = 2$: $4$ colored triangles in row `by_`
forming two matched pairs (`{upTriangle bx by_, downTriangle (bx + 1) by_}` and
`{upTriangle (bx + 1) by_, downTriangle (bx + 2) by_}`) and $4$ uncolored strip triangles in the
adjacent rows `by_ + 1` and `by_ - 1`. -/
def trigS2BlockWinningSets (bx by_ : ℤ) : Finset (Finset (ℤ × ℤ)) :=
  {upTriangle bx by_, upTriangle (bx + 1) by_, upTriangle bx (by_ + 1),
   upTriangle (bx + 1) (by_ + 1),
   downTriangle (bx + 1) by_, downTriangle (bx + 2) by_, downTriangle bx (by_ - 1),
   downTriangle (bx + 1) (by_ - 1)}

/-- The fundamental $8$-triangle positional game block for $s = 2$ at base coordinates
`(bx, by_)`. -/
def trigS2Block (bx by_ : ℤ) : PositionalGame (ℤ × ℤ) :=
  ofWinningSets (trigS2BlockWinningSets bx by_)

/-- The fundamental block `trigS2Block bx by_` is $3$-uniform. -/
theorem trigS2Block_isUniform (bx by_ : ℤ) :
    (trigS2Block bx by_).IsUniform 3 := by
  intro e he
  change e ∈ trigS2BlockWinningSets bx by_ at he
  simp only [trigS2BlockWinningSets, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [card_upTriangle, card_downTriangle]

/-- The fundamental block `trigS2Block bx by_` has exactly $8$ winning triangles. -/
theorem trigS2Block_numWinningSets (bx by_ : ℤ) :
    (trigS2Block bx by_).numWinningSets = 8 := by
  change (trigS2BlockWinningSets bx by_).card = 8
  unfold trigS2BlockWinningSets
  exact card_four_up_four_down
    (a₁ := (bx, by_)) (a₂ := (bx + 1, by_)) (a₃ := (bx, by_ + 1)) (a₄ := (bx + 1, by_ + 1))
    (b₁ := (bx + 1, by_)) (b₂ := (bx + 2, by_)) (b₃ := (bx, by_ - 1)) (b₄ := (bx + 1, by_ - 1))
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]; omega)
    (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])

/-- The $4$ uncolored strip triangles of `trigS2Block bx by_`. -/
def trigS2UncoloredTriangles (bx by_ : ℤ) : Finset (Finset (ℤ × ℤ)) :=
  {upTriangle bx (by_ + 1), upTriangle (bx + 1) (by_ + 1),
   downTriangle bx (by_ - 1), downTriangle (bx + 1) (by_ - 1)}

lemma card_trigS2UncoloredTriangles (bx by_ : ℤ) :
    (trigS2UncoloredTriangles bx by_).card = 4 := by
  unfold trigS2UncoloredTriangles
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [downTriangle_eq_downTriangle_iff]
  · simp [upTriangle_ne_downTriangle]
  · simp [upTriangle_eq_upTriangle_iff, upTriangle_ne_downTriangle]

lemma trigS2Block_subsets_board (bx by_ : ℤ) :
    upTriangle bx by_ ⊆ (trigS2Block bx by_).board ∧
    upTriangle (bx + 1) by_ ⊆ (trigS2Block bx by_).board ∧
    upTriangle bx (by_ + 1) ⊆ (trigS2Block bx by_).board ∧
    upTriangle (bx + 1) (by_ + 1) ⊆ (trigS2Block bx by_).board ∧
    downTriangle (bx + 1) by_ ⊆ (trigS2Block bx by_).board ∧
    downTriangle (bx + 2) by_ ⊆ (trigS2Block bx by_).board ∧
    downTriangle bx (by_ - 1) ⊆ (trigS2Block bx by_).board ∧
    downTriangle (bx + 1) (by_ - 1) ⊆ (trigS2Block bx by_).board := by
  have h := (trigS2Block bx by_).winningSets_subset_board
  change ∀ T ∈ ({upTriangle bx by_, upTriangle (bx + 1) by_, upTriangle bx (by_ + 1),
    upTriangle (bx + 1) (by_ + 1), downTriangle (bx + 1) by_, downTriangle (bx + 2) by_,
    downTriangle bx (by_ - 1), downTriangle (bx + 1) (by_ - 1)} : Finset (Finset (ℤ × ℤ))),
    T ⊆ (trigS2Block bx by_).board at h
  rw [Finset.forall_mem_insert, Finset.forall_mem_insert, Finset.forall_mem_insert,
    Finset.forall_mem_insert, Finset.forall_mem_insert, Finset.forall_mem_insert,
    Finset.forall_mem_insert] at h
  simpa only [Finset.mem_singleton, forall_eq] using h

lemma trigS2BlockPairing_sub_aux (bx by_ : ℤ) {B : Finset (ℤ × ℤ)}
    (h : upTriangle bx by_ ⊆ B ∧ upTriangle (bx + 1) by_ ⊆ B ∧
      upTriangle bx (by_ + 1) ⊆ B ∧ upTriangle (bx + 1) (by_ + 1) ⊆ B ∧
      downTriangle (bx + 1) by_ ⊆ B ∧ downTriangle (bx + 2) by_ ⊆ B ∧
      downTriangle bx (by_ - 1) ⊆ B ∧ downTriangle (bx + 1) (by_ - 1) ⊆ B) :
    ∀ q ∈ [((bx + 1, by_ + 2), (bx + 2, by_ - 1)), ((bx, by_ + 2), (bx + 1, by_ - 1)),
      ((bx + 3, by_), (bx + 3, by_ + 1)), ((bx + 2, by_), (bx + 2, by_ + 1)),
      ((bx + 1, by_), (bx + 1, by_ + 1)), ((bx, by_), (bx, by_ + 1))],
      q.1 ∈ B ∧ q.2 ∈ B := by
  obtain ⟨hU0, hU1, hU2, hU3, hD1, hD2, hD3, hD4⟩ := h
  refine (List.forall_mem_cons.mpr ⟨⟨Finset.mem_of_subset hU3 ?_, Finset.mem_of_subset hD4 ?_⟩,
    List.forall_mem_cons.mpr ⟨⟨Finset.mem_of_subset hU2 ?_, Finset.mem_of_subset hD3 ?_⟩,
    List.forall_mem_cons.mpr ⟨⟨Finset.mem_of_subset hD2 ?_, Finset.mem_of_subset hD2 ?_⟩,
    List.forall_mem_cons.mpr ⟨⟨Finset.mem_of_subset hD1 ?_, Finset.mem_of_subset hD1 ?_⟩,
    List.forall_mem_cons.mpr ⟨⟨Finset.mem_of_subset hU1 ?_, Finset.mem_of_subset hU1 ?_⟩,
    List.forall_mem_cons.mpr ⟨⟨Finset.mem_of_subset hU0 ?_, Finset.mem_of_subset hU0 ?_⟩,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩) <;>
    simp [Prod.ext_iff] <;> omega

lemma trigS2BlockPairing_sub (bx by_ : ℤ) :
    ∀ q ∈ [((bx + 1, by_ + 2), (bx + 2, by_ - 1)), ((bx, by_ + 2), (bx + 1, by_ - 1)),
      ((bx + 3, by_), (bx + 3, by_ + 1)), ((bx + 2, by_), (bx + 2, by_ + 1)),
      ((bx + 1, by_), (bx + 1, by_ + 1)), ((bx, by_), (bx, by_ + 1))],
      q.1 ∈ (trigS2Block bx by_).board ∧ q.2 ∈ (trigS2Block bx by_).board :=
  trigS2BlockPairing_sub_aux bx by_ (trigS2Block_subsets_board bx by_)

/-- The $6$-pair red slanted-edge pairing on `trigS2Block bx by_`: the $4$ consecutive slanted edges
`p₀ = {(bx, by_), (bx, by_ + 1)}`, `p₁ = {(bx + 1, by_), (bx + 1, by_ + 1)}`,
`p₂ = {(bx + 2, by_), (bx + 2, by_ + 1)}`, `p₃ = {(bx + 3, by_), (bx + 3, by_ + 1)}` in the colored
strip, together with the $2$ outer uncolored-strip apex pairs
`p₄ = {(bx, by_ + 2), (bx + 1, by_ - 1)}` and `p₅ = {(bx + 1, by_ + 2), (bx + 2, by_ - 1)}`. -/
def trigS2BlockPairing (bx by_ : ℤ) : Pairing (trigS2Block bx by_).board :=
  Pairing.ofNodupPairs (trigS2Block bx by_).board
    [((bx + 1, by_ + 2), (bx + 2, by_ - 1)), ((bx, by_ + 2), (bx + 1, by_ - 1)),
     ((bx + 3, by_), (bx + 3, by_ + 1)), ((bx + 2, by_), (bx + 2, by_ + 1)),
     ((bx + 1, by_), (bx + 1, by_ + 1)), ((bx, by_), (bx, by_ + 1))]
    (trigS2BlockPairing_sub bx by_)
    (nodup_of_map_translatePt bx by_
      (L₀ := [(1, 2), (2, -1), (0, 2), (1, -1), (3, 0), (3, 1),
              (2, 0), (2, 1), (1, 0), (1, 1), (0, 0), (0, 1)])
      (by simp [translatePt, sub_eq_add_neg]) (by decide))

@[simp]
lemma trigS2BlockPairing_pairs (bx by_ : ℤ) :
    (trigS2BlockPairing bx by_).pairs =
      {{(bx + 1, by_ + 2), (bx + 2, by_ - 1)}, {(bx, by_ + 2), (bx + 1, by_ - 1)},
       {(bx + 3, by_), (bx + 3, by_ + 1)}, {(bx + 2, by_), (bx + 2, by_ + 1)},
       {(bx + 1, by_), (bx + 1, by_ + 1)}, {(bx, by_), (bx, by_ + 1)}} := by
  simp [trigS2BlockPairing]

private lemma sum_three_inter {α : Type*} [DecidableEq α] (M : Finset α) {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (({a, b, c} : Finset α) ∩ M).card =
      (if a ∈ M then 1 else 0) + (if b ∈ M then 1 else 0) + (if c ∈ M then 1 else 0) := by
  by_cases ha : a ∈ M <;> by_cases hb : b ∈ M <;> by_cases hc : c ∈ M <;>
    simp [Finset.insert_inter_of_mem, Finset.insert_inter_of_notMem,
      Finset.singleton_inter_of_notMem, ha, hb, hc, hab, hac, hbc]

private lemma three_le_card_inter_add_card_inter_of_pairs
    {M : Finset (ℤ × ℤ)} {a₁ a₂ b₁ b₂ c₁ c₂ : ℤ × ℤ}
    (ha : a₁ ∈ M ∨ a₂ ∈ M) (hb : b₁ ∈ M ∨ b₂ ∈ M) (hc : c₁ ∈ M ∨ c₂ ∈ M)
    (ha1b1 : a₁ ≠ b₁) (ha1c1 : a₁ ≠ c₁) (hb1c1 : b₁ ≠ c₁)
    (ha2b2 : a₂ ≠ b₂) (ha2c2 : a₂ ≠ c₂) (hb2c2 : b₂ ≠ c₂) :
    3 ≤ (({a₁, b₁, c₁} : Finset (ℤ × ℤ)) ∩ M).card +
      (({a₂, b₂, c₂} : Finset (ℤ × ℤ)) ∩ M).card := by
  rw [sum_three_inter M ha1b1 ha1c1 hb1c1, sum_three_inter M ha2b2 ha2c2 hb2c2]
  rcases ha with h | h <;> rcases hb with h' | h' <;> rcases hc with h'' | h'' <;>
    simp_all <;> omega

/-- For every transversal `M` of `trigS2BlockPairing bx by_`, the total number of Maker vertices
across the $4$ uncolored strip triangles `trigS2UncoloredTriangles bx by_` is at least $6$
(an average of at least $1.5$ Maker vertices per uncolored triangle). -/
lemma six_le_sum_trigS2UncoloredTriangles {bx by_ : ℤ} {M : Finset (ℤ × ℤ)}
    (hM : (trigS2BlockPairing bx by_).IsTransversal M) :
    6 ≤ ∑ T ∈ trigS2UncoloredTriangles bx by_, (T ∩ M).card := by
  have hp0 : ({(bx, by_), (bx, by_ + 1)} : Finset (ℤ × ℤ)) ∈
      (trigS2BlockPairing bx by_).pairs := by simp
  have hp1 : ({(bx + 1, by_), (bx + 1, by_ + 1)} : Finset (ℤ × ℤ)) ∈
      (trigS2BlockPairing bx by_).pairs := by simp
  have hp2 : ({(bx + 2, by_), (bx + 2, by_ + 1)} : Finset (ℤ × ℤ)) ∈
      (trigS2BlockPairing bx by_).pairs := by simp
  have hp4 : ({(bx, by_ + 2), (bx + 1, by_ - 1)} : Finset (ℤ × ℤ)) ∈
      (trigS2BlockPairing bx by_).pairs := by simp
  have hp5 : ({(bx + 1, by_ + 2), (bx + 2, by_ - 1)} : Finset (ℤ × ℤ)) ∈
      (trigS2BlockPairing bx by_).pairs := by simp
  have hHit0 := mem_or_mem_of_isTransversal hM hp0
  have hHit1 := mem_or_mem_of_isTransversal hM hp1
  have hHit2 := mem_or_mem_of_isTransversal hM hp2
  have hHit4 := mem_or_mem_of_isTransversal hM hp4
  have hHit5 := mem_or_mem_of_isTransversal hM hp5
  have hSumEq : ∑ T ∈ trigS2UncoloredTriangles bx by_, (T ∩ M).card =
      ((upTriangle bx (by_ + 1) ∩ M).card + (downTriangle bx (by_ - 1) ∩ M).card) +
      ((upTriangle (bx + 1) (by_ + 1) ∩ M).card +
        (downTriangle (bx + 1) (by_ - 1) ∩ M).card) := by
    unfold trigS2UncoloredTriangles
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · omega
    · simp
    · simp
    · simp
  have hT1 : upTriangle bx (by_ + 1) = {(bx, by_ + 1), (bx + 1, by_ + 1), (bx, by_ + 2)} := by
    ext p; simp [Prod.ext_iff]; omega
  have hT3 : downTriangle bx (by_ - 1) = {(bx, by_), (bx + 1, by_), (bx + 1, by_ - 1)} := by
    ext p; simp [Prod.ext_iff]; omega
  have hT2 : upTriangle (bx + 1) (by_ + 1) =
      {(bx + 1, by_ + 1), (bx + 2, by_ + 1), (bx + 1, by_ + 2)} := by
    ext p; simp [Prod.ext_iff]; omega
  have hT4 : downTriangle (bx + 1) (by_ - 1) =
      {(bx + 1, by_), (bx + 2, by_), (bx + 2, by_ - 1)} := by
    ext p; simp [Prod.ext_iff]; omega
  have hLeft : 3 ≤ (upTriangle bx (by_ + 1) ∩ M).card + (downTriangle bx (by_ - 1) ∩ M).card := by
    rw [hT1, hT3]
    exact three_le_card_inter_add_card_inter_of_pairs hHit0.symm hHit1.symm hHit4
      (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
      (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]; omega)
  have hRight : 3 ≤ (upTriangle (bx + 1) (by_ + 1) ∩ M).card +
      (downTriangle (bx + 1) (by_ - 1) ∩ M).card := by
    rw [hT2, hT4]
    exact three_le_card_inter_add_card_inter_of_pairs hHit1.symm hHit2.symm hHit5
      (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
      (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]; omega)
  omega

/-- Every transversal of `trigS2BlockPairing bx by_` scores at least $1$ triangle in each of the
two matched colored triangle pairs and at least $1$ of the $4$ uncolored strip triangles,
guaranteeing at least $3$ of the $8$ triangles at threshold $s = 2$. -/
theorem three_le_trigS2Block_pairingGuaranteedScore (bx by_ : ℤ) :
    3 ≤ (trigS2Block bx by_).pairingGuaranteedScore 2 (trigS2BlockPairing bx by_) := by
  refine (trigS2Block bx by_).le_pairingGuaranteedScore 2 (trigS2BlockPairing bx by_)
    fun M _ hM ↦ ?_
  have hp0 : ({(bx, by_), (bx, by_ + 1)} : Finset (ℤ × ℤ)) ∈
      (trigS2BlockPairing bx by_).pairs := by simp
  have hp1 : ({(bx + 1, by_), (bx + 1, by_ + 1)} : Finset (ℤ × ℤ)) ∈
      (trigS2BlockPairing bx by_).pairs := by simp
  have hp2 : ({(bx + 2, by_), (bx + 2, by_ + 1)} : Finset (ℤ × ℤ)) ∈
      (trigS2BlockPairing bx by_).pairs := by simp
  have hp3 : ({(bx + 3, by_), (bx + 3, by_ + 1)} : Finset (ℤ × ℤ)) ∈
      (trigS2BlockPairing bx by_).pairs := by simp
  have hMatch1 : 2 ≤ (upTriangle bx by_ ∩ M).card ∨ 2 ≤ (downTriangle (bx + 1) by_ ∩ M).card :=
    matched_triangles_score_s2 (trigS2BlockPairing bx by_) hM hp0 hp2 hp1
      (by simp) (by simp) (by simp) (by simp [Prod.ext_iff]; omega) (by simp [Prod.ext_iff]; omega)
      (by simp) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
      (by simp [Prod.ext_iff])
  have hMatch2 : 2 ≤ (upTriangle (bx + 1) by_ ∩ M).card ∨
      2 ≤ (downTriangle (bx + 2) by_ ∩ M).card :=
    matched_triangles_score_s2 (trigS2BlockPairing bx by_) hM hp1 hp3 hp2
      (by simp) (by simp) (by simp [Prod.ext_iff]; omega) (by simp [Prod.ext_iff]; omega)
      (by simp [Prod.ext_iff]; omega) (by simp) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
      (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
  have hUnifU : ∀ T ∈ trigS2UncoloredTriangles bx by_, T.card = 3 := by
    intro T hT; simp only [trigS2UncoloredTriangles, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> simp
  have hSum6 := six_le_sum_trigS2UncoloredTriangles hM
  have hCardU := card_trigS2UncoloredTriangles bx by_
  have hUnc : 1 ≤ ((trigS2UncoloredTriangles bx by_).filter (fun T ↦ 2 ≤ (T ∩ M).card)).card := by
    have h4 := uncolored_triangles_score_s2 (trigS2UncoloredTriangles bx by_) M hUnifU (by omega)
    omega
  obtain ⟨T_u, hTu⟩ := Finset.card_pos.mp hUnc
  obtain ⟨hTuMem, hTuGood⟩ := Finset.mem_filter.mp hTu
  obtain ⟨T_c1, hTc1Mem, hTc1Good, hTc1Tag⟩ :
      ∃ T ∈ (trigS2Block bx by_).winningSets, 2 ≤ (T ∩ M).card ∧
        (T = upTriangle bx by_ ∨ T = downTriangle (bx + 1) by_) := by
    rcases hMatch1 with h1 | h2
    · exact ⟨upTriangle bx by_, by simp [trigS2Block, trigS2BlockWinningSets], h1, Or.inl rfl⟩
    · exact ⟨downTriangle (bx + 1) by_,
        by simp [trigS2Block, trigS2BlockWinningSets], h2, Or.inr rfl⟩
  obtain ⟨T_c2, hTc2Mem, hTc2Good, hTc2Tag⟩ :
      ∃ T ∈ (trigS2Block bx by_).winningSets, 2 ≤ (T ∩ M).card ∧
        (T = upTriangle (bx + 1) by_ ∨ T = downTriangle (bx + 2) by_) := by
    rcases hMatch2 with h1 | h2
    · exact ⟨upTriangle (bx + 1) by_,
        by simp [trigS2Block, trigS2BlockWinningSets], h1, Or.inl rfl⟩
    · exact ⟨downTriangle (bx + 2) by_,
        by simp [trigS2Block, trigS2BlockWinningSets], h2, Or.inr rfl⟩
  have hTuWin : T_u ∈ (trigS2Block bx by_).winningSets := by
    simp only [trigS2UncoloredTriangles, Finset.mem_insert, Finset.mem_singleton] at hTuMem
    rcases hTuMem with rfl | rfl | rfl | rfl <;> simp [trigS2Block, trigS2BlockWinningSets]
  have hSub3 : ({T_c1, T_c2, T_u} : Finset (Finset (ℤ × ℤ))) ⊆
      (trigS2Block bx by_).goodWinningSets 2 M := by
    intro T hT; simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · exact PositionalGame.mem_goodWinningSets.mpr ⟨hTc1Mem, hTc1Good⟩
    · exact PositionalGame.mem_goodWinningSets.mpr ⟨hTc2Mem, hTc2Good⟩
    · exact PositionalGame.mem_goodWinningSets.mpr ⟨hTuWin, hTuGood⟩
  have hNe12 : T_c1 ≠ T_c2 := by
    rcases hTc1Tag with rfl | rfl <;> rcases hTc2Tag with rfl | rfl <;> simp
  have hNe1u : T_c1 ≠ T_u := by
    simp only [trigS2UncoloredTriangles, Finset.mem_insert, Finset.mem_singleton] at hTuMem
    (rcases hTc1Tag with rfl | rfl <;> rcases hTuMem with rfl | rfl | rfl | rfl <;> simp); omega
  have hNe2u : T_c2 ≠ T_u := by
    simp only [trigS2UncoloredTriangles, Finset.mem_insert, Finset.mem_singleton] at hTuMem
    rcases hTc2Tag with rfl | rfl <;> rcases hTuMem with rfl | rfl | rfl | rfl <;> simp
  have hCard3 : ({T_c1, T_c2, T_u} : Finset (Finset (ℤ × ℤ))).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hNe2u]
    · simp [hNe12, hNe1u]
  rw [PositionalGame.terminalScore_def]
  exact hCard3 ▸ Finset.card_le_card hSub3

/-- Pairing score lower bound for $s = 2$ on any triangular grid game `G` tiled by disjoint
fundamental $8$-triangle blocks `trigS2Block`:
$3 \cdot |\mathcal{F}| \le 8 \cdot \mathrm{SC}_2(\mathcal{G}_\triangle, 2)$. -/
theorem thm_scrp_trig_s2 (G : PositionalGame (ℤ × ℤ)) (I : Finset (ℤ × ℤ))
    (hBoard : ∀ p ∈ I, (trigS2Block p.1 p.2).board ⊆ G.board)
    (hBoardDisj : (I : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ (trigS2Block p.1 p.2).board))
    (hWin : G.winningSets = I.biUnion (fun p ↦ (trigS2Block p.1 p.2).winningSets)) :
    3 * G.numWinningSets ≤ 8 * G.pairingScore 2 :=
  mul_numWinningSets_le_mul_pairingScore_of_tiling G I trigS2Block
    (fun p ↦ trigS2BlockPairing p.1 p.2) (by omega : 0 < 3)
    (fun p _ ↦ trigS2Block_isUniform p.1 p.2)
    (fun p _ ↦ trigS2Block_numWinningSets p.1 p.2)
    (fun p _ ↦ three_le_trigS2Block_pairingGuaranteedScore p.1 p.2)
    hBoard hBoardDisj hWin

/-- Real-division form of the pairing score lower bound for $s = 2$ on the triangular grid:
$3n / 8 \le \mathrm{SC}_2(\mathcal{G}_\triangle, 2)$. -/
theorem thm_scrp_trig_s2_real (G : PositionalGame (ℤ × ℤ)) (I : Finset (ℤ × ℤ))
    (hBoard : ∀ p ∈ I, (trigS2Block p.1 p.2).board ⊆ G.board)
    (hBoardDisj : (I : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ (trigS2Block p.1 p.2).board))
    (hWin : G.winningSets = I.biUnion (fun p ↦ (trigS2Block p.1 p.2).winningSets)) :
    3 * (G.numWinningSets : ℝ) / 8 ≤ (G.pairingScore 2 : ℝ) := by
  have h : ((3 * G.numWinningSets : ℕ) : ℝ) ≤ ((8 * G.pairingScore 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_scrp_trig_s2 G I hBoard hBoardDisj hWin)
  push_cast at h
  linarith

/-! ### Part 5: Section 3.3, Theorem 5 ($n/28 \le \mathrm{SC}_2(\mathcal{G}_\triangle, 3)$ and
$\mathrm{SC}(\mathcal{G}_\triangle, 1) \le 27n/28$) -/

private lemma three_le_card_inter_of_subset {V : Type*} [DecidableEq V]
    {T M : Finset V} (hCard : T.card = 3) (hSub : T ⊆ M) :
    3 ≤ (T ∩ M).card := by
  rw [Finset.inter_eq_left.mpr hSub, hCard]

/-- Unit-hexagon triangle completion lemma: in the $7$-vertex unit hexagon centered at `(cx, cy)` on
the triangular lattice, if Maker claims the center `(cx, cy)`, claims at least one vertex of the
green opposite-vertex pair `{(cx + 1, cy), (cx - 1, cy)}`, and claims at least one vertex of each
adjacent orange pair `{(cx, cy + 1), (cx + 1, cy - 1)}` and `{(cx - 1, cy + 1), (cx, cy - 1)}`,
then Maker claims all $3$ vertices of at least one of the $6$ unit triangles incident to
`(cx, cy)`. -/
theorem hexagon_scores_s3_of_center (cx cy : ℤ) (M : Finset (ℤ × ℤ))
    (hCenter : (cx, cy) ∈ M)
    (hGreen : (cx + 1, cy) ∈ M ∨ (cx - 1, cy) ∈ M)
    (hOrange1 : (cx, cy + 1) ∈ M ∨ (cx + 1, cy - 1) ∈ M)
    (hOrange2 : (cx - 1, cy + 1) ∈ M ∨ (cx, cy - 1) ∈ M) :
    ∃ T ∈ incidentUnitTriangles cx cy, 3 ≤ (T ∩ M).card := by
  rcases hGreen with hG1 | hG2
  · rcases hOrange1 with hO1a | hO1b
    · refine ⟨upTriangle cx cy, by simp [incidentUnitTriangles],
        three_le_card_inter_of_subset (card_upTriangle cx cy) fun p hp ↦ ?_⟩
      rcases mem_upTriangle.mp hp with rfl | rfl | rfl
      · exact hCenter
      · exact hG1
      · exact hO1a
    · refine ⟨downTriangle cx (cy - 1), by simp [incidentUnitTriangles],
        three_le_card_inter_of_subset (card_downTriangle cx (cy - 1)) fun p hp ↦ ?_⟩
      rcases mem_downTriangle.mp hp with rfl | rfl | rfl
      · exact hO1b
      · have hEq : (cx, cy - 1 + 1) = (cx, cy) := by ext <;> omega
        exact hEq ▸ hCenter
      · have hEq : (cx + 1, cy - 1 + 1) = (cx + 1, cy) := by ext <;> omega
        exact hEq ▸ hG1
  · rcases hOrange2 with hO2a | hO2b
    · refine ⟨upTriangle (cx - 1) cy, by simp [incidentUnitTriangles],
        three_le_card_inter_of_subset (card_upTriangle (cx - 1) cy) fun p hp ↦ ?_⟩
      rcases mem_upTriangle.mp hp with rfl | rfl | rfl
      · exact hG2
      · have hEq : (cx - 1 + 1, cy) = (cx, cy) := by ext <;> omega
        exact hEq ▸ hCenter
      · exact hO2a
    · refine ⟨downTriangle (cx - 1) (cy - 1), by simp [incidentUnitTriangles],
        three_le_card_inter_of_subset (card_downTriangle (cx - 1) (cy - 1)) fun p hp ↦ ?_⟩
      rcases mem_downTriangle.mp hp with rfl | rfl | rfl
      · have hEq : (cx - 1 + 1, cy - 1) = (cx, cy - 1) := by ext <;> omega
        exact hEq ▸ hO2b
      · have hEq : (cx - 1, cy - 1 + 1) = (cx - 1, cy) := by ext <;> omega
        exact hEq ▸ hG2
      · have hEq : (cx - 1 + 1, cy - 1 + 1) = (cx, cy) := by ext <;> omega
        exact hEq ▸ hCenter

/-- The $28$ unit triangles of the $7 \times 2$ double-hexagon fundamental block at base
coordinates `(bx, by_)` (containing the two vertex-disjoint $7$-vertex unit hexagons centered at
`(bx + 1, by_ + 1)` and `(bx + 4, by_ + 1)`). -/
def trigS3BlockWinningSets (bx by_ : ℤ) : Finset (Finset (ℤ × ℤ)) :=
  (triangularGridWinningSets 7 2).image (fun T ↦ T.image (translatePt bx by_))

private lemma translate_upTriangle (bx by_ x y : ℤ) :
    (upTriangle x y).image (translatePt bx by_) = upTriangle (bx + x) (by_ + y) := by
  ext ⟨u, v⟩
  simp only [Finset.mem_image, translatePt, mem_upTriangle, Prod.exists, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, by omega⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
    · exact ⟨x + 1, y, Or.inr (Or.inl ⟨rfl, rfl⟩), by omega, rfl⟩
    · exact ⟨x, y + 1, Or.inr (Or.inr ⟨rfl, rfl⟩), rfl, by omega⟩

private lemma translate_downTriangle (bx by_ x y : ℤ) :
    (downTriangle x y).image (translatePt bx by_) = downTriangle (bx + x) (by_ + y) := by
  ext ⟨u, v⟩
  simp only [Finset.mem_image, translatePt, mem_downTriangle, Prod.exists, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl, rfl⟩
    · exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨x + 1, y, Or.inl ⟨rfl, rfl⟩, by omega, rfl⟩
    · exact ⟨x, y + 1, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, by omega⟩
    · exact ⟨x + 1, y + 1, Or.inr (Or.inr ⟨rfl, rfl⟩), by omega, by omega⟩

private lemma upTriangle_mem_trigS3BlockWinningSets {bx by_ : ℤ} {i j : ℕ}
    (hi : i < 7) (hj : j < 2) :
    upTriangle (bx + i) (by_ + j) ∈ trigS3BlockWinningSets bx by_ := by
  rw [trigS3BlockWinningSets, Finset.mem_image]
  refine ⟨upTriangle i j, Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ?_)),
    translate_upTriangle bx by_ i j⟩
  exact ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, rfl⟩

private lemma downTriangle_mem_trigS3BlockWinningSets {bx by_ : ℤ} {i j : ℕ}
    (hi : i < 7) (hj : j < 2) :
    downTriangle (bx + i) (by_ + j) ∈ trigS3BlockWinningSets bx by_ := by
  rw [trigS3BlockWinningSets, Finset.mem_image]
  refine ⟨downTriangle i j, Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ?_)),
    translate_downTriangle bx by_ i j⟩
  exact ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, rfl⟩

/-- The fundamental $28$-triangle double-hexagon positional game block for $s = 3$ at base
coordinates `(bx, by_)`. -/
def trigS3Block (bx by_ : ℤ) : PositionalGame (ℤ × ℤ) :=
  ofWinningSets (trigS3BlockWinningSets bx by_)

/-- The fundamental block `trigS3Block bx by_` is $3$-uniform. -/
theorem trigS3Block_isUniform (bx by_ : ℤ) :
    (trigS3Block bx by_).IsUniform 3 := by
  intro e he
  change e ∈ trigS3BlockWinningSets bx by_ at he
  rw [trigS3BlockWinningSets, Finset.mem_image] at he
  obtain ⟨T, hT, rfl⟩ := he
  rw [Finset.card_image_of_injective _ (translatePt_injective bx by_)]
  exact triangularGridGame_isUniform 7 2 T hT

/-- The fundamental block `trigS3Block bx by_` has exactly $28$ winning triangles. -/
theorem trigS3Block_numWinningSets (bx by_ : ℤ) :
    (trigS3Block bx by_).numWinningSets = 28 := by
  change (trigS3BlockWinningSets bx by_).card = 28
  have hSetInj : Function.Injective
      (fun T : Finset (ℤ × ℤ) ↦ T.image (translatePt bx by_)) := by
    intro T₁ T₂ h; ext p
    have hp := Finset.ext_iff.mp h (translatePt bx by_ p)
    simpa [Finset.mem_image, (translatePt_injective bx by_).eq_iff] using hp
  rw [trigS3BlockWinningSets, Finset.card_image_of_injective _ hSetInj]
  exact triangularGridGame_numWinningSets 7 2

private lemma incidentUnitTriangles_subset_trigS3BlockWinningSets {bx by_ : ℤ} {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 5) :
    incidentUnitTriangles (bx + k) (by_ + 1) ⊆ trigS3BlockWinningSets bx by_ := by
  intro T hT
  simp only [incidentUnitTriangles, Finset.mem_insert, Finset.mem_singleton] at hT
  have hkPred : (bx + (k : ℤ) - 1) = bx + ((k - 1 : ℕ) : ℤ) := by omega
  have hyPred : (by_ + 1 - 1) = by_ + ((0 : ℕ) : ℤ) := by omega
  have hyOne : by_ + 1 = by_ + ((1 : ℕ) : ℤ) := by omega
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hyOne]; exact upTriangle_mem_trigS3BlockWinningSets (by omega) (by omega)
  · rw [hkPred, hyOne]; exact upTriangle_mem_trigS3BlockWinningSets (by omega) (by omega)
  · rw [hyPred]; exact upTriangle_mem_trigS3BlockWinningSets (by omega) (by omega)
  · rw [hkPred, hyOne]; exact downTriangle_mem_trigS3BlockWinningSets (by omega) (by omega)
  · rw [hyPred]; exact downTriangle_mem_trigS3BlockWinningSets (by omega) (by omega)
  · rw [hkPred, hyPred]; exact downTriangle_mem_trigS3BlockWinningSets (by omega) (by omega)

lemma mem_trigS3Block_board_of_incident {bx by_ : ℤ} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 5)
    {T : Finset (ℤ × ℤ)} (hT : T ∈ incidentUnitTriangles (bx + k) (by_ + 1))
    {v : ℤ × ℤ} (hv : v ∈ T) :
    v ∈ (trigS3Block bx by_).board :=
  (trigS3Block bx by_).mem_board_of_mem_winningSets
    (incidentUnitTriangles_subset_trigS3BlockWinningSets hk1 hk2 hT) hv

/-- The $7$-pair double-hexagon pairing on `trigS3Block bx by_`: the red center pair
`{(bx + 1, by_ + 1), (bx + 4, by_ + 1)}`, the green and two orange boundary pairs of the first unit
hexagon centered at `(bx + 1, by_ + 1)`, and the green and two orange boundary pairs of the second
unit hexagon centered at `(bx + 4, by_ + 1)`. -/
def trigS3BlockPairing (bx by_ : ℤ) : Pairing (trigS3Block bx by_).board :=
  Pairing.ofNodupPairs (trigS3Block bx by_).board
    [((bx + 3, by_ + 2), (bx + 4, by_)), ((bx + 4, by_ + 2), (bx + 5, by_)),
     ((bx + 5, by_ + 1), (bx + 3, by_ + 1)), ((bx, by_ + 2), (bx + 1, by_)),
     ((bx + 1, by_ + 2), (bx + 2, by_)), ((bx + 2, by_ + 1), (bx, by_ + 1)),
     ((bx + 1, by_ + 1), (bx + 4, by_ + 1))]
    (by
      intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hNil
      · exact ⟨mem_trigS3Block_board_of_incident (k := 4) (by omega) (by omega)
          (T := upTriangle (bx + 4 - 1) (by_ + 1)) (by simp [incidentUnitTriangles])
          (by simp [Prod.ext_iff]; omega),
          mem_trigS3Block_board_of_incident (k := 4) (by omega) (by omega)
          (T := upTriangle (bx + 4) (by_ + 1 - 1)) (by simp [incidentUnitTriangles]) (by simp)⟩
      · exact ⟨mem_trigS3Block_board_of_incident (k := 4) (by omega) (by omega)
          (T := upTriangle (bx + 4) (by_ + 1)) (by simp [incidentUnitTriangles])
          (by simp [Prod.ext_iff]; omega),
          mem_trigS3Block_board_of_incident (k := 4) (by omega) (by omega)
          (T := downTriangle (bx + 4) (by_ + 1 - 1)) (by simp [incidentUnitTriangles])
          (by simp [Prod.ext_iff]; omega)⟩
      · exact ⟨mem_trigS3Block_board_of_incident (k := 4) (by omega) (by omega)
          (T := upTriangle (bx + 4) (by_ + 1)) (by simp [incidentUnitTriangles])
          (by simp [Prod.ext_iff]; omega),
          mem_trigS3Block_board_of_incident (k := 4) (by omega) (by omega)
          (T := upTriangle (bx + 4 - 1) (by_ + 1)) (by simp [incidentUnitTriangles])
          (by simp [Prod.ext_iff]; omega)⟩
      · exact ⟨mem_trigS3Block_board_of_incident (k := 1) (by omega) (by omega)
          (T := upTriangle (bx + 1 - 1) (by_ + 1)) (by simp [incidentUnitTriangles])
          (by simp [Prod.ext_iff]; omega),
          mem_trigS3Block_board_of_incident (k := 1) (by omega) (by omega)
          (T := upTriangle (bx + 1) (by_ + 1 - 1)) (by simp [incidentUnitTriangles]) (by simp)⟩
      · exact ⟨mem_trigS3Block_board_of_incident (k := 1) (by omega) (by omega)
          (T := upTriangle (bx + 1) (by_ + 1)) (by simp [incidentUnitTriangles])
          (by simp [Prod.ext_iff]; omega),
          mem_trigS3Block_board_of_incident (k := 1) (by omega) (by omega)
          (T := downTriangle (bx + 1) (by_ + 1 - 1)) (by simp [incidentUnitTriangles])
          (by simp [Prod.ext_iff]; omega)⟩
      · exact ⟨mem_trigS3Block_board_of_incident (k := 1) (by omega) (by omega)
          (T := upTriangle (bx + 1) (by_ + 1)) (by simp [incidentUnitTriangles])
          (by simp [Prod.ext_iff]; omega),
          mem_trigS3Block_board_of_incident (k := 1) (by omega) (by omega)
          (T := upTriangle (bx + 1 - 1) (by_ + 1)) (by simp [incidentUnitTriangles]) (by simp)⟩
      · exact ⟨mem_trigS3Block_board_of_incident (k := 1) (by omega) (by omega)
          (T := upTriangle (bx + 1) (by_ + 1)) (by simp [incidentUnitTriangles]) (by simp),
          mem_trigS3Block_board_of_incident (k := 4) (by omega) (by omega)
          (T := upTriangle (bx + 4) (by_ + 1)) (by simp [incidentUnitTriangles]) (by simp)⟩
      · cases hNil)
    (nodup_of_map_translatePt bx by_
      (L₀ := [(3, 2), (4, 0), (4, 2), (5, 0), (5, 1), (3, 1), (0, 2),
              (1, 0), (1, 2), (2, 0), (2, 1), (0, 1), (1, 1), (4, 1)])
      (by simp [translatePt]) (by decide))

@[simp]
lemma trigS3BlockPairing_pairs (bx by_ : ℤ) :
    (trigS3BlockPairing bx by_).pairs =
      {{(bx + 3, by_ + 2), (bx + 4, by_)}, {(bx + 4, by_ + 2), (bx + 5, by_)},
       {(bx + 5, by_ + 1), (bx + 3, by_ + 1)}, {(bx, by_ + 2), (bx + 1, by_)},
       {(bx + 1, by_ + 2), (bx + 2, by_)}, {(bx + 2, by_ + 1), (bx, by_ + 1)},
       {(bx + 1, by_ + 1), (bx + 4, by_ + 1)}} := by
  simp [trigS3BlockPairing]

/-- Every transversal of `trigS3BlockPairing bx by_` claims all $3$ vertices of at least $1$ of the
$28$ unit triangles in `trigS3Block bx by_`. -/
theorem one_le_trigS3Block_pairingGuaranteedScore (bx by_ : ℤ) :
    1 ≤ (trigS3Block bx by_).pairingGuaranteedScore 3 (trigS3BlockPairing bx by_) := by
  refine (trigS3Block bx by_).le_pairingGuaranteedScore 3 (trigS3BlockPairing bx by_)
    fun M _ hM ↦ ?_
  have hpC : ({(bx + 1, by_ + 1), (bx + 4, by_ + 1)} : Finset (ℤ × ℤ)) ∈
      (trigS3BlockPairing bx by_).pairs := by simp
  have hpG1 : ({(bx + 2, by_ + 1), (bx, by_ + 1)} : Finset (ℤ × ℤ)) ∈
      (trigS3BlockPairing bx by_).pairs := by simp
  have hpO1a : ({(bx + 1, by_ + 2), (bx + 2, by_)} : Finset (ℤ × ℤ)) ∈
      (trigS3BlockPairing bx by_).pairs := by simp
  have hpO1b : ({(bx, by_ + 2), (bx + 1, by_)} : Finset (ℤ × ℤ)) ∈
      (trigS3BlockPairing bx by_).pairs := by simp
  have hpG2 : ({(bx + 5, by_ + 1), (bx + 3, by_ + 1)} : Finset (ℤ × ℤ)) ∈
      (trigS3BlockPairing bx by_).pairs := by simp
  have hpO2a : ({(bx + 4, by_ + 2), (bx + 5, by_)} : Finset (ℤ × ℤ)) ∈
      (trigS3BlockPairing bx by_).pairs := by simp
  have hpO2b : ({(bx + 3, by_ + 2), (bx + 4, by_)} : Finset (ℤ × ℤ)) ∈
      (trigS3BlockPairing bx by_).pairs := by simp
  rw [PositionalGame.terminalScore_def]
  rcases mem_or_mem_of_isTransversal hM hpC with hC1 | hC2
  · have hG1 : (bx + 1 + 1, by_ + 1) ∈ M ∨ (bx + 1 - 1, by_ + 1) ∈ M := by
      have hEq1 : (bx + 1 + 1, by_ + 1) = (bx + 2, by_ + 1) := by ext <;> omega
      have hEq2 : (bx + 1 - 1, by_ + 1) = (bx, by_ + 1) := by ext <;> omega
      rw [hEq1, hEq2]; exact mem_or_mem_of_isTransversal hM hpG1
    have hO1a : (bx + 1, by_ + 1 + 1) ∈ M ∨ (bx + 1 + 1, by_ + 1 - 1) ∈ M := by
      have hEq1 : (bx + 1, by_ + 1 + 1) = (bx + 1, by_ + 2) := by ext <;> omega
      have hEq2 : (bx + 1 + 1, by_ + 1 - 1) = (bx + 2, by_) := by ext <;> omega
      rw [hEq1, hEq2]; exact mem_or_mem_of_isTransversal hM hpO1a
    have hO1b : (bx + 1 - 1, by_ + 1 + 1) ∈ M ∨ (bx + 1, by_ + 1 - 1) ∈ M := by
      have hEq1 : (bx + 1 - 1, by_ + 1 + 1) = (bx, by_ + 2) := by ext <;> omega
      have hEq2 : (bx + 1, by_ + 1 - 1) = (bx + 1, by_) := by ext <;> omega
      rw [hEq1, hEq2]; exact mem_or_mem_of_isTransversal hM hpO1b
    obtain ⟨T, hTInc, hTScore⟩ := hexagon_scores_s3_of_center (bx + 1) (by_ + 1) M
      hC1 hG1 hO1a hO1b
    have hTWin : T ∈ (trigS3Block bx by_).winningSets :=
      incidentUnitTriangles_subset_trigS3BlockWinningSets (k := 1) (by omega) (by omega) hTInc
    exact Finset.card_pos.mpr ⟨T, PositionalGame.mem_goodWinningSets.mpr ⟨hTWin, hTScore⟩⟩
  · have hG2 : (bx + 4 + 1, by_ + 1) ∈ M ∨ (bx + 4 - 1, by_ + 1) ∈ M := by
      have hEq1 : (bx + 4 + 1, by_ + 1) = (bx + 5, by_ + 1) := by ext <;> omega
      have hEq2 : (bx + 4 - 1, by_ + 1) = (bx + 3, by_ + 1) := by ext <;> omega
      rw [hEq1, hEq2]; exact mem_or_mem_of_isTransversal hM hpG2
    have hO2a : (bx + 4, by_ + 1 + 1) ∈ M ∨ (bx + 4 + 1, by_ + 1 - 1) ∈ M := by
      have hEq1 : (bx + 4, by_ + 1 + 1) = (bx + 4, by_ + 2) := by ext <;> omega
      have hEq2 : (bx + 4 + 1, by_ + 1 - 1) = (bx + 5, by_) := by ext <;> omega
      rw [hEq1, hEq2]; exact mem_or_mem_of_isTransversal hM hpO2a
    have hO2b : (bx + 4 - 1, by_ + 1 + 1) ∈ M ∨ (bx + 4, by_ + 1 - 1) ∈ M := by
      have hEq1 : (bx + 4 - 1, by_ + 1 + 1) = (bx + 3, by_ + 2) := by ext <;> omega
      have hEq2 : (bx + 4, by_ + 1 - 1) = (bx + 4, by_) := by ext <;> omega
      rw [hEq1, hEq2]; exact mem_or_mem_of_isTransversal hM hpO2b
    obtain ⟨T, hTInc, hTScore⟩ := hexagon_scores_s3_of_center (bx + 4) (by_ + 1) M
      hC2 hG2 hO2a hO2b
    have hTWin : T ∈ (trigS3Block bx by_).winningSets :=
      incidentUnitTriangles_subset_trigS3BlockWinningSets (k := 4) (by omega) (by omega) hTInc
    exact Finset.card_pos.mpr ⟨T, PositionalGame.mem_goodWinningSets.mpr ⟨hTWin, hTScore⟩⟩

/-- Double-hexagon pairing score lower bound for $s = 3$ on any triangular grid game `G` tiled by
disjoint $28$-triangle blocks `trigS3Block`:
$|\mathcal{F}| \le 28 \cdot \mathrm{SC}_2(\mathcal{G}_\triangle, 3)$. -/
theorem thm_Maker_s3 (G : PositionalGame (ℤ × ℤ)) (I : Finset (ℤ × ℤ))
    (hBoard : ∀ p ∈ I, (trigS3Block p.1 p.2).board ⊆ G.board)
    (hBoardDisj : (I : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ (trigS3Block p.1 p.2).board))
    (hWin : G.winningSets = I.biUnion (fun p ↦ (trigS3Block p.1 p.2).winningSets)) :
    G.numWinningSets ≤ 28 * G.pairingScore 3 := by
  have h := mul_numWinningSets_le_mul_pairingScore_of_tiling G I trigS3Block
    (fun p ↦ trigS3BlockPairing p.1 p.2) (by omega : 0 < 3)
    (fun p _ ↦ trigS3Block_isUniform p.1 p.2)
    (fun p _ ↦ trigS3Block_numWinningSets p.1 p.2)
    (fun p _ ↦ one_le_trigS3Block_pairingGuaranteedScore p.1 p.2)
    hBoard hBoardDisj hWin
  omega

/-- Real-division form of the pairing score lower bound for $s = 3$ on the triangular grid:
$n / 28 \le \mathrm{SC}_2(\mathcal{G}_\triangle, 3)$. -/
theorem thm_Maker_s3_real (G : PositionalGame (ℤ × ℤ)) (I : Finset (ℤ × ℤ))
    (hBoard : ∀ p ∈ I, (trigS3Block p.1 p.2).board ⊆ G.board)
    (hBoardDisj : (I : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ (trigS3Block p.1 p.2).board))
    (hWin : G.winningSets = I.biUnion (fun p ↦ (trigS3Block p.1 p.2).winningSets)) :
    (G.numWinningSets : ℝ) / 28 ≤ (G.pairingScore 3 : ℝ) := by
  have h : ((G.numWinningSets : ℕ) : ℝ) ≤ ((28 * G.pairingScore 3 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_Maker_s3 G I hBoard hBoardDisj hWin)
  push_cast at h
  linarith

/-- Duality upper bound for Maker's optimal score at threshold $s = 1$ on any triangular grid game
`G` tiled by disjoint $28$-triangle blocks `trigS3Block`:
$28 \cdot \mathrm{SC}(\mathcal{G}_\triangle, 1) \le 27 \cdot |\mathcal{F}|$. -/
theorem thm_Maker_s1_upper (G : PositionalGame (ℤ × ℤ)) (I : Finset (ℤ × ℤ))
    (hBoard : ∀ p ∈ I, (trigS3Block p.1 p.2).board ⊆ G.board)
    (hBoardDisj : (I : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ (trigS3Block p.1 p.2).board))
    (hWin : G.winningSets = I.biUnion (fun p ↦ (trigS3Block p.1 p.2).winningSets)) :
    28 * G.score 1 ≤ 27 * G.numWinningSets := by
  have hUnif : G.IsUniform 3 := by
    intro e he
    rw [hWin, Finset.mem_biUnion] at he
    obtain ⟨p, _, hep⟩ := he
    exact trigS3Block_isUniform p.1 p.2 e hep
  have hS3 : G.numWinningSets ≤ 28 * G.pairingScore 3 :=
    thm_Maker_s3 G I hBoard hBoardDisj hWin
  have hBreaker : G.pairingScore 3 ≤ G.scoreBreakerFirst (3 + 1 - 1) :=
    G.pairingScore_le_scoreBreakerFirst 3
  have hSub : G.score 1 ≤ G.numWinningSets - G.pairingScore 3 :=
    G.score_le_numWinningSets_sub_of_le_scoreBreakerFirst hUnif (by omega) hBreaker
  omega

/-- Real-division form of the duality upper bound for Maker's optimal score at threshold $s = 1$ on
the triangular grid:
$\mathrm{SC}(\mathcal{G}_\triangle, 1) \le 27n / 28$. -/
theorem thm_Maker_s1_upper_real (G : PositionalGame (ℤ × ℤ)) (I : Finset (ℤ × ℤ))
    (hBoard : ∀ p ∈ I, (trigS3Block p.1 p.2).board ⊆ G.board)
    (hBoardDisj : (I : Set (ℤ × ℤ)).PairwiseDisjoint (fun p ↦ (trigS3Block p.1 p.2).board))
    (hWin : G.winningSets = I.biUnion (fun p ↦ (trigS3Block p.1 p.2).winningSets)) :
    (G.score 1 : ℝ) ≤ 27 * (G.numWinningSets : ℝ) / 28 := by
  have h : ((28 * G.score 1 : ℕ) : ℝ) ≤ ((27 * G.numWinningSets : ℕ) : ℝ) :=
    Nat.cast_le.mpr (thm_Maker_s1_upper G I hBoard hBoardDisj hWin)
  push_cast at h
  linarith

end Papers.arxiv_2603_05007
