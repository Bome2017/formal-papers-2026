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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2603_05007.Basic
public import Papers.arxiv_2603_05007.GameMaps
public import Papers.arxiv_2603_05007.GeneralBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positional $s$-of-$k$ Games on the Square Grid ($k = 4$, Sections 4.1–4.2 & Toroidal Grid)

This module formalizes the canonical planar and toroidal square grid carriers and Sections 4.1–4.2
of Duchêne, Gledel, and Stojaković (`arXiv:2603.05007v1`), while Section 4.3 (`s = 3`, Theorem 8,
$G_{3, 5}$ Lemma, and Theorem 10) lives in `Papers.arxiv_2603_05007.SquareGridS3`:

- **Canonical Planar Square Grid Carrier**:
  - `Papers.arxiv_2603_05007.unitSquare`, `Papers.arxiv_2603_05007.squareGridGame`: the finite
    $R \times C$ vertex grid game $G_{R, C}$ (`0 ≤ x < R`, `0 ≤ y < C`) whose winning sets are the
    $(R - 1)(C - 1)$ unit squares (`squareGridGame_isUniform`, `squareGridGame_numWinningSets`).
- **Canonical Toroidal Square Grid Carrier**:
  - `Papers.arxiv_2603_05007.torusSquare`, `Papers.arxiv_2603_05007.toroidalSquareGridGame`:
    periodic $R \times C$ square grid on $\mathrm{ZMod}\ R \times \mathrm{ZMod}\ C$, proved
    $4$-uniform, $4$-regular (`IsRegular 4`), with $n = R C$ squares and max codegree $2$
    (`HasMaxCodegree 2`) for $R, C \ge 3$, instantiating Table 2's $(k, \ell, q) = (4, 4, 2)$ bounds
    (`toroidalSquareGridGame_table2`).
- **Section 4.1 (`s ∈ {1, 4}`, Observation 6)**:
  - `Papers.arxiv_2603_05007.checkerboardSquarePairing`,
    `Papers.arxiv_2603_05007.obs_square_s14`, and
    `Papers.arxiv_2603_05007.toroidal_obs_square_s14`: checkerboard vertical edge pairing
    proving $\mathrm{SC}(\mathcal{G}_\square, 1) = \mathrm{SC}_2(\mathcal{G}_\square, 1) = n$ and
    $\mathrm{SC}(\mathcal{G}_\square, 4) = \mathrm{SC}_2(\mathcal{G}_\square, 4) = 0$.
- **Section 4.2 (`s = 2`, Theorem 7)**:
  - `Papers.arxiv_2603_05007.s2GreenPairing`,
    `Papers.arxiv_2603_05007.redTriple_score_ge_one`,
    `Papers.arxiv_2603_05007.thm_square_s2`, `Papers.arxiv_2603_05007.thm_square_s2_general`,
    `Papers.arxiv_2603_05007.cor_square_s3_upper`, and toroidal `toroidal_thm_square_s2`:
    green horizontal pairing proving $\mathrm{SC}_2(\mathcal{G}_\square, 2) \ge 2n/3$ (with
    $O(C)$ boundary term on general planar $G_{R, C}$ and exact on $G_{6K + 1, C}$ and toroidal
    $(6A) \times C$) and dual $\mathrm{SC}(\mathcal{G}_\square, 3) \le n/3$.

## Source correspondence

- `main_journal.tex`:
  - Section 4.1 (`Square with s ∈ {1, 4}`, lines 458–468): `\label{obs:square-s14}`.
  - Section 4.2 (`Square with s = 2`, lines 470–491): `\label{thm:square-s2}`, Figure 4.

## Formalization Notes

None in this module (Table 2's $s = 2$ square-grid LP value is documented in
`GeneralBounds.lean`).
-/

public section

namespace Papers.arxiv_2603_05007

/-! ### 1. Canonical Planar Square Grid Carrier on $\mathbb{Z} \times \mathbb{Z}$ -/

/-- The unit square of $4$ vertices in $\mathbb{Z} \times \mathbb{Z}$ with bottom-left corner
$(x, y)$: $\{(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)\}$. -/
@[expose] def unitSquare (x y : ℤ) : Finset (ℤ × ℤ) :=
  {(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)}

/-- Definitional unfolding of `unitSquare`. -/
lemma unitSquare_def (x y : ℤ) :
    unitSquare x y = {(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)} := by rfl

@[simp, grind =]
lemma mem_unitSquare {x y : ℤ} {p : ℤ × ℤ} :
    p ∈ unitSquare x y ↔
      p = (x, y) ∨ p = (x + 1, y) ∨ p = (x, y + 1) ∨ p = (x + 1, y + 1) := by
  simp [unitSquare]

/-- Every unit square has cardinality $4$. -/
@[simp]
lemma card_unitSquare (x y : ℤ) : (unitSquare x y).card = 4 := by
  rw [unitSquare_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    (simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)

private lemma le_of_mem_unitSquare {x y a b : ℤ} (h : (a, b) ∈ unitSquare x y) :
    x ≤ a ∧ y ≤ b := by
  simp only [mem_unitSquare, Prod.mk.injEq] at h; omega

/-- Two unit squares are equal if and only if their bottom-left corners are equal. -/
@[simp]
lemma unitSquare_inj {x y x' y' : ℤ} :
    unitSquare x y = unitSquare x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by subst hx hy; rfl⟩
  have ⟨hx1, hy1⟩ := le_of_mem_unitSquare (h ▸ mem_unitSquare.mpr (Or.inl rfl))
  have ⟨hx2, hy2⟩ := le_of_mem_unitSquare (h.symm ▸ mem_unitSquare.mpr (Or.inl rfl))
  exact ⟨by omega, by omega⟩

/-- Embedding of natural-number grid coordinates `(i, j) : ℕ × ℕ` into `ℤ × ℤ`. -/
def gridVertexEmb : ℕ × ℕ ↪ ℤ × ℤ where
  toFun p := ((p.1 : ℤ), (p.2 : ℤ))
  inj' := by rintro ⟨_, _⟩ ⟨_, _⟩ h; simp only [Prod.mk.injEq] at h; ext <;> omega

@[simp]
lemma gridVertexEmb_apply (p : ℕ × ℕ) : gridVertexEmb p = ((p.1 : ℤ), (p.2 : ℤ)) := by rfl

/-- Embedding of natural-number square coordinates `(i, j) : ℕ × ℕ` into unit squares. -/
def unitSquareEmb : ℕ × ℕ ↪ Finset (ℤ × ℤ) where
  toFun p := unitSquare p.1 p.2
  inj' := by rintro ⟨_, _⟩ ⟨_, _⟩ h; simp only [unitSquare_inj] at h; ext <;> omega

@[simp]
lemma unitSquareEmb_apply (p : ℕ × ℕ) : unitSquareEmb p = unitSquare p.1 p.2 := by rfl

/-- The rectangular $R \times C$ vertex grid board $\{0, \dots, R - 1\} \times \{0, \dots, C - 1\}
\subseteq \mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def squareGridBoard (R C : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range R ×ˢ Finset.range C).map gridVertexEmb

@[simp, grind =]
lemma mem_squareGridBoard {R C : ℕ} {v : ℤ × ℤ} :
    v ∈ squareGridBoard R C ↔ 0 ≤ v.1 ∧ v.1 < R ∧ 0 ≤ v.2 ∧ v.2 < C := by
  simp only [squareGridBoard, Finset.mem_map, Finset.mem_product, Finset.mem_range,
    gridVertexEmb_apply, Prod.exists]
  refine ⟨by rintro ⟨i, j, ⟨hi, hj⟩, hEq⟩; rw [← hEq]; omega, fun ⟨hx0, hxR, hy0, hyC⟩ ↦ ?_⟩
  refine ⟨v.1.toNat, v.2.toNat, ⟨by omega, by omega⟩, ?_⟩
  ext <;> simp <;> omega

@[simp]
lemma card_squareGridBoard (R C : ℕ) : (squareGridBoard R C).card = R * C := by
  simp [squareGridBoard]

/-- The family of $(R - 1)(C - 1)$ unit squares inside `squareGridBoard R C`. -/
@[expose] def squareGridWinningSets (R C : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (Finset.range (R - 1) ×ˢ Finset.range (C - 1)).map unitSquareEmb

@[simp, grind =]
lemma mem_squareGridWinningSets {R C : ℕ} {e : Finset (ℤ × ℤ)} :
    e ∈ squareGridWinningSets R C ↔ ∃ i < R - 1, ∃ j < C - 1, unitSquare i j = e := by
  simp only [squareGridWinningSets, Finset.mem_map, Finset.mem_product, Finset.mem_range,
    unitSquareEmb_apply, Prod.exists]; tauto

/-- Every unit square in `squareGridWinningSets R C` is contained in `squareGridBoard R C`. -/
lemma squareGridWinningSets_subset_board (R C : ℕ) :
    ∀ e ∈ squareGridWinningSets R C, e ⊆ squareGridBoard R C := by
  intro e he v hv
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_squareGridWinningSets.mp he
  rw [mem_squareGridBoard]
  rcases mem_unitSquare.mp hv with rfl | rfl | rfl | rfl <;>
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- The finite $R \times C$ square-grid positional game $G_{R, C}$ on $\mathbb{Z} \times
\mathbb{Z}$, with board $\{0, \dots, R - 1\} \times \{0, \dots, C - 1\}$ and $(R - 1)(C - 1)$
unit-square winning sets ($k = 4$). -/
@[expose] def squareGridGame (R C : ℕ) : PositionalGame (ℤ × ℤ) :=
  ⟨squareGridBoard R C, squareGridWinningSets R C, squareGridWinningSets_subset_board R C⟩

/-- The square-grid positional game $G_{R, C}$ is $4$-uniform. -/
theorem squareGridGame_isUniform (R C : ℕ) : (squareGridGame R C).IsUniform 4 := by
  intro e he
  obtain ⟨i, _, j, _, rfl⟩ := mem_squareGridWinningSets.mp he
  exact card_unitSquare i j

/-- The number of winning unit squares in $G_{R, C}$ is $(R - 1)(C - 1)$. -/
@[simp]
theorem squareGridGame_numWinningSets (R C : ℕ) :
    (squareGridGame R C).numWinningSets = (R - 1) * (C - 1) := by
  rw [PositionalGame.numWinningSets_def]
  change (squareGridWinningSets R C).card = (R - 1) * (C - 1)
  rw [squareGridWinningSets, Finset.card_map, Finset.card_product,
    Finset.card_range, Finset.card_range]

/-! ### 2. Section 4.1: Observation 6 ($s \in \{1, 4\}$) on Planar Square Grids -/

/-- A vertical lattice edge $\{(x, y), (x + 1, y)\} \subseteq \mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def vEdge (x y : ℤ) : Finset (ℤ × ℤ) := {(x, y), (x + 1, y)}

@[simp, grind =]
lemma mem_vEdge {x y : ℤ} {v : ℤ × ℤ} : v ∈ vEdge x y ↔ v = (x, y) ∨ v = (x + 1, y) := by
  simp [vEdge]

@[simp]
lemma card_vEdge (x y : ℤ) : (vEdge x y).card = 2 := by rw [vEdge, Finset.card_pair]; simp

@[simp]
lemma vEdge_inj {x y x' y' : ℤ} : vEdge x y = vEdge x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by subst hx hy; rfl⟩
  have h1 : (x, y) ∈ vEdge x' y' := h ▸ mem_vEdge.mpr (Or.inl rfl)
  have h2 : (x', y') ∈ vEdge x y := h.symm ▸ mem_vEdge.mpr (Or.inl rfl)
  simp only [mem_vEdge, Prod.mk.injEq] at h1 h2; omega

/-- Embedding of coordinates `(i, j)` into vertical edges `vEdge i j`. -/
def vEdgeEmb : ℕ × ℕ ↪ Finset (ℤ × ℤ) where
  toFun p := vEdge p.1 p.2
  inj' := by rintro ⟨_, _⟩ ⟨_, _⟩ h; simp only [vEdge_inj] at h; ext <;> omega

@[simp]
lemma vEdgeEmb_apply (p : ℕ × ℕ) : vEdgeEmb p = vEdge p.1 p.2 := by rfl

/-- The finset of checkerboard vertical edges on `squareGridGame R C`. -/
def checkerboardSquarePairs (R C : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  ((Finset.range (R - 1) ×ˢ Finset.range C).filter (fun p ↦ (p.1 + p.2) % 2 = 0)).map vEdgeEmb

@[simp]
lemma mem_checkerboardSquarePairs {R C : ℕ} {p : Finset (ℤ × ℤ)} :
    p ∈ checkerboardSquarePairs R C ↔
      ∃ i < R - 1, ∃ j < C, (i + j) % 2 = 0 ∧ vEdge i j = p := by
  simp only [checkerboardSquarePairs, Finset.mem_map, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, vEdgeEmb_apply, Prod.exists]; tauto

/-- The checkerboard vertical edge pairing on `squareGridGame R C`. -/
def checkerboardSquarePairing (R C : ℕ) : Pairing (squareGridGame R C).board where
  pairs := checkerboardSquarePairs R C
  subset_board p hp v hv := by
    obtain ⟨i, hi, j, hj, _, rfl⟩ := mem_checkerboardSquarePairs.mp hp
    rw [squareGridGame, mem_squareGridBoard]
    rcases mem_vEdge.mp hv with rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩
  card_eq_two p hp := by
    obtain ⟨i, _, j, _, _, rfl⟩ := mem_checkerboardSquarePairs.mp hp
    exact card_vEdge i j
  pairwiseDisjoint p hp q hq hpq := by
    obtain ⟨i₁, _, j₁, _, _, rfl⟩ := mem_checkerboardSquarePairs.mp (Finset.mem_coe.mp hp)
    obtain ⟨i₂, _, j₂, _, _, rfl⟩ := mem_checkerboardSquarePairs.mp (Finset.mem_coe.mp hq)
    change Disjoint (vEdge i₁ j₁) (vEdge i₂ j₂); rw [Finset.disjoint_left]
    rintro ⟨vx, vy⟩ hv1 hv2; apply hpq
    simp only [mem_vEdge, Prod.mk.injEq] at hv1 hv2; rw [vEdge_inj]; omega

/-- Every unit square in `squareGridGame R C` contains at least one pair from
`checkerboardSquarePairing R C`. -/
lemma checkerboardSquarePairing_covers (R C : ℕ) :
    ∀ e ∈ (squareGridGame R C).winningSets,
      1 ≤ ((checkerboardSquarePairing R C).pairs.filter (· ⊆ e)).card := by
  intro e he
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_squareGridWinningSets.mp he
  rw [Finset.one_le_card]
  by_cases hPar : (i + j) % 2 = 0
  · refine ⟨vEdge i j, Finset.mem_filter.mpr
      ⟨mem_checkerboardSquarePairs.mpr ⟨i, hi, j, by omega, hPar, rfl⟩, fun v hv ↦ ?_⟩⟩
    rcases mem_vEdge.mp hv with rfl | rfl <;> simp [unitSquare]
  · refine ⟨vEdge i (j + 1), Finset.mem_filter.mpr
      ⟨mem_checkerboardSquarePairs.mpr ⟨i, hi, j + 1, by omega, by omega, rfl⟩, fun v hv ↦ ?_⟩⟩
    rcases mem_vEdge.mp hv with rfl | rfl <;> simp [unitSquare]

/-- **Observation 6**: for any square grid $G_{R, C}$,
$\mathrm{SC}(G_{R, C}, 1) = \mathrm{SC}_2(G_{R, C}, 1) = n$ and
$\mathrm{SC}(G_{R, C}, 4) = \mathrm{SC}_2(G_{R, C}, 4) = 0$. -/
theorem obs_square_s14 (R C : ℕ) :
    (squareGridGame R C).score 1 = (squareGridGame R C).numWinningSets ∧
      (squareGridGame R C).pairingScore 1 = (squareGridGame R C).numWinningSets ∧
      (squareGridGame R C).score 4 = 0 ∧
      (squareGridGame R C).pairingScore 4 = 0 := by
  have h1 := (squareGridGame R C).pairingScore_eq_numWinningSets_of_pairs_subset
    (checkerboardSquarePairing R C) (r := 1) (s := 1) le_rfl
    (checkerboardSquarePairing_covers R C)
  have h4 := (squareGridGame R C).score_eq_zero_of_pairs_subset
    (squareGridGame_isUniform R C) (checkerboardSquarePairing R C)
    (r := 1) (s := 4) le_rfl le_rfl (checkerboardSquarePairing_covers R C)
  exact ⟨h1.2, h1.1, h4.1, h4.2⟩

/-! ### 3. Section 4.2: Theorem 7 ($s = 2$, $\mathrm{SC}_2(\mathcal{G}_\square, 2) \ge 2n/3$) -/

/-- Embedding of `(m, y) : ℕ × ℕ` into the green pair `vEdge (2 * m) y`. -/
def s2GreenPairEmb : ℕ × ℕ ↪ Finset (ℤ × ℤ) where
  toFun p := vEdge (2 * p.1) p.2
  inj' := by rintro ⟨_, _⟩ ⟨_, _⟩ h; have ⟨h1, h2⟩ := vEdge_inj.mp h; ext <;> omega

@[simp]
lemma s2GreenPairEmb_apply (p : ℕ × ℕ) : s2GreenPairEmb p = vEdge (2 * p.1) p.2 := by rfl

/-- The finset of green horizontal pairs of Figure 4 on `squareGridGame R C`. -/
def s2GreenPairs (R C : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (Finset.range (R / 2) ×ˢ Finset.range C).map s2GreenPairEmb

@[simp]
lemma mem_s2GreenPairs {R C : ℕ} {p : Finset (ℤ × ℤ)} :
    p ∈ s2GreenPairs R C ↔ ∃ m < R / 2, ∃ y < C, vEdge (2 * m) y = p := by
  simp only [s2GreenPairs, Finset.mem_map, Finset.mem_product, Finset.mem_range,
    s2GreenPairEmb_apply, Prod.exists]; tauto

/-- The green pairing of Figure 4 on `squareGridGame R C`. -/
def s2GreenPairing (R C : ℕ) : Pairing (squareGridGame R C).board where
  pairs := s2GreenPairs R C
  subset_board p hp v hv := by
    obtain ⟨m, hm, y, hy, rfl⟩ := mem_s2GreenPairs.mp hp
    rw [squareGridGame, mem_squareGridBoard]
    rcases mem_vEdge.mp hv with rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩
  card_eq_two p hp := by
    obtain ⟨m, _, y, _, rfl⟩ := mem_s2GreenPairs.mp hp; exact card_vEdge _ _
  pairwiseDisjoint p hp q hq hpq := by
    obtain ⟨m₁, _, y₁, _, rfl⟩ := mem_s2GreenPairs.mp (Finset.mem_coe.mp hp)
    obtain ⟨m₂, _, y₂, _, rfl⟩ := mem_s2GreenPairs.mp (Finset.mem_coe.mp hq)
    change Disjoint (vEdge (2 * m₁) y₁) (vEdge (2 * m₂) y₂); rw [Finset.disjoint_left]
    rintro ⟨vx, vy⟩ hv1 hv2; apply hpq
    simp only [mem_vEdge, Prod.mk.injEq] at hv1 hv2; rw [vEdge_inj]; omega

/-- Every blue square `unitSquare (2 * m) y` contains two disjoint pairs of `s2GreenPairing`, so
Maker claims at least $2$ vertices in every blue square. -/
lemma blueSquare_good_of_s2GreenPairing {R C m y : ℕ} (hm : 2 * m + 1 < R) (hy : y < C - 1)
    {M : Finset (ℤ × ℤ)} (hM : (s2GreenPairing R C).IsTransversal M) :
    2 ≤ (unitSquare (2 * m) y ∩ M).card := by
  obtain ⟨u₀, hu₀⟩ := hM _ (mem_s2GreenPairs.mpr ⟨m, by omega, y, by omega, rfl⟩)
  obtain ⟨u₁, hu₁⟩ := hM _
    (mem_s2GreenPairs.mpr ⟨m, by omega, y + 1, by omega, by push_cast; rfl⟩)
  obtain ⟨hu₀P, hu₀M⟩ := Finset.mem_inter.mp hu₀
  obtain ⟨hu₁P, hu₁M⟩ := Finset.mem_inter.mp hu₁
  have hu₀Sq : u₀ ∈ unitSquare (2 * m) y := by
    rcases mem_vEdge.mp hu₀P with rfl | rfl <;> simp [unitSquare]
  have hu₁Sq : u₁ ∈ unitSquare (2 * m) y := by
    rcases mem_vEdge.mp hu₁P with rfl | rfl <;> simp [unitSquare]
  have hNe : u₀ ≠ u₁ := fun hEq ↦ by
    rw [← hEq] at hu₁P; rcases u₀ with ⟨ux, uy⟩
    simp only [mem_vEdge, Prod.mk.injEq] at hu₀P hu₁P; omega
  have hSub : ({u₀, u₁} : Finset (ℤ × ℤ)) ⊆ unitSquare (2 * m) y ∩ M := fun v hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_inter.mpr ⟨hu₀Sq, hu₀M⟩
    · exact (Finset.mem_singleton.mp hv) ▸ Finset.mem_inter.mpr ⟨hu₁Sq, hu₁M⟩
  simpa [Finset.card_pair hNe] using Finset.card_le_card hSub

private lemma vEdge_subset_adj_unitSquares_bot (x y : ℤ) {v : ℤ × ℤ} (hv : v ∈ vEdge (x + 1) y) :
    v ∈ unitSquare x y ∨ v ∈ unitSquare (x + 2) y := by
  rcases mem_vEdge.mp hv with rfl | rfl
  · exact Or.inl (mem_unitSquare.mpr (Or.inr (Or.inl rfl)))
  · exact Or.inr (mem_unitSquare.mpr (Or.inl (Prod.ext (by omega) rfl)))

private lemma vEdge_subset_adj_unitSquares_top (x y : ℤ) {v : ℤ × ℤ}
    (hv : v ∈ vEdge (x + 1) (y + 1)) :
    v ∈ unitSquare x y ∨ v ∈ unitSquare (x + 2) y := by
  rcases mem_vEdge.mp hv with rfl | rfl
  · exact Or.inl (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl))))
  · exact Or.inr (mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl (Prod.ext (by omega) rfl)))))

/-- **Red-Triple Pigeonhole Lemma (Figure 4)**: for any triple of red squares
$R_1 = \mathrm{unitSquare}(x_0 + 1, y_0)$, $R_2 = \mathrm{unitSquare}(x_0 + 3, y_0)$,
$R_3 = \mathrm{unitSquare}(x_0 + 5, y_0)$ and any set $M$ hitting the green horizontal pairs,
at least one of the three red squares contains at least $2$ vertices of $M$. -/
lemma redTriple_score_ge_one (x₀ y₀ : ℤ) {M : Finset (ℤ × ℤ)}
    (h10 : (vEdge (x₀ + 2) y₀ ∩ M).Nonempty) (h11 : (vEdge (x₀ + 2) (y₀ + 1) ∩ M).Nonempty)
    (h20 : (vEdge (x₀ + 4) y₀ ∩ M).Nonempty) (h21 : (vEdge (x₀ + 4) (y₀ + 1) ∩ M).Nonempty) :
    2 ≤ (unitSquare (x₀ + 1) y₀ ∩ M).card ∨ 2 ≤ (unitSquare (x₀ + 3) y₀ ∩ M).card ∨
      2 ≤ (unitSquare (x₀ + 5) y₀ ∩ M).card := by
  obtain ⟨⟨x₁, y₁⟩, hu₁⟩ := h10; obtain ⟨⟨x₂, y₂⟩, hu₂⟩ := h11
  obtain ⟨⟨x₃, y₃⟩, hu₃⟩ := h20; obtain ⟨⟨x₄, y₄⟩, hu₄⟩ := h21
  let R₁ := unitSquare (x₀ + 1) y₀
  let R₂ := unitSquare (x₀ + 3) y₀
  let R₃ := unitSquare (x₀ + 5) y₀
  let T := (R₁ ∩ M) ∪ (R₂ ∩ M) ∪ (R₃ ∩ M)
  have h12 : ∀ {u}, u ∈ vEdge (x₀ + 2) y₀ ∩ M → u ∈ T := fun h ↦ by
    obtain ⟨hE, hM'⟩ := Finset.mem_inter.mp h
    simp only [T, Finset.mem_union, Finset.mem_inter]
    rcases mem_vEdge.mp hE with rfl | rfl
    · left; left; refine ⟨?_, hM'⟩
      rw [show x₀ + 2 = (x₀ + 1) + 1 by ring]; exact mem_unitSquare.mpr (Or.inr (Or.inl rfl))
    · left; right; refine ⟨?_, hM'⟩
      rw [show x₀ + 2 + 1 = x₀ + 3 by ring]; exact mem_unitSquare.mpr (Or.inl rfl)
  have h12' : ∀ {u}, u ∈ vEdge (x₀ + 2) (y₀ + 1) ∩ M → u ∈ T := fun h ↦ by
    obtain ⟨hE, hM'⟩ := Finset.mem_inter.mp h
    simp only [T, Finset.mem_union, Finset.mem_inter]
    rcases mem_vEdge.mp hE with rfl | rfl
    · left; left; refine ⟨?_, hM'⟩
      rw [show x₀ + 2 = (x₀ + 1) + 1 by ring]
      exact mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl)))
    · left; right; refine ⟨?_, hM'⟩
      rw [show x₀ + 2 + 1 = x₀ + 3 by ring]
      exact mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have h34 : ∀ {u}, u ∈ vEdge (x₀ + 4) y₀ ∩ M → u ∈ T := fun h ↦ by
    obtain ⟨hE, hM'⟩ := Finset.mem_inter.mp h
    simp only [T, Finset.mem_union, Finset.mem_inter]
    rcases mem_vEdge.mp hE with rfl | rfl
    · left; right; refine ⟨?_, hM'⟩
      rw [show x₀ + 4 = (x₀ + 3) + 1 by ring]; exact mem_unitSquare.mpr (Or.inr (Or.inl rfl))
    · right; refine ⟨?_, hM'⟩
      rw [show x₀ + 4 + 1 = x₀ + 5 by ring]; exact mem_unitSquare.mpr (Or.inl rfl)
  have h34' : ∀ {u}, u ∈ vEdge (x₀ + 4) (y₀ + 1) ∩ M → u ∈ T := fun h ↦ by
    obtain ⟨hE, hM'⟩ := Finset.mem_inter.mp h
    simp only [T, Finset.mem_union, Finset.mem_inter]
    rcases mem_vEdge.mp hE with rfl | rfl
    · left; right; refine ⟨?_, hM'⟩
      rw [show x₀ + 4 = (x₀ + 3) + 1 by ring]
      exact mem_unitSquare.mpr (Or.inr (Or.inr (Or.inr rfl)))
    · right; refine ⟨?_, hM'⟩
      rw [show x₀ + 4 + 1 = x₀ + 5 by ring]
      exact mem_unitSquare.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hu₁T := h12 hu₁; have hu₂T := h12' hu₂
  have hu₃T := h34 hu₃; have hu₄T := h34' hu₄
  obtain ⟨hu₁E, _⟩ := Finset.mem_inter.mp hu₁; obtain ⟨hu₂E, _⟩ := Finset.mem_inter.mp hu₂
  obtain ⟨hu₃E, _⟩ := Finset.mem_inter.mp hu₃; obtain ⟨hu₄E, _⟩ := Finset.mem_inter.mp hu₄
  simp only [mem_vEdge, Prod.mk.injEq] at hu₁E hu₂E hu₃E hu₄E
  let U : Finset (ℤ × ℤ) := {(x₁, y₁), (x₂, y₂), (x₃, y₃), (x₄, y₄)}
  have hCardU : U.card = 4 := by
    dsimp only [U]; rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)
  have hSubUnion : U ⊆ T := fun v hv ↦ by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hLeSum : 4 ≤ (R₁ ∩ M).card + (R₂ ∩ M).card + (R₃ ∩ M).card := by
    rw [← hCardU]; exact (Finset.card_le_card hSubUnion).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  change 2 ≤ (R₁ ∩ M).card ∨ 2 ≤ (R₂ ∩ M).card ∨ 2 ≤ (R₃ ∩ M).card; omega

/-- In every $6$-square horizontal block $\{6t, \dots, 6t + 5\} \times \{y\}$ of
`squareGridGame R C` (with `6 * K + 1 ≤ R`), any transversal `M` of `s2GreenPairing R C` scores
at least $4$ of the $6$ squares at threshold $s = 2$. -/
lemma sixSquareBlock_score_ge_four {R C K t y : ℕ} (hKR : 6 * K + 1 ≤ R) (ht : t < K)
    (hy : y < C - 1) {M : Finset (ℤ × ℤ)} (hM : (s2GreenPairing R C).IsTransversal M) :
    4 ≤ ((Finset.range 6).filter (fun d ↦
      2 ≤ (unitSquare (6 * t + d : ℕ) y ∩ M).card)).card := by
  have hBlue (k : ℕ) (hk : 2 * k + 1 < R) : 2 ≤ (unitSquare (2 * k : ℕ) y ∩ M).card := by
    simpa [Nat.cast_mul] using blueSquare_good_of_s2GreenPairing hk hy hM
  have hB0 : 2 ≤ (unitSquare (6 * t + 0 : ℕ) y ∩ M).card := by
    simpa [show 6 * t + 0 = 2 * (3 * t) by omega] using hBlue (3 * t) (by omega)
  have hB2 : 2 ≤ (unitSquare (6 * t + 2 : ℕ) y ∩ M).card := by
    simpa [show 6 * t + 2 = 2 * (3 * t + 1) by omega] using hBlue (3 * t + 1) (by omega)
  have hB4 : 2 ≤ (unitSquare (6 * t + 4 : ℕ) y ∩ M).card := by
    simpa [show 6 * t + 4 = 2 * (3 * t + 2) by omega] using hBlue (3 * t + 2) (by omega)
  have hMemPair (m r : ℕ) (hm : m < R / 2) (hr : r < C) : (vEdge (2 * m) r ∩ M).Nonempty :=
    hM _ (mem_s2GreenPairs.mpr ⟨m, hm, r, hr, rfl⟩)
  have hRed : 2 ≤ (unitSquare (6 * t + 1 : ℕ) y ∩ M).card ∨
      2 ≤ (unitSquare (6 * t + 3 : ℕ) y ∩ M).card ∨
      2 ≤ (unitSquare (6 * t + 5 : ℕ) y ∩ M).card := by
    have hR := redTriple_score_ge_one (6 * t : ℤ) (y : ℤ)
      (by convert hMemPair (3 * t + 1) y (by omega) (by omega) using 2; rw [vEdge_inj]; omega)
      (by convert hMemPair (3 * t + 1) (y + 1) (by omega) (by omega) using 2; rw [vEdge_inj]; omega)
      (by convert hMemPair (3 * t + 2) y (by omega) (by omega) using 2; rw [vEdge_inj]; omega)
      (by convert hMemPair (3 * t + 2) (y + 1) (by omega) (by omega) using 2; rw [vEdge_inj]; omega)
    simpa [Nat.cast_add, Nat.cast_mul] using hR
  have hFour (r : ℕ) (hr : r < 6) (hrNe : r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 4)
      (hGoodR : 2 ≤ (unitSquare (6 * t + r : ℕ) y ∩ M).card) :
      4 ≤ ((Finset.range 6).filter (fun d ↦
        2 ≤ (unitSquare (6 * t + d : ℕ) y ∩ M).card)).card := by
    have hCard4 : ({0, 2, 4, r} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        (simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [← hCard4]
    refine Finset.card_le_card fun d hd ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨by omega, hB0⟩
    · exact ⟨by omega, hB2⟩
    · exact ⟨by omega, hB4⟩
    · exact ⟨hr, hGoodR⟩
  rcases hRed with hR1 | hR3 | hR5
  · exact hFour 1 (by omega) ⟨by omega, by omega, by omega⟩ hR1
  · exact hFour 3 (by omega) ⟨by omega, by omega, by omega⟩ hR3
  · exact hFour 5 (by omega) ⟨by omega, by omega, by omega⟩ hR5

private def blockSquareEmb (p : ℕ × ℕ) : ℕ ↪ Finset (ℤ × ℤ) where
  toFun d := unitSquare (6 * p.1 + d : ℕ) p.2
  inj' _ _ h := by have ⟨h1, _⟩ := unitSquare_inj.mp h; omega

@[simp]
private lemma blockSquareEmb_apply (p : ℕ × ℕ) (d : ℕ) :
    blockSquareEmb p d = unitSquare (6 * p.1 + d : ℕ) p.2 := by rfl

/-- Pairing score lower bound on $K$ horizontal $6$-square blocks inside `squareGridGame R C`
whenever `6 * K + 1 ≤ R`: $4 K (C - 1) \le \mathrm{SC}_2(G_{R, C}, 2)$. -/
theorem s2_pairing_blocks_le {R C K : ℕ} (hKR : 6 * K + 1 ≤ R) :
    4 * (K * (C - 1)) ≤ (squareGridGame R C).pairingScore 2 := by
  refine (squareGridGame R C).le_pairingScore_of_pairing 2 (s2GreenPairing R C) fun M _ hM ↦ ?_
  let f (p : ℕ × ℕ) : Finset (Finset (ℤ × ℤ)) :=
    ((Finset.range 6).filter (fun d ↦
      2 ≤ (unitSquare (6 * p.1 + d : ℕ) p.2 ∩ M).card)).map (blockSquareEmb p)
  let B := (Finset.range K ×ˢ Finset.range (C - 1)).biUnion f
  have hBSub : B ⊆ (squareGridGame R C).goodWinningSets 2 M := by
    intro e he
    simp only [B, f, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_map,
      Finset.mem_filter, blockSquareEmb_apply, Prod.exists] at he
    obtain ⟨t, y, ⟨ht, hy⟩, d, ⟨hd, hGood⟩, rfl⟩ := he
    exact PositionalGame.mem_goodWinningSets.mpr
      ⟨mem_squareGridWinningSets.mpr ⟨6 * t + d, by omega, y, hy, rfl⟩, hGood⟩
  have hBDisj : ((Finset.range K ×ˢ Finset.range (C - 1) : Finset (ℕ × ℕ)) :
      Set (ℕ × ℕ)).PairwiseDisjoint f := by
    intro ⟨t₁, y₁⟩ _ ⟨t₂, y₂⟩ _ hne
    change Disjoint (f (t₁, y₁)) (f (t₂, y₂)); rw [Finset.disjoint_left]; intro e he₁ he₂
    simp only [f, Finset.mem_map, Finset.mem_filter, Finset.mem_range,
      blockSquareEmb_apply] at he₁ he₂
    obtain ⟨d₁, ⟨hd₁, _⟩, rfl⟩ := he₁; obtain ⟨d₂, ⟨hd₂, _⟩, hEq⟩ := he₂
    have ⟨hx, hy⟩ := unitSquare_inj.mp hEq; apply hne; ext <;> omega
  refine le_trans ?_ (Finset.card_le_card hBSub)
  rw [Finset.card_biUnion hBDisj]
  have hTerm : ∀ p ∈ Finset.range K ×ˢ Finset.range (C - 1), 4 ≤ (f p).card := by
    rintro ⟨t, y⟩ hp; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    dsimp only [f]; rw [Finset.card_map]; exact sixSquareBlock_score_ge_four hKR hp.1 hp.2 hM
  refine le_trans ?_ (Finset.sum_le_sum hTerm); simp [Nat.mul_assoc, Nat.mul_comm]

/-- **Theorem 7**: on the square grid $G_{6K + 1, C}$ of
$n = 6K(C - 1)$ unit squares, Maker's green pairing strategy guarantees at least $4K(C - 1) =
2n/3$ squares at threshold $s = 2$:
$2 \cdot |\mathcal{F}| \le 3 \cdot \mathrm{SC}_2(G_{6K + 1, C}, 2)$. -/
theorem thm_square_s2 (K C : ℕ) :
    2 * (squareGridGame (6 * K + 1) C).numWinningSets ≤
      3 * (squareGridGame (6 * K + 1) C).pairingScore 2 := by
  have hNum : (squareGridGame (6 * K + 1) C).numWinningSets = 6 * (K * (C - 1)) := by
    rw [squareGridGame_numWinningSets, Nat.add_sub_cancel, Nat.mul_assoc]
  have hLow := s2_pairing_blocks_le (R := 6 * K + 1) (C := C) (K := K) le_rfl
  omega

/-- General-dimension **Theorem 7**: on any finite planar square grid
$G_{R, C}$, Maker's green pairing guarantees $\mathrm{SC}_2(G_{R, C}, 2) \ge 2n / 3 - O(C)$,
precisely $2 \cdot |\mathcal{F}| \le 3 \cdot \mathrm{SC}_2(G_{R, C}, 2) + 10 \cdot (C - 1)$, and
by exact duality $3 \cdot \mathrm{SC}(G_{R, C}, 3) \le |\mathcal{F}| + 10 \cdot (C - 1)$. -/
theorem thm_square_s2_general (R C : ℕ) :
    2 * (squareGridGame R C).numWinningSets ≤
      3 * (squareGridGame R C).pairingScore 2 + 10 * (C - 1) ∧
      3 * (squareGridGame R C).score 3 ≤
        (squareGridGame R C).numWinningSets + 10 * (C - 1) := by
  have hMain : 2 * (squareGridGame R C).numWinningSets ≤
      3 * (squareGridGame R C).pairingScore 2 + 10 * (C - 1) := by
    rcases eq_or_ne R 0 with rfl | hR
    · simp
    · let K := (R - 1) / 6
      have hKR : 6 * K + 1 ≤ R := by dsimp [K]; omega
      have hNumLe : (squareGridGame R C).numWinningSets ≤ 6 * (K * (C - 1)) + 5 * (C - 1) := by
        rw [squareGridGame_numWinningSets]
        have hRem : R - 1 ≤ 6 * K + 5 := by dsimp [K]; omega
        calc (R - 1) * (C - 1) ≤ (6 * K + 5) * (C - 1) := Nat.mul_le_mul_right _ hRem
          _ = 6 * (K * (C - 1)) + 5 * (C - 1) := by rw [Nat.add_mul, Nat.mul_assoc]
      have hLow := s2_pairing_blocks_le hKR (C := C)
      omega
  have hDual := (squareGridGame R C).obs_one_exact_duality
    (squareGridGame_isUniform R C) (s := 3) (by omega)
  have hPair := (squareGridGame R C).pairingScore_le_scoreBreakerFirst 2
  rw [show 4 + 1 - 3 = 2 by omega] at hDual
  exact ⟨hMain, by omega⟩

/-- Corollary of Theorem 7 for the general Maker-first score:
$2 \cdot |\mathcal{F}| \le 3 \cdot \mathrm{SC}(G_{6K + 1, C}, 2)$. -/
theorem thm_square_s2_score (K C : ℕ) :
    2 * (squareGridGame (6 * K + 1) C).numWinningSets ≤
      3 * (squareGridGame (6 * K + 1) C).score 2 :=
  (thm_square_s2 K C).trans
    (Nat.mul_le_mul_left 3 ((squareGridGame (6 * K + 1) C).obs_two_pairingScore_le 2))

/-- **Section 4.3 Dual Upper Bound (`s = 3`, line 497)**: combining Theorem 7
($\mathrm{SC}_2(\mathcal{G}_\square, 2) \ge 2n/3$) with Observation 1 duality ($k = 4, s = 3$)
yields $\mathrm{SC}(\mathcal{G}_\square, 3) \le n/3$, i.e.,
$3 \cdot \mathrm{SC}(G_{6K + 1, C}, 3) \le |\mathcal{F}|$. -/
theorem cor_square_s3_upper (K C : ℕ) :
    3 * (squareGridGame (6 * K + 1) C).score 3 ≤
      (squareGridGame (6 * K + 1) C).numWinningSets := by
  have hDual : (squareGridGame (6 * K + 1) C).score 3 +
      (squareGridGame (6 * K + 1) C).scoreBreakerFirst 2 =
      (squareGridGame (6 * K + 1) C).numWinningSets :=
    (squareGridGame (6 * K + 1) C).obs_one_exact_duality
      (squareGridGame_isUniform (6 * K + 1) C) (s := 3) (by omega)
  have hPair := (squareGridGame (6 * K + 1) C).pairingScore_le_scoreBreakerFirst 2
  have hThm7 := thm_square_s2 K C; omega

/-! ### 4. Toroidal Square Grid (`toroidalSquareGridGame`), Table 2, Obs 6 & Thm 7 -/

lemma sqZModIntCastNeZero {N : ℕ} {d : ℤ} (hd0 : d ≠ 0) (hd : d.natAbs < N) :
    (d : ZMod N) ≠ 0 := by
  intro h
  have hdvd : (N : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d N).mp h
  have hLe : N ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) (Int.natCast_dvd.mp hdvd)
  omega

lemma sqZModAddIntNe {N : ℕ} {x : ZMod N} {a b : ℤ} (hab : a ≠ b)
    (hLt : (a - b).natAbs < N) : x + (a : ZMod N) ≠ x + (b : ZMod N) := by
  intro h
  have hDiff : (x + (a : ZMod N)) - (x + (b : ZMod N)) = ((a - b : ℤ) : ZMod N) := by
    push_cast; ring
  rw [h, sub_self] at hDiff
  exact sqZModIntCastNeZero (sub_ne_zero.mpr hab) hLt hDiff.symm

/-- Toroidal unit square at `(x, y) : ZMod R × ZMod C`. -/
def torusSquare (R C : ℕ) (x : ZMod R) (y : ZMod C) : Finset (ZMod R × ZMod C) :=
  {(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)}

/-- Board of the toroidal $R \times C$ square grid on `ZMod R × ZMod C`. -/
def torusSqBoard (R C : ℕ) : Finset (ZMod R × ZMod C) :=
  (Finset.range R ×ˢ Finset.range C).image (fun p : ℕ × ℕ ↦ ((p.1 : ZMod R), (p.2 : ZMod C)))

private lemma torusSqCast_injOn (R C : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ ↦ ((p.1 : ZMod R), (p.2 : ZMod C)))
      (Finset.range R ×ˢ Finset.range C : Finset (ℕ × ℕ)) := by
  have inj1 : ∀ N a, a ∈ Finset.range N → ∀ b ∈ Finset.range N, (a : ZMod N) = b → a = b := by
    intro N a ha b hb h; rw [Finset.mem_range] at ha hb
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hEq
  rw [Finset.mem_coe, Finset.mem_product] at h1 h2; rw [Prod.mk.injEq] at hEq
  exact Prod.ext (inj1 R a₁ h1.1 a₂ h2.1 hEq.1) (inj1 C b₁ h1.2 b₂ h2.2 hEq.2)

/-- Every vertex of `ZMod R × ZMod C` belongs to `torusSqBoard R C` for `0 < R, 0 < C`. -/
lemma mem_torusSqBoard {R C : ℕ} (hR : 0 < R) (hC : 0 < C) (v : ZMod R × ZMod C) :
    v ∈ torusSqBoard R C := by
  have : NeZero R := ⟨Nat.ne_of_gt hR⟩; have : NeZero C := ⟨Nat.ne_of_gt hC⟩
  rw [torusSqBoard, Finset.mem_image]
  exact ⟨(v.1.val, v.2.val), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (ZMod.val_lt _), Finset.mem_range.mpr (ZMod.val_lt _)⟩,
    by ext <;> simp⟩

/-- Cardinality of `torusSqBoard R C` is $R \cdot C$. -/
@[simp] lemma card_torusSqBoard (R C : ℕ) : (torusSqBoard R C).card = R * C := by
  rw [torusSqBoard, Finset.card_image_of_injOn (torusSqCast_injOn R C),
    Finset.card_product, Finset.card_range, Finset.card_range]

/-- Every `torusSquare R C x y` has cardinality $4$ when $R, C \ge 2$. -/
lemma card_torusSquare {R C : ℕ} (hR : 2 ≤ R) (hC : 2 ≤ C) (x : ZMod R) (y : ZMod C) :
    (torusSquare R C x y).card = 4 := by
  have h1x : (1 : ZMod R) ≠ 0 := by
    simpa using sqZModIntCastNeZero (N := R) (d := 1) (by omega) (by omega)
  have h1y : (1 : ZMod C) ≠ 0 := by
    simpa using sqZModIntCastNeZero (N := C) (d := 1) (by omega) (by omega)
  rw [torusSquare, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_pair] <;> simp [h1x, h1y]

private lemma zmod_sq_pair_eq_pair_iff {N : ℕ} (hN : 3 ≤ N) (a b : ZMod N) :
    ({a, a + 1} : Finset (ZMod N)) = {b, b + 1} ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h1 : a ∈ ({b, b + 1} : Finset (ZMod N)) := h ▸ Finset.mem_insert_self a {a + 1}
  have h2 : a + 1 ∈ ({b, b + 1} : Finset (ZMod N)) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (a + 1))
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl
  · rfl
  · exfalso; rcases h2 with h2 | h2
    · exact sqZModAddIntNe (N := N) (x := b) (a := 2) (b := 0) (by omega) (by omega)
        (by push_cast; rw [show b + (2 : ZMod N) = (b + 1) + 1 by ring, h2]; ring)
    · exact sqZModAddIntNe (N := N) (x := b) (a := 2) (b := 1) (by omega) (by omega)
        (by push_cast; rw [show b + (2 : ZMod N) = (b + 1) + 1 by ring, h2])

/-- Injectivity of `torusSquare R C` for $R, C \ge 3$. -/
lemma torusSquare_inj {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C)
    {x₁ x₂ : ZMod R} {y₁ y₂ : ZMod C} :
    torusSquare R C x₁ y₁ = torusSquare R C x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩
  have hf : ∀ x y, (torusSquare R C x y).image Prod.fst = {x, x + 1} := fun x y ↦ by
    ext; simp [torusSquare]
  have hs : ∀ x y, (torusSquare R C x y).image Prod.snd = {y, y + 1} := fun x y ↦ by
    ext; simp [torusSquare]
  have hfEq := congrArg (Finset.image Prod.fst) h
  have hsEq := congrArg (Finset.image Prod.snd) h
  rw [hf, hf, zmod_sq_pair_eq_pair_iff hR] at hfEq
  rw [hs, hs, zmod_sq_pair_eq_pair_iff hC] at hsEq; exact ⟨hfEq, hsEq⟩

/-- The toroidal $R \times C$ square-grid positional game on `ZMod R × ZMod C` ($k = 4$,
$4$-regular, $R C$ winning squares, maximum codegree $2$ for $R, C \ge 3$). -/
def toroidalSquareGridGame (R C : ℕ) : PositionalGame (ZMod R × ZMod C) where
  board := torusSqBoard R C
  winningSets := (torusSqBoard R C).image (fun p ↦ torusSquare R C p.1 p.2)
  winningSets_subset_board := by
    intro e he v _
    rcases eq_or_ne R 0 with rfl | hR
    · simp [torusSqBoard] at he
    · rcases eq_or_ne C 0 with rfl | hC
      · simp [torusSqBoard] at he
      · exact mem_torusSqBoard (Nat.pos_of_ne_zero hR) (Nat.pos_of_ne_zero hC) v

lemma torusSquare_mem_winningSets {R C : ℕ} (hR : 0 < R) (hC : 0 < C)
    (x : ZMod R) (y : ZMod C) :
    torusSquare R C x y ∈ (toroidalSquareGridGame R C).winningSets :=
  Finset.mem_image.mpr ⟨(x, y), mem_torusSqBoard hR hC (x, y), rfl⟩

/-- `toroidalSquareGridGame R C` is $4$-uniform for $R, C \ge 2$. -/
theorem toroidalSquareGridGame_isUniform {R C : ℕ} (hR : 2 ≤ R) (hC : 2 ≤ C) :
    (toroidalSquareGridGame R C).IsUniform 4 := by
  intro e he; obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp he; exact card_torusSquare hR hC x y

/-- `toroidalSquareGridGame R C` has $n = R \cdot C$ winning squares for $R, C \ge 3$. -/
@[simp] theorem toroidalSquareGridGame_numWinningSets {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalSquareGridGame R C).numWinningSets = R * C := by
  rw [PositionalGame.numWinningSets_def, toroidalSquareGridGame, Finset.card_image_of_injective _
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using (torusSquare_inj hR hC).mp h), card_torusSqBoard]

private lemma incWinningSets_toroidalSquare_eq {R C : ℕ} (hR : 0 < R) (hC : 0 < C)
    (u : ZMod R) (v : ZMod C) :
    (toroidalSquareGridGame R C).incWinningSets (u, v) =
      {torusSquare R C u v, torusSquare R C (u - 1) v,
       torusSquare R C u (v - 1), torusSquare R C (u - 1) (v - 1)} := by
  ext e; rw [PositionalGame.mem_incWinningSets]; constructor
  · rintro ⟨he, huv⟩
    obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp he
    simp only [torusSquare, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, h2⟩ | ⟨h1, h2⟩
    · simp
    · rw [eq_sub_of_add_eq h1.symm]; simp
    · rw [eq_sub_of_add_eq h2.symm]; simp
    · rw [eq_sub_of_add_eq h1.symm, eq_sub_of_add_eq h2.symm]; simp
  · intro he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      exact ⟨torusSquare_mem_winningSets hR hC _ _, by simp [torusSquare]⟩

/-- `toroidalSquareGridGame R C` is $4$-regular for $R, C \ge 3$. -/
theorem toroidalSquareGridGame_isRegular {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalSquareGridGame R C).IsRegular 4 := by
  intro ⟨u, v⟩ _
  rw [PositionalGame.degree_def, incWinningSets_toroidalSquare_eq (by omega) (by omega) u v]
  have hux : u ≠ u - 1 := by
    simpa [sub_eq_add_neg] using
      sqZModAddIntNe (N := R) (x := u) (a := 0) (b := -1) (by omega) (by omega)
  have hvy : v ≠ v - 1 := by
    simpa [sub_eq_add_neg] using
      sqZModAddIntNe (N := C) (x := v) (a := 0) (b := -1) (by omega) (by omega)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton] <;>
    simp [torusSquare_inj hR hC, hux, hux.symm, hvy]

private lemma zmod_add_one_ne_self {N : ℕ} (hN : 2 ≤ N) (a : ZMod N) : a + 1 ≠ a := fun h ↦
  sqZModIntCastNeZero (N := N) (d := 1) (by omega) (by omega)
    (by simpa using congrArg (· - a) h)

private lemma zmod_add_one_ne_sub_one {N : ℕ} (hN : 3 ≤ N) (a : ZMod N) : a + 1 ≠ a - 1 :=
  fun h ↦ sqZModIntCastNeZero (N := N) (d := 2) (by omega) (by omega) (by
    have h' := congrArg (· - (a - 1)) h
    have h2 : (a + 1) - (a - 1) = ((2 : ℤ) : ZMod N) := by push_cast; ring
    rw [← h2, h', sub_self])

private lemma mem_torusSquare {R C : ℕ} {a x : ZMod R} {b y : ZMod C} :
    (a, b) ∈ torusSquare R C x y ↔ (a = x ∨ a = x + 1) ∧ (b = y ∨ b = y + 1) := by
  simp only [torusSquare, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; tauto

private lemma torusSquare_notMem_of_fst {R C : ℕ} {u x : ZMod R} {v y : ZMod C}
    (h1 : u ≠ x) (h2 : u ≠ x + 1) : (u, v) ∉ torusSquare R C x y := by
  rw [mem_torusSquare]; rintro ⟨h | h, _⟩
  · exact h1 h
  · exact h2 h

private lemma torusSquare_notMem_of_snd {R C : ℕ} {u x : ZMod R} {v y : ZMod C}
    (h1 : v ≠ y) (h2 : v ≠ y + 1) : (u, v) ∉ torusSquare R C x y := by
  rw [mem_torusSquare]; rintro ⟨_, h | h⟩
  · exact h1 h
  · exact h2 h

/-- `toroidalSquareGridGame R C` has maximum codegree at most $2$ (`HasMaxCodegree 2`) for
$R, C \ge 3$. -/
theorem toroidalSquareGridGame_hasMaxCodegree {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalSquareGridGame R C).HasMaxCodegree 2 := by
  intro ⟨u, v⟩ _ ⟨u', v'⟩ _ hNe
  rw [PositionalGame.codegree_def, PositionalGame.pairWinningSets_def]
  let S : Finset (Finset (ZMod R × ZMod C)) :=
    {torusSquare R C u v, torusSquare R C (u - 1) v,
     torusSquare R C u (v - 1), torusSquare R C (u - 1) (v - 1)}
  have hInc : (toroidalSquareGridGame R C).winningSets.filter
      (fun e ↦ (u, v) ∈ e ∧ (u', v') ∈ e) = S.filter (fun e ↦ (u', v') ∈ e) := by
    ext e; simp only [Finset.mem_filter, S]
    have hI := Finset.ext_iff.mp (incWinningSets_toroidalSquare_eq (by omega) (by omega) u v) e
    rw [PositionalGame.mem_incWinningSets] at hI
    tauto
  rw [hInc]
  have hx1 := zmod_add_one_ne_self (by omega : 2 ≤ R)
  have hx2 := zmod_add_one_ne_sub_one hR
  have hy1 := zmod_add_one_ne_self (by omega : 2 ≤ C)
  have hy2 := zmod_add_one_ne_sub_one hC
  have hSub2 : ∀ a₁ b₁ a₂ b₂,
      S.filter (fun e ↦ (u', v') ∈ e) ⊆ {torusSquare R C a₁ b₁, torusSquare R C a₂ b₂} →
      (S.filter (fun e ↦ (u', v') ∈ e)).card ≤ 2 :=
    fun _ _ _ _ hS ↦ (Finset.card_le_card hS).trans Finset.card_le_two
  have hV_not_m1 : v' = v + 1 → ∀ e ∈ ({torusSquare R C u (v - 1),
      torusSquare R C (u - 1) (v - 1)} : Finset (Finset (ZMod R × ZMod C))),
      (u', v') ∉ e := fun hvP e he ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> exact torusSquare_notMem_of_snd
      (hvP ▸ (hy2 v)) (by simpa [sub_add_cancel, hvP] using (hy1 v).symm)
  by_cases hu0 : u' = u
  · have hvNe : v' ≠ v := fun h ↦ hNe (Prod.ext hu0.symm h.symm)
    by_cases hvP : v' = v + 1
    · refine hSub2 u v (u - 1) v fun e he ↦ ?_
      obtain ⟨heS, heMem⟩ := Finset.mem_filter.mp he
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS ⊢
      rcases heS with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd heMem (hV_not_m1 hvP _ (Finset.mem_insert_self _ _))
      · exact absurd heMem
          (hV_not_m1 hvP _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · by_cases hvM : v' = v - 1
      · refine hSub2 u (v - 1) (u - 1) (v - 1) fun e he ↦ ?_
        obtain ⟨heS, heMem⟩ := Finset.mem_filter.mp he
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS ⊢
        rcases heS with rfl | rfl | rfl | rfl
        · exact absurd heMem (torusSquare_notMem_of_snd hvNe (hvM ▸ (hy2 v).symm))
        · exact absurd heMem (torusSquare_notMem_of_snd hvNe (hvM ▸ (hy2 v).symm))
        · exact Or.inl rfl
        · exact Or.inr rfl
      · have hEmp : S.filter (fun e ↦ (u', v') ∈ e) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro e he
          obtain ⟨heS, heMem⟩ := Finset.mem_filter.mp he
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS
          rcases heS with rfl | rfl | rfl | rfl
          · exact torusSquare_notMem_of_snd hvNe hvP heMem
          · exact torusSquare_notMem_of_snd hvNe hvP heMem
          · exact torusSquare_notMem_of_snd hvM (by simpa [sub_add_cancel] using hvNe) heMem
          · exact torusSquare_notMem_of_snd hvM (by simpa [sub_add_cancel] using hvNe) heMem
        rw [hEmp, Finset.card_empty]; omega
  · by_cases huP : u' = u + 1
    · refine hSub2 u v u (v - 1) fun e he ↦ ?_
      obtain ⟨heS, heMem⟩ := Finset.mem_filter.mp he
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS ⊢
      rcases heS with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd heMem (torusSquare_notMem_of_fst (huP ▸ hx2 u)
          (by simpa [sub_add_cancel, huP] using (hx1 u).symm))
      · exact Or.inr rfl
      · exact absurd heMem (torusSquare_notMem_of_fst (huP ▸ hx2 u)
          (by simpa [sub_add_cancel, huP] using (hx1 u).symm))
    · by_cases huM : u' = u - 1
      · refine hSub2 (u - 1) v (u - 1) (v - 1) fun e he ↦ ?_
        obtain ⟨heS, heMem⟩ := Finset.mem_filter.mp he
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS ⊢
        rcases heS with rfl | rfl | rfl | rfl
        · exact absurd heMem (torusSquare_notMem_of_fst hu0 (huM ▸ (hx2 u).symm))
        · exact Or.inl rfl
        · exact absurd heMem (torusSquare_notMem_of_fst hu0 (huM ▸ (hx2 u).symm))
        · exact Or.inr rfl
      · have hEmp : S.filter (fun e ↦ (u', v') ∈ e) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro e he
          obtain ⟨heS, heMem⟩ := Finset.mem_filter.mp he
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at heS
          rcases heS with rfl | rfl | rfl | rfl
          · exact torusSquare_notMem_of_fst hu0 huP heMem
          · exact torusSquare_notMem_of_fst huM (by simpa [sub_add_cancel] using hu0) heMem
          · exact torusSquare_notMem_of_fst hu0 huP heMem
          · exact torusSquare_notMem_of_fst huM (by simpa [sub_add_cancel] using hu0) heMem
        rw [hEmp, Finset.card_empty]; omega

/-- **Table 2 Instantiation on Toroidal Square Grid**:
for $R, C \ge 3$, `toroidalSquareGridGame R C` satisfies the exact $(k, \ell, q) = (4, 4, 2)$
upper bounds for $s \in \{1, 2, 3, 4\}$. -/
theorem toroidalSquareGridGame_table2 {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    ((toroidalSquareGridGame R C).pairingScore 1 : ℝ) ≤
      1 * ((toroidalSquareGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalSquareGridGame R C).pairingScore 2 : ℝ) ≤
      (27 / 32 : ℝ) * ((toroidalSquareGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalSquareGridGame R C).pairingScore 3 : ℝ) ≤
      (5 / 16 : ℝ) * ((toroidalSquareGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalSquareGridGame R C).pairingScore 4 : ℝ) ≤
      (1 / 16 : ℝ) * ((toroidalSquareGridGame R C).numWinningSets : ℝ) :=
  have hU := toroidalSquareGridGame_isUniform (by omega : 2 ≤ R) (by omega : 2 ≤ C)
  have hReg := toroidalSquareGridGame_isRegular hR hC
  have hCod := toroidalSquareGridGame_hasMaxCodegree hR hC
  ⟨(toroidalSquareGridGame R C).table2_square_s1 hU hReg hCod,
   (toroidalSquareGridGame R C).table2_square_s2 hU hReg hCod,
   (toroidalSquareGridGame R C).table2_square_s3 hU hReg hCod,
   (toroidalSquareGridGame R C).table2_square_s4 hU hReg hCod⟩

private def torusPairOfInv {V : Type*} [DecidableEq V] (B : Finset V) (f : V → V)
    (hClosed : ∀ v ∈ B, f v ∈ B) (hInv : ∀ v ∈ B, f (f v) = v) (hNe : ∀ v ∈ B, f v ≠ v) :
    Pairing B where
  pairs := B.image (fun v ↦ ({v, f v} : Finset V))
  subset_board p hp x hx := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hv
    · rw [Finset.mem_singleton.mp hx']; exact hClosed v hv
  card_eq_two p hp := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp; exact Finset.card_pair (hNe v hv).symm
  pairwiseDisjoint p hp q hq hpq := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    have hEq : ∀ w ∈ B, ∀ z ∈ ({w, f w} : Finset V), ({w, f w} : Finset V) = {z, f z} := by
      intro w hw z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · rfl
      · rw [Finset.mem_singleton.mp hz', hInv w hw, Finset.pair_comm]
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro z hzu hzv
    exact hpq ((hEq u hu z hzu).trans (hEq v hv z hzv).symm)

private lemma torusZModFlipEven_invol {N : ℕ} (hEven : 2 ∣ N) (x : ZMod N) :
    (fun y ↦ if ZMod.castHom hEven (ZMod 2) y = 0 then y + 1 else y - 1)
      (if ZMod.castHom hEven (ZMod 2) x = 0 then x + 1 else x - 1) = x := by
  have hCases : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  dsimp only []
  by_cases h : ZMod.castHom hEven (ZMod 2) x = 0
  · have hNe : ZMod.castHom hEven (ZMod 2) (x + 1) ≠ 0 := by
      rw [map_add, h, map_one, zero_add]; decide
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h'),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' hNe)]; ring
  · have h0 : ZMod.castHom hEven (ZMod 2) (x - 1) = 0 := by
      rw [map_sub, hCases _ h, map_one, sub_self]
    rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h),
      ite_eq_left_iff.mpr (fun h' ↦ absurd h0 h')]; ring

/-- **Toroidal Observation 6**: on
`toroidalSquareGridGame (2 * A) (2 * B)` ($A, B \ge 2$), $\mathrm{SC} = \mathrm{SC}_2 = n$ at
$s = 1$ and $0$ at $s = 4$. -/
theorem toroidal_obs_square_s14 {A B : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B) :
    (toroidalSquareGridGame (2 * A) (2 * B)).score 1 =
      (toroidalSquareGridGame (2 * A) (2 * B)).numWinningSets ∧
    (toroidalSquareGridGame (2 * A) (2 * B)).pairingScore 1 =
      (toroidalSquareGridGame (2 * A) (2 * B)).numWinningSets ∧
    (toroidalSquareGridGame (2 * A) (2 * B)).score 4 = 0 ∧
    (toroidalSquareGridGame (2 * A) (2 * B)).pairingScore 4 = 0 := by
  let R := 2 * A; let C := 2 * B
  let hEvenR : 2 ∣ R := ⟨A, rfl⟩; let hEvenC : 2 ∣ C := ⟨B, rfl⟩
  let hCast := fun p : ZMod R × ZMod C ↦
    ZMod.castHom hEvenR (ZMod 2) p.1 + ZMod.castHom hEvenC (ZMod 2) p.2
  let f : ZMod R × ZMod C → ZMod R × ZMod C := fun p ↦
    if hCast p = 0 then (p.1 + 1, p.2) else (p.1 - 1, p.2)
  have hOneR : (1 : ZMod R) ≠ 0 := by
    simpa using sqZModIntCastNeZero (N := R) (d := 1) (by omega) (by omega)
  have hCases : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  have hInv : ∀ p ∈ (toroidalSquareGridGame R C).board, f (f p) = p := fun ⟨x, y⟩ _ ↦ by
    dsimp only [f]
    by_cases h : hCast (x, y) = 0
    · have hNe : hCast (x + 1, y) ≠ 0 := by
        have hEq : hCast (x + 1, y) = hCast (x, y) + 1 := by
          dsimp only [hCast]; rw [map_add, map_one]; ring
        rw [hEq, h, zero_add]; decide
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h']
      dsimp only []
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hNe, Prod.mk.injEq]
      exact ⟨by ring, rfl⟩
    · have h0 : hCast (x - 1, y) = 0 := by
        have hEq : hCast (x - 1, y) = hCast (x, y) - 1 := by
          dsimp only [hCast]; rw [map_sub, map_one]; ring
        rw [hEq, hCases _ h, sub_self]
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      dsimp only []
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd h0 h', Prod.mk.injEq]
      exact ⟨by ring, rfl⟩
  have hNe : ∀ p ∈ (toroidalSquareGridGame R C).board, f p ≠ p := fun ⟨x, y⟩ _ ↦ by
    dsimp only [f]; split_ifs <;> intro hEq
    · have hx := (Prod.mk.injEq _ _ _ _ ▸ hEq).1
      exact hOneR (by have h := congrArg (· - x) hx; simpa using h)
    · have hx := (Prod.mk.injEq _ _ _ _ ▸ hEq).1
      exact hOneR (by have h := congrArg (x - ·) hx; simpa using h)
  let P := torusPairOfInv (toroidalSquareGridGame R C).board f
    (fun p _ ↦ mem_torusSqBoard (by omega) (by omega) (f p)) hInv hNe
  have hCov : ∀ e ∈ (toroidalSquareGridGame R C).winningSets,
      1 ≤ (P.pairs.filter (· ⊆ e)).card := by
    intro e he; obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.one_le_card]
    by_cases h0 : hCast (x, y) = 0
    · refine ⟨{(x, y), (x + 1, y)}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_image.mpr ⟨(x, y), mem_torusSqBoard (by omega) (by omega) _, ?_⟩
        simp [f, h0]
      · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp [torusSquare]
        · rw [Finset.mem_singleton.mp hv']; simp [torusSquare]
    · have h01 : hCast (x, y + 1) = 0 := by
        have hEq : hCast (x, y + 1) = hCast (x, y) + 1 := by
          dsimp only [hCast]; rw [map_add, map_one]; ring
        rw [hEq, hCases _ h0]; decide
      refine ⟨{(x, y + 1), (x + 1, y + 1)}, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · refine Finset.mem_image.mpr ⟨(x, y + 1), mem_torusSqBoard (by omega) (by omega) _, ?_⟩
        simp [f, h01]
      · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
        · simp [torusSquare]
        · rw [Finset.mem_singleton.mp hv']; simp [torusSquare]
  have h1 := (toroidalSquareGridGame R C).pairingScore_eq_numWinningSets_of_pairs_subset
    P (r := 1) (s := 1) le_rfl hCov
  have h4 := (toroidalSquareGridGame R C).score_eq_zero_of_pairs_subset
    (toroidalSquareGridGame_isUniform (by omega) (by omega))
    P (r := 1) (s := 4) le_rfl le_rfl hCov
  exact ⟨h1.2, h1.1, h4.1, h4.2⟩

/-- **Toroidal Theorem 7**: on `toroidalSquareGridGame (6 * A) C`
($1 \le A, 3 \le C$) of $n = 6 A C$ unit squares, Maker's green pairing guarantees
$2 n \le 3 \cdot \mathrm{SC}_2$, $2 n \le 3 \cdot \mathrm{SC}$, and dual
$3 \cdot \mathrm{SC}(\mathcal{G}, 3) \le n$ with zero boundary error. -/
theorem toroidal_thm_square_s2 {A C : ℕ} (hA : 1 ≤ A) (hC : 3 ≤ C) :
    2 * (toroidalSquareGridGame (6 * A) C).numWinningSets ≤
      3 * (toroidalSquareGridGame (6 * A) C).pairingScore 2 ∧
    2 * (toroidalSquareGridGame (6 * A) C).numWinningSets ≤
      3 * (toroidalSquareGridGame (6 * A) C).score 2 ∧
    3 * (toroidalSquareGridGame (6 * A) C).score 3 ≤
      (toroidalSquareGridGame (6 * A) C).numWinningSets := by
  have hEvenR : 2 ∣ 6 * A := ⟨3 * A, by ring⟩
  let flipX : ZMod (6 * A) → ZMod (6 * A) := fun x ↦
    if ZMod.castHom hEvenR (ZMod 2) x = 0 then x + 1 else x - 1
  let f : ZMod (6 * A) × ZMod C → ZMod (6 * A) × ZMod C := fun p ↦ (flipX p.1, p.2)
  have hOneR : (1 : ZMod (6 * A)) ≠ 0 := by
    simpa using sqZModIntCastNeZero (N := 6 * A) (d := 1) (by omega) (by omega)
  have hInv : ∀ p ∈ (toroidalSquareGridGame (6 * A) C).board, f (f p) = p := fun ⟨x, y⟩ _ ↦
    Prod.ext (torusZModFlipEven_invol hEvenR x) rfl
  have hNe : ∀ p ∈ (toroidalSquareGridGame (6 * A) C).board, f p ≠ p := fun ⟨x, y⟩ _ ↦ by
    dsimp only [f, flipX]; split_ifs <;> intro hEq
    · have hx := (Prod.mk.injEq _ _ _ _ ▸ hEq).1
      exact hOneR (by have h := congrArg (· - x) hx; simpa using h)
    · have hx := (Prod.mk.injEq _ _ _ _ ▸ hEq).1
      exact hOneR (by have h := congrArg (x - ·) hx; simpa using h)
  let P := torusPairOfInv (toroidalSquareGridGame (6 * A) C).board f
    (fun p _ ↦ mem_torusSqBoard (by omega) (by omega) (f p)) hInv hNe
  have hFlip2m : ∀ t : ℕ, ZMod.castHom hEvenR (ZMod 2) ((2 * t : ℕ) : ZMod (6 * A)) = 0 :=
    fun t ↦ by
      rw [Nat.cast_mul, map_mul]
      have h2z : ZMod.castHom hEvenR (ZMod 2) (2 : ℕ) = 0 := by
        rw [Nat.cast_ofNat, map_ofNat]; decide
      rw [h2z, zero_mul]
  have hLow : 4 * (A * C) ≤ (toroidalSquareGridGame (6 * A) C).pairingScore 2 := by
    refine (toroidalSquareGridGame (6 * A) C).le_pairingScore_of_pairing 2 P fun M _ hM ↦ ?_
    have hHitEdge : ∀ (m y : ℕ),
        ({(((2 * m : ℕ) : ZMod (6 * A)), (y : ZMod C)),
          (((2 * m : ℕ) : ZMod (6 * A)) + 1, (y : ZMod C))} : Finset (ZMod (6 * A) × ZMod C)) ∩
            M |>.Nonempty := fun m y ↦ by
      refine hM _ (Finset.mem_image.mpr ⟨(((2 * m : ℕ) : ZMod (6 * A)), (y : ZMod C)),
        mem_torusSqBoard (by omega) (by omega) _, ?_⟩)
      dsimp only [f, flipX]; rw [hFlip2m m]; simp
    have hBlock : ∀ t < A, ∀ y < C,
        4 ≤ ((Finset.range 6).filter (fun d ↦
          2 ≤ (torusSquare (6 * A) C ((6 * t + d : ℕ) : ZMod (6 * A))
            (y : ZMod C) ∩ M).card)).card := by
      intro t _ y _
      have hBlue : ∀ k : ℕ,
          2 ≤ (torusSquare (6 * A) C ((2 * k : ℕ) : ZMod (6 * A)) (y : ZMod C) ∩ M).card :=
        fun k ↦ by
          obtain ⟨u₀, hu₀⟩ := hHitEdge k y; obtain ⟨u₁, hu₁⟩ := hHitEdge k (y + 1)
          obtain ⟨hu₀P, hu₀M⟩ := Finset.mem_inter.mp hu₀
          obtain ⟨hu₁P, hu₁M⟩ := Finset.mem_inter.mp hu₁
          have h1y := zmod_add_one_ne_self (by omega : 2 ≤ C) (y : ZMod C)
          have hNeU : u₀ ≠ u₁ := fun hEq ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀P hu₁P
            have hy0 : u₀.2 = (y : ZMod C) := by rcases hu₀P with rfl | rfl <;> rfl
            have hy1 : u₁.2 = ((y + 1 : ℕ) : ZMod C) := by rcases hu₁P with rfl | rfl <;> rfl
            have hEqY := hy0.symm.trans ((congrArg Prod.snd hEq).trans hy1)
            exact h1y (by push_cast at hEqY; exact hEqY.symm)
          have hSubU : ({u₀, u₁} : Finset (ZMod (6 * A) × ZMod C)) ⊆
              torusSquare (6 * A) C ((2 * k : ℕ) : ZMod (6 * A)) (y : ZMod C) ∩ M :=
            fun v hv ↦ by
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · refine Finset.mem_inter.mpr ⟨?_, hu₀M⟩
                rcases Finset.mem_insert.mp hu₀P with rfl | hu₀'
                · simp [torusSquare]
                · rw [Finset.mem_singleton.mp hu₀']; simp [torusSquare]
              · rw [Finset.mem_singleton.mp hv']; refine Finset.mem_inter.mpr ⟨?_, hu₁M⟩
                rcases Finset.mem_insert.mp hu₁P with rfl | hu₁'
                · simp [torusSquare, Nat.cast_add]
                · rw [Finset.mem_singleton.mp hu₁']; simp [torusSquare, Nat.cast_add]
          simpa [Finset.card_pair hNeU] using Finset.card_le_card hSubU
      have hB0 : 2 ≤ (torusSquare (6 * A) C ((6 * t + 0 : ℕ) : ZMod (6 * A))
          (y : ZMod C) ∩ M).card := by
        simpa [show 6 * t + 0 = 2 * (3 * t) by omega] using hBlue (3 * t)
      have hB2 : 2 ≤ (torusSquare (6 * A) C ((6 * t + 2 : ℕ) : ZMod (6 * A))
          (y : ZMod C) ∩ M).card := by
        simpa [show 6 * t + 2 = 2 * (3 * t + 1) by omega] using hBlue (3 * t + 1)
      have hB4 : 2 ≤ (torusSquare (6 * A) C ((6 * t + 4 : ℕ) : ZMod (6 * A))
          (y : ZMod C) ∩ M).card := by
        simpa [show 6 * t + 4 = 2 * (3 * t + 2) by omega] using hBlue (3 * t + 2)
      obtain ⟨u₁, hu₁⟩ := hHitEdge (3 * t + 1) y
      obtain ⟨u₂, hu₂⟩ := hHitEdge (3 * t + 1) (y + 1)
      obtain ⟨u₃, hu₃⟩ := hHitEdge (3 * t + 2) y
      obtain ⟨u₄, hu₄⟩ := hHitEdge (3 * t + 2) (y + 1)
      obtain ⟨hu₁P, hu₁M⟩ := Finset.mem_inter.mp hu₁
      obtain ⟨hu₂P, hu₂M⟩ := Finset.mem_inter.mp hu₂
      obtain ⟨hu₃P, hu₃M⟩ := Finset.mem_inter.mp hu₃
      obtain ⟨hu₄P, hu₄M⟩ := Finset.mem_inter.mp hu₄
      let X0 : ZMod (6 * A) := ((6 * t : ℕ) : ZMod (6 * A))
      let Y0 : ZMod C := (y : ZMod C)
      let R₁ := torusSquare (6 * A) C (X0 + 1) Y0
      let R₂ := torusSquare (6 * A) C (X0 + 3) Y0
      let R₃ := torusSquare (6 * A) C (X0 + 5) Y0
      let T := (R₁ ∩ M) ∪ (R₂ ∩ M) ∪ (R₃ ∩ M)
      have hX2 : ((2 * (3 * t + 1) : ℕ) : ZMod (6 * A)) = X0 + 2 := by
        dsimp only [X0]; push_cast; ring
      have hX4 : ((2 * (3 * t + 2) : ℕ) : ZMod (6 * A)) = X0 + 4 := by
        dsimp only [X0]; push_cast; ring
      have hU12 : u₁ ∈ T ∧ u₂ ∈ T := by
        have hIn1 : ∀ {u} {z : ZMod C}, z = Y0 ∨ z = Y0 + 1 →
            u = (X0 + 2, z) ∨ u = (X0 + 3, z) → u ∈ M → u ∈ T := by
          intro u z hz hu huM
          simp only [T, Finset.mem_union, Finset.mem_inter, R₁, R₂]
          rcases hu with rfl | rfl
          · left; left; refine ⟨mem_torusSquare.mpr ⟨Or.inr ?_, hz⟩, huM⟩; ring
          · left; right; exact ⟨mem_torusSquare.mpr ⟨Or.inl rfl, hz⟩, huM⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁P hu₂P
        have hu1' : u₁ = (X0 + 2, Y0) ∨ u₁ = (X0 + 3, Y0) := by
          rcases hu₁P with rfl | rfl
          · exact Or.inl (Prod.ext hX2 rfl)
          · exact Or.inr (Prod.ext (by rw [hX2]; ring) rfl)
        have hu2' : u₂ = (X0 + 2, Y0 + 1) ∨ u₂ = (X0 + 3, Y0 + 1) := by
          rcases hu₂P with rfl | rfl
          · exact Or.inl (Prod.ext hX2 (by dsimp only [Y0]; push_cast; ring))
          · exact Or.inr (Prod.ext (by rw [hX2]; ring) (by dsimp only [Y0]; push_cast; ring))
        exact ⟨hIn1 (Or.inl rfl) hu1' hu₁M, hIn1 (Or.inr rfl) hu2' hu₂M⟩
      have hU34 : u₃ ∈ T ∧ u₄ ∈ T := by
        have hIn2 : ∀ {u} {z : ZMod C}, z = Y0 ∨ z = Y0 + 1 →
            u = (X0 + 4, z) ∨ u = (X0 + 5, z) → u ∈ M → u ∈ T := by
          intro u z hz hu huM
          simp only [T, Finset.mem_union, Finset.mem_inter, R₂, R₃]
          rcases hu with rfl | rfl
          · left; right; refine ⟨mem_torusSquare.mpr ⟨Or.inr ?_, hz⟩, huM⟩; ring
          · right; exact ⟨mem_torusSquare.mpr ⟨Or.inl rfl, hz⟩, huM⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu₃P hu₄P
        have hu3' : u₃ = (X0 + 4, Y0) ∨ u₃ = (X0 + 5, Y0) := by
          rcases hu₃P with rfl | rfl
          · exact Or.inl (Prod.ext hX4 rfl)
          · exact Or.inr (Prod.ext (by rw [hX4]; ring) rfl)
        have hu4' : u₄ = (X0 + 4, Y0 + 1) ∨ u₄ = (X0 + 5, Y0 + 1) := by
          rcases hu₄P with rfl | rfl
          · exact Or.inl (Prod.ext hX4 (by dsimp only [Y0]; push_cast; ring))
          · exact Or.inr (Prod.ext (by rw [hX4]; ring) (by dsimp only [Y0]; push_cast; ring))
        exact ⟨hIn2 (Or.inl rfl) hu3' hu₃M, hIn2 (Or.inr rfl) hu4' hu₄M⟩
      have h1y := zmod_add_one_ne_self (by omega : 2 ≤ C) Y0
      have hCardU : ({u₁, u₂, u₃, u₄} : Finset (ZMod (6 * A) × ZMod C)).card = 4 := by
        have hyOf : ∀ {u : ZMod (6 * A) × ZMod C} {z : ZMod C} {a : ZMod (6 * A)},
            u = (a, z) ∨ u = (a + 1, z) → u.2 = z := by
          rintro u z a (rfl | rfl) <;> rfl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁P hu₂P hu₃P hu₄P
        have h12 : u₁ ≠ u₂ := fun hEq ↦ by
          have hEqY : (y : ZMod C) = ((y + 1 : ℕ) : ZMod C) :=
            (hyOf hu₁P).symm.trans ((congrArg Prod.snd hEq).trans (hyOf hu₂P))
          exact h1y (by dsimp only [Y0]; push_cast at hEqY; exact hEqY.symm)
        have h34 : u₃ ≠ u₄ := fun hEq ↦ by
          have hEqY : (y : ZMod C) = ((y + 1 : ℕ) : ZMod C) :=
            (hyOf hu₃P).symm.trans ((congrArg Prod.snd hEq).trans (hyOf hu₄P))
          exact h1y (by dsimp only [Y0]; push_cast at hEqY; exact hEqY.symm)
        have hx12 : ∀ {u : ZMod (6 * A) × ZMod C} {z : ZMod C},
            u = (((2 * (3 * t + 1) : ℕ) : ZMod (6 * A)), z) ∨
            u = (((2 * (3 * t + 1) : ℕ) : ZMod (6 * A)) + 1, z) →
            u.1 = X0 + 2 ∨ u.1 = X0 + 3 := by
          rintro u z (rfl | rfl)
          · exact Or.inl hX2
          · exact Or.inr (by rw [hX2]; ring)
        have hx34 : ∀ {u : ZMod (6 * A) × ZMod C} {z : ZMod C},
            u = (((2 * (3 * t + 2) : ℕ) : ZMod (6 * A)), z) ∨
            u = (((2 * (3 * t + 2) : ℕ) : ZMod (6 * A)) + 1, z) →
            u.1 = X0 + 4 ∨ u.1 = X0 + 5 := by
          rintro u z (rfl | rfl)
          · exact Or.inl hX4
          · exact Or.inr (by rw [hX4]; ring)
        have hDisjX : ∀ {u w : ZMod (6 * A) × ZMod C},
            (u.1 = X0 + 2 ∨ u.1 = X0 + 3) → (w.1 = X0 + 4 ∨ w.1 = X0 + 5) → u ≠ w := by
          intro u w hu hw hEq
          have hx : u.1 = w.1 := congrArg Prod.fst hEq
          rcases hu with hu | hu <;> rcases hw with hw | hw <;> rw [hu, hw] at hx
          · exact sqZModAddIntNe (N := 6 * A) (x := X0) (a := 2) (b := 4)
              (by omega) (by omega) (by push_cast; exact hx)
          · exact sqZModAddIntNe (N := 6 * A) (x := X0) (a := 2) (b := 5)
              (by omega) (by omega) (by push_cast; exact hx)
          · exact sqZModAddIntNe (N := 6 * A) (x := X0) (a := 3) (b := 4)
              (by omega) (by omega) (by push_cast; exact hx)
          · exact sqZModAddIntNe (N := 6 * A) (x := X0) (a := 3) (b := 5)
              (by omega) (by omega) (by push_cast; exact hx)
        have hx1 := hx12 hu₁P; have hx2 := hx12 hu₂P
        have hx3 := hx34 hu₃P; have hx4 := hx34 hu₄P
        have h13 : u₁ ≠ u₃ := hDisjX hx1 hx3
        have h14 : u₁ ≠ u₄ := hDisjX hx1 hx4
        have h23 : u₂ ≠ u₃ := hDisjX hx2 hx3
        have h24 : u₂ ≠ u₄ := hDisjX hx2 hx4
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h23, h24⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h12, h13, h14⟩
      have hSubU : ({u₁, u₂, u₃, u₄} : Finset (ZMod (6 * A) × ZMod C)) ⊆ T := fun v hv ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact hU12.1
        · exact hU12.2
        · exact hU34.1
        · exact hU34.2
      have hLe4 : 4 ≤ (R₁ ∩ M).card + (R₂ ∩ M).card + (R₃ ∩ M).card := by
        rw [← hCardU]; exact (Finset.card_le_card hSubU).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have hRed : 2 ≤ (torusSquare (6 * A) C ((6 * t + 1 : ℕ) : ZMod (6 * A))
            (y : ZMod C) ∩ M).card ∨
          2 ≤ (torusSquare (6 * A) C ((6 * t + 3 : ℕ) : ZMod (6 * A)) (y : ZMod C) ∩ M).card ∨
          2 ≤ (torusSquare (6 * A) C ((6 * t + 5 : ℕ) : ZMod (6 * A)) (y : ZMod C) ∩ M).card := by
        have hEq1 : R₁ = torusSquare (6 * A) C ((6 * t + 1 : ℕ) : ZMod (6 * A)) (y : ZMod C) := by
          dsimp [R₁, X0, Y0]; simp [Nat.cast_add]
        have hEq2 : R₂ = torusSquare (6 * A) C ((6 * t + 3 : ℕ) : ZMod (6 * A)) (y : ZMod C) := by
          dsimp [R₂, X0, Y0]; simp [Nat.cast_add]
        have hEq3 : R₃ = torusSquare (6 * A) C ((6 * t + 5 : ℕ) : ZMod (6 * A)) (y : ZMod C) := by
          dsimp [R₃, X0, Y0]; simp [Nat.cast_add]
        rw [← hEq1, ← hEq2, ← hEq3]; omega
      have hFour (r : ℕ) (hr : r < 6) (hrNe : r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 4)
          (hGoodR : 2 ≤ (torusSquare (6 * A) C ((6 * t + r : ℕ) : ZMod (6 * A))
            (y : ZMod C) ∩ M).card) :
          4 ≤ ((Finset.range 6).filter (fun d ↦
            2 ≤ (torusSquare (6 * A) C ((6 * t + d : ℕ) : ZMod (6 * A))
              (y : ZMod C) ∩ M).card)).card := by
        have hCard4 : ({0, 2, 4, r} : Finset ℕ).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton] <;>
            (simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
        rw [← hCard4]; refine Finset.card_le_card fun d hd ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rw [Finset.mem_filter, Finset.mem_range]
        rcases hd with rfl | rfl | rfl | rfl
        · exact ⟨by omega, hB0⟩
        · exact ⟨by omega, hB2⟩
        · exact ⟨by omega, hB4⟩
        · exact ⟨hr, hGoodR⟩
      rcases hRed with hR1 | hR3 | hR5
      · exact hFour 1 (by omega) ⟨by omega, by omega, by omega⟩ hR1
      · exact hFour 3 (by omega) ⟨by omega, by omega, by omega⟩ hR3
      · exact hFour 5 (by omega) ⟨by omega, by omega, by omega⟩ hR5
    let g (p : ℕ × ℕ) : Finset (Finset (ZMod (6 * A) × ZMod C)) :=
      ((Finset.range 6).filter (fun d ↦
        2 ≤ (torusSquare (6 * A) C ((6 * p.1 + d : ℕ) : ZMod (6 * A))
          (p.2 : ZMod C) ∩ M).card)).image
          (fun d ↦ torusSquare (6 * A) C ((6 * p.1 + d : ℕ) : ZMod (6 * A)) (p.2 : ZMod C))
    let Grid := Finset.range A ×ˢ Finset.range C
    have hInjD : ∀ t < A, ∀ y < C, Set.InjOn (fun d ↦
        torusSquare (6 * A) C ((6 * t + d : ℕ) : ZMod (6 * A)) (y : ZMod C)) (Finset.range 6) := by
      intro t ht y hy d₁ hd₁ d₂ hd₂ hEq
      have h1 := ((torusSquare_inj (by omega) hC).mp hEq).1
      rw [Finset.mem_coe, Finset.mem_range] at hd₁ hd₂
      have hv := congrArg ZMod.val h1; have : NeZero (6 * A) := ⟨by omega⟩
      rwa [ZMod.val_natCast_of_lt (by omega : 6 * t + d₁ < 6 * A),
        ZMod.val_natCast_of_lt (by omega : 6 * t + d₂ < 6 * A), Nat.add_left_cancel_iff] at hv
    have hSub : Grid.biUnion g ⊆ (toroidalSquareGridGame (6 * A) C).goodWinningSets 2 M := by
      intro e he
      simp only [Grid, g, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range,
        Finset.mem_image, Finset.mem_filter, Prod.exists] at he
      obtain ⟨t, y, ⟨ht, hy⟩, d, ⟨hd, hGood⟩, rfl⟩ := he
      exact PositionalGame.mem_goodWinningSets.mpr
        ⟨torusSquare_mem_winningSets (by omega) (by omega) _ _, hGood⟩
    have hDisj : (Grid : Set (ℕ × ℕ)).PairwiseDisjoint g := by
      rintro ⟨t₁, y₁⟩ hp₁ ⟨t₂, y₂⟩ hp₂ hne
      simp only [Grid, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      change Disjoint (g (t₁, y₁)) (g (t₂, y₂)); rw [Finset.disjoint_left]; intro e he₁ he₂
      simp only [g, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at he₁ he₂
      obtain ⟨d₁, ⟨hd₁, _⟩, rfl⟩ := he₁; obtain ⟨d₂, ⟨hd₂, _⟩, hEq⟩ := he₂
      have ⟨hx, hy⟩ := (torusSquare_inj (by omega) hC).mp hEq
      have : NeZero (6 * A) := ⟨by omega⟩; have : NeZero C := ⟨by omega⟩
      have hvx := congrArg ZMod.val hx; have hvy := congrArg ZMod.val hy
      rw [ZMod.val_natCast_of_lt (by omega : 6 * t₁ + d₁ < 6 * A),
        ZMod.val_natCast_of_lt (by omega : 6 * t₂ + d₂ < 6 * A)] at hvx
      rw [ZMod.val_natCast_of_lt hp₁.2, ZMod.val_natCast_of_lt hp₂.2] at hvy
      apply hne; ext <;> omega
    refine le_trans ?_ (Finset.card_le_card hSub)
    rw [Finset.card_biUnion hDisj]
    have hTerm : ∀ p ∈ Grid, 4 ≤ (g p).card := by
      rintro ⟨t, y⟩ hp
      simp only [Grid, Finset.mem_product, Finset.mem_range] at hp
      dsimp only [g]
      rw [Finset.card_image_of_injOn ((hInjD t hp.1 y hp.2).mono (Finset.filter_subset _ _))]
      exact hBlock t hp.1 y hp.2
    refine le_trans ?_ (Finset.sum_le_sum hTerm); simp [Grid, Nat.mul_assoc, Nat.mul_comm]
  have hNum : (toroidalSquareGridGame (6 * A) C).numWinningSets = 6 * (A * C) := by
    rw [toroidalSquareGridGame_numWinningSets (by omega) hC]; ring
  have hPair : 2 * (toroidalSquareGridGame (6 * A) C).numWinningSets ≤
      3 * (toroidalSquareGridGame (6 * A) C).pairingScore 2 := by omega
  have hScore : 2 * (toroidalSquareGridGame (6 * A) C).numWinningSets ≤
      3 * (toroidalSquareGridGame (6 * A) C).score 2 :=
    hPair.trans (Nat.mul_le_mul_left 3
      ((toroidalSquareGridGame (6 * A) C).obs_two_pairingScore_le 2))
  have hDual := (toroidalSquareGridGame (6 * A) C).obs_one_exact_duality
    (toroidalSquareGridGame_isUniform (by omega) (by omega : 2 ≤ C)) (s := 3) (by omega)
  have hBF := (toroidalSquareGridGame (6 * A) C).pairingScore_le_scoreBreakerFirst 2
  rw [show 4 + 1 - 3 = 2 by omega] at hDual
  exact ⟨hPair, hScore, by omega⟩

end Papers.arxiv_2603_05007
