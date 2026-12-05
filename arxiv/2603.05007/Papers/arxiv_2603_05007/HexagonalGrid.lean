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
public import Papers.arxiv_2603_05007.GeneralBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6: Hexagonal Grid, Hexagon ($k = 6$), Carrier & Observation 15

This module formalizes the planar and toroidal hexagonal grid carriers, Table 2 instantiation, and
Observation 15 from Section 6 of Duchêne, Gledel, and Stojaković,
*"Positional $s$-of-$k$ games"* (`arXiv:2603.05007v1`). Section 6.2 (Theorem 16, flower pairing)
is formalized in `Papers.arxiv_2603_05007.HexagonalGridS3`, and Section 6.3 (`s = 4`,
Corollary 17, Theorem 18, and Theorem 19) is formalized in
`Papers.arxiv_2603_05007.HexagonalGridS4` (Theorem 18) and
`Papers.arxiv_2603_05007.HexagonalGridS4Maker` (Theorem 19 and Corollary 17).

1. **Planar Hexagonal Grid Carrier (`unitHexagon`, `hexagonalGridGame`)**: brick-honeycomb
   representation on `ℤ × ℤ`, proved $6$-uniform with $n = R \cdot C$ winning hexagons.
2. **Toroidal Hexagonal Grid Carrier (`torusHexagon`, `toroidalHexagonalGridGame`)**: periodic
   hexagonal grid on `ZMod (2 * C) × ZMod R`, proved $6$-uniform, $3$-regular (`IsRegular 3`),
   with $n = R \cdot C$ winning hexagons and maximum codegree $2$ (`HasMaxCodegree 2`) for
   $R, C \ge 3$ (instantiating Table 2's $(k, \ell, q) = (6, 3, 2)$ bounds in
   `toroidalHexagonalGridGame_table2`).
3. **Observation 15 (`\label{obs:hexa-s1256}`, `obs_hexa_s1256`, `obs_hexa_s1256_torus`)**:
   horizontal pairing placing two disjoint horizontal edges inside every hexagon, yielding
   $\mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, s) = \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, s) = n$
   for $s \in \{1, 2\}$ and $0$ for $s \in \{5, 6\}$ on both planar and toroidal hexagonal grids.

## Main declarations

- `Papers.arxiv_2603_05007.unitHexagon`, `Papers.arxiv_2603_05007.hexagonalGridGame`
- `Papers.arxiv_2603_05007.torusHexagon`, `Papers.arxiv_2603_05007.toroidalHexagonalGridGame`
- `Papers.arxiv_2603_05007.toroidalHexagonalGridGame_table2`
- `Papers.arxiv_2603_05007.obs_hexa_s1256`, `Papers.arxiv_2603_05007.obs_hexa_s1256_torus`

## Source correspondence

- `main_journal.tex`, Section 6 (`\label{sec:hexagon}`,
  lines 777–812): Observation 15 (`\label{obs:hexa-s1256}`, Figure 15).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

/-! ## Section 6.1: Planar Hexagonal Grid Carrier and Observation 15 (`s ∈ {1, 2, 5, 6}`) -/

/-- The unit hexagon at cell $(r, c) \in \mathbb{Z} \times \mathbb{Z}$ in the brick-honeycomb
representation of $\mathcal{G}_{\mathrm{hex}}$:
$H(r, c) = \{(2c - 1, r), (2c, r), (2c + 1, r), (2c, r + 1), (2c + 1, r + 1), (2c + 2, r + 1)\}$.
-/
@[expose] def unitHexagon (r c : ℤ) : Finset (ℤ × ℤ) :=
  {(2 * c - 1, r), (2 * c, r), (2 * c + 1, r),
   (2 * c, r + 1), (2 * c + 1, r + 1), (2 * c + 2, r + 1)}

/-- Definitional unfolding of `unitHexagon`. -/
lemma unitHexagon_def (r c : ℤ) :
    unitHexagon r c =
      {(2 * c - 1, r), (2 * c, r), (2 * c + 1, r),
       (2 * c, r + 1), (2 * c + 1, r + 1), (2 * c + 2, r + 1)} := rfl

@[simp]
lemma mem_unitHexagon {r c : ℤ} {v : ℤ × ℤ} :
    v ∈ unitHexagon r c ↔
      v = (2 * c - 1, r) ∨ v = (2 * c, r) ∨ v = (2 * c + 1, r) ∨
      v = (2 * c, r + 1) ∨ v = (2 * c + 1, r + 1) ∨ v = (2 * c + 2, r + 1) := by
  simp [unitHexagon]

/-- Every unit hexagon has cardinality $k = 6$. -/
@[simp]
lemma card_unitHexagon (r c : ℤ) : (unitHexagon r c).card = 6 := by
  rw [unitHexagon,
    Finset.card_insert_of_notMem (by simp [Prod.mk.injEq]; omega),
    Finset.card_insert_of_notMem (by simp [Prod.mk.injEq]),
    Finset.card_insert_of_notMem (by simp [Prod.mk.injEq]),
    Finset.card_insert_of_notMem (by simp [Prod.mk.injEq]),
    Finset.card_pair (by simp [Prod.mk.injEq])]

/-- Coordinate bounds on any vertex $(x, y) \in \mathrm{unitHexagon}\ r\ c$. -/
lemma bounds_of_mem_unitHexagon {r c : ℤ} {v : ℤ × ℤ} (hv : v ∈ unitHexagon r c) :
    2 * c - 1 ≤ v.1 ∧ v.1 ≤ 2 * c + 2 ∧ r ≤ v.2 ∧ v.2 ≤ r + 1 := by
  rcases mem_unitHexagon.mp hv with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Injectivity of `unitHexagon`: `unitHexagon r₁ c₁ = unitHexagon r₂ c₂ ↔ r₁ = r₂ ∧ c₁ = c₂`. -/
lemma unitHexagon_inj {r₁ c₁ r₂ c₂ : ℤ} :
    unitHexagon r₁ c₁ = unitHexagon r₂ c₂ ↔ r₁ = r₂ ∧ c₁ = c₂ := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hr, hc⟩ ↦ by rw [hr, hc]⟩
  have hB1 := bounds_of_mem_unitHexagon (hEq ▸ mem_unitHexagon.mpr (Or.inl rfl))
  have hB2 := bounds_of_mem_unitHexagon (hEq.symm ▸ mem_unitHexagon.mpr (Or.inl rfl))
  dsimp at hB1 hB2; omega

/-- The finite $R \times C$ hexagonal grid positional game $\mathcal{G}_{\mathrm{hex}}$ on
`ℤ × ℤ`. -/
@[expose] def hexagonalGridGame (R C : ℕ) : PositionalGame (ℤ × ℤ) where
  board := (Finset.range R ×ˢ Finset.range C).biUnion (fun p ↦ unitHexagon p.1 p.2)
  winningSets := (Finset.range R ×ˢ Finset.range C).image (fun p ↦ unitHexagon p.1 p.2)
  winningSets_subset_board e he := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact fun _ hx ↦ Finset.mem_biUnion.mpr ⟨p, hp, hx⟩

lemma hexagonalGridGame_board_def (R C : ℕ) :
    (hexagonalGridGame R C).board =
      (Finset.range R ×ˢ Finset.range C).biUnion (fun p ↦ unitHexagon p.1 p.2) := rfl

lemma hexagonalGridGame_winningSets_def (R C : ℕ) :
    (hexagonalGridGame R C).winningSets =
      (Finset.range R ×ˢ Finset.range C).image (fun p ↦ unitHexagon p.1 p.2) := rfl

lemma unitHexagon_mem_hexagonalGridGame {R C r c : ℕ} (hr : r < R) (hc : c < C) :
    unitHexagon r c ∈ (hexagonalGridGame R C).winningSets :=
  Finset.mem_image.mpr ⟨(r, c), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hr, Finset.mem_range.mpr hc⟩, rfl⟩

/-- `hexagonalGridGame R C` is $6$-uniform. -/
lemma hexagonalGridGame_isUniform (R C : ℕ) : (hexagonalGridGame R C).IsUniform 6 := by
  intro e he; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he; exact card_unitHexagon p.1 p.2

/-- `hexagonalGridGame R C` has $n = R \cdot C$ winning hexagons. -/
@[simp]
lemma hexagonalGridGame_numWinningSets (R C : ℕ) :
    (hexagonalGridGame R C).numWinningSets = R * C := by
  rw [PositionalGame.numWinningSets_def, hexagonalGridGame, Finset.card_image_of_injective]
  · simp [Finset.card_product]
  · intro p₁ p₂ hEq; obtain ⟨hr, hc⟩ := unitHexagon_inj.mp hEq; ext <;> omega

/-- Shift a point $(x, y) \in \mathbb{Z}^2$ by $(\Delta x, \Delta y)$. -/
@[expose] def shiftPt (dx dy : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (v.1 + dx, v.2 + dy)

lemma shiftPt_def (dx dy : ℤ) (v : ℤ × ℤ) : shiftPt dx dy v = (v.1 + dx, v.2 + dy) := rfl

lemma shiftPt_injective (dx dy : ℤ) : Function.Injective (shiftPt dx dy) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hEq; simp only [shiftPt, Prod.mk.injEq] at hEq; ext <;> omega

/-- Shift a finite vertex set $S \subseteq \mathbb{Z}^2$ by $(\Delta x, \Delta y)$. -/
@[expose] def shiftFinset (dx dy : ℤ) (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S.image (shiftPt dx dy)

lemma shiftFinset_def (dx dy : ℤ) (S : Finset (ℤ × ℤ)) :
    shiftFinset dx dy S = S.image (shiftPt dx dy) := rfl

@[simp]
lemma card_shiftFinset (dx dy : ℤ) (S : Finset (ℤ × ℤ)) :
    (shiftFinset dx dy S).card = S.card :=
  Finset.card_image_of_injective S (shiftPt_injective dx dy)

@[simp]
lemma mem_shiftFinset {dx dy : ℤ} {S : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ shiftFinset dx dy S ↔ (v.1 - dx, v.2 - dy) ∈ S := by
  simp only [shiftFinset, Finset.mem_image, shiftPt]
  refine ⟨fun ⟨w, hw, hEq⟩ ↦ ?_, fun hMem ↦ ⟨(v.1 - dx, v.2 - dy), hMem, by ext <;> simp⟩⟩
  rw [← hEq]; simpa using hw

/-- Shifting `unitHexagon r c` by `(2 * dc, dr)` yields `unitHexagon (r + dr) (c + dc)`. -/
lemma shiftFinset_unitHexagon (r c dr dc : ℤ) :
    shiftFinset (2 * dc) dr (unitHexagon r c) = unitHexagon (r + dr) (c + dc) := by
  ext ⟨x, y⟩; simp only [mem_shiftFinset, mem_unitHexagon, Prod.mk.injEq]; omega

/-- The horizontal edge pair $h(r, c) = \{(2c, r), (2c + 1, r)\}$ of the hexagonal grid
(Figure 15). -/
@[expose] def hexHorizPair (r c : ℤ) : Finset (ℤ × ℤ) := {(2 * c, r), (2 * c + 1, r)}

@[simp]
lemma card_hexHorizPair (r c : ℤ) : (hexHorizPair r c).card = 2 := by
  rw [hexHorizPair, Finset.card_pair (by simp [Prod.mk.injEq])]

lemma hexHorizPair_inj {r₁ c₁ r₂ c₂ : ℤ} :
    hexHorizPair r₁ c₁ = hexHorizPair r₂ c₂ ↔ r₁ = r₂ ∧ c₁ = c₂ := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hr, hc⟩ ↦ by rw [hr, hc]⟩
  have hM : (2 * c₁, r₁) ∈ hexHorizPair r₂ c₂ := hEq ▸ Finset.mem_insert_self _ _
  simp only [hexHorizPair, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM; omega

lemma hexHorizPair_disjoint {r₁ c₁ r₂ c₂ : ℤ} (hNe : hexHorizPair r₁ c₁ ≠ hexHorizPair r₂ c₂) :
    Disjoint (hexHorizPair r₁ c₁) (hexHorizPair r₂ c₂) := by
  rw [Finset.disjoint_left]; intro ⟨x, y⟩ hv1 hv2
  simp only [hexHorizPair, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hv1 hv2
  exact hNe (hexHorizPair_inj.mpr ⟨by omega, by omega⟩)

/-- The horizontal pairing strategy on `hexagonalGridGame R C` (Figure 15). -/
def hexHorizPairing (R C : ℕ) : Pairing (hexagonalGridGame R C).board where
  pairs := (Finset.range R ×ˢ Finset.range C).biUnion
    (fun p ↦ {hexHorizPair p.1 p.2, hexHorizPair ((p.1 : ℤ) + 1) p.2})
  subset_board q hq := by
    obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
    have hHexSub : unitHexagon p.1 p.2 ⊆ (hexagonalGridGame R C).board := fun _ hx ↦
      Finset.mem_biUnion.mpr ⟨p, hp, hx⟩
    rcases Finset.mem_insert.mp hqp with rfl | hqp2
    · exact fun _ hv ↦ hHexSub (by
        rcases Finset.mem_insert.mp hv with rfl | h <;> simp_all [hexHorizPair])
    · rw [Finset.mem_singleton.mp hqp2]
      exact fun _ hv ↦ hHexSub (by
        rcases Finset.mem_insert.mp hv with rfl | h <;> simp_all [hexHorizPair])
  card_eq_two q hq := by
    obtain ⟨p, _, hqp⟩ := Finset.mem_biUnion.mp hq
    rcases Finset.mem_insert.mp hqp with rfl | hqp2
    · exact card_hexHorizPair p.1 p.2
    · rw [Finset.mem_singleton.mp hqp2]; exact card_hexHorizPair ((p.1 : ℤ) + 1) p.2
  pairwiseDisjoint q₁ hq₁ q₂ hq₂ hNe := by
    dsimp [Function.onFun]
    obtain ⟨_, _, hqp₁⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hq₁)
    obtain ⟨_, _, hqp₂⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hq₂)
    rcases Finset.mem_insert.mp hqp₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hqp₂ with rfl | h2
    · exact hexHorizPair_disjoint hNe
    · rw [Finset.mem_singleton.mp h2] at hNe ⊢; exact hexHorizPair_disjoint hNe
    · rw [Finset.mem_singleton.mp h1] at hNe ⊢; exact hexHorizPair_disjoint hNe
    · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hNe ⊢
      exact hexHorizPair_disjoint hNe

/-- **Observation 15**: on `hexagonalGridGame R C` with
$n = |\mathcal{F}| = R \cdot C$ hexagons,
$\mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 1) = \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 1) =
 \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 2) = \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 2) = n$
and
$\mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 5) = \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 5) =
 \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 6) = \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 6) = 0$.
-/
theorem obs_hexa_s1256 (R C : ℕ) :
    (hexagonalGridGame R C).score 1 = (hexagonalGridGame R C).numWinningSets ∧
    (hexagonalGridGame R C).pairingScore 1 = (hexagonalGridGame R C).numWinningSets ∧
    (hexagonalGridGame R C).score 2 = (hexagonalGridGame R C).numWinningSets ∧
    (hexagonalGridGame R C).pairingScore 2 = (hexagonalGridGame R C).numWinningSets ∧
    (hexagonalGridGame R C).score 5 = 0 ∧
    (hexagonalGridGame R C).pairingScore 5 = 0 ∧
    (hexagonalGridGame R C).score 6 = 0 ∧
    (hexagonalGridGame R C).pairingScore 6 = 0 := by
  have hUnif := hexagonalGridGame_isUniform R C
  have hCov : ∀ e ∈ (hexagonalGridGame R C).winningSets,
      2 ≤ ((hexHorizPairing R C).pairs.filter (· ⊆ e)).card := by
    intro e he; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hSub : ({hexHorizPair p.1 p.2, hexHorizPair ((p.1 : ℤ) + 1) p.2} :
        Finset (Finset (ℤ × ℤ))) ⊆
        (hexHorizPairing R C).pairs.filter (· ⊆ unitHexagon p.1 p.2) := fun q hq ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨p, hp, hq⟩, fun _ hv ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq2
      · rcases Finset.mem_insert.mp hv with rfl | h <;> simp_all [hexHorizPair]
      · rw [Finset.mem_singleton.mp hq2] at hv
        rcases Finset.mem_insert.mp hv with rfl | h <;> simp_all [hexHorizPair]
    have hNe : hexHorizPair (p.1 : ℤ) (p.2 : ℤ) ≠ hexHorizPair ((p.1 : ℤ) + 1) (p.2 : ℤ) :=
      fun hEq ↦ by have := (hexHorizPair_inj.mp hEq).1; omega
    exact (Finset.card_pair hNe).symm.le.trans (Finset.card_le_card hSub)
  have h1 := (hexagonalGridGame R C).pairingScore_eq_numWinningSets_of_pairs_subset
    (hexHorizPairing R C) (by omega : 1 ≤ 2) hCov
  have h2 := (hexagonalGridGame R C).pairingScore_eq_numWinningSets_of_pairs_subset
    (hexHorizPairing R C) (by omega : 2 ≤ 2) hCov
  have h5 := (hexagonalGridGame R C).score_eq_zero_of_pairs_subset hUnif
    (hexHorizPairing R C) (by omega : 6 + 1 - 2 ≤ 5) (by omega : 5 ≤ 6) hCov
  have h6 := (hexagonalGridGame R C).score_eq_zero_of_pairs_subset hUnif
    (hexHorizPairing R C) (by omega : 6 + 1 - 2 ≤ 6) (by omega : 6 ≤ 6) hCov
  exact ⟨h1.2, h1.1, h2.2, h2.1, h5.1, h5.2, h6.1, h6.2⟩


/-! ## Section 6.1b: Toroidal Hexagonal Grid (`toroidalHexagonalGridGame`) -/

section ToroidalHexagonalGrid

/-- Construct a `Pairing B` from a fixed-point-free involution `f` on a closed subset `S ⊆ B`. -/
@[expose] def hexPairingOfInvolution {V : Type*} [DecidableEq V] (B S : Finset V) (f : V → V)
    (hSB : S ⊆ B) (hClosed : ∀ v ∈ S, f v ∈ S) (hInv : ∀ v ∈ S, f (f v) = v)
    (hNe : ∀ v ∈ S, f v ≠ v) : Pairing B where
  pairs := S.image (fun v ↦ ({v, f v} : Finset V))
  subset_board _ hp _ hx := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hSB hv
    · rw [Finset.mem_singleton.mp hx']; exact hSB (hClosed v hv)
  card_eq_two _ hp := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp; exact Finset.card_pair (hNe v hv).symm
  pairwiseDisjoint _ hp _ hq hpq := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    have hEq : ∀ w ∈ S, ∀ z ∈ ({w, f w} : Finset V), ({w, f w} : Finset V) = {z, f z} := by
      intro w hw z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · rfl
      · rw [Finset.mem_singleton.mp hz', hInv w hw, Finset.pair_comm]
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro z hzu hzv
    exact hpq ((hEq u hu z hzu).trans (hEq v hv z hzv).symm)

@[simp]
lemma hexPairingOfInvolution_pairs {V : Type*} [DecidableEq V] (B S : Finset V) (f : V → V)
    (hSB : S ⊆ B) (hClosed : ∀ v ∈ S, f v ∈ S) (hInv : ∀ v ∈ S, f (f v) = v)
    (hNe : ∀ v ∈ S, f v ≠ v) :
    (hexPairingOfInvolution B S f hSB hClosed hInv hNe).pairs =
      S.image (fun v ↦ ({v, f v} : Finset V)) := rfl

lemma hexZModIntCastNeZero {N : ℕ} {d : ℤ} (hd0 : d ≠ 0) (hd : d.natAbs < N) :
    (d : ZMod N) ≠ 0 := fun h0 ↦ by
  have hdvd : (N : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d N).mp h0
  have hle : N ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd0) (Int.natCast_dvd.mp hdvd)
  omega

lemma hexZModAddIntNe {N : ℕ} {x : ZMod N} {a b : ℤ} (hab : a ≠ b)
    (hDiff : (a - b).natAbs < N) : x + (a : ZMod N) ≠ x + (b : ZMod N) := fun hEq ↦ by
  have hZero : ((a - b : ℤ) : ZMod N) = 0 := by
    have h1 : (x + (a : ZMod N)) - (x + (b : ZMod N)) = ((a - b : ℤ) : ZMod N) := by
      push_cast; ring
    rw [hEq, sub_self] at h1; exact h1.symm
  exact hexZModIntCastNeZero (sub_ne_zero.mpr hab) hDiff hZero

lemma hexZModAddIntInj {N : ℕ} {x : ZMod N} {a b : ℤ} (hDiff : (a - b).natAbs < N)
    (h : x + (a : ZMod N) = x + (b : ZMod N)) : a = b := by
  by_contra hNe; exact hexZModAddIntNe hNe hDiff h

lemma hexZModIntCastVal {N : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    ((a : ZMod N).val : ℤ) = a % (N : ℤ) := by
  have : NeZero N := ⟨by omega⟩
  have hnn : 0 ≤ a % (N : ℤ) := Int.emod_nonneg a (by omega)
  have hlt : (a % (N : ℤ)).toNat < N := by
    have := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < N); omega
  have hCst : (((a % (N : ℤ)).toNat : ℕ) : ZMod N) = (a : ZMod N) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]; exact ZMod.intCast_mod a N
  rw [← hCst, ZMod.val_natCast_of_lt hlt]; exact Int.toNat_of_nonneg hnn

/-- Horizontal column-origin lift `c : ZMod C ↦ (2 * c.val : ZMod (2 * C))`. -/
@[expose] def torusHexX (C : ℕ) (c : ZMod C) : ZMod (2 * C) :=
  ((2 * c.val : ℕ) : ZMod (2 * C))

/-- Toroidal coordinate shift from `(ℤ × ℤ)` into `ZMod (2 * C) × ZMod R` centered at `(c₀, r₀)`.
-/
@[expose] def torusHexShift (R C : ℕ) (r₀ : ZMod R) (c₀ : ZMod C) (p : ℤ × ℤ) :
    ZMod (2 * C) × ZMod R :=
  (torusHexX C c₀ + (p.1 : ZMod (2 * C)), r₀ + (p.2 : ZMod R))

/-- Quotient projection `ℤ × ℤ → ZMod (2 * C) × ZMod R` for the toroidal hexagonal grid. -/
@[expose] def torusHexProj (R C : ℕ) (p : ℤ × ℤ) : ZMod (2 * C) × ZMod R :=
  ((p.1 : ZMod (2 * C)), (p.2 : ZMod R))

lemma torusHexShift_def (R C : ℕ) (r₀ : ZMod R) (c₀ : ZMod C) (p : ℤ × ℤ) :
    torusHexShift R C r₀ c₀ p = (torusHexX C c₀ + (p.1 : ZMod (2 * C)), r₀ + (p.2 : ZMod R)) :=
  rfl

lemma torusHexProj_def (R C : ℕ) (p : ℤ × ℤ) :
    torusHexProj R C p = ((p.1 : ZMod (2 * C)), (p.2 : ZMod R)) := rfl

/-- The toroidal unit hexagon at cell `(r, c) : ZMod R × ZMod C` on `ZMod (2 * C) × ZMod R`. -/
@[expose] def torusHexagon (R C : ℕ) (r : ZMod R) (c : ZMod C) :
    Finset (ZMod (2 * C) × ZMod R) :=
  (unitHexagon 0 0).image (torusHexShift R C r c)

/-- Definitional unfolding of `torusHexagon`. -/
lemma torusHexagon_def (R C : ℕ) (r : ZMod R) (c : ZMod C) :
    torusHexagon R C r c = (unitHexagon 0 0).image (torusHexShift R C r c) := rfl

lemma torusHexX_add {C : ℕ} (hC : 1 ≤ C) (a b : ZMod C) :
    torusHexX C (a + b) = torusHexX C a + torusHexX C b := by
  have : NeZero C := ⟨by omega⟩; unfold torusHexX
  rw [ZMod.val_add, ← Nat.mul_mod_mul_left 2 (a.val + b.val) C, ZMod.natCast_mod]
  push_cast; ring

lemma torusHexX_intCast {C : ℕ} (hC : 1 ≤ C) (k : ℤ) :
    torusHexX C (k : ZMod C) = (2 * k : ZMod (2 * C)) := by
  have hV := hexZModIntCastVal hC k
  rw [torusHexX, ← Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, hV]
  rw [show (2 : ZMod (2 * C)) * (k : ZMod (2 * C)) = ((2 * k : ℤ) : ZMod (2 * C)) by
    push_cast; rfl]
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub (2 * (k % C)) (2 * k) (2 * C)).mpr ⟨k / C, ?_⟩
  have hDiv := Int.mul_ediv_add_emod k C
  push_cast
  calc 2 * k - 2 * (k % (C : ℤ))
      = 2 * ((C : ℤ) * (k / (C : ℤ)) + k % (C : ℤ)) - 2 * (k % (C : ℤ)) := by rw [hDiv]
    _ = 2 * (C : ℤ) * (k / (C : ℤ)) := by ring

lemma torusHexX_inj {C : ℕ} (hC : 1 ≤ C) : Function.Injective (torusHexX C) := by
  have : NeZero C := ⟨by omega⟩; have : NeZero (2 * C) := ⟨by omega⟩
  intro a b hEq; unfold torusHexX at hEq
  have ha : 2 * a.val < 2 * C := by have := ZMod.val_lt a; omega
  have hb : 2 * b.val < 2 * C := by have := ZMod.val_lt b; omega
  have hVal := congrArg ZMod.val hEq
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hVal
  exact ZMod.val_injective C (by omega)

lemma torusHexX_val_mod_two {C : ℕ} (hC : 1 ≤ C) (c : ZMod C) :
    (torusHexX C c).val % 2 = 0 := by
  have : NeZero C := ⟨by omega⟩; have : NeZero (2 * C) := ⟨by omega⟩
  rw [torusHexX, ZMod.val_natCast_of_lt (by have := ZMod.val_lt c; omega)]; omega

lemma torusHexX_add_parity {C : ℕ} (hC : 1 ≤ C) (c : ZMod C) (d : ℤ) :
    (torusHexX C c + (d : ZMod (2 * C))).val % 2 = if d % 2 = 0 then 0 else 1 := by
  have hEq : torusHexX C c + (d : ZMod (2 * C)) = ((2 * (c.val : ℤ) + d : ℤ) : ZMod (2 * C)) := by
    rw [torusHexX]; push_cast; ring
  have hVal := hexZModIntCastVal (N := 2 * C) (by omega) (2 * (c.val : ℤ) + d)
  let q : ℤ := C * ((2 * (c.val : ℤ) + d) / ((2 * C : ℕ) : ℤ))
  have hDiv : 2 * (c.val : ℤ) + d = 2 * q + (2 * (c.val : ℤ) + d) % ((2 * C : ℕ) : ℤ) := by
    dsimp [q]; have := Int.mul_ediv_add_emod (2 * (c.val : ℤ) + d) ((2 * C : ℕ) : ℤ)
    push_cast at this ⊢; linarith
  zify; rw [hEq, hVal]; split_ifs <;> omega

lemma torusHexProj_injOn_of_bounds {R C : ℕ} {S : Finset (ℤ × ℤ)}
    (hB : ∀ p ∈ S, ∀ q ∈ S, (p.1 - q.1).natAbs < 2 * C ∧ (p.2 - q.2).natAbs < R) :
    Set.InjOn (torusHexProj R C) S := fun p hp q hq hEq ↦ by
  rw [torusHexProj, torusHexProj, Prod.mk.injEq] at hEq
  by_contra hNe
  have hOrd : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra h; push Not at h; exact hNe (Prod.ext h.1 h.2)
  rcases hOrd with h1 | h2
  · exact hexZModAddIntNe (x := 0) h1 (hB p hp q hq).1 (by simpa using hEq.1)
  · exact hexZModAddIntNe (x := 0) h2 (hB p hp q hq).2 (by simpa using hEq.2)

lemma torusHexProj_mem_torusHexagon {R C : ℕ} (hC : 1 ≤ C) {r c : ℤ} {v : ℤ × ℤ}
    (hv : v ∈ unitHexagon r c) :
    torusHexProj R C v ∈ torusHexagon R C (r : ZMod R) (c : ZMod C) := by
  rw [← zero_add r, ← zero_add c, ← shiftFinset_unitHexagon] at hv
  obtain ⟨p, hp0, rfl⟩ := Finset.mem_image.mp hv
  refine Finset.mem_image.mpr ⟨p, hp0, ?_⟩
  rw [torusHexShift, torusHexX_intCast hC, torusHexProj, Prod.mk.injEq]
  simp only [shiftPt]; push_cast; exact ⟨by ring, by ring⟩

lemma torusHexProj_surj {R C : ℕ} (hR : 1 ≤ R) (hC : 1 ≤ C) (v : ZMod (2 * C) × ZMod R) :
    ∃ p : ℤ × ℤ, torusHexProj R C p = v := by
  have : NeZero R := ⟨by omega⟩; have : NeZero (2 * C) := ⟨by omega⟩
  exact ⟨(v.1.val, v.2.val), by ext <;> simp [torusHexProj]⟩

/-- Every toroidal unit hexagon has cardinality $6$ when $R, C \ge 3$. -/
@[simp]
lemma card_torusHexagon {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) (r : ZMod R) (c : ZMod C) :
    (torusHexagon R C r c).card = 6 := by
  have hInj : Set.InjOn (torusHexShift R C r c) (unitHexagon 0 0) := fun p hp q hq hEq ↦ by
    rw [torusHexShift, torusHexShift, Prod.mk.injEq] at hEq
    have bp := bounds_of_mem_unitHexagon hp; have bq := bounds_of_mem_unitHexagon hq
    exact Prod.ext (hexZModAddIntInj (by omega) hEq.1) (hexZModAddIntInj (by omega) hEq.2)
  rw [torusHexagon, Finset.card_image_of_injOn hInj, card_unitHexagon]

lemma mem_torusHexagon_coords {R C : ℕ} (r : ZMod R) (c : ZMod C)
    (v : ZMod (2 * C) × ZMod R) :
    v ∈ torusHexagon R C r c ↔
      (v.2 = r ∧ (v.1 = torusHexX C c + (-1 : ℤ) ∨ v.1 = torusHexX C c + (0 : ℤ) ∨
        v.1 = torusHexX C c + (1 : ℤ))) ∨
      (v.2 = r + (1 : ℤ) ∧ (v.1 = torusHexX C c + (0 : ℤ) ∨ v.1 = torusHexX C c + (1 : ℤ) ∨
        v.1 = torusHexX C c + (2 : ℤ))) := by
  simp only [torusHexagon, Finset.mem_image, mem_unitHexagon, torusHexShift]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, (rfl | rfl | rfl | rfl | rfl | rfl), rfl⟩ <;> simp
  · rintro (⟨h2, h1 | h1 | h1⟩ | ⟨h2, h1 | h1 | h1⟩)
    · exact ⟨(-1, 0), Or.inl rfl, by ext <;> simp [h1, h2]⟩
    · exact ⟨(0, 0), Or.inr (Or.inl rfl), by ext <;> simp [h1, h2]⟩
    · exact ⟨(1, 0), Or.inr (Or.inr (Or.inl rfl)), by ext <;> simp [h1, h2]⟩
    · exact ⟨(0, 1), Or.inr (Or.inr (Or.inr (Or.inl rfl))), by ext <;> simp [h1, h2]⟩
    · exact ⟨(1, 1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by ext <;> simp [h1, h2]⟩
    · exact ⟨(2, 1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by ext <;> simp [h1, h2]⟩

/-- Injectivity of `torusHexagon R C` for $R, C \ge 3$. -/
lemma torusHexagon_inj {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) {r₁ r₂ : ZMod R} {c₁ c₂ : ZMod C} :
    torusHexagon R C r₁ c₁ = torusHexagon R C r₂ c₂ ↔ r₁ = r₂ ∧ c₁ = c₂ := by
  refine ⟨fun hEq ↦ ?_, fun ⟨hr, hc⟩ ↦ by rw [hr, hc]⟩
  have hM0 : (torusHexX C c₁, r₁) ∈ torusHexagon R C r₂ c₂ :=
    hEq ▸ (mem_torusHexagon_coords _ _ _).mpr (Or.inl ⟨rfl, Or.inr (Or.inl (by simp))⟩)
  have hM1 : (torusHexX C c₁, r₁ + (1 : ℤ)) ∈ torusHexagon R C r₂ c₂ :=
    hEq ▸ (mem_torusHexagon_coords _ _ _).mpr (Or.inr ⟨rfl, Or.inl (by simp)⟩)
  have hr : r₁ = r₂ := by
    rcases (mem_torusHexagon_coords _ _ _).mp hM0 with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact h0
    · exfalso; rcases (mem_torusHexagon_coords _ _ _).mp hM1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · dsimp only at h0 h1
        exact absurd (hexZModAddIntInj (N := R) (x := r₂) (a := 2) (b := 0) (by omega)
          (by rw [show ((2 : ℤ) : ZMod R) = ((1 : ℤ) : ZMod R) + ((1 : ℤ) : ZMod R) by
                push_cast; ring, ← add_assoc, ← h0, h1]; simp)) (by omega)
      · dsimp only at h0 h1
        have hEq1 : r₂ + ((2 : ℤ) : ZMod R) = r₂ + ((1 : ℤ) : ZMod R) := by
          calc r₂ + ((2 : ℤ) : ZMod R) = (r₂ + (1 : ℤ)) + (1 : ℤ) := by push_cast; ring
            _ = r₁ + (1 : ℤ) := by rw [← h0]
            _ = r₂ + (1 : ℤ) := h1
        exact absurd (hexZModAddIntInj (N := R) (x := r₂) (a := 2) (b := 1) (by omega) hEq1)
          (by omega)
  subst hr; refine ⟨rfl, ?_⟩
  rcases (mem_torusHexagon_coords _ _ _).mp hM0 with ⟨_, hX⟩ | ⟨hY, _⟩
  · rcases hX with h | h | h
    · have hp := congrArg (fun z : ZMod (2 * C) ↦ z.val % 2) h
      rw [torusHexX_val_mod_two (by omega), torusHexX_add_parity (by omega)] at hp; simp at hp
    · exact torusHexX_inj (by omega) (by simpa using h)
    · have hp := congrArg (fun z : ZMod (2 * C) ↦ z.val % 2) h
      rw [torusHexX_val_mod_two (by omega), torusHexX_add_parity (by omega)] at hp; simp at hp
  · exact absurd (by simpa using hY.symm)
      (hexZModAddIntNe (N := R) (x := r₁) (a := 1) (b := 0) (by omega) (by omega))

/-- The toroidal $R \times C$ hexagonal grid positional game on `ZMod (2 * C) × ZMod R`. -/
@[expose] def toroidalHexagonalGridGame (R C : ℕ) :
    PositionalGame (ZMod (2 * C) × ZMod R) where
  board := (Finset.range (2 * C) ×ˢ Finset.range R).image
    (fun p ↦ ((p.1 : ZMod (2 * C)), (p.2 : ZMod R)))
  winningSets := (Finset.range R ×ˢ Finset.range C).image
    (fun p ↦ torusHexagon R C p.1 p.2)
  winningSets_subset_board e he v _ := by
    by_cases hR0 : R = 0; · subst hR0; simp at he
    by_cases hC0 : C = 0; · subst hC0; simp at he
    have : NeZero R := ⟨hR0⟩; have : NeZero (2 * C) := ⟨by omega⟩
    exact Finset.mem_image.mpr ⟨(v.1.val, v.2.val), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (ZMod.val_lt _), Finset.mem_range.mpr (ZMod.val_lt _)⟩,
      by ext <;> simp⟩

lemma mem_toroidalHexagonalGridGame_board {R C : ℕ} (hR : 1 ≤ R) (hC : 1 ≤ C)
    (v : ZMod (2 * C) × ZMod R) : v ∈ (toroidalHexagonalGridGame R C).board := by
  have : NeZero R := ⟨by omega⟩; have : NeZero (2 * C) := ⟨by omega⟩
  exact Finset.mem_image.mpr ⟨(v.1.val, v.2.val), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (ZMod.val_lt _), Finset.mem_range.mpr (ZMod.val_lt _)⟩,
    by ext <;> simp⟩

lemma torusHexagon_mem_winningSets {R C : ℕ} (hR : 1 ≤ R) (hC : 1 ≤ C)
    (r : ZMod R) (c : ZMod C) :
    torusHexagon R C r c ∈ (toroidalHexagonalGridGame R C).winningSets := by
  have : NeZero R := ⟨by omega⟩; have : NeZero C := ⟨by omega⟩
  exact Finset.mem_image.mpr ⟨(r.val, c.val), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (ZMod.val_lt _), Finset.mem_range.mpr (ZMod.val_lt _)⟩, by simp⟩

/-- `toroidalHexagonalGridGame R C` is $6$-uniform for $R, C \ge 3$. -/
theorem toroidalHexagonalGridGame_isUniform {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalHexagonalGridGame R C).IsUniform 6 := by
  intro e he; obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he; exact card_torusHexagon hR hC p.1 p.2

lemma torusHexagon_injOn_range {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    Set.InjOn (fun p : ℕ × ℕ ↦ torusHexagon R C p.1 p.2)
      ↑(Finset.range R ×ˢ Finset.range C) := by
  intro ⟨r₁, c₁⟩ h1 ⟨r₂, c₂⟩ h2 hEq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
  obtain ⟨hr, hc⟩ := (torusHexagon_inj hR hC).mp hEq
  have hrVal := congrArg ZMod.val hr; have hcVal := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt h1.1, ZMod.val_natCast_of_lt h2.1] at hrVal
  rw [ZMod.val_natCast_of_lt h1.2, ZMod.val_natCast_of_lt h2.2] at hcVal
  exact Prod.ext hrVal hcVal

/-- `toroidalHexagonalGridGame R C` has $n = R \cdot C$ winning hexagons for $R, C \ge 3$. -/
@[simp]
theorem toroidalHexagonalGridGame_numWinningSets {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalHexagonalGridGame R C).numWinningSets = R * C := by
  rw [PositionalGame.numWinningSets_def, toroidalHexagonalGridGame,
    Finset.card_image_of_injOn (torusHexagon_injOn_range hR hC)]
  simp [Finset.card_product]

private lemma torusHexX_decomp {C : ℕ} (hC : 1 ≤ C) (x : ZMod (2 * C)) :
    torusHexX C ((x.val / 2 : ℕ) : ZMod C) + ((x.val % 2 : ℕ) : ZMod (2 * C)) = x := by
  have : NeZero C := ⟨by omega⟩; have : NeZero (2 * C) := ⟨by omega⟩
  rw [torusHexX, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt x; omega)]
  have hNat : 2 * (x.val / 2) + x.val % 2 = x.val := by omega
  have hCst : ((2 * (x.val / 2) : ℕ) : ZMod (2 * C)) + ((x.val % 2 : ℕ) : ZMod (2 * C)) =
      ((x.val : ℕ) : ZMod (2 * C)) := by rw [← Nat.cast_add, hNat]
  rw [hCst, ZMod.natCast_zmod_val]

private lemma torusHex_solve_c {C : ℕ} (hC : 1 ≤ C) {c₁ c₂ : ZMod C} {d₁ d₂ : ℤ}
    (hd : (d₁ - d₂) % 2 = 0)
    (hEq : torusHexX C c₁ + (d₁ : ZMod (2 * C)) = torusHexX C c₂ + (d₂ : ZMod (2 * C))) :
    c₁ = c₂ + (((d₂ - d₁) / 2 : ℤ) : ZMod C) := by
  refine torusHexX_inj hC ?_; rw [torusHexX_add hC, torusHexX_intCast hC]
  have h2 : (2 * (((d₂ - d₁) / 2 : ℤ) : ZMod (2 * C))) = ((d₂ - d₁ : ℤ) : ZMod (2 * C)) := by
    rw [← Int.cast_ofNat, ← Int.cast_mul, show 2 * ((d₂ - d₁) / 2) = d₂ - d₁ from by omega]
  rw [h2]; have h1 := eq_sub_of_add_eq hEq; rw [h1]; push_cast; ring

private lemma incWinningSets_toroidalHex {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C)
    (x : ZMod (2 * C)) (y : ZMod R) :
    (toroidalHexagonalGridGame R C).incWinningSets (x, y) =
      if x.val % 2 = 0 then
        {torusHexagon R C y ((x.val / 2 : ℕ) : ZMod C),
         torusHexagon R C (y - 1) ((x.val / 2 : ℕ) : ZMod C),
         torusHexagon R C (y - 1) (((x.val / 2 : ℕ) : ZMod C) - 1)}
      else
        {torusHexagon R C y ((x.val / 2 : ℕ) : ZMod C),
         torusHexagon R C y (((x.val / 2 : ℕ) : ZMod C) + 1),
         torusHexagon R C (y - 1) ((x.val / 2 : ℕ) : ZMod C)} := by
  have hPar : ∀ c : ZMod C, ∀ d : ℤ,
      torusHexX C c + (d : ZMod (2 * C)) = x → (d - (x.val % 2 : ℤ)) % 2 = 0 := fun c d h ↦ by
    have h1 := congrArg (fun z : ZMod (2 * C) ↦ z.val % 2) h
    rw [torusHexX_add_parity (by omega)] at h1; split_ifs at h1 <;> omega
  rcases Nat.mod_two_eq_zero_or_one x.val with hx | hx <;> simp only [hx, ↓reduceIte, one_ne_zero]
  · have hc₀ : torusHexX C ((x.val / 2 : ℕ) : ZMod C) = x := by
      simpa [hx] using torusHexX_decomp (by omega) x
    ext e; simp only [PositionalGame.mem_incWinningSets, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨he, hxy⟩; obtain ⟨⟨rN, cN⟩, _, rfl⟩ := Finset.mem_image.mp he
      rw [mem_torusHexagon_coords] at hxy
      rcases hxy with ⟨rfl, hX⟩ | ⟨hY, hX⟩
      · rcases hX with h | h | h
        · exact absurd (hPar _ (-1) (by simpa using h.symm)) (by omega)
        · left; have hc : (cN : ZMod C) = ((x.val / 2 : ℕ) : ZMod C) :=
            torusHexX_inj (by omega) (by simpa [hc₀] using h.symm)
          rw [hc]
        · exact absurd (hPar _ 1 (by simpa using h.symm)) (by omega)
      · have hr : (rN : ZMod R) = y - 1 := eq_sub_of_add_eq (by simpa using hY.symm)
        rcases hX with h | h | h
        · right; left; have hc : (cN : ZMod C) = ((x.val / 2 : ℕ) : ZMod C) :=
            torusHexX_inj (by omega) (by simpa [hc₀] using h.symm)
          rw [hr, hc]
        · exact absurd (hPar _ 1 (by simpa using h.symm)) (by omega)
        · right; right; have hc := torusHex_solve_c (by omega) (c₁ := (cN : ZMod C))
            (c₂ := ((x.val / 2 : ℕ) : ZMod C)) (d₁ := 2) (d₂ := 0) (by omega)
            (by simpa [hc₀] using h.symm)
          rw [hr, hc, show (((0 - 2 : ℤ) / 2 : ℤ) : ZMod C) = -1 from by norm_num,
            ← sub_eq_add_neg]
    · rintro (rfl | rfl | rfl)
      · exact ⟨torusHexagon_mem_winningSets (by omega) (by omega) _ _,
          (mem_torusHexagon_coords _ _ _).mpr (Or.inl ⟨rfl, Or.inr (Or.inl (by simp [hc₀]))⟩)⟩
      · exact ⟨torusHexagon_mem_winningSets (by omega) (by omega) _ _,
          (mem_torusHexagon_coords _ _ _).mpr (Or.inr ⟨by simp, Or.inl (by simp [hc₀])⟩)⟩
      · refine ⟨torusHexagon_mem_winningSets (by omega) (by omega) _ _,
          (mem_torusHexagon_coords _ _ _).mpr (Or.inr ⟨by simp, Or.inr (Or.inr ?_)⟩)⟩
        rw [sub_eq_add_neg, torusHexX_add (by omega),
          show (-1 : ZMod C) = ((-1 : ℤ) : ZMod C) from by push_cast; ring,
          torusHexX_intCast (by omega)]
        conv_lhs => rw [← hc₀]
        push_cast; ring
  · have hc₀ : torusHexX C ((x.val / 2 : ℕ) : ZMod C) + 1 = x := by
      simpa [hx] using torusHexX_decomp (by omega) x
    ext e; simp only [PositionalGame.mem_incWinningSets, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨he, hxy⟩; obtain ⟨⟨rN, cN⟩, _, rfl⟩ := Finset.mem_image.mp he
      rw [mem_torusHexagon_coords] at hxy
      rcases hxy with ⟨rfl, hX⟩ | ⟨hY, hX⟩
      · rcases hX with h | h | h
        · right; left; have hc := torusHex_solve_c (by omega) (c₁ := (cN : ZMod C))
            (c₂ := ((x.val / 2 : ℕ) : ZMod C)) (d₁ := -1) (d₂ := 1) (by omega)
            (by simpa [hc₀] using h.symm)
          rw [hc, show (((1 - (-1) : ℤ) / 2 : ℤ) : ZMod C) = 1 from by norm_num]
        · exact absurd (hPar _ 0 (by simpa using h.symm)) (by omega)
        · left; have hc := torusHex_solve_c (by omega) (c₁ := (cN : ZMod C))
            (c₂ := ((x.val / 2 : ℕ) : ZMod C)) (d₁ := 1) (d₂ := 1) (by omega)
            (by simpa [hc₀] using h.symm)
          rw [hc]; simp
      · have hr : (rN : ZMod R) = y - 1 := eq_sub_of_add_eq (by simpa using hY.symm)
        rcases hX with h | h | h
        · exact absurd (hPar _ 0 (by simpa using h.symm)) (by omega)
        · right; right; have hc := torusHex_solve_c (by omega) (c₁ := (cN : ZMod C))
            (c₂ := ((x.val / 2 : ℕ) : ZMod C)) (d₁ := 1) (d₂ := 1) (by omega)
            (by simpa [hc₀] using h.symm)
          rw [hr, hc]; simp
        · exact absurd (hPar _ 2 (by simpa using h.symm)) (by omega)
    · rintro (rfl | rfl | rfl)
      · refine ⟨torusHexagon_mem_winningSets (by omega) (by omega) _ _,
          (mem_torusHexagon_coords _ _ _).mpr (Or.inl ⟨rfl, Or.inr (Or.inr ?_)⟩)⟩
        conv_lhs => rw [← hc₀]
        push_cast; ring
      · refine ⟨torusHexagon_mem_winningSets (by omega) (by omega) _ _,
          (mem_torusHexagon_coords _ _ _).mpr (Or.inl ⟨rfl, Or.inl ?_⟩)⟩
        rw [torusHexX_add (by omega), show (1 : ZMod C) = ((1 : ℤ) : ZMod C) from by simp,
          torusHexX_intCast (by omega)]
        conv_lhs => rw [← hc₀]
        push_cast; ring
      · refine ⟨torusHexagon_mem_winningSets (by omega) (by omega) _ _,
          (mem_torusHexagon_coords _ _ _).mpr (Or.inr ⟨by simp, Or.inr (Or.inl ?_)⟩)⟩
        conv_lhs => rw [← hc₀]
        push_cast; ring

/-- `toroidalHexagonalGridGame R C` is $3$-regular for $R, C \ge 3$. -/
theorem toroidalHexagonalGridGame_isRegular {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalHexagonalGridGame R C).IsRegular 3 := by
  intro ⟨x, y⟩ _; rw [PositionalGame.degree_def, incWinningSets_toroidalHex hR hC]
  have hyNe : y ≠ y - 1 := fun h ↦ absurd (hexZModAddIntInj (N := R) (x := y) (a := 0) (b := -1)
    (by omega) (by rw [sub_eq_add_neg] at h; push_cast; rw [← h]; ring)) (by omega)
  have hcNe : ∀ c₀ : ZMod C, c₀ ≠ c₀ - 1 ∧ c₀ ≠ c₀ + 1 := fun c₀ ↦
    ⟨fun h ↦ absurd (hexZModAddIntInj (N := C) (x := c₀) (a := 0) (b := -1) (by omega)
      (by rw [sub_eq_add_neg] at h; push_cast; rw [← h]; ring)) (by omega),
     fun h ↦ absurd (hexZModAddIntInj (N := C) (x := c₀) (a := 0) (b := 1) (by omega)
      (by push_cast; rw [← h]; ring)) (by omega)⟩
  split_ifs
  · rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun hEq ↦ (hcNe _).1 ((torusHexagon_inj hR hC).mp hEq).2
    · simp only [Finset.mem_insert, Finset.mem_singleton, torusHexagon_inj hR hC]
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact hyNe h
  · rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun hEq ↦ hyNe ((torusHexagon_inj hR hC).mp hEq).1
    · simp only [Finset.mem_insert, Finset.mem_singleton, torusHexagon_inj hR hC]
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact (hcNe _).2 h
      · exact hyNe h

private lemma filter_triple_card_le_two {α : Type*} [DecidableEq α] (H₁ H₂ H₃ : α) (P : α → Prop)
    [DecidablePred P] (hNot : ¬ (P H₁ ∧ P H₂ ∧ P H₃)) :
    (({H₁, H₂, H₃} : Finset α).filter P).card ≤ 2 := by
  have hSub : ({H₁, H₂, H₃} : Finset α).filter P ⊆
      if P H₁ then if P H₂ then {H₁, H₂} else {H₁, H₃} else {H₂, H₃} := by
    intro H hH; obtain ⟨hIn, hP⟩ := Finset.mem_filter.mp hH
    simp only [Finset.mem_insert, Finset.mem_singleton] at hIn
    split_ifs with h1 h2
    · rcases hIn with rfl | rfl | rfl <;> [simp; simp; exact absurd ⟨h1, h2, hP⟩ hNot]
    · rcases hIn with rfl | rfl | rfl <;> [simp; exact absurd hP h2; simp]
    · rcases hIn with rfl | rfl | rfl <;> [exact absurd hP h1; simp; simp]
  refine (Finset.card_le_card hSub).trans ?_
  split_ifs <;> exact (Finset.card_insert_le _ _).trans (by simp)

/-- `toroidalHexagonalGridGame R C` has maximum codegree at most $2$ for $R, C \ge 3$. -/
theorem toroidalHexagonalGridGame_hasMaxCodegree {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalHexagonalGridGame R C).HasMaxCodegree 2 := by
  intro ⟨x, y⟩ _ ⟨vx, vy⟩ _ huv
  rw [PositionalGame.codegree_def, PositionalGame.pairWinningSets_def]
  have hSub : (toroidalHexagonalGridGame R C).winningSets.filter
      (fun e ↦ (x, y) ∈ e ∧ (vx, vy) ∈ e) =
      ((toroidalHexagonalGridGame R C).incWinningSets (x, y)).filter ((vx, vy) ∈ ·) := by
    rw [PositionalGame.incWinningSets_def]; ext e; simp [and_assoc]
  rw [hSub, incWinningSets_toroidalHex hR hC]
  have hyN1 : y ≠ y - 1 := fun h ↦ absurd (hexZModAddIntInj (N := R) (x := y) (a := 0) (b := -1)
    (by omega) (by rw [sub_eq_add_neg] at h; push_cast; rw [← h]; ring)) (by omega)
  have hyP1 : y + (1 : ℤ) ≠ y := fun h ↦
    absurd (hexZModAddIntInj (N := R) (x := y) (a := 1) (b := 0) (by omega) (by simpa using h))
      (by omega)
  have hyPN : y + (1 : ℤ) ≠ y - 1 := fun h ↦
    absurd (hexZModAddIntInj (N := R) (x := y) (a := 1) (b := -1) (by omega)
      (by simpa [sub_eq_add_neg] using h)) (by omega)
  let c₀ : ZMod C := ((x.val / 2 : ℕ) : ZMod C)
  rcases Nat.mod_two_eq_zero_or_one x.val with hx | hx <;> simp only [hx, ↓reduceIte, one_ne_zero]
  · refine filter_triple_card_le_two _ _ _ _ fun ⟨h1, h2, h3⟩ ↦ huv ?_
    have hc₀ : torusHexX C c₀ = x := by simpa [c₀, hx] using torusHexX_decomp (by omega) x
    rcases (mem_torusHexagon_coords _ _ _).mp h1 with ⟨rfl, _⟩ | ⟨hY, _⟩
    · rcases (mem_torusHexagon_coords _ _ _).mp h2 with ⟨hY2, _⟩ | ⟨_, hx2⟩
      · exact absurd hY2 hyN1
      rcases (mem_torusHexagon_coords _ _ _).mp h3 with ⟨hY3, _⟩ | ⟨_, hx3⟩
      · exact absurd hY3 hyN1
      rw [sub_eq_add_neg, torusHexX_add (by omega),
        show (-1 : ZMod C) = ((-1 : ℤ) : ZMod C) from by push_cast; ring,
        torusHexX_intCast (by omega), hc₀] at hx3
      rw [hc₀] at hx2
      dsimp only at hx2 hx3
      have hAddEq : ∀ a b : ℤ, (a - b).natAbs < 2 * C →
          x + (a : ZMod (2 * C)) = x + (b : ZMod (2 * C)) → a = b :=
        fun a b hd h ↦ hexZModAddIntInj hd h
      have hx3' : vx = x + (-2 : ℤ) ∨ vx = x + (-1 : ℤ) ∨ vx = x + (0 : ℤ) := by
        rcases hx3 with k | k | k
        · exact Or.inl (by rw [k]; push_cast; ring)
        · exact Or.inr (Or.inl (by rw [k]; push_cast; ring))
        · exact Or.inr (Or.inr (by rw [k]; push_cast; ring))
      have hvx : vx = x := by
        rcases hx2 with g | g | g <;> rcases hx3' with k | k | k
        · simpa using g
        · exact absurd (hAddEq 0 (-1) (by omega) (g.symm.trans k)) (by omega)
        · simpa using g
        · exact absurd (hAddEq 1 (-2) (by omega) (g.symm.trans k)) (by omega)
        · exact absurd (hAddEq 1 (-1) (by omega) (g.symm.trans k)) (by omega)
        · exact absurd (hAddEq 1 0 (by omega) (g.symm.trans k)) (by omega)
        · exact absurd (hAddEq 2 (-2) (by omega) (g.symm.trans k)) (by omega)
        · exact absurd (hAddEq 2 (-1) (by omega) (g.symm.trans k)) (by omega)
        · exact absurd (hAddEq 2 0 (by omega) (g.symm.trans k)) (by omega)
      subst hvx; rfl
    · rcases (mem_torusHexagon_coords _ _ _).mp h2 with ⟨hY2, _⟩ | ⟨hY2, _⟩
      · exact absurd (hY.symm.trans hY2) hyPN
      · exact absurd (by simpa using hY.symm.trans hY2) hyP1
  · refine filter_triple_card_le_two _ _ _ _ fun ⟨h1, h2, h3⟩ ↦ huv ?_
    have hc₀ : torusHexX C c₀ + 1 = x := by simpa [c₀, hx] using torusHexX_decomp (by omega) x
    rcases (mem_torusHexagon_coords _ _ _).mp h1 with ⟨rfl, hx1⟩ | ⟨hY, _⟩
    · rcases (mem_torusHexagon_coords _ _ _).mp h3 with ⟨hY3, _⟩ | _
      · exact absurd hY3 hyN1
      rcases (mem_torusHexagon_coords _ _ _).mp h2 with ⟨_, hx2⟩ | ⟨hY2, _⟩
      · rw [torusHexX_add (by omega), show (1 : ZMod C) = ((1 : ℤ) : ZMod C) from by simp,
          torusHexX_intCast (by omega)] at hx2
        dsimp only at hx1 hx2
        have hAddEq : ∀ a b : ℤ, (a - b).natAbs < 2 * C →
            torusHexX C c₀ + (a : ZMod (2 * C)) = torusHexX C c₀ + (b : ZMod (2 * C)) →
            a = b := fun a b hd h ↦ hexZModAddIntInj hd h
        have hx2' : vx = torusHexX C c₀ + (1 : ℤ) ∨
            vx = torusHexX C c₀ + (2 : ℤ) ∨ vx = torusHexX C c₀ + (3 : ℤ) := by
          rcases hx2 with k | k | k
          · exact Or.inl (by rw [k]; push_cast; ring)
          · exact Or.inr (Or.inl (by rw [k]; push_cast; ring))
          · exact Or.inr (Or.inr (by rw [k]; push_cast; ring))
        have hvx : vx = x := by
          rcases hx1 with h | h | h <;> rcases hx2' with k | k | k
          · exact absurd (hAddEq (-1) 1 (by omega) (h.symm.trans k)) (by omega)
          · exact absurd (hAddEq (-1) 2 (by omega) (h.symm.trans k)) (by omega)
          · exact absurd (hAddEq (-1) 3 (by omega) (h.symm.trans k)) (by omega)
          · exact absurd (hAddEq 0 1 (by omega) (h.symm.trans k)) (by omega)
          · exact absurd (hAddEq 0 2 (by omega) (h.symm.trans k)) (by omega)
          · exact absurd (hAddEq 0 3 (by omega) (h.symm.trans k)) (by omega)
          · rw [k, ← hc₀, Int.cast_one]
          · exact absurd (hAddEq 1 2 (by omega) (h.symm.trans k)) (by omega)
          · exact absurd (hAddEq 1 3 (by omega) (h.symm.trans k)) (by omega)
        subst hvx; rfl
      · exact absurd (by simpa using hY2) hyP1.symm
    · rcases (mem_torusHexagon_coords _ _ _).mp h3 with ⟨hY3, _⟩ | ⟨hY3, _⟩
      · exact absurd (hY.symm.trans hY3) hyPN
      · exact absurd (by simpa using hY.symm.trans hY3) hyP1

/-- Instantiation of Table 2 LP bounds on `toroidalHexagonalGridGame R C` ($R, C \ge 3$,
$k = 6, \ell = 3, q = 2$). -/
theorem toroidalHexagonalGridGame_table2 {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    ((toroidalHexagonalGridGame R C).pairingScore 1 : ℝ) ≤
      1 * ((toroidalHexagonalGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalHexagonalGridGame R C).pairingScore 2 : ℝ) ≤
      1 * ((toroidalHexagonalGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalHexagonalGridGame R C).pairingScore 3 : ℝ) ≤
      (85 / 96 : ℝ) * ((toroidalHexagonalGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalHexagonalGridGame R C).pairingScore 4 : ℝ) ≤
      (11 / 32 : ℝ) * ((toroidalHexagonalGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalHexagonalGridGame R C).pairingScore 5 : ℝ) ≤
      (7 / 64 : ℝ) * ((toroidalHexagonalGridGame R C).numWinningSets : ℝ) ∧
    ((toroidalHexagonalGridGame R C).pairingScore 6 : ℝ) ≤
      (1 / 64 : ℝ) * ((toroidalHexagonalGridGame R C).numWinningSets : ℝ) := by
  have hU := toroidalHexagonalGridGame_isUniform hR hC
  have hReg := toroidalHexagonalGridGame_isRegular hR hC
  have hCod := toroidalHexagonalGridGame_hasMaxCodegree hR hC
  exact ⟨PositionalGame.table2_hexagonal_s1 hU hReg hCod,
    PositionalGame.table2_hexagonal_s2 hU hReg hCod,
    PositionalGame.table2_hexagonal_s3 hU hReg hCod,
    PositionalGame.table2_hexagonal_s4 hU hReg hCod,
    PositionalGame.table2_hexagonal_s5 hU hReg hCod,
    PositionalGame.table2_hexagonal_s6 hU hReg hCod⟩

private def torusHexHorizInv {R C : ℕ} (v : ZMod (2 * C) × ZMod R) : ZMod (2 * C) × ZMod R :=
  (if v.1.val % 2 = 0 then v.1 + 1 else v.1 - 1, v.2)

private lemma torusHexHorizInv_invol {R C : ℕ} (hC : 1 ≤ C) (v : ZMod (2 * C) × ZMod R) :
    torusHexHorizInv (torusHexHorizInv v) = v ∧ torusHexHorizInv v ≠ v := by
  have : NeZero (2 * C) := ⟨by omega⟩
  rcases Nat.mod_two_eq_zero_or_one v.1.val with hx | hx
  · have hPlusVal : (v.1 + 1).val = v.1.val + 1 := by
      have hCst : ((v.1.val + 1 : ℕ) : ZMod (2 * C)) = v.1 + 1 := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [← hCst, ZMod.val_natCast_of_lt (by have := ZMod.val_lt v.1; omega)]
    refine ⟨by simp [torusHexHorizInv, hx, show (v.1 + 1).val % 2 = 1 from by omega], fun hEq ↦ ?_⟩
    simp only [torusHexHorizInv, hx, ↓reduceIte] at hEq
    exact hexZModAddIntNe (N := 2 * C) (x := v.1) (a := 1) (b := 0) (by omega) (by omega)
      (by simpa using congrArg Prod.fst hEq)
  · have hSubVal : (v.1 - 1).val = v.1.val - 1 := by
      have hCst : ((v.1.val - 1 : ℕ) : ZMod (2 * C)) = v.1 - 1 := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
      rw [← hCst, ZMod.val_natCast_of_lt (by have := ZMod.val_lt v.1; omega)]
    refine ⟨by simp [torusHexHorizInv, hx, show (v.1 - 1).val % 2 = 0 from by omega], fun hEq ↦ ?_⟩
    simp only [torusHexHorizInv, hx, one_ne_zero, ↓reduceIte] at hEq
    exact hexZModAddIntNe (N := 2 * C) (x := v.1) (a := -1) (b := 0) (by omega) (by omega)
      (by push_cast; simpa [sub_eq_add_neg] using congrArg Prod.fst hEq)

/-- **Observation 15 on the Toroidal Hexagonal Grid**: on `toroidalHexagonalGridGame R C`
($R, C \ge 3$) with $n = R \cdot C$ hexagons,
$\mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 1) = \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 1) =
 \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 2) = \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 2) = n$
and
$\mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 5) = \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 5) =
 \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 6) = \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 6) = 0$.
-/
theorem obs_hexa_s1256_torus {R C : ℕ} (hR : 3 ≤ R) (hC : 3 ≤ C) :
    (toroidalHexagonalGridGame R C).score 1 = (toroidalHexagonalGridGame R C).numWinningSets ∧
    (toroidalHexagonalGridGame R C).pairingScore 1 =
      (toroidalHexagonalGridGame R C).numWinningSets ∧
    (toroidalHexagonalGridGame R C).score 2 = (toroidalHexagonalGridGame R C).numWinningSets ∧
    (toroidalHexagonalGridGame R C).pairingScore 2 =
      (toroidalHexagonalGridGame R C).numWinningSets ∧
    (toroidalHexagonalGridGame R C).score 5 = 0 ∧
    (toroidalHexagonalGridGame R C).pairingScore 5 = 0 ∧
    (toroidalHexagonalGridGame R C).score 6 = 0 ∧
    (toroidalHexagonalGridGame R C).pairingScore 6 = 0 := by
  let P : Pairing (toroidalHexagonalGridGame R C).board :=
    hexPairingOfInvolution (toroidalHexagonalGridGame R C).board
      (toroidalHexagonalGridGame R C).board torusHexHorizInv (Finset.Subset.refl _)
      (fun _ _ ↦ mem_toroidalHexagonalGridGame_board (by omega) (by omega) _)
      (fun v _ ↦ (torusHexHorizInv_invol (by omega) v).1)
      (fun v _ ↦ (torusHexHorizInv_invol (by omega) v).2)
  have hCov : ∀ e ∈ (toroidalHexagonalGridGame R C).winningSets,
      2 ≤ (P.pairs.filter (· ⊆ e)).card := by
    intro e he; obtain ⟨⟨rNat, cNat⟩, _, rfl⟩ := Finset.mem_image.mp he
    have hx₀Even : (torusHexX C (cNat : ZMod C)).val % 2 = 0 := torusHexX_val_mod_two (by omega) _
    let x₀ := torusHexX C (cNat : ZMod C); let r : ZMod R := (rNat : ZMod R)
    let pBot : Finset (ZMod (2 * C) × ZMod R) := {(x₀, r), (x₀ + 1, r)}
    let pTop : Finset (ZMod (2 * C) × ZMod R) := {(x₀, r + 1), (x₀ + 1, r + 1)}
    have hpMem : ∀ y₀ : ZMod R, ({(x₀, y₀), (x₀ + 1, y₀)} : Finset _) ∈ P.pairs := fun y₀ ↦
      Finset.mem_image.mpr ⟨(x₀, y₀), mem_toroidalHexagonalGridGame_board (by omega) (by omega) _,
        by dsimp only [torusHexHorizInv, x₀]; rw [ite_eq_left hx₀Even]⟩
    have hpBotSub : pBot ⊆ torusHexagon R C r cNat := fun _ hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact (mem_torusHexagon_coords _ _ _).mpr (Or.inl ⟨rfl, Or.inr (Or.inl (by simp [x₀]))⟩)
      · rw [Finset.mem_singleton.mp hv']
        exact (mem_torusHexagon_coords _ _ _).mpr (Or.inl ⟨rfl, Or.inr (Or.inr (by simp [x₀]))⟩)
    have hpTopSub : pTop ⊆ torusHexagon R C r cNat := fun _ hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact (mem_torusHexagon_coords _ _ _).mpr (Or.inr ⟨by simp, Or.inl (by simp [x₀])⟩)
      · rw [Finset.mem_singleton.mp hv']
        exact (mem_torusHexagon_coords _ _ _).mpr (Or.inr ⟨by simp, Or.inr (Or.inl (by simp [x₀]))⟩)
    have hpNe : pBot ≠ pTop := fun hEq ↦ by
      have hM : (x₀, r) ∈ pTop := hEq ▸ Finset.mem_insert_self _ _
      simp only [pTop, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hM
      rcases hM with ⟨_, hrEq⟩ | ⟨_, hrEq⟩ <;>
        exact hexZModAddIntNe (N := R) (x := r) (a := 0) (b := 1) (by omega) (by omega)
          (by simpa using hrEq)
    have hSub2 : ({pBot, pTop} : Finset (Finset (ZMod (2 * C) × ZMod R))) ⊆
        P.pairs.filter (· ⊆ torusHexagon R C r cNat) := fun _ hq ↦ by
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Finset.mem_filter.mpr ⟨hpMem r, hpBotSub⟩
      · rw [Finset.mem_singleton.mp hq']; exact Finset.mem_filter.mpr ⟨hpMem (r + 1), hpTopSub⟩
    exact (Finset.card_pair hpNe).symm.le.trans (Finset.card_le_card hSub2)
  have hUnif := toroidalHexagonalGridGame_isUniform hR hC
  have h1 := (toroidalHexagonalGridGame R C).pairingScore_eq_numWinningSets_of_pairs_subset
    P (by omega : 1 ≤ 2) hCov
  have h2 := (toroidalHexagonalGridGame R C).pairingScore_eq_numWinningSets_of_pairs_subset
    P (by omega : 2 ≤ 2) hCov
  have h5 := (toroidalHexagonalGridGame R C).score_eq_zero_of_pairs_subset hUnif
    P (by omega : 6 + 1 - 2 ≤ 5) (by omega : 5 ≤ 6) hCov
  have h6 := (toroidalHexagonalGridGame R C).score_eq_zero_of_pairs_subset hUnif
    P (by omega : 6 + 1 - 2 ≤ 6) (by omega : 6 ≤ 6) hCov
  exact ⟨h1.2, h1.1, h2.2, h2.1, h5.1, h5.2, h6.1, h6.2⟩

end ToroidalHexagonalGrid

end Papers.arxiv_2603_05007
