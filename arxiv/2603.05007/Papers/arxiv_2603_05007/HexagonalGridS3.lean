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
public import Papers.arxiv_2603_05007.HexagonalGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6.2: Flower Pairing and Theorem 16 (`s = 3`, Dual `s = 4`)

This module formalizes Section 6.2 of Duchêne, Gledel, and Stojaković, *"Positional $s$-of-$k$
games"* (`arXiv:2603.05007v1`): the Flower Pairing configuration (`FlowerPairingConfig`) and
Theorem 16 on abstract $6$-uniform games, on toroidal hexagonal
grids `toroidalHexagonalGridGame (3 * A) (3 * B)` (exact), and on finite planar hexagonal grids
`hexagonalGridGame R C` (up to $O(R + C)$ boundary loss), together with the Table 1 dual upper
bound $\mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 4) \le n / 4$.

## Main declarations

- `Papers.arxiv_2603_05007.FlowerPairingConfig`
- `Papers.arxiv_2603_05007.card_good_flowerHexagons_ge`
- `Papers.arxiv_2603_05007.thm_hex_s3_pairing_nat`, `Papers.arxiv_2603_05007.thm_hex_s3_pairing`
- `Papers.arxiv_2603_05007.thm_hex_s4_upper_of_flowerPairing`
- `Papers.arxiv_2603_05007.torusFlowerPairingConfig`
- `Papers.arxiv_2603_05007.thm_hex_s3_pairing_torus`
- `Papers.arxiv_2603_05007.thm_hex_s3_pairing_planar`

## Source correspondence

- `main_journal.tex`, Section 6.2 (`\label{sec:hexagon}`,
  lines 813–863): Theorem 16 (`\label{thm:hex-s3-pairing}`, Figure 17).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

/-! ## Section 6.2: Flower Pairing and Theorem 16 (`s = 3`) -/

section FlowerPairing

variable {V : Type*} [DecidableEq V]

private lemma card_good_flowerHexagons_aux (F : Finset (Finset V)) (M : Finset V) (K : ℕ)
    (hCard6 : ∀ H ∈ F, H.card ≤ 6) (hSumGe : K ≤ ∑ H ∈ F, (H ∩ M).card) :
    K ≤ 2 * F.card + 4 * (F.filter (fun H ↦ 3 ≤ (H ∩ M).card)).card := by
  let Fgood := F.filter (fun H ↦ 3 ≤ (H ∩ M).card)
  let Fbad := F.filter (fun H ↦ ¬ (3 ≤ (H ∩ M).card))
  have hSplitSum : ∑ H ∈ F, (H ∩ M).card =
      (∑ H ∈ Fgood, (H ∩ M).card) + (∑ H ∈ Fbad, (H ∩ M).card) :=
    (Finset.sum_filter_add_sum_filter_not F (fun H ↦ 3 ≤ (H ∩ M).card) _).symm
  have hSplitCard : F.card = Fgood.card + Fbad.card := by
    simpa [Fgood, Fbad] using (Finset.sum_filter_add_sum_filter_not F
      (fun H ↦ 3 ≤ (H ∩ M).card) (fun _ ↦ (1 : ℕ))).symm
  have hGoodLe : ∑ H ∈ Fgood, (H ∩ M).card ≤ 6 * Fgood.card := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 6) fun H hH ↦ ?_).trans ?_
    · exact (Finset.card_le_card Finset.inter_subset_left).trans
        (hCard6 H (Finset.mem_filter.mp hH).1)
    · simp only [Finset.sum_const, smul_eq_mul, mul_comm, le_rfl]
  have hBadLe : ∑ H ∈ Fbad, (H ∩ M).card ≤ 2 * Fbad.card := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 2) fun H hH ↦ ?_).trans ?_
    · have := (Finset.mem_filter.mp hH).2; omega
    · simp only [Finset.sum_const, smul_eq_mul, mul_comm, le_rfl]
  dsimp only [Fgood, Fbad] at hSplitSum hSplitCard hGoodLe hBadLe; omega

/-- **Flower-Hexagon Counting Lemma (Theorem 16 proof)**: if `F` is a family of hexagons of size
at most $6$ and `3 * F.card ≤ ∑ H ∈ F, (H ∩ M).card`, then `F.card ≤ 4 * m₁` where
$m_1 = |\{H \in F \mid 3 \le |H \cap M|\}|$. -/
lemma card_good_flowerHexagons_ge (F : Finset (Finset V)) (M : Finset V)
    (hCard6 : ∀ H ∈ F, H.card ≤ 6) (hSumGe : 3 * F.card ≤ ∑ H ∈ F, (H ∩ M).card) :
    F.card ≤ 4 * (F.filter (fun H ↦ 3 ≤ (H ∩ M).card)).card := by
  have := card_good_flowerHexagons_aux F M (3 * F.card) hCard6 hSumGe; omega

/-- A **Flower Pairing Configuration** (Figure 17) on a $6$-uniform positional
game `G`: a pairing `P : Pairing G.board` and a partition of `G.winningSets` into `petalHexagons`
($2/3$) and `flowerHexagons` ($1/3$). -/
structure FlowerPairingConfig (G : PositionalGame V) where
  /-- The flower pairing on `G.board`. -/
  pairing : Pairing G.board
  /-- The $2n/3$ non-flower (petal) hexagons, each containing 3 paired edges. -/
  petalHexagons : Finset (Finset V)
  /-- The $n/3$ purple flower hexagons. -/
  flowerHexagons : Finset (Finset V)
  /-- `petalHexagons` and `flowerHexagons` are disjoint. -/
  disjoint_petal_flower : Disjoint petalHexagons flowerHexagons
  /-- `petalHexagons` and `flowerHexagons` partition `G.winningSets`. -/
  union_eq_winningSets : petalHexagons ∪ flowerHexagons = G.winningSets
  /-- There are twice as many petal hexagons as flower hexagons ($2n/3$ and $n/3$). -/
  card_petal_eq_two_mul : petalHexagons.card = 2 * flowerHexagons.card
  /-- Every petal hexagon contains at least $3$ pairs of `pairing`. -/
  three_pairs_in_petal : ∀ H ∈ petalHexagons, 3 ≤ (pairing.pairs.filter (· ⊆ H)).card
  /-- Distinct flower hexagons are vertex-disjoint. -/
  flower_pairwiseDisjoint : (flowerHexagons : Set (Finset V)).PairwiseDisjoint id
  /-- At least $3 \cdot |\mathrm{flowerHexagons}|$ pairs of `pairing` lie in the flower union. -/
  three_mul_le_flower_pairs :
    3 * flowerHexagons.card ≤ (pairing.pairs.filter (· ⊆ flowerHexagons.biUnion id)).card

lemma FlowerPairingConfig.three_mul_le_sum_flower_inter {G : PositionalGame V}
    (cfg : FlowerPairingConfig G) {M : Finset V} (hM : cfg.pairing.IsTransversal M) :
    3 * cfg.flowerHexagons.card ≤ ∑ H ∈ cfg.flowerHexagons, (H ∩ M).card := by
  have hBiEq : ∑ H ∈ cfg.flowerHexagons, (H ∩ M).card =
      ((cfg.flowerHexagons.biUnion id) ∩ M).card := by
    have hDisj : (cfg.flowerHexagons : Set (Finset V)).PairwiseDisjoint (fun H ↦ H ∩ M) :=
      fun _ h₁ _ h₂ hne ↦ (cfg.flower_pairwiseDisjoint h₁ h₂ hne).mono
        Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hDisj]; congr 1; ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter, id_eq]
    exact ⟨fun ⟨H, hH, hxH, hxM⟩ ↦ ⟨⟨H, hH, hxH⟩, hxM⟩, fun ⟨⟨H, hH, hxH⟩, hxM⟩ ↦ ⟨H, hH, hxH, hxM⟩⟩
  rw [hBiEq]
  exact PositionalGame.card_inter_ge_of_pairs_subset cfg.pairing hM cfg.three_mul_le_flower_pairs

/-- **Theorem 16 (`\label{thm:hex-s3-pairing}`, natural-number scaling)**: for any $6$-uniform
hexagonal grid game `G` with a flower pairing configuration `cfg`,
$3 \cdot |\mathcal{F}| \le 4 \cdot G.\mathrm{pairingGuaranteedScore}\ 3\ \mathrm{cfg.pairing}$ and
$3 \cdot |\mathcal{F}| \le 4 \cdot \mathrm{SC}_2(G, 3)$. -/
theorem thm_hex_s3_pairing_nat {G : PositionalGame V} (hUnif : G.IsUniform 6)
    (cfg : FlowerPairingConfig G) :
    3 * G.numWinningSets ≤ 4 * G.pairingGuaranteedScore 3 cfg.pairing ∧
      3 * G.numWinningSets ≤ 4 * G.pairingScore 3 := by
  have hGuar : 3 * G.numWinningSets ≤ 4 * G.pairingGuaranteedScore 3 cfg.pairing := by
    obtain ⟨M, hM, hInf⟩ := Finset.exists_mem_eq_inf' cfg.pairing.transversals_nonempty
      (G.terminalScore 3)
    rw [PositionalGame.pairingGuaranteedScore_def, hInf]
    have hTrans : cfg.pairing.IsTransversal M := (Pairing.mem_transversals.mp hM).2
    have hGoodSplit : G.terminalScore 3 M =
        (cfg.petalHexagons.filter (fun H ↦ 3 ≤ (H ∩ M).card)).card +
          (cfg.flowerHexagons.filter (fun H ↦ 3 ≤ (H ∩ M).card)).card := by
      rw [PositionalGame.terminalScore_def, PositionalGame.goodWinningSets_def,
        ← cfg.union_eq_winningSets, Finset.filter_union]
      exact Finset.card_union_of_disjoint
        (cfg.disjoint_petal_flower.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hPetalAll : cfg.petalHexagons.filter (fun H ↦ 3 ≤ (H ∩ M).card) = cfg.petalHexagons := by
      ext H; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hH
      exact PositionalGame.card_inter_ge_of_pairs_subset cfg.pairing hTrans
        (cfg.three_pairs_in_petal H hH)
    have hFlowerGood := card_good_flowerHexagons_ge cfg.flowerHexagons M
      (fun H hH ↦ (hUnif H (cfg.union_eq_winningSets ▸ Finset.mem_union_right _ hH)).le)
      (cfg.three_mul_le_sum_flower_inter hTrans)
    have hTotalWin : G.numWinningSets = 3 * cfg.flowerHexagons.card := by
      rw [PositionalGame.numWinningSets_def, ← cfg.union_eq_winningSets,
        Finset.card_union_of_disjoint cfg.disjoint_petal_flower, cfg.card_petal_eq_two_mul]
      omega
    rw [hGoodSplit, hPetalAll, cfg.card_petal_eq_two_mul, hTotalWin]; omega
  exact ⟨hGuar, hGuar.trans (Nat.mul_le_mul_left 4
    (G.pairingGuaranteedScore_le_pairingScore 3 cfg.pairing))⟩

/-- **Theorem 16**: $\frac{3}{4} n \le \mathrm{SC}_2(G, 3)$. -/
theorem thm_hex_s3_pairing {G : PositionalGame V} (hUnif : G.IsUniform 6)
    (cfg : FlowerPairingConfig G) :
    3 * (G.numWinningSets : ℝ) / 4 ≤ (G.pairingScore 3 : ℝ) := by
  have hNat : ((3 * G.numWinningSets : ℕ) : ℝ) ≤ ((4 * G.pairingScore 3 : ℕ) : ℝ) := by
    exact_mod_cast (thm_hex_s3_pairing_nat hUnif cfg).2
  push_cast at hNat; linarith

/-- **Table 1 Dual Upper Bound at $s = 4$ from Theorem 16**: $4 \cdot \mathrm{SC}(G, 4) \le n$. -/
theorem thm_hex_s4_upper_of_flowerPairing {G : PositionalGame V} (hUnif : G.IsUniform 6)
    (cfg : FlowerPairingConfig G) :
    4 * G.score 4 ≤ G.numWinningSets := by
  have hBF : 3 * G.numWinningSets ≤ 4 * G.scoreBreakerFirst 3 :=
    (thm_hex_s3_pairing_nat hUnif cfg).2.trans
      (Nat.mul_le_mul_left 4 (G.pairingScore_le_scoreBreakerFirst 3))
  have hDual := G.obs_one_exact_duality hUnif (by omega : 4 ≤ 6 + 1)
  change G.score 4 + G.scoreBreakerFirst 3 = G.numWinningSets at hDual; omega

/-- Concrete non-vacuity witness for `FlowerPairingConfig` on `ℤ × ℤ`. -/
@[expose] def flowerUnitCellGame : PositionalGame (ℤ × ℤ) where
  board := unitHexagon 0 1 ∪ unitHexagon 0 5 ∪ unitHexagon 0 9
  winningSets := {unitHexagon 0 1, unitHexagon 0 5, unitHexagon 0 9}
  winningSets_subset_board e he _ hx := by
    rcases Finset.mem_insert.mp he with rfl | he1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · rcases Finset.mem_insert.mp he1 with rfl | he2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
      · rw [Finset.mem_singleton.mp he2] at hx; exact Finset.mem_union_right _ hx

/-- `flowerUnitCellGame` is $6$-uniform. -/
lemma flowerUnitCellGame_isUniform : flowerUnitCellGame.IsUniform 6 := fun e he ↦ by
  rcases Finset.mem_insert.mp he with rfl | he1
  · exact card_unitHexagon 0 1
  · rcases Finset.mem_insert.mp he1 with rfl | he2
    · exact card_unitHexagon 0 5
    · rw [Finset.mem_singleton.mp he2]; exact card_unitHexagon 0 9

/-- Explicit `FlowerPairingConfig` instance on `flowerUnitCellGame`. -/
def flowerUnitCellConfig : FlowerPairingConfig flowerUnitCellGame where
  pairing :=
    { pairs :=
        {{(1, 0), (2, 0)}, {(3, 0), (4, 1)}, {(2, 1), (3, 1)},
         {(9, 0), (10, 0)}, {(11, 0), (12, 1)}, {(10, 1), (11, 1)},
         {(17, 0), (18, 0)}, {(19, 0), (20, 1)}, {(18, 1), (19, 1)}}
      subset_board := by decide
      card_eq_two := by decide
      pairwiseDisjoint := fun p hp q hq hne ↦ by revert p q hp hq hne; decide }
  petalHexagons := {unitHexagon 0 1, unitHexagon 0 5}
  flowerHexagons := {unitHexagon 0 9}
  disjoint_petal_flower := by decide
  union_eq_winningSets := by decide
  card_petal_eq_two_mul := by decide
  three_pairs_in_petal := by decide
  flower_pairwiseDisjoint := fun p hp q hq hne ↦ by revert p q hp hq hne; decide
  three_mul_le_flower_pairs := by decide

end FlowerPairing


/-! ## Section 6.2b: Theorem 16 on Toroidal & Planar Hexagonal Grids -/

section ConcreteFlowerInstantiations

private def hexFlowerInv (p : ℤ × ℤ) : ℤ × ℤ :=
  let m := (p.2 + p.1 / 2) % 3
  if p.1 % 2 = 0 then
    if m = 0 then (p.1 - 1, p.2 - 1) else if m = 1 then (p.1 - 1, p.2) else (p.1 + 1, p.2)
  else
    if m = 1 then (p.1 + 1, p.2 + 1) else if m = 0 then (p.1 + 1, p.2) else (p.1 - 1, p.2)

private lemma hexFlowerInv_invol (p : ℤ × ℤ) :
    hexFlowerInv (hexFlowerInv p) = p ∧ (hexFlowerInv p).1 ≠ p.1 := by
  rcases p with ⟨x, y⟩; dsimp only [hexFlowerInv]
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
  · have hm : (y + x / 2) % 3 = 0 ∨ (y + x / 2) % 3 = 1 ∨ (y + x / 2) % 3 = 2 := by omega
    rcases hm with h0 | h1 | h2
    · refine ⟨?_, by simp [hx, h0]⟩
      first
      | simp [hx, h0, show (x - 1) % 2 = 1 from by omega,
          show ((y - 1) + (x - 1) / 2) % 3 = 1 from by omega]
      | simp [hx, h0, show (x + 1) % 2 = 0 from by omega,
          show (y + (x + 1) / 2) % 3 = 1 from by omega]
    · refine ⟨?_, by simp [hx, h1]⟩
      first
      | simp [hx, h1, show (x - 1) % 2 = 1 from by omega,
          show (y + (x - 1) / 2) % 3 = 0 from by omega]
      | simp [hx, h1, show (x + 1) % 2 = 0 from by omega,
          show ((y + 1) + (x + 1) / 2) % 3 = 0 from by omega]
    · refine ⟨?_, by simp [hx, h2]⟩
      first
      | simp [hx, h2, show (x + 1) % 2 = 1 from by omega,
          show (y + (x + 1) / 2) % 3 = 2 from by omega]
      | simp [hx, h2, show (x - 1) % 2 = 0 from by omega,
          show (y + (x - 1) / 2) % 3 = 2 from by omega]

private lemma hexFlowerInv_fst_eq (p : ℤ × ℤ) :
    (hexFlowerInv p).1 = p.1 - 1 ∨ (hexFlowerInv p).1 = p.1 + 1 := by
  dsimp only [hexFlowerInv]; split_ifs <;> simp

private lemma pair_ne_of_left_notMem {a₁ b₁ a₂ b₂ : ℤ × ℤ} (h : a₁ ≠ a₂ ∧ a₁ ≠ b₂) :
    ({a₁, b₁} : Finset (ℤ × ℤ)) ≠ {a₂, b₂} := fun hEq ↦ by
  have hm : a₁ ∈ ({a₂, b₂} : Finset (ℤ × ℤ)) := hEq ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hm with h1 | h2
  · exact h.1 h1
  · exact h.2 (Finset.mem_singleton.mp h2)

private lemma hexFlowerInv_petal_pairs {r c : ℤ} (hNe : (r + c) % 3 ≠ 0) :
    ∃ q₁ q₂ q₃ : Finset (ℤ × ℤ),
      (∀ q ∈ ({q₁, q₂, q₃} : Finset (Finset (ℤ × ℤ))),
        q ∈ (unitHexagon r c).image (fun u ↦ ({u, hexFlowerInv u} : Finset (ℤ × ℤ))) ∧
          q ⊆ unitHexagon r c) ∧
      ({q₁, q₂, q₃} : Finset (Finset (ℤ × ℤ))).card = 3 := by
  have hm : (r + c) % 3 = 1 ∨ (r + c) % 3 = 2 := by omega
  rcases hm with h1 | h2
  · have e1 : hexFlowerInv (2 * c - 1, r) = (2 * c, r) := by
      simp [hexFlowerInv, show (2 * c - 1) % 2 = 1 from by omega,
        show (2 * c - 1) / 2 = c - 1 from by omega, show (r + (c - 1)) % 3 = 0 from by omega]
    have e2 : hexFlowerInv (2 * c + 1, r) = (2 * c + 2, r + 1) := by
      simp [hexFlowerInv, show (2 * c + 1) % 2 = 1 from by omega,
        show (2 * c + 1) / 2 = c from by omega, h1]; omega
    have e3 : hexFlowerInv (2 * c, r + 1) = (2 * c + 1, r + 1) := by
      simp [hexFlowerInv, show (2 * c) % 2 = 0 from by omega,
        show (2 * c) / 2 = c from by omega, show (r + 1 + c) % 3 = 2 from by omega]
    have h12 : ({(2 * c - 1, r), (2 * c, r)} : Finset (ℤ × ℤ)) ≠
        {(2 * c + 1, r), (2 * c + 2, r + 1)} :=
      pair_ne_of_left_notMem ⟨fun h ↦ by rw [Prod.mk.injEq] at h; omega,
        fun h ↦ by rw [Prod.mk.injEq] at h; omega⟩
    have h13 : ({(2 * c - 1, r), (2 * c, r)} : Finset (ℤ × ℤ)) ≠
        {(2 * c, r + 1), (2 * c + 1, r + 1)} :=
      pair_ne_of_left_notMem ⟨fun h ↦ by rw [Prod.mk.injEq] at h; omega,
        fun h ↦ by rw [Prod.mk.injEq] at h; omega⟩
    have h23 : ({(2 * c + 1, r), (2 * c + 2, r + 1)} : Finset (ℤ × ℤ)) ≠
        {(2 * c, r + 1), (2 * c + 1, r + 1)} :=
      pair_ne_of_left_notMem ⟨fun h ↦ by rw [Prod.mk.injEq] at h; omega,
        fun h ↦ by rw [Prod.mk.injEq] at h; omega⟩
    refine ⟨{(2 * c - 1, r), (2 * c, r)}, {(2 * c + 1, r), (2 * c + 2, r + 1)},
      {(2 * c, r + 1), (2 * c + 1, r + 1)}, fun q hq ↦ ?_,
      by rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨Finset.mem_image.mpr ⟨(2 * c - 1, r), by simp, by simp [e1]⟩,
        fun _ hx ↦ by rcases Finset.mem_insert.mp hx with rfl | h <;> simp_all⟩
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨Finset.mem_image.mpr ⟨(2 * c + 1, r), by simp, by simp [e2]⟩,
          fun _ hx ↦ by rcases Finset.mem_insert.mp hx with rfl | h <;> simp_all⟩
      · rw [Finset.mem_singleton.mp hq]
        exact ⟨Finset.mem_image.mpr ⟨(2 * c, r + 1), by simp, by simp [e3]⟩,
          fun _ hx ↦ by rcases Finset.mem_insert.mp hx with rfl | h <;> simp_all⟩
  · have e1 : hexFlowerInv (2 * c - 1, r) = (2 * c, r + 1) := by
      simp [hexFlowerInv, show (2 * c - 1) % 2 = 1 from by omega,
        show (2 * c - 1) / 2 = c - 1 from by omega, show (r + (c - 1)) % 3 = 1 from by omega]
    have e2 : hexFlowerInv (2 * c, r) = (2 * c + 1, r) := by
      simp [hexFlowerInv, show (2 * c) % 2 = 0 from by omega,
        show (2 * c) / 2 = c from by omega, h2]
    have e3 : hexFlowerInv (2 * c + 1, r + 1) = (2 * c + 2, r + 1) := by
      simp [hexFlowerInv, show (2 * c + 1) % 2 = 1 from by omega,
        show (2 * c + 1) / 2 = c from by omega, show (r + 1 + c) % 3 = 0 from by omega]; omega
    have h12 : ({(2 * c - 1, r), (2 * c, r + 1)} : Finset (ℤ × ℤ)) ≠
        {(2 * c, r), (2 * c + 1, r)} :=
      pair_ne_of_left_notMem ⟨fun h ↦ by rw [Prod.mk.injEq] at h; omega,
        fun h ↦ by rw [Prod.mk.injEq] at h; omega⟩
    have h13 : ({(2 * c - 1, r), (2 * c, r + 1)} : Finset (ℤ × ℤ)) ≠
        {(2 * c + 1, r + 1), (2 * c + 2, r + 1)} :=
      pair_ne_of_left_notMem ⟨fun h ↦ by rw [Prod.mk.injEq] at h; omega,
        fun h ↦ by rw [Prod.mk.injEq] at h; omega⟩
    have h23 : ({(2 * c, r), (2 * c + 1, r)} : Finset (ℤ × ℤ)) ≠
        {(2 * c + 1, r + 1), (2 * c + 2, r + 1)} :=
      pair_ne_of_left_notMem ⟨fun h ↦ by rw [Prod.mk.injEq] at h; omega,
        fun h ↦ by rw [Prod.mk.injEq] at h; omega⟩
    refine ⟨{(2 * c - 1, r), (2 * c, r + 1)}, {(2 * c, r), (2 * c + 1, r)},
      {(2 * c + 1, r + 1), (2 * c + 2, r + 1)}, fun q hq ↦ ?_,
      by rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨Finset.mem_image.mpr ⟨(2 * c - 1, r), by simp, by simp [e1]⟩,
        fun _ hx ↦ by rcases Finset.mem_insert.mp hx with rfl | h <;> simp_all⟩
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨Finset.mem_image.mpr ⟨(2 * c, r), by simp, by simp [e2]⟩,
          fun _ hx ↦ by rcases Finset.mem_insert.mp hx with rfl | h <;> simp_all⟩
      · rw [Finset.mem_singleton.mp hq]
        exact ⟨Finset.mem_image.mpr ⟨(2 * c + 1, r + 1), by simp, by simp [e3]⟩,
          fun _ hx ↦ by rcases Finset.mem_insert.mp hx with rfl | h <;> simp_all⟩

private lemma unitHexagon_flower_disjoint {r₁ c₁ r₂ c₂ : ℤ}
    (h1 : (r₁ + c₁) % 3 = 0) (h2 : (r₂ + c₂) % 3 = 0) (hNe : (r₁, c₁) ≠ (r₂, c₂)) :
    Disjoint (unitHexagon r₁ c₁) (unitHexagon r₂ c₂) := by
  rw [Finset.disjoint_left]; intro ⟨x, y⟩ hv1 hv2
  rcases mem_unitHexagon.mp hv1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases mem_unitHexagon.mp hv2 with h | h | h | h | h | h <;>
  simp only [Prod.mk.injEq] at h <;> (apply hNe; ext <;> omega)

private lemma exists_flower_unitHexagon (x y : ℤ) :
    ∃ r c : ℤ, (r + c) % 3 = 0 ∧ (x, y) ∈ unitHexagon r c := by
  have hm : (y + x / 2) % 3 = 0 ∨ (y + x / 2) % 3 = 1 ∨ (y + x / 2) % 3 = 2 := by omega
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;> rcases hm with h0 | h1 | h2
  · exact ⟨y, x / 2, h0, mem_unitHexagon.mpr (Or.inr (Or.inl (by ext <;> omega)))⟩
  · exact ⟨y - 1, x / 2, by omega,
      mem_unitHexagon.mpr (Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> omega)))))⟩
  · exact ⟨y - 1, x / 2 - 1, by omega,
      mem_unitHexagon.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext <;> omega))))))⟩
  · exact ⟨y, (x - 1) / 2, by omega,
      mem_unitHexagon.mpr (Or.inr (Or.inr (Or.inl (by ext <;> omega))))⟩
  · exact ⟨y - 1, (x - 1) / 2, by omega,
      mem_unitHexagon.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> omega))))))⟩
  · exact ⟨y, (x + 1) / 2, by omega, mem_unitHexagon.mpr (Or.inl (by ext <;> omega))⟩

private def torusFlowerInv (A B : ℕ) (v : ZMod (2 * (3 * B)) × ZMod (3 * A)) :
    ZMod (2 * (3 * B)) × ZMod (3 * A) :=
  let k : ZMod 3 := ((v.2.val + v.1.val / 2 : ℕ) : ZMod 3)
  if v.1.val % 2 = 0 then
    if k = 0 then (v.1 - 1, v.2 - 1) else if k = 1 then (v.1 - 1, v.2) else (v.1 + 1, v.2)
  else
    if k = 1 then (v.1 + 1, v.2 + 1) else if k = 0 then (v.1 + 1, v.2) else (v.1 - 1, v.2)

private lemma torusFlowerInv_torusProj {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (p : ℤ × ℤ) :
    torusFlowerInv A B (torusHexProj (3 * A) (3 * B) p) =
      torusHexProj (3 * A) (3 * B) (hexFlowerInv p) := by
  let v1 : ℕ := (p.1 : ZMod (2 * (3 * B))).val
  let v2 : ℕ := (p.2 : ZMod (3 * A)).val
  have hValX : (v1 : ℤ) = p.1 % ((2 * (3 * B) : ℕ) : ℤ) :=
    hexZModIntCastVal (N := 2 * (3 * B)) (by omega) p.1
  have hValY : (v2 : ℤ) = p.2 % ((3 * A : ℕ) : ℤ) :=
    hexZModIntCastVal (N := 3 * A) (by omega) p.2
  let Kx : ℤ := B * (p.1 / ((2 * (3 * B) : ℕ) : ℤ))
  let Ky : ℤ := A * (p.2 / ((3 * A : ℕ) : ℤ))
  have hEx : p.1 = 6 * Kx + (v1 : ℤ) := by
    rw [hValX]; dsimp [Kx]; have := Int.mul_ediv_add_emod p.1 ((2 * (3 * B) : ℕ) : ℤ)
    push_cast at this ⊢; linarith
  have hEy : p.2 = 3 * Ky + (v2 : ℤ) := by
    rw [hValY]; dsimp [Ky]; have := Int.mul_ediv_add_emod p.2 ((3 * A : ℕ) : ℤ)
    push_cast at this ⊢; linarith
  have hV1 : (v1 : ℤ) = 2 * ((v1 / 2 : ℕ) : ℤ) + ((v1 % 2 : ℕ) : ℤ) := by zify; omega
  have hk : ((v2 + v1 / 2 : ℕ) : ZMod 3) = ((p.2 + p.1 / 2 : ℤ) : ZMod 3) := by
    rw [← Int.cast_natCast]
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).mpr ⟨Ky + Kx, ?_⟩
    rw [Nat.cast_add]; omega
  have hxMod : v1 % 2 = 0 ↔ p.1 % 2 = 0 := by omega
  have hk0 : (((p.2 + p.1 / 2 : ℤ) : ZMod 3) = 0) ↔ (p.2 + p.1 / 2) % 3 = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
  have hk1 : (((p.2 + p.1 / 2 : ℤ) : ZMod 3) = 1) ↔ (p.2 + p.1 / 2) % 3 = 1 := by
    rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) from by simp, ZMod.intCast_eq_intCast_iff,
      Int.ModEq]; omega
  dsimp only [torusFlowerInv, hexFlowerInv]
  rw [torusHexProj_def]
  change (if v1 % 2 = 0 then _ else _) = _
  rw [hk]
  rcases Int.emod_two_eq_zero_or_one p.1 with hx | hx
  · have hvx : v1 % 2 = 0 := hxMod.mpr hx
    simp only [hvx, hx, ↓reduceIte]
    have hm : (p.2 + p.1 / 2) % 3 = 0 ∨ (p.2 + p.1 / 2) % 3 = 1 ∨
        (p.2 + p.1 / 2) % 3 = 2 := by omega
    rcases hm with h0 | h1 | h2
    · have hkZ : ((p.2 + p.1 / 2 : ℤ) : ZMod 3) = 0 := hk0.mpr h0
      simp only [hkZ, h0, ↓reduceIte]
      rw [torusHexProj_def]; ext <;> push_cast <;> ring
    · have hkO : ((p.2 + p.1 / 2 : ℤ) : ZMod 3) = 1 := hk1.mpr h1
      have h10 : (1 : ZMod 3) ≠ 0 := by decide
      simp only [hkO, h10, h1, ↓reduceIte]
      rw [torusHexProj_def]; ext <;> push_cast <;> ring
    · have hkNZ : ((p.2 + p.1 / 2 : ℤ) : ZMod 3) ≠ 0 :=
        fun h ↦ by have := hk0.mp h; omega
      have hkNO : ((p.2 + p.1 / 2 : ℤ) : ZMod 3) ≠ 1 :=
        fun h ↦ by have := hk1.mp h; omega
      simp only [hkNZ, hkNO, show (p.2 + p.1 / 2) % 3 ≠ 0 by omega,
        show (p.2 + p.1 / 2) % 3 ≠ 1 by omega, ↓reduceIte]
      rw [torusHexProj_def]; ext <;> push_cast <;> ring
  · have hvx : v1 % 2 ≠ 0 := by omega
    simp only [hvx, show p.1 % 2 ≠ 0 by omega, ↓reduceIte]
    have hm : (p.2 + p.1 / 2) % 3 = 0 ∨ (p.2 + p.1 / 2) % 3 = 1 ∨
        (p.2 + p.1 / 2) % 3 = 2 := by omega
    rcases hm with h0 | h1 | h2
    · have hkZ : ((p.2 + p.1 / 2 : ℤ) : ZMod 3) = 0 := hk0.mpr h0
      have h01 : (0 : ZMod 3) ≠ 1 := by decide
      simp only [hkZ, h01, h0, ↓reduceIte]
      rw [torusHexProj_def]; ext <;> push_cast <;> ring
    · have hkO : ((p.2 + p.1 / 2 : ℤ) : ZMod 3) = 1 := hk1.mpr h1
      simp only [hkO, h1, ↓reduceIte]
      rw [torusHexProj_def]; ext <;> push_cast <;> ring
    · have hkNZ : ((p.2 + p.1 / 2 : ℤ) : ZMod 3) ≠ 0 :=
        fun h ↦ by have := hk0.mp h; omega
      have hkNO : ((p.2 + p.1 / 2 : ℤ) : ZMod 3) ≠ 1 :=
        fun h ↦ by have := hk1.mp h; omega
      simp only [hkNZ, hkNO, show (p.2 + p.1 / 2) % 3 ≠ 0 by omega,
        show (p.2 + p.1 / 2) % 3 ≠ 1 by omega, ↓reduceIte]
      rw [torusHexProj_def]; ext <;> push_cast <;> ring

private lemma torusFlowerInv_invol {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (v : ZMod (2 * (3 * B)) × ZMod (3 * A)) :
    torusFlowerInv A B (torusFlowerInv A B v) = v ∧ torusFlowerInv A B v ≠ v := by
  obtain ⟨p, rfl⟩ := torusHexProj_surj (R := 3 * A) (C := 3 * B) (by omega) (by omega) v
  rw [torusFlowerInv_torusProj hA hB, torusFlowerInv_torusProj hA hB]
  refine ⟨by rw [(hexFlowerInv_invol p).1], fun hEq ↦ ?_⟩
  rw [torusHexProj_def, torusHexProj_def, Prod.mk.injEq] at hEq
  have hNe := (hexFlowerInv_invol p).2
  rcases hexFlowerInv_fst_eq p with hF | hF
  · exact hexZModAddIntNe (N := 2 * (3 * B)) (x := (p.1 : ZMod (2 * (3 * B)))) (a := -1) (b := 0)
      (by omega) (by omega) (by simpa [hF] using hEq.1)
  · exact hexZModAddIntNe (N := 2 * (3 * B)) (x := (p.1 : ZMod (2 * (3 * B)))) (a := 1) (b := 0)
      (by omega) (by omega) (by simpa [hF] using hEq.1)

private def torusFlowerPairing (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    Pairing (toroidalHexagonalGridGame (3 * A) (3 * B)).board :=
  hexPairingOfInvolution (toroidalHexagonalGridGame (3 * A) (3 * B)).board
    (toroidalHexagonalGridGame (3 * A) (3 * B)).board (torusFlowerInv A B)
    (Finset.Subset.refl _)
    (fun _ _ ↦ mem_toroidalHexagonalGridGame_board (by omega) (by omega) _)
    (fun v _ ↦ (torusFlowerInv_invol hA hB v).1)
    (fun v _ ↦ (torusFlowerInv_invol hA hB v).2)

private lemma torusFlowerPairing_pairs (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    (torusFlowerPairing A B hA hB).pairs =
      (toroidalHexagonalGridGame (3 * A) (3 * B)).board.image
        (fun v ↦ ({v, torusFlowerInv A B v} : Finset (ZMod (2 * (3 * B)) × ZMod (3 * A)))) :=
  hexPairingOfInvolution_pairs _ _ _ _ _ _ _

private def torusFlowerIdxAll (A B : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (3 * A) ×ˢ Finset.range (3 * B)

private def torusFlowerIdx (A B : ℕ) : Finset (ℕ × ℕ) :=
  (torusFlowerIdxAll A B).filter (fun p ↦ (p.1 + p.2) % 3 = 0)

private def torusPetalIdx (A B : ℕ) : Finset (ℕ × ℕ) :=
  (torusFlowerIdxAll A B).filter (fun p ↦ (p.1 + p.2) % 3 ≠ 0)

private lemma torusFlowerIdx_card (A B : ℕ) : (torusFlowerIdx A B).card = 3 * A * B := by
  let f : ℕ × ℕ → ℕ × ℕ := fun q ↦ (3 * q.1 + (3 - q.2 % 3) % 3, q.2)
  have hEq : torusFlowerIdx A B = (Finset.range A ×ˢ Finset.range (3 * B)).image f := by
    ext ⟨r, c⟩; simp only [torusFlowerIdx, torusFlowerIdxAll, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.exists, f]
    refine ⟨fun ⟨⟨hr, hc⟩, hM⟩ ↦ ⟨r / 3, c, ⟨by omega, hc⟩, Prod.ext (by omega) rfl⟩, ?_⟩
    rintro ⟨a, c', ⟨ha, hc'⟩, hEq⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
    exact ⟨⟨by omega, hc'⟩, by omega⟩
  rw [hEq, Finset.card_image_of_injOn (fun ⟨a₁, c₁⟩ _ ⟨a₂, c₂⟩ _ hEqF ↦ by
    simp only [f, Prod.mk.injEq] at hEqF; ext <;> omega)]
  simp [Finset.card_product]; ring

private lemma torusPetalIdx_card (A B : ℕ) :
    (torusPetalIdx A B).card = 2 * (torusFlowerIdx A B).card := by
  have hSum := Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ ↦ (p.1 + p.2) % 3 = 0)
    (s := torusFlowerIdxAll A B)
  have hAll : (torusFlowerIdxAll A B).card = 3 * A * (3 * B) := by
    simp [torusFlowerIdxAll, Finset.card_product]
  have hFl := torusFlowerIdx_card A B
  change (torusFlowerIdx A B).card + (torusPetalIdx A B).card = (torusFlowerIdxAll A B).card
    at hSum
  have h9 : 3 * A * (3 * B) = 9 * (A * B) := by ring
  have h3 : 3 * A * B = 3 * (A * B) := by ring
  omega

private def torusFlowerHexagons (A B : ℕ) : Finset (Finset (ZMod (2 * (3 * B)) × ZMod (3 * A))) :=
  (torusFlowerIdx A B).image (fun p ↦ torusHexagon (3 * A) (3 * B) p.1 p.2)

private def torusPetalHexagons (A B : ℕ) : Finset (Finset (ZMod (2 * (3 * B)) × ZMod (3 * A))) :=
  (torusPetalIdx A B).image (fun p ↦ torusHexagon (3 * A) (3 * B) p.1 p.2)

private lemma torusFlower_disj (A B : ℕ) (_hA : 1 ≤ A) (hB : 1 ≤ B) :
    (torusFlowerHexagons A B :
      Set (Finset (ZMod (2 * (3 * B)) × ZMod (3 * A)))).PairwiseDisjoint id := by
  intro H₁ h1 H₂ h2 hNe
  rw [torusFlowerHexagons] at h1 h2
  obtain ⟨⟨r₁, c₁⟩, hrc1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
  obtain ⟨⟨r₂, c₂⟩, hrc2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
  dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro v hv1 hv2; apply hNe
  obtain ⟨p₁, hp₁, hv1Eq⟩ := Finset.mem_image.mp hv1
  obtain ⟨p₂, hp₂, hv2Eq⟩ := Finset.mem_image.mp hv2
  have hProjEq : torusHexProj (3 * A) (3 * B) (p₁.1 + 2 * c₁, p₁.2 + r₁) =
      torusHexProj (3 * A) (3 * B) (p₂.1 + 2 * c₂, p₂.2 + r₂) := by
    have hEqS : ∀ (r c : ℕ) (p : ℤ × ℤ),
        torusHexShift (3 * A) (3 * B) (r : ZMod (3 * A)) (c : ZMod (3 * B)) p =
          torusHexProj (3 * A) (3 * B) (p.1 + 2 * c, p.2 + r) := fun r c p ↦ by
      rw [torusHexShift_def, ← Int.cast_natCast c, torusHexX_intCast (by omega),
        torusHexProj_def, Prod.mk.injEq]
      push_cast; exact ⟨by ring, by ring⟩
    rw [← hEqS r₁ c₁ p₁, ← hEqS r₂ c₂ p₂, hv1Eq, hv2Eq]
  rw [torusHexProj_def, torusHexProj_def, Prod.mk.injEq] at hProjEq
  obtain ⟨kx, hkx⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hProjEq.1
  obtain ⟨ky, hky⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hProjEq.2
  let Kx : ℤ := B * kx; let Ky : ℤ := A * ky
  have hIn1 : (p₁.1 + 2 * (c₁ : ℤ), p₁.2 + (r₁ : ℤ)) ∈ unitHexagon (r₁ : ℤ) (c₁ : ℤ) := by
    rw [← zero_add (r₁ : ℤ), ← zero_add (c₁ : ℤ), ← shiftFinset_unitHexagon]
    exact Finset.mem_image.mpr ⟨p₁, hp₁, by ext <;> simp [shiftPt_def, add_comm]⟩
  have hIn2 : (p₁.1 + 2 * (c₁ : ℤ), p₁.2 + (r₁ : ℤ)) ∈
      unitHexagon ((r₂ : ℤ) - 3 * Ky) ((c₂ : ℤ) - 3 * Kx) := by
    rw [← zero_add ((r₂ : ℤ) - 3 * Ky), ← zero_add ((c₂ : ℤ) - 3 * Kx), ← shiftFinset_unitHexagon]
    refine Finset.mem_image.mpr ⟨p₂, hp₂, ?_⟩
    simp only [shiftPt_def, Prod.mk.injEq] at hkx hky ⊢; dsimp [Kx, Ky]
    push_cast at hkx hky; exact ⟨by linarith, by linarith⟩
  have hMod1 : ((r₁ : ℤ) + (c₁ : ℤ)) % 3 = 0 := by have := (Finset.mem_filter.mp hrc1).2; omega
  have hMod2 : ((r₂ : ℤ) - 3 * Ky + ((c₂ : ℤ) - 3 * Kx)) % 3 = 0 := by
    have := (Finset.mem_filter.mp hrc2).2; omega
  by_contra hDiff
  refine Finset.disjoint_left.mp (unitHexagon_flower_disjoint hMod1 hMod2 fun hEqP ↦ ?_) hIn1 hIn2
  rw [Prod.mk.injEq] at hEqP
  have hR : ((r₁ : ℤ) : ZMod (3 * A)) = ((r₂ : ℤ) : ZMod (3 * A)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨ky, by dsimp [Ky]; linarith⟩
  have hC : ((c₁ : ℤ) : ZMod (3 * B)) = ((c₂ : ℤ) : ZMod (3 * B)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨kx, by dsimp [Kx]; linarith⟩
  push_cast at hR hC; exact hDiff (by rw [hR, hC])

private lemma torusFlower_three_mul_le (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    3 * (torusFlowerHexagons A B).card ≤
      ((torusFlowerPairing A B hA hB).pairs.filter
        (· ⊆ (torusFlowerHexagons A B).biUnion id)).card := by
  let G := toroidalHexagonalGridGame (3 * A) (3 * B)
  let P := torusFlowerPairing A B hA hB
  let hexFn : ℕ × ℕ → Finset (ZMod (2 * (3 * B)) × ZMod (3 * A)) :=
    fun p ↦ torusHexagon (3 * A) (3 * B) p.1 p.2
  have hHexInj := torusHexagon_injOn_range (R := 3 * A) (C := 3 * B) (by omega) (by omega)
  have hFlDef : torusFlowerHexagons A B = (torusFlowerIdx A B).image hexFn := rfl
  have hBoardCov : G.board ⊆ (torusFlowerHexagons A B).biUnion id := fun v _ ↦ by
    obtain ⟨⟨x, y⟩, rfl⟩ := torusHexProj_surj (R := 3 * A) (C := 3 * B) (by omega) (by omega) v
    obtain ⟨r, c, hrcMod, hMemH⟩ := exists_flower_unitHexagon x y
    let rN := (r % ((3 * A : ℕ) : ℤ)).toNat; let cN := (c % ((3 * B : ℕ) : ℤ)).toNat
    have hRnn : 0 ≤ r % ((3 * A : ℕ) : ℤ) := Int.emod_nonneg r (by omega)
    have hCnn : 0 ≤ c % ((3 * B : ℕ) : ℤ) := Int.emod_nonneg c (by omega)
    have hR : (rN : ℤ) = r % ((3 * A : ℕ) : ℤ) := Int.toNat_of_nonneg hRnn
    have hC : (cN : ℤ) = c % ((3 * B : ℕ) : ℤ) := Int.toNat_of_nonneg hCnn
    let Kr : ℤ := A * (r / ((3 * A : ℕ) : ℤ)); let Kc : ℤ := B * (c / ((3 * B : ℕ) : ℤ))
    have hrD : r = 3 * Kr + rN := by
      rw [hR]; dsimp [Kr]; have := Int.mul_ediv_add_emod r ((3 * A : ℕ) : ℤ)
      push_cast at this ⊢; linarith
    have hcD : c = 3 * Kc + cN := by
      rw [hC]; dsimp [Kc]; have := Int.mul_ediv_add_emod c ((3 * B : ℕ) : ℤ)
      push_cast at this ⊢; linarith
    have hrN : rN < 3 * A := by zify; rw [hR]; exact Int.emod_lt_of_pos r (by omega)
    have hcN : cN < 3 * B := by zify; rw [hC]; exact Int.emod_lt_of_pos c (by omega)
    have hMemF : (rN, cN) ∈ torusFlowerIdx A B := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hrN, Finset.mem_range.mpr hcN⟩, by omega⟩
    rw [hFlDef]
    refine Finset.mem_biUnion.mpr ⟨hexFn (rN, cN), Finset.mem_image_of_mem _ hMemF, ?_⟩
    have hReq : (r : ZMod (3 * A)) = ((rN : ℤ) : ZMod (3 * A)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
        ⟨-(r / ((3 * A : ℕ) : ℤ)), by dsimp [Kr] at hrD; push_cast; linarith⟩
    have hCeq : (c : ZMod (3 * B)) = ((cN : ℤ) : ZMod (3 * B)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
        ⟨-(c / ((3 * B : ℕ) : ℤ)), by dsimp [Kc] at hcD; push_cast; linarith⟩
    rw [Int.cast_natCast] at hReq hCeq
    have hM := torusHexProj_mem_torusHexagon (R := 3 * A) (C := 3 * B) (by omega) hMemH
    dsimp [hexFn]; rwa [← hReq, ← hCeq]
  have hFilterAll : P.pairs.filter (· ⊆ (torusFlowerHexagons A B).biUnion id) = P.pairs := by
    ext q; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hq ↦ (P.subset_board q hq).trans hBoardCov
  have hUnionEq : P.pairs.biUnion id = G.board := by
    ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ Finset.mem_biUnion.mpr
      ⟨{v, torusFlowerInv A B v}, by
        dsimp only [P]; rw [torusFlowerPairing_pairs]; exact Finset.mem_image_of_mem _ hv,
        Finset.mem_insert_self _ _⟩⟩
    obtain ⟨q, hq, hvq⟩ := Finset.mem_biUnion.mp hv; exact P.subset_board q hq hvq
  have hBoardCard : G.board.card = 2 * (3 * B) * (3 * A) := by
    change ((Finset.range (2 * (3 * B)) ×ˢ Finset.range (3 * A)).image _).card = _
    rw [Finset.card_image_of_injOn (fun ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 hEq ↦ by
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
      rw [Prod.mk.injEq] at hEq
      have hx := congrArg ZMod.val hEq.1; have hy := congrArg ZMod.val hEq.2
      rw [ZMod.val_natCast_of_lt h1.1, ZMod.val_natCast_of_lt h2.1] at hx
      rw [ZMod.val_natCast_of_lt h1.2, ZMod.val_natCast_of_lt h2.2] at hy
      exact Prod.ext hx hy)]
    simp [Finset.card_product]
  have hPairsCard : 2 * P.pairs.card = (P.pairs.biUnion id).card := by
    rw [Finset.card_biUnion (fun _ h1 _ h2 hne ↦ P.pairwiseDisjoint h1 h2 hne),
      Finset.sum_congr rfl fun p hp ↦ by simpa using P.card_eq_two p hp,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hFlCard : (torusFlowerHexagons A B).card = 3 * A * B := by
    have hSub : ((torusFlowerIdx A B : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆
        ↑(Finset.range (3 * A) ×ˢ Finset.range (3 * B)) :=
      Finset.coe_subset.mpr (Finset.filter_subset _ _)
    rw [hFlDef]; dsimp only [hexFn]
    rw [Finset.card_image_of_injOn (hHexInj.mono hSub), torusFlowerIdx_card A B]
  rw [hUnionEq, hBoardCard] at hPairsCard
  rw [hFilterAll, hFlCard]
  have hB2 : 2 * (3 * B) * (3 * A) = 6 * (3 * A * B) := by ring
  omega

/-- **Theorem 16 on the Toroidal Hexagonal Grid**: explicit `FlowerPairingConfig` on
`toroidalHexagonalGridGame (3 * A) (3 * B)` for $A, B \ge 1$. -/
def torusFlowerPairingConfig (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    FlowerPairingConfig (toroidalHexagonalGridGame (3 * A) (3 * B)) where
  pairing := torusFlowerPairing A B hA hB
  petalHexagons := torusPetalHexagons A B
  flowerHexagons := torusFlowerHexagons A B
  disjoint_petal_flower := by
    have hHexInj := torusHexagon_injOn_range (R := 3 * A) (C := 3 * B) (by omega) (by omega)
    rw [torusPetalHexagons, torusFlowerHexagons, Finset.disjoint_left]; intro e h1 h2
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p₂, hp₂, hEq⟩ := Finset.mem_image.mp h2
    have hpEq := hHexInj (Finset.mem_filter.mp hp₂).1 (Finset.mem_filter.mp hp₁).1 hEq
    subst hpEq; exact (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
  union_eq_winningSets := by
    rw [torusPetalHexagons, torusFlowerHexagons, ← Finset.image_union]; congr 1; ext p
    simp only [torusPetalIdx, torusFlowerIdx, torusFlowerIdxAll, Finset.mem_union,
      Finset.mem_filter]; tauto
  card_petal_eq_two_mul := by
    have hHexInj := torusHexagon_injOn_range (R := 3 * A) (C := 3 * B) (by omega) (by omega)
    have hSubP : ((torusPetalIdx A B : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆
        ↑(Finset.range (3 * A) ×ˢ Finset.range (3 * B)) :=
      Finset.coe_subset.mpr (Finset.filter_subset _ _)
    have hSubF : ((torusFlowerIdx A B : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆
        ↑(Finset.range (3 * A) ×ˢ Finset.range (3 * B)) :=
      Finset.coe_subset.mpr (Finset.filter_subset _ _)
    rw [torusPetalHexagons, torusFlowerHexagons,
      Finset.card_image_of_injOn (hHexInj.mono hSubP),
      Finset.card_image_of_injOn (hHexInj.mono hSubF), torusPetalIdx_card A B]
  three_pairs_in_petal := fun H hH ↦ by
    rw [torusPetalHexagons] at hH
    obtain ⟨⟨r, c⟩, hrc, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨_, hNe0⟩ := Finset.mem_filter.mp hrc
    obtain ⟨q₁, q₂, q₃, hqProp, hCard3⟩ := hexFlowerInv_petal_pairs (r := r) (c := c) (by omega)
    have hInjHex := torusHexProj_injOn_of_bounds (R := 3 * A) (C := 3 * B) (S := unitHexagon r c)
      fun p hp q hq ↦ by
        have bp := bounds_of_mem_unitHexagon hp; have bq := bounds_of_mem_unitHexagon hq; omega
    have hSub3 : ({q₁, q₂, q₃} : Finset (Finset (ℤ × ℤ))).image
        (Finset.image (torusHexProj (3 * A) (3 * B))) ⊆
        (torusFlowerPairing A B hA hB).pairs.filter
          (· ⊆ torusHexagon (3 * A) (3 * B) r c) := by
      intro _ hs; obtain ⟨q, hq3, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨hqImg, hqSub⟩ := hqProp q hq3; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hqImg
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [torusFlowerPairing_pairs]
        refine Finset.mem_image.mpr ⟨torusHexProj (3 * A) (3 * B) u,
          mem_toroidalHexagonalGridGame_board (by omega) (by omega) _, ?_⟩
        rw [torusFlowerInv_torusProj hA hB]
        simp only [Finset.image_insert, Finset.image_singleton]
      · intro _ hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
        simpa only [Int.cast_natCast] using torusHexProj_mem_torusHexagon (by omega) (hqSub hw)
    have hSetInj : Set.InjOn (Finset.image (torusHexProj (3 * A) (3 * B)))
        ({q₁, q₂, q₃} : Finset (Finset (ℤ × ℤ))) := fun q' h' q'' h'' hEq ↦ by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem _ hx)
        exact (hInjHex ((hqProp q'' h'').2 hy) ((hqProp q' h').2 hx) hyx) ▸ hy
      · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem _ hx)
        exact (hInjHex ((hqProp q' h').2 hy) ((hqProp q'' h'').2 hx) hyx) ▸ hy
    have hCardLe := Finset.card_le_card hSub3
    rwa [Finset.card_image_of_injOn hSetInj, hCard3] at hCardLe
  flower_pairwiseDisjoint := torusFlower_disj A B hA hB
  three_mul_le_flower_pairs := torusFlower_three_mul_le A B hA hB

/-- **Theorem 16 on the Toroidal Hexagonal Grid**:
on `toroidalHexagonalGridGame (3 * A) (3 * B)` ($A, B \ge 1$),
$3 \cdot |\mathcal{F}| \le 4 \cdot \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 3)$,
$\frac{3}{4} n \le \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 3)$, and
$4 \cdot \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 4) \le |\mathcal{F}|$. -/
theorem thm_hex_s3_pairing_torus (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    3 * (toroidalHexagonalGridGame (3 * A) (3 * B)).numWinningSets ≤
      4 * (toroidalHexagonalGridGame (3 * A) (3 * B)).pairingScore 3 ∧
    3 * ((toroidalHexagonalGridGame (3 * A) (3 * B)).numWinningSets : ℝ) / 4 ≤
      ((toroidalHexagonalGridGame (3 * A) (3 * B)).pairingScore 3 : ℝ) ∧
    4 * (toroidalHexagonalGridGame (3 * A) (3 * B)).score 4 ≤
      (toroidalHexagonalGridGame (3 * A) (3 * B)).numWinningSets := by
  have hUnif := toroidalHexagonalGridGame_isUniform (R := 3 * A) (C := 3 * B) (by omega) (by omega)
  let cfg := torusFlowerPairingConfig A B hA hB
  exact ⟨(thm_hex_s3_pairing_nat hUnif cfg).2, thm_hex_s3_pairing hUnif cfg,
    thm_hex_s4_upper_of_flowerPairing hUnif cfg⟩

private lemma hexFlowerInv_flower_neighbor {r c : ℤ} (hMod : (r + c) % 3 = 0)
    {v : ℤ × ℤ} (hv : v ∈ unitHexagon r c) :
    ∃ dr dc : ℤ, (-2 ≤ dr ∧ dr ≤ 2) ∧ (-2 ≤ dc ∧ dc ≤ 2) ∧
      (r + dr + (c + dc)) % 3 = 0 ∧ hexFlowerInv v ∈ unitHexagon (r + dr) (c + dc) := by
  rcases mem_unitHexagon.mp hv with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨-1, -2, by omega, by omega, by omega, ?_⟩
    rw [show hexFlowerInv (2 * c - 1, r) = (2 * c - 2, r) by
      simp [hexFlowerInv, show (2 * c - 1) % 2 = 1 from by omega,
        show (2 * c - 1) / 2 = c - 1 from by omega,
        show (r + (c - 1)) % 3 = 2 from by omega]; omega]
    rw [mem_unitHexagon]; simp [Prod.mk.injEq]; omega
  · refine ⟨-2, -1, by omega, by omega, by omega, ?_⟩
    rw [show hexFlowerInv (2 * c, r) = (2 * c - 1, r - 1) by
      simp [hexFlowerInv, show (2 * c) % 2 = 0 from by omega,
        show (2 * c) / 2 = c from by omega, hMod]]
    rw [mem_unitHexagon]; simp [Prod.mk.injEq]; omega
  · refine ⟨-1, 1, by omega, by omega, by omega, ?_⟩
    rw [show hexFlowerInv (2 * c + 1, r) = (2 * c + 2, r) by
      simp [hexFlowerInv, show (2 * c + 1) % 2 = 1 from by omega,
        show (2 * c + 1) / 2 = c from by omega, hMod]; omega]
    rw [mem_unitHexagon]; simp [Prod.mk.injEq]; omega
  · refine ⟨1, -1, by omega, by omega, by omega, ?_⟩
    rw [show hexFlowerInv (2 * c, r + 1) = (2 * c - 1, r + 1) by
      simp [hexFlowerInv, show (2 * c) % 2 = 0 from by omega,
        show (2 * c) / 2 = c from by omega, show (r + 1 + c) % 3 = 1 from by omega]]
    rw [mem_unitHexagon]; simp [Prod.mk.injEq]; omega
  · refine ⟨2, 1, by omega, by omega, by omega, ?_⟩
    rw [show hexFlowerInv (2 * c + 1, r + 1) = (2 * c + 2, r + 2) by
      simp [hexFlowerInv, show (2 * c + 1) % 2 = 1 from by omega,
        show (2 * c + 1) / 2 = c from by omega, show (r + 1 + c) % 3 = 1 from by omega]; omega]
    rw [mem_unitHexagon]; simp [Prod.mk.injEq]; omega
  · refine ⟨1, 2, by omega, by omega, by omega, ?_⟩
    rw [show hexFlowerInv (2 * c + 2, r + 1) = (2 * c + 3, r + 1) by
      simp [hexFlowerInv, show (2 * c + 2) % 2 = 0 from by omega,
        show (2 * c + 2) / 2 = c + 1 from by omega,
        show (r + 1 + (c + 1)) % 3 = 2 from by omega]; omega]
    rw [mem_unitHexagon]; simp [Prod.mk.injEq]; omega

/-- **Theorem 16 on the Finite Planar Hexagonal Grid**:
on `hexagonalGridGame R C` ($n = R \cdot C$),
$3 n \le 4 \cdot \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 3) + 20 (R + C)$ and
$4 \cdot \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 4) \le n + 20 (R + C)$. -/
theorem thm_hex_s3_pairing_planar (R C : ℕ) :
    3 * (hexagonalGridGame R C).numWinningSets ≤
      4 * (hexagonalGridGame R C).pairingScore 3 + 20 * R + 20 * C ∧
    4 * (hexagonalGridGame R C).score 4 ≤
      (hexagonalGridGame R C).numWinningSets + 20 * R + 20 * C := by
  have hMain : 3 * (hexagonalGridGame R C).numWinningSets ≤
      4 * (hexagonalGridGame R C).pairingScore 3 + 20 * R + 20 * C := by
    rw [hexagonalGridGame_numWinningSets]
    by_cases hRC : R < 4 ∨ C < 4; · rcases hRC with hR | hC <;> nlinarith
    push Not at hRC; obtain ⟨hR4, hC4⟩ := hRC
    let B := (hexagonalGridGame R C).board
    let S := B.filter (fun u ↦ hexFlowerInv u ∈ B)
    let P : Pairing B := hexPairingOfInvolution B S hexFlowerInv (Finset.filter_subset _ _)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2,
        (hexFlowerInv_invol u).1.symm ▸ (Finset.mem_filter.mp hu).1⟩)
      (fun u _ ↦ (hexFlowerInv_invol u).1)
      (fun u _ h ↦ (hexFlowerInv_invol u).2 (congrArg Prod.fst h))
    have hP_pairs : P.pairs = S.image (fun v ↦ ({v, hexFlowerInv v} : Finset (ℤ × ℤ))) :=
      hexPairingOfInvolution_pairs _ _ _ _ _ _ _
    let idxAll := Finset.range R ×ˢ Finset.range C
    let idxPet := idxAll.filter (fun p ↦ (p.1 + p.2) % 3 ≠ 0)
    let idxFlAll := idxAll.filter (fun p ↦ (p.1 + p.2) % 3 = 0)
    let idxFlInt := (Finset.Ico 2 (R - 2) ×ˢ Finset.Ico 2 (C - 2)).filter
      (fun p ↦ (p.1 + p.2) % 3 = 0)
    let hexFn : ℕ × ℕ → Finset (ℤ × ℤ) := fun p ↦ unitHexagon p.1 p.2
    have hHexInj : Function.Injective hexFn := fun p₁ p₂ hEq ↦ by
      obtain ⟨hr, hc⟩ := unitHexagon_inj.mp hEq; ext <;> omega
    have hFlIntSub : idxFlInt ⊆ idxFlAll := fun ⟨r, c⟩ hrc ↦ by
      obtain ⟨hIco, hMod⟩ := Finset.mem_filter.mp hrc
      obtain ⟨hr, hc⟩ := Finset.mem_product.mp hIco; rw [Finset.mem_Ico] at hr hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hMod⟩
    have hPetMem : ∀ p ∈ idxPet, 3 ≤ (P.pairs.filter (· ⊆ unitHexagon p.1 p.2)).card := by
      intro ⟨r, c⟩ hrc; obtain ⟨hrcAll, hNe0⟩ := Finset.mem_filter.mp hrc
      have hHSub : unitHexagon r c ⊆ B := fun _ hx ↦ Finset.mem_biUnion.mpr ⟨(r, c), hrcAll, hx⟩
      obtain ⟨q₁, q₂, q₃, hqProp, hCard3⟩ := hexFlowerInv_petal_pairs (r := r) (c := c) (by omega)
      exact hCard3 ▸ Finset.card_le_card fun q hq ↦ by
        obtain ⟨hqImg, hqSub⟩ := hqProp q hq; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hqImg
        exact Finset.mem_filter.mpr ⟨by
          rw [hP_pairs]
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨hHSub hu, hHSub (hqSub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩),
          hqSub⟩
    have hFlAllDisj : (idxFlAll.image hexFn : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id :=
      fun _ h1 _ h2 hNe ↦ by
        obtain ⟨⟨r₁, c₁⟩, hp1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h1)
        obtain ⟨⟨r₂, c₂⟩, hp2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h2)
        refine unitHexagon_flower_disjoint (by have := (Finset.mem_filter.mp hp1).2; omega)
          (by have := (Finset.mem_filter.mp hp2).2; omega) (fun hEq ↦ hNe ?_)
        rw [Prod.mk.injEq] at hEq; dsimp [hexFn]; rw [hEq.1, hEq.2]
    have hTwoLePet : 2 * idxFlInt.card ≤ idxPet.card := by
      let f1 : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 + 1)
      let f2 : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1, p.2 + 2)
      have hf1 : Set.InjOn f1 idxFlInt := fun _ _ _ _ h ↦ by
        simp only [f1, Prod.mk.injEq] at h; ext <;> omega
      have hf2 : Set.InjOn f2 idxFlInt := fun _ _ _ _ h ↦ by
        simp only [f2, Prod.mk.injEq] at h; ext <;> omega
      have hSub1 : idxFlInt.image f1 ⊆ idxPet := fun _ hq ↦ by
        obtain ⟨⟨r, c⟩, hrc, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hIco, _⟩ := Finset.mem_filter.mp hrc
        obtain ⟨hr, hc⟩ := Finset.mem_product.mp hIco; rw [Finset.mem_Ico] at hr hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by dsimp [f1]; omega),
           Finset.mem_range.mpr (by dsimp [f1]; omega)⟩,
          show ((f1 (r, c)).1 + (f1 (r, c)).2) % 3 ≠ 0 from by dsimp [f1]; omega⟩
      have hSub2 : idxFlInt.image f2 ⊆ idxPet := fun _ hq ↦ by
        obtain ⟨⟨r, c⟩, hrc, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hIco, _⟩ := Finset.mem_filter.mp hrc
        obtain ⟨hr, hc⟩ := Finset.mem_product.mp hIco; rw [Finset.mem_Ico] at hr hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by dsimp [f2]; omega),
           Finset.mem_range.mpr (by dsimp [f2]; omega)⟩,
          show ((f2 (r, c)).1 + (f2 (r, c)).2) % 3 ≠ 0 from by dsimp [f2]; omega⟩
      have hDisj12 : Disjoint (idxFlInt.image f1) (idxFlInt.image f2) := by
        rw [Finset.disjoint_left]; intro _ h1 h2
        obtain ⟨⟨r₁, c₁⟩, hp1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨r₂, c₂⟩, hp2, hEq⟩ := Finset.mem_image.mp h2
        have hm1 := (Finset.mem_filter.mp hp1).2; have hm2 := (Finset.mem_filter.mp hp2).2
        simp only [f1, f2, Prod.mk.injEq] at hEq; omega
      have hU := Finset.card_le_card (Finset.union_subset hSub1 hSub2)
      rw [Finset.card_union_of_disjoint hDisj12, Finset.card_image_of_injOn hf1,
        Finset.card_image_of_injOn hf2] at hU; omega
    have hFlDiff : idxFlAll.card ≤ idxFlInt.card + 4 * C + 4 * R := by
      let boxInt := Finset.Ico 2 (R - 2) ×ˢ Finset.Ico 2 (C - 2)
      have hBoxSub : boxInt ⊆ idxAll := fun ⟨r, c⟩ hrc ↦ by
        obtain ⟨hr, hc⟩ := Finset.mem_product.mp hrc; rw [Finset.mem_Ico] at hr hc
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩
      have hSdiffSub : idxFlAll \ idxFlInt ⊆ idxAll \ boxInt := fun p hp ↦ by
        rw [Finset.mem_sdiff] at hp ⊢
        obtain ⟨hpAll, hpMod⟩ := Finset.mem_filter.mp hp.1
        exact ⟨hpAll, fun hpBox ↦ hp.2 (Finset.mem_filter.mpr ⟨hpBox, hpMod⟩)⟩
      have hBoxCard : (idxAll \ boxInt).card + boxInt.card = idxAll.card := by
        have := Finset.card_sdiff_add_card_inter idxAll boxInt
        rwa [Finset.inter_eq_right.mpr hBoxSub] at this
      have hCAll : idxAll.card = R * C := by simp [idxAll, Finset.card_product]
      have hCBox : boxInt.card = (R - 4) * (C - 4) := by
        dsimp only [boxInt]
        rw [Finset.card_product, Nat.card_Ico, Nat.card_Ico,
          show R - 2 - 2 = R - 4 from by omega, show C - 2 - 2 = C - 4 from by omega]
      have hAlg : R * C - (R - 4) * (C - 4) ≤ 4 * C + 4 * R := by
        have h1 : R = (R - 4) + 4 := by omega
        have h2 : C = (C - 4) + 4 := by omega
        have h3 : R * C = (R - 4) * (C - 4) + 4 * (C - 4) + 4 * (R - 4) + 16 := by
          conv_lhs => rw [h1, h2]
          ring
        omega
      have hSdiff1 := Finset.card_le_card hSdiffSub
      have hSdiff2 := Finset.card_sdiff_add_card_inter idxFlAll idxFlInt
      rw [Finset.inter_eq_right.mpr hFlIntSub] at hSdiff2; omega
    have hSplitIdx : idxPet.card + idxFlAll.card = R * C := by
      have h := Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ ↦ (p.1 + p.2) % 3 = 0)
        (s := idxAll)
      have hCAll : idxAll.card = R * C := by simp [idxAll, Finset.card_product]
      change idxFlAll.card + idxPet.card = idxAll.card at h; omega
    have hBase : (3 * (R * C) - (20 * R + 20 * C) + 3) / 4 ≤
        (hexagonalGridGame R C).pairingScore 3 := by
      refine (hexagonalGridGame R C).le_pairingScore_of_pairing 3 P fun M _ hM ↦ ?_
      have hPetWin : idxPet.image hexFn ⊆ (hexagonalGridGame R C).winningSets := fun _ he ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_image_of_mem _ (Finset.filter_subset _ _ hp)
      have hFlWin : idxFlAll.image hexFn ⊆ (hexagonalGridGame R C).winningSets := fun _ he ↦ by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        exact Finset.mem_image_of_mem _ (Finset.filter_subset _ _ hp)
      have hPetGood : idxPet.image hexFn ⊆ (hexagonalGridGame R C).goodWinningSets 3 M :=
        fun _ he ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
          exact PositionalGame.mem_goodWinningSets.mpr
            ⟨hPetWin he, PositionalGame.card_inter_ge_of_pairs_subset P hM (hPetMem p hp)⟩
      let QFl := P.pairs.filter (· ⊆ (idxFlAll.image hexFn).biUnion id)
      have hIntPairs : 3 * idxFlInt.card ≤ QFl.card := by
        have hIntInQ : (idxFlInt.image hexFn).biUnion id ⊆ QFl.biUnion id := fun v hv ↦ by
          obtain ⟨H, hH, hvH⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨⟨r, c⟩, hrc, rfl⟩ := Finset.mem_image.mp hH
          obtain ⟨hIco, hMod⟩ := Finset.mem_filter.mp hrc
          obtain ⟨hr, hc⟩ := Finset.mem_product.mp hIco; rw [Finset.mem_Ico] at hr hc
          obtain ⟨dr, dc, hdr, hdc, hModN, hInN⟩ := hexFlowerInv_flower_neighbor
            (r := r) (c := c) (by omega) hvH
          have hMemFl : ∀ u ∈ ({v, hexFlowerInv v} : Finset (ℤ × ℤ)),
              u ∈ (idxFlAll.image hexFn).biUnion id := fun u hu ↦ by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact Finset.mem_biUnion.mpr ⟨hexFn (r, c),
                Finset.mem_image_of_mem _ (hFlIntSub hrc), hvH⟩
            · rw [Finset.mem_singleton.mp hu']
              have hrN : (r : ℤ) + dr = ((r + dr).toNat : ℤ) := by omega
              have hcN : (c : ℤ) + dc = ((c + dc).toNat : ℤ) := by omega
              refine Finset.mem_biUnion.mpr ⟨hexFn ((r + dr).toNat, (c + dc).toNat),
                Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                  ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
                  by omega⟩), ?_⟩
              rwa [show hexFn ((r + dr).toNat, (c + dc).toNat) =
                unitHexagon (r + dr) (c + dc) from by dsimp [hexFn]; rw [← hrN, ← hcN]]
          have hB1 : v ∈ B := (hexagonalGridGame R C).winningSets_subset_board _
            (hFlWin (Finset.mem_image_of_mem _ (hFlIntSub hrc))) hvH
          have hB2 : hexFlowerInv v ∈ B := by
            obtain ⟨H', hH', hvH'⟩ := Finset.mem_biUnion.mp
              (hMemFl _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            exact (hexagonalGridGame R C).winningSets_subset_board _ (hFlWin hH') hvH'
          exact Finset.mem_biUnion.mpr ⟨{v, hexFlowerInv v},
            Finset.mem_filter.mpr ⟨by
              rw [hP_pairs]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hB1, hB2⟩),
              hMemFl⟩, Finset.mem_insert_self _ _⟩
        have hCardInt : ((idxFlInt.image hexFn).biUnion id).card = 6 * idxFlInt.card := by
          have hDisj :=
            hFlAllDisj.subset (Finset.coe_subset.mpr (Finset.image_subset_image hFlIntSub))
          have hImgCard : (idxFlInt.image hexFn).card = idxFlInt.card :=
            Finset.card_image_of_injective _ hHexInj
          have hSum6 : ∑ H ∈ idxFlInt.image hexFn, (id H).card = ∑ _ ∈ idxFlInt.image hexFn, 6 :=
            Finset.sum_congr rfl fun H hH ↦ by
              obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hH
              exact card_unitHexagon p.1 p.2
          rw [Finset.card_biUnion hDisj, hSum6, Finset.sum_const, smul_eq_mul, hImgCard, mul_comm]
        have hCardQ : (QFl.biUnion id).card ≤ 2 * QFl.card := by
          refine (Finset.card_biUnion_le).trans ?_
          rw [Finset.sum_congr rfl fun q hq ↦
              by simpa using P.card_eq_two q (Finset.mem_filter.mp hq).1,
            Finset.sum_const, smul_eq_mul, mul_comm]
        have hLe := Finset.card_le_card hIntInQ; omega
      have hFlSum : 3 * idxFlInt.card ≤ ∑ H ∈ idxFlAll.image hexFn, (H ∩ M).card := by
        have hBiEq : ∑ H ∈ idxFlAll.image hexFn, (H ∩ M).card =
            (((idxFlAll.image hexFn).biUnion id) ∩ M).card := by
          have hDisj : (idxFlAll.image hexFn : Set (Finset (ℤ × ℤ))).PairwiseDisjoint
              (fun H ↦ H ∩ M) := fun _ h1 _ h2 hne ↦ (hFlAllDisj h1 h2 hne).mono
            Finset.inter_subset_left Finset.inter_subset_left
          rw [← Finset.card_biUnion hDisj]; congr 1; ext x
          simp only [Finset.mem_biUnion, Finset.mem_inter, id_eq]
          exact ⟨fun ⟨H, hH, hxH, hxM⟩ ↦ ⟨⟨H, hH, hxH⟩, hxM⟩,
            fun ⟨⟨H, hH, hxH⟩, hxM⟩ ↦ ⟨H, hH, hxH, hxM⟩⟩
        rw [hBiEq]; exact hIntPairs.trans (PositionalGame.card_inter_ge_of_pairs_subset P hM le_rfl)
      let F := idxFlAll.image hexFn
      let Fgood := F.filter (fun H ↦ 3 ≤ (H ∩ M).card)
      have hFCard : F.card = idxFlAll.card := Finset.card_image_of_injective _ hHexInj
      have hFlGoodAux := card_good_flowerHexagons_aux F M (3 * idxFlInt.card)
        (fun H hH ↦ by obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hH
                       exact (card_unitHexagon p.1 p.2).le) hFlSum
      have hGoodSub : idxPet.image hexFn ∪ Fgood ⊆ (hexagonalGridGame R C).goodWinningSets 3 M :=
        Finset.union_subset hPetGood fun H hH ↦ PositionalGame.mem_goodWinningSets.mpr
          ⟨hFlWin (Finset.mem_filter.mp hH).1, (Finset.mem_filter.mp hH).2⟩
      have hDisjPF : Disjoint (idxPet.image hexFn) Fgood := by
        refine Disjoint.mono_right (Finset.filter_subset _ _) ?_
        rw [Finset.disjoint_left]; intro _ h1 h2
        obtain ⟨p₁, hp1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨p₂, hp2, hEq⟩ := Finset.mem_image.mp h2
        have := hHexInj hEq; subst this
        exact (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
      have hScoreLe := Finset.card_le_card hGoodSub
      rw [Finset.card_union_of_disjoint hDisjPF,
        Finset.card_image_of_injective _ hHexInj, ← PositionalGame.terminalScore_def] at hScoreLe
      dsimp only [Fgood] at hFlGoodAux hScoreLe; omega
    omega
  refine ⟨hMain, ?_⟩
  have hUnif := hexagonalGridGame_isUniform R C
  have hDual := (hexagonalGridGame R C).obs_one_exact_duality hUnif (by omega : 4 ≤ 6 + 1)
  have hLe := (hexagonalGridGame R C).pairingScore_le_scoreBreakerFirst 3
  change (hexagonalGridGame R C).score 4 + (hexagonalGridGame R C).scoreBreakerFirst 3 =
    (hexagonalGridGame R C).numWinningSets at hDual; omega

end ConcreteFlowerInstantiations

end Papers.arxiv_2603_05007
