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
# Section 6.3: Hexagonal Grid at $s = 4$ Pairing Bound (Theorem 18)

This module formalizes Theorem 18 from Section 6.3 of Duchêne,
Gledel, and Stojaković, *"Positional $s$-of-$k$ games"* (`arXiv:2603.05007v1`):
$n / 10 \le \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 4)$, via the $10$-pair fundamental domain
modulo $L_{10} = \mathbb{Z}(5, 5) + \mathbb{Z}(0, 2)$ and the coupled pair of $3$-hexagon triplets
(Figures 18–19). Both the toroidal hexagonal grid `toroidalHexagonalGridGame (10 * A) (2 * B)`
($A \ge 1, B \ge 2$, exact with zero boundary error) and the finite planar hexagonal grid
`hexagonalGridGame R C` (up to $O(R + C)$ boundary loss, together with the asymptotic bound) are
established under standard Lean axioms. For Theorem 19
($n / 6 \le \mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 4)$) and Corollary 17
($\mathrm{SC}(\mathcal{G}_{\mathrm{hex}}, 3) \le 5 n / 6$), see
`Papers.arxiv_2603_05007.HexagonalGridS4Maker`.

## Main declarations

- `Papers.arxiv_2603_05007.hexCoupleCells`, `Papers.arxiv_2603_05007.hexS4Inv`,
  `Papers.arxiv_2603_05007.torusHexS4Inv`
- `Papers.arxiv_2603_05007.thm_hex_s4_pairing_torus`,
  `Papers.arxiv_2603_05007.thm_hex_s4_pairing_planar`,
  `Papers.arxiv_2603_05007.thm_hex_s4_pairing_planar_asymptotic`

## Source correspondence

- `main_journal.tex`, Section 6.3 (`\label{sec:hexagon}`,
  lines 903–926): Theorem 18 (`\label{thm:hex-s4-Maker-pairing}`, Figures 18–19).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2603_05007

open scoped BigOperators

/-! ## Part 1: Section 6.3 Theorem 18 ($n / 10 \le \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 4)$) -/

section Theorem18

/-- The base $6$-hexagon coupled-triplet block in cell coordinates `(r, c) : ℤ × ℤ`
(`Figure 19`): left triplet `{(0,0), (0,1), (1,1)}` and right triplet
`{(2,1), (3,1), (3,2)}`. -/
def hexCoupleCells : Finset (ℤ × ℤ) :=
  {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)}

@[simp]
lemma mem_hexCoupleCells {c : ℤ × ℤ} :
    c ∈ hexCoupleCells ↔
      c = (0, 0) ∨ c = (0, 1) ∨ c = (1, 1) ∨ c = (2, 1) ∨ c = (3, 1) ∨ c = (3, 2) := by
  simp [hexCoupleCells]

private def hexS4DeltaFin : Fin 5 → Fin 4 → ℤ × ℤ
  | 0, 0 => (2, 0)
  | 0, 1 => (3, 2)
  | 0, 2 => (-2, 0)
  | 0, 3 => (1, 1)
  | 1, 0 => (1, 2)
  | 1, 1 => (-2, 0)
  | 1, 2 => (-1, -1)
  | 1, 3 => (2, 0)
  | 2, 0 => (-3, -2)
  | 2, 1 => (3, 2)
  | 2, 2 => (1, 0)
  | 2, 3 => (-1, 0)
  | 3, 0 => (2, 0)
  | 3, 1 => (-1, -2)
  | 3, 2 => (-2, 0)
  | 3, 3 => (1, 1)
  | 4, 0 => (-3, -2)
  | 4, 1 => (-2, 0)
  | 4, 2 => (-1, -1)
  | 4, 3 => (2, 0)

private lemma hexS4DeltaFin_bounds :
    ∀ ry : Fin 5, ∀ rx : Fin 4,
      ((hexS4DeltaFin ry rx).1 ≠ 0 ∨ (hexS4DeltaFin ry rx).2 ≠ 0) ∧
        (hexS4DeltaFin ry rx).1.natAbs ≤ 3 ∧ (hexS4DeltaFin ry rx).2.natAbs ≤ 2 := by
  decide

private lemma hexS4DeltaFin_invol :
    ∀ ry : Fin 5, ∀ rx : Fin 4,
      let d := hexS4DeltaFin ry rx
      let ry' : Fin 5 := ⟨(((ry.val : ℤ) + d.2) % 5).toNat, by omega⟩
      let rx' : Fin 4 := ⟨(((rx.val : ℤ) + d.1 - 2 * d.2) % 4).toNat, by omega⟩
      hexS4DeltaFin ry' rx' = (-d.1, -d.2) := by
  decide

private def hexS4KeyFin (p : ℤ × ℤ) : Fin 5 × Fin 4 :=
  (⟨(p.2 % 5).toNat, by omega⟩, ⟨((p.1 - 2 * p.2) % 4).toNat, by omega⟩)

/-- The $L_{10}$-periodic fixed-point-free pairing involution on `ℤ × ℤ` for Theorem 18,
determined by the $10$ pairs across the $20$ residue classes `(y % 5, (x - 2 * y) % 4)`. -/
def hexS4Inv (p : ℤ × ℤ) : ℤ × ℤ :=
  let k := hexS4KeyFin p
  let d := hexS4DeltaFin k.1 k.2
  (p.1 + d.1, p.2 + d.2)

private lemma hexS4Inv_def (p : ℤ × ℤ) :
    hexS4Inv p =
      let k := hexS4KeyFin p
      let d := hexS4DeltaFin k.1 k.2
      (p.1 + d.1, p.2 + d.2) := rfl

private lemma hexS4KeyFin_add (p d : ℤ × ℤ) :
    hexS4KeyFin (p.1 + d.1, p.2 + d.2) =
      (⟨(((hexS4KeyFin p).1.val : ℤ) + d.2) % 5 |>.toNat, by omega⟩,
       ⟨(((hexS4KeyFin p).2.val : ℤ) + d.1 - 2 * d.2) % 4 |>.toNat, by omega⟩) := by
  ext <;> dsimp only [hexS4KeyFin]
  · have h5 : ((p.2 % 5).toNat : ℤ) = p.2 % 5 := Int.toNat_of_nonneg (by omega)
    rw [h5]; congr 1; omega
  · have h4 : (((p.1 - 2 * p.2) % 4).toNat : ℤ) = (p.1 - 2 * p.2) % 4 :=
      Int.toNat_of_nonneg (by omega)
    rw [h4]; congr 1; omega

lemma hexS4Inv_invol (p : ℤ × ℤ) : hexS4Inv (hexS4Inv p) = p ∧ hexS4Inv p ≠ p := by
  dsimp only [hexS4Inv]
  rw [hexS4KeyFin_add]
  have hInv := hexS4DeltaFin_invol (hexS4KeyFin p).1 (hexS4KeyFin p).2
  dsimp only at hInv
  rw [hInv]
  have hB := hexS4DeltaFin_bounds (hexS4KeyFin p).1 (hexS4KeyFin p).2
  refine ⟨by ext <;> dsimp <;> omega, fun hEq ↦ ?_⟩
  rw [Prod.mk.injEq] at hEq
  omega

private lemma hexS4Inv_shift (sr sc : ℤ) (hsr : sr % 5 = 0) (hsc : (sc - sr) % 2 = 0)
    (p : ℤ × ℤ) :
    hexS4Inv (p.1 + 2 * sc, p.2 + sr) =
      ((hexS4Inv p).1 + 2 * sc, (hexS4Inv p).2 + sr) := by
  have hKey : hexS4KeyFin (p.1 + 2 * sc, p.2 + sr) = hexS4KeyFin p := by
    ext <;> dsimp only [hexS4KeyFin]
    · congr 1; omega
    · congr 1; omega
  dsimp only [hexS4Inv]
  rw [hKey]
  ext <;> dsimp <;> omega

private lemma couple_scores_four_of_transversal {V : Type*} [DecidableEq V]
    (f : ℤ × ℤ → V)
    (hf : Set.InjOn f
      ((hexCoupleCells.biUnion (fun c ↦ unitHexagon c.1 c.2)) : Set (ℤ × ℤ)))
    (M : Finset V)
    (hP : f (2, 1) ∈ M ∨ f (3, 3) ∈ M)
    (hRedL : f (4, 2) ∈ M ∨ f (1, 0) ∈ M)
    (hChordL : f (1, 1) ∈ M ∨ f (3, 1) ∈ M)
    (hTop : f (2, 2) ∈ M ∨ f (3, 2) ∈ M)
    (hOrL : f (0, 0) ∈ M ∨ f (2, 0) ∈ M)
    (hGrLL : f (-1, 0) ∈ M ∨ f (0, 1) ∈ M)
    (hGrLR : f (3, 0) ∈ M ∨ f (4, 1) ∈ M)
    (hRedR : f (1, 2) ∈ M ∨ f (4, 4) ∈ M)
    (hChordR : f (2, 3) ∈ M ∨ f (4, 3) ∈ M)
    (hOrR : f (3, 4) ∈ M ∨ f (5, 4) ∈ M)
    (hGrRL : f (1, 3) ∈ M ∨ f (2, 4) ∈ M)
    (hGrRR : f (5, 3) ∈ M ∨ f (6, 4) ∈ M) :
    ∃ c ∈ hexCoupleCells, 4 ≤ ((unitHexagon c.1 c.2).image f ∩ M).card := by
  have hFour : ∀ {r c : ℤ} {a₁ a₂ a₃ a₄ : ℤ × ℤ},
      (r, c) ∈ hexCoupleCells →
      a₁ ∈ unitHexagon r c → a₂ ∈ unitHexagon r c →
      a₃ ∈ unitHexagon r c → a₄ ∈ unitHexagon r c →
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₁ ≠ a₄ → a₂ ≠ a₃ → a₂ ≠ a₄ → a₃ ≠ a₄ →
      f a₁ ∈ M → f a₂ ∈ M → f a₃ ∈ M → f a₄ ∈ M →
      4 ≤ ((unitHexagon r c).image f ∩ M).card := by
    intro r c a₁ a₂ a₃ a₄ hrc ha₁ ha₂ ha₃ ha₄ h12 h13 h14 h23 h24 h34 hm₁ hm₂ hm₃ hm₄
    have hQuadSub : ({a₁, a₂, a₃, a₄} : Finset (ℤ × ℤ)) ⊆
        hexCoupleCells.biUnion (fun p ↦ unitHexagon p.1 p.2) := fun a ha ↦ by
      refine Finset.mem_biUnion.mpr ⟨(r, c), hrc, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> assumption
    have hInjQuad : Set.InjOn f ↑({a₁, a₂, a₃, a₄} : Finset (ℤ × ℤ)) :=
      hf.mono (Finset.coe_subset.mpr hQuadSub)
    have hSub : ({a₁, a₂, a₃, a₄} : Finset (ℤ × ℤ)).image f ⊆
        (unitHexagon r c).image f ∩ M := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f ha₁, hm₁⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f ha₂, hm₂⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f ha₃, hm₃⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem f ha₄, hm₄⟩
    have hCard : ({a₁, a₂, a₃, a₄} : Finset (ℤ × ℤ)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
    calc 4 = ({a₁, a₂, a₃, a₄} : Finset (ℤ × ℤ)).card := hCard.symm
      _ = (({a₁, a₂, a₃, a₄} : Finset (ℤ × ℤ)).image f).card :=
          (Finset.card_image_of_injOn hInjQuad).symm
      _ ≤ ((unitHexagon r c).image f ∩ M).card := Finset.card_le_card hSub
  rcases hP with h21 | h33
  · rcases hRedL with h42 | h10
    · rcases hChordL with h11 | h31 <;> rcases hTop with h22 | h32
      · exact ⟨(1, 1), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h21 h42 h11 h22⟩
      · exact ⟨(1, 1), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h21 h42 h11 h32⟩
      · exact ⟨(1, 1), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h21 h42 h31 h22⟩
      · exact ⟨(1, 1), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h21 h42 h31 h32⟩
    · rcases hOrL with h00 | h20
      · rcases hGrLL with hm10 | h01
        · exact ⟨(0, 0), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h21 h10 h00 hm10⟩
        · exact ⟨(0, 0), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h21 h10 h00 h01⟩
      · rcases hGrLR with h30 | h41
        · exact ⟨(0, 1), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h21 h10 h20 h30⟩
        · exact ⟨(0, 1), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h21 h10 h20 h41⟩
  · rcases hRedR with h12 | h44
    · rcases hTop with h22 | h32 <;> rcases hChordR with h23 | h43
      · exact ⟨(2, 1), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h33 h12 h22 h23⟩
      · exact ⟨(2, 1), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h33 h12 h22 h43⟩
      · exact ⟨(2, 1), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h33 h12 h32 h23⟩
      · exact ⟨(2, 1), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          h33 h12 h32 h43⟩
    · rcases hOrR with h34 | h54
      · rcases hGrRL with h13 | h24
        · exact ⟨(3, 1), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h33 h44 h34 h13⟩
        · exact ⟨(3, 1), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h33 h44 h34 h24⟩
      · rcases hGrRR with h53 | h64
        · exact ⟨(3, 2), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            h33 h44 h54 h53⟩
        · exact ⟨(3, 2), by simp, hFour (by simp) (by simp) (by simp) (by simp) (by simp)
            (by decide) (by decide) (by simp) (by decide) (by decide) (by decide)
            h33 h44 h54 h64⟩

private lemma hexCoupleCells_bounds {c : ℤ × ℤ} (hc : c ∈ hexCoupleCells) :
    0 ≤ c.1 ∧ c.1 ≤ 3 ∧ 0 ≤ c.2 ∧ c.2 ≤ 2 := by
  rcases mem_hexCoupleCells.mp hc with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma mem_hexCoupleVerts_bounds {c : ℤ × ℤ} (hc : c ∈ hexCoupleCells) {u : ℤ × ℤ}
    (hu : u ∈ unitHexagon c.1 c.2) :
    -1 ≤ u.1 ∧ u.1 ≤ 6 ∧ 0 ≤ u.2 ∧ u.2 ≤ 4 := by
  have bc := hexCoupleCells_bounds hc
  have bu := bounds_of_mem_unitHexagon hu
  omega

private lemma hexS4Inv_couple_pairs_eval :
    hexS4Inv (2, 1) = (3, 3) ∧ hexS4Inv (4, 2) = (1, 0) ∧ hexS4Inv (1, 1) = (3, 1) ∧
    hexS4Inv (2, 2) = (3, 2) ∧ hexS4Inv (0, 0) = (2, 0) ∧ hexS4Inv (-1, 0) = (0, 1) ∧
    hexS4Inv (3, 0) = (4, 1) ∧ hexS4Inv (1, 2) = (4, 4) ∧ hexS4Inv (2, 3) = (4, 3) ∧
    hexS4Inv (3, 4) = (5, 4) ∧ hexS4Inv (1, 3) = (2, 4) ∧ hexS4Inv (5, 3) = (6, 4) := by
  decide

private lemma couple_pairs_mem_hexCoupleVerts :
    let S₀ := hexCoupleCells.biUnion (fun c ↦ unitHexagon c.1 c.2)
    (2, 1) ∈ S₀ ∧ (3, 3) ∈ S₀ ∧ (4, 2) ∈ S₀ ∧ (1, 0) ∈ S₀ ∧ (1, 1) ∈ S₀ ∧ (3, 1) ∈ S₀ ∧
    (2, 2) ∈ S₀ ∧ (3, 2) ∈ S₀ ∧ (0, 0) ∈ S₀ ∧ (2, 0) ∈ S₀ ∧ (-1, 0) ∈ S₀ ∧ (0, 1) ∈ S₀ ∧
    (3, 0) ∈ S₀ ∧ (4, 1) ∈ S₀ ∧ (1, 2) ∈ S₀ ∧ (4, 4) ∈ S₀ ∧ (2, 3) ∈ S₀ ∧ (4, 3) ∈ S₀ ∧
    (3, 4) ∈ S₀ ∧ (5, 4) ∈ S₀ ∧ (1, 3) ∈ S₀ ∧ (2, 4) ∈ S₀ ∧ (5, 3) ∈ S₀ ∧ (6, 4) ∈ S₀ := by
  have hM : ∀ (r c : ℤ) (p : ℤ × ℤ), (r, c) ∈ hexCoupleCells → p ∈ unitHexagon r c →
      p ∈ hexCoupleCells.biUnion (fun c ↦ unitHexagon c.1 c.2) :=
    fun r c p hc hp ↦ Finset.mem_biUnion.mpr ⟨(r, c), hc, hp⟩
  refine ⟨hM 0 0 _ (by simp) (by simp), hM 2 1 _ (by simp) (by simp),
    hM 1 1 _ (by simp) (by simp), hM 0 0 _ (by simp) (by simp),
    hM 0 0 _ (by simp) (by simp), hM 0 1 _ (by simp) (by simp),
    hM 1 1 _ (by simp) (by simp), hM 1 1 _ (by simp) (by simp),
    hM 0 0 _ (by simp) (by simp), hM 0 1 _ (by simp) (by simp),
    hM 0 0 _ (by simp) (by simp), hM 0 0 _ (by simp) (by simp),
    hM 0 1 _ (by simp) (by simp), hM 0 1 _ (by simp) (by simp),
    hM 2 1 _ (by simp) (by simp), hM 3 1 _ (by simp) (by simp),
    hM 2 1 _ (by simp) (by simp), hM 2 1 _ (by simp) (by simp),
    hM 3 1 _ (by simp) (by simp), hM 3 2 _ (by simp) (by simp),
    hM 3 1 _ (by simp) (by simp), hM 3 1 _ (by simp) (by simp),
    hM 3 2 _ (by simp) (by simp), hM 3 2 _ (by simp) (by simp)⟩

private def torusHexS4KeyFin (A B : ℕ) (v : ZMod (2 * (2 * B)) × ZMod (10 * A)) :
    Fin 5 × Fin 4 :=
  (⟨v.2.val % 5, Nat.mod_lt _ (by omega)⟩,
   ⟨(v.1.val + 2 * (v.2.val % 2)) % 4, Nat.mod_lt _ (by omega)⟩)

/-- The toroidal $L_{10}$-periodic fixed-point-free pairing involution on
`ZMod (2 * (2 * B)) × ZMod (10 * A)` for $A \ge 1, B \ge 2$. -/
def torusHexS4Inv (A B : ℕ) (v : ZMod (2 * (2 * B)) × ZMod (10 * A)) :
    ZMod (2 * (2 * B)) × ZMod (10 * A) :=
  let k := torusHexS4KeyFin A B v
  let d := hexS4DeltaFin k.1 k.2
  (v.1 + (d.1 : ZMod (2 * (2 * B))), v.2 + (d.2 : ZMod (10 * A)))

private lemma torusHexS4KeyFin_proj {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (p : ℤ × ℤ) :
    torusHexS4KeyFin A B (torusHexProj (10 * A) (2 * B) p) = hexS4KeyFin p := by
  have hxV : ((torusHexProj (10 * A) (2 * B) p).1.val : ℤ) =
      p.1 % ((2 * (2 * B) : ℕ) : ℤ) :=
    hexZModIntCastVal (N := 2 * (2 * B)) (by omega) p.1
  have hyV : ((torusHexProj (10 * A) (2 * B) p).2.val : ℤ) =
      p.2 % ((10 * A : ℕ) : ℤ) :=
    hexZModIntCastVal (N := 10 * A) (by omega) p.2
  have h10 : ((10 * A : ℕ) : ℤ) = 10 * (A : ℤ) := by push_cast; ring
  have h4 : ((2 * (2 * B) : ℕ) : ℤ) = 4 * (B : ℤ) := by push_cast; ring
  have hyMod5 : p.2 % (10 * (A : ℤ)) % 5 = p.2 % 5 :=
    Int.emod_emod_of_dvd p.2 ⟨2 * A, by ring⟩
  have hyMod2 : p.2 % (10 * (A : ℤ)) % 2 = p.2 % 2 :=
    Int.emod_emod_of_dvd p.2 ⟨5 * A, by ring⟩
  have hxMod4 : p.1 % (4 * (B : ℤ)) % 4 = p.1 % 4 :=
    Int.emod_emod_of_dvd p.1 ⟨B, by ring⟩
  ext <;> dsimp only [torusHexS4KeyFin, hexS4KeyFin]
  · zify
    rw [hyV, h10, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), hyMod5]
  · zify
    rw [hxV, hyV, h4, h10, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    rw [Int.add_emod, Int.mul_emod, hyMod2, hxMod4]
    omega

private lemma torusHexS4Inv_proj {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B) (p : ℤ × ℤ) :
    torusHexS4Inv A B (torusHexProj (10 * A) (2 * B) p) =
      torusHexProj (10 * A) (2 * B) (hexS4Inv p) := by
  dsimp only [torusHexS4Inv, hexS4Inv]
  rw [torusHexS4KeyFin_proj hA hB p]
  rw [torusHexProj_def, torusHexProj_def, Prod.mk.injEq]
  push_cast; exact ⟨rfl, rfl⟩

lemma torusHexS4Inv_invol {A B : ℕ} (hA : 1 ≤ A) (hB : 2 ≤ B)
    (v : ZMod (2 * (2 * B)) × ZMod (10 * A)) :
    torusHexS4Inv A B (torusHexS4Inv A B v) = v ∧ torusHexS4Inv A B v ≠ v := by
  obtain ⟨p, rfl⟩ := torusHexProj_surj (R := 10 * A) (C := 2 * B) (by omega) (by omega) v
  rw [torusHexS4Inv_proj hA (by omega), torusHexS4Inv_proj hA (by omega), (hexS4Inv_invol p).1]
  refine ⟨rfl, fun hEq ↦ ?_⟩
  rw [← torusHexS4Inv_proj hA (by omega)] at hEq
  dsimp only [torusHexS4Inv] at hEq
  rw [Prod.mk.injEq] at hEq
  let k := torusHexS4KeyFin A B (torusHexProj (10 * A) (2 * B) p)
  have hBnd := hexS4DeltaFin_bounds k.1 k.2
  rcases hBnd.1 with h1 | h2
  · exact hexZModAddIntNe (N := 2 * (2 * B)) (x := (p.1 : ZMod (2 * (2 * B))))
      (a := (hexS4DeltaFin k.1 k.2).1) (b := 0) h1 (by omega) (by simpa [k] using hEq.1)
  · exact hexZModAddIntNe (N := 10 * A) (x := (p.2 : ZMod (10 * A)))
      (a := (hexS4DeltaFin k.1 k.2).2) (b := 0) h2 (by omega) (by simpa [k] using hEq.2)

private lemma torusHex_couple_cell_inj {A B : ℕ} (hA : 1 ≤ A) (hB : 2 ≤ B)
    {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ < 2 * A) (hb₁ : b₁ < B) (ha₂ : a₂ < 2 * A) (hb₂ : b₂ < B)
    {c₁ c₂ : ℤ × ℤ} (hc₁ : c₁ ∈ hexCoupleCells) (hc₂ : c₂ ∈ hexCoupleCells)
    (hEq : torusHexagon (10 * A) (2 * B)
        ((5 * a₁ : ℤ) + c₁.1 : ℤ) ((5 * a₁ + 2 * b₁ : ℤ) + c₁.2 : ℤ) =
      torusHexagon (10 * A) (2 * B)
        ((5 * a₂ : ℤ) + c₂.1 : ℤ) ((5 * a₂ + 2 * b₂ : ℤ) + c₂.2 : ℤ)) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  obtain ⟨hrZ, hcZ⟩ := (torusHexagon_inj (R := 10 * A) (C := 2 * B) (by omega) (by omega)).mp hEq
  have hr : 5 * (a₁ : ℤ) + c₁.1 ≡ 5 * (a₂ : ℤ) + c₂.1 [ZMOD (10 * A : ℕ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using hrZ)
  have hc : 5 * (a₁ : ℤ) + 2 * (b₁ : ℤ) + c₁.2 ≡
      5 * (a₂ : ℤ) + 2 * (b₂ : ℤ) + c₂.2 [ZMOD (2 * B : ℕ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using hcZ)
  obtain ⟨kr, hkr⟩ := Int.modEq_iff_dvd.mp hr
  obtain ⟨kc, hkc⟩ := Int.modEq_iff_dvd.mp hc
  have h10 : ((10 * A : ℕ) : ℤ) = 10 * (A : ℤ) := by push_cast; ring
  have h2 : ((2 * B : ℕ) : ℤ) = 2 * (B : ℤ) := by push_cast; ring
  rw [h10] at hkr; rw [h2] at hkc
  have hDvd5 : c₂.1 - c₁.1 = 5 * ((a₁ : ℤ) - a₂ + 2 * ((A : ℤ) * kr)) := by linarith
  have hMod5 : c₁.1 % 5 = c₂.1 % 5 := by omega
  have hDvd2 : (c₂.2 - c₂.1) - (c₁.2 - c₁.1) =
      2 * ((B : ℤ) * kc - 5 * ((A : ℤ) * kr) - ((b₂ : ℤ) - b₁)) := by linarith
  have hMod2 : (c₁.2 - c₁.1) % 2 = (c₂.2 - c₂.1) % 2 := by omega
  have hcEq : c₁ = c₂ := by
    rcases mem_hexCoupleCells.mp hc₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases mem_hexCoupleCells.mp hc₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; dsimp at hMod5 hMod2; omega)
  subst hcEq
  have ha : (a₁ : ℤ) = a₂ := by
    have hEqA : 5 * ((a₂ : ℤ) - a₁) = 5 * (2 * ((A : ℤ) * kr)) := by linarith
    have hDiffA : (a₂ : ℤ) - a₁ = 2 * ((A : ℤ) * kr) := by omega
    have hZ : kr = 0 := by nlinarith
    rw [hZ, mul_zero, mul_zero] at hDiffA
    omega
  have haNat : a₁ = a₂ := by omega
  subst haNat
  have hb : (b₁ : ℤ) = b₂ := by
    have hEqB : 2 * ((b₂ : ℤ) - b₁) = 2 * ((B : ℤ) * kc) := by linarith
    have hDiffB : (b₂ : ℤ) - b₁ = (B : ℤ) * kc := by omega
    have hZ : kc = 0 := by nlinarith
    rw [hZ, mul_zero] at hDiffB
    omega
  exact ⟨rfl, by omega, rfl⟩

private lemma image_torusHexProj_shift_unitHexagon {R C : ℕ} (hC : 1 ≤ C)
    (sr sc : ℤ) (c : ℤ × ℤ) :
    (unitHexagon c.1 c.2).image (fun u : ℤ × ℤ ↦ torusHexProj R C (u.1 + 2 * sc, u.2 + sr)) =
      torusHexagon R C ((sr + c.1 : ℤ) : ZMod R) ((sc + c.2 : ℤ) : ZMod C) := by
  rw [← zero_add c.1, ← zero_add c.2, ← shiftFinset_unitHexagon,
    shiftFinset_def, Finset.image_image, torusHexagon_def]
  refine Finset.image_congr fun p _ ↦ ?_
  rw [Function.comp_apply, shiftPt_def, torusHexProj_def, torusHexShift_def,
    torusHexX_intCast hC, Prod.mk.injEq]
  push_cast; exact ⟨by ring, by ring⟩

/-- **Theorem 18 on the Toroidal Hexagonal Grid**:
for $A \ge 1, B \ge 2$, on `toroidalHexagonalGridGame (10 * A) (2 * B)`,
$|\mathcal{F}| \le 10 \cdot \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 4)$ and
$n / 10 \le \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 4)$ with zero boundary error. -/
theorem thm_hex_s4_pairing_torus (A B : ℕ) (hA : 1 ≤ A) (hB : 2 ≤ B) :
    (toroidalHexagonalGridGame (10 * A) (2 * B)).numWinningSets ≤
      10 * (toroidalHexagonalGridGame (10 * A) (2 * B)).pairingScore 4 ∧
    ((toroidalHexagonalGridGame (10 * A) (2 * B)).numWinningSets : ℝ) / 10 ≤
      ((toroidalHexagonalGridGame (10 * A) (2 * B)).pairingScore 4 : ℝ) := by
  let G := toroidalHexagonalGridGame (10 * A) (2 * B)
  let P : Pairing G.board := hexPairingOfInvolution G.board G.board (torusHexS4Inv A B)
    (Finset.Subset.refl _)
    (fun _ _ ↦ mem_toroidalHexagonalGridGame_board (by omega) (by omega) _)
    (fun v _ ↦ (torusHexS4Inv_invol hA hB v).1)
    (fun v _ ↦ (torusHexS4Inv_invol hA hB v).2)
  let I : Finset (ℕ × ℕ) := Finset.range (2 * A) ×ˢ Finset.range B
  let cellFn : ℕ × ℕ → ℤ × ℤ → Finset (ZMod (2 * (2 * B)) × ZMod (10 * A)) :=
    fun q c ↦ torusHexagon (10 * A) (2 * B)
      ((5 * q.1 : ℤ) + c.1 : ℤ) ((5 * q.1 + 2 * q.2 : ℤ) + c.2 : ℤ)
  let W : ℕ × ℕ → Finset (Finset (ZMod (2 * (2 * B)) × ZMod (10 * A))) :=
    fun q ↦ hexCoupleCells.image (cellFn q)
  have hWin : ∀ q ∈ I, W q ⊆ G.winningSets := fun _ _ _ he ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp he
    exact torusHexagon_mem_winningSets (by omega) (by omega) _ _
  have hWinDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint W := fun ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 hne ↦ by
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro _ he₁ he₂
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨c₂, hc₂, hEq⟩ := Finset.mem_image.mp he₂
    obtain ⟨ha, hb, _⟩ := torusHex_couple_cell_inj hA hB h1.1 h1.2 h2.1 h2.2 hc₁ hc₂ hEq.symm
    exact hne (Prod.ext ha hb)
  have hBlock : ∀ q ∈ I, ∀ M : Finset (ZMod (2 * (2 * B)) × ZMod (10 * A)),
      P.IsTransversal M → 1 ≤ ((W q).filter (fun e ↦ 4 ≤ (e ∩ M).card)).card := by
    intro ⟨a, b⟩ _ M hM
    let sr : ℤ := 5 * a
    let sc : ℤ := 5 * a + 2 * b
    let S₀ : Finset (ℤ × ℤ) := hexCoupleCells.biUnion (fun c ↦ unitHexagon c.1 c.2)
    let f : ℤ × ℤ → ZMod (2 * (2 * B)) × ZMod (10 * A) :=
      fun u ↦ torusHexProj (10 * A) (2 * B) (u.1 + 2 * sc, u.2 + sr)
    have hInjS₀ : Set.InjOn f S₀ := fun u hu v hv hEq ↦ by
      obtain ⟨c₁, hc₁, hu'⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨c₂, hc₂, hv'⟩ := Finset.mem_biUnion.mp hv
      have bu := mem_hexCoupleVerts_bounds hc₁ hu'
      have bv := mem_hexCoupleVerts_bounds hc₂ hv'
      dsimp only [f] at hEq
      rw [torusHexProj_def, torusHexProj_def, Prod.mk.injEq] at hEq
      have hX := hexZModAddIntInj (N := 2 * (2 * B)) (x := (2 * sc : ZMod (2 * (2 * B))))
        (a := u.1) (b := v.1) (by omega)
        (by simpa [add_comm, add_left_comm, add_assoc] using hEq.1)
      have hY := hexZModAddIntInj (N := 10 * A) (x := (sr : ZMod (10 * A)))
        (a := u.2) (b := v.2) (by omega)
        (by simpa [add_comm, add_left_comm, add_assoc] using hEq.2)
      exact Prod.ext hX hY
    have hPairMem : ∀ p : ℤ × ℤ, f p ∈ M ∨ f (hexS4Inv p) ∈ M := fun p ↦ by
      have hShift : torusHexS4Inv A B (f p) = f (hexS4Inv p) := by
        dsimp only [f]
        rw [torusHexS4Inv_proj hA (by omega),
          hexS4Inv_shift sr sc (by dsimp [sr]; omega) (by dsimp [sr, sc]; omega)]
      have hInP : ({f p, f (hexS4Inv p)} : Finset _) ∈ P.pairs := by
        rw [← hShift]
        dsimp only [P]
        rw [hexPairingOfInvolution_pairs]
        exact Finset.mem_image_of_mem _
          (mem_toroidalHexagonalGridGame_board (by omega) (by omega) _)
      obtain ⟨w, hw⟩ := hM _ hInP
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
      exact hw.1.elim (fun h ↦ Or.inl (h ▸ hw.2)) (fun h ↦ Or.inr (h ▸ hw.2))
    have hEv := hexS4Inv_couple_pairs_eval
    obtain ⟨c, hc, hScore⟩ := couple_scores_four_of_transversal f hInjS₀ M
      (hEv.1 ▸ hPairMem (2, 1))
      (hEv.2.1 ▸ hPairMem (4, 2))
      (hEv.2.2.1 ▸ hPairMem (1, 1))
      (hEv.2.2.2.1 ▸ hPairMem (2, 2))
      (hEv.2.2.2.2.1 ▸ hPairMem (0, 0))
      (hEv.2.2.2.2.2.1 ▸ hPairMem (-1, 0))
      (hEv.2.2.2.2.2.2.1 ▸ hPairMem (3, 0))
      (hEv.2.2.2.2.2.2.2.1 ▸ hPairMem (1, 2))
      (hEv.2.2.2.2.2.2.2.2.1 ▸ hPairMem (2, 3))
      (hEv.2.2.2.2.2.2.2.2.2.1 ▸ hPairMem (3, 4))
      (hEv.2.2.2.2.2.2.2.2.2.2.1 ▸ hPairMem (1, 3))
      (hEv.2.2.2.2.2.2.2.2.2.2.2 ▸ hPairMem (5, 3))
    have hImgEq : (unitHexagon c.1 c.2).image f = cellFn (a, b) c := by
      simpa [f, cellFn, sr, sc] using
        image_torusHexProj_shift_unitHexagon (R := 10 * A) (C := 2 * B) (by omega) sr sc c
    rw [hImgEq] at hScore
    exact Finset.card_pos.mpr ⟨cellFn (a, b) c,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hc, hScore⟩⟩
  have hSum := G.le_pairingScore_of_disjoint_winningSetBlocks P I W 4 (fun _ ↦ 1)
    hWin hWinDisj hBlock
  have hCardI : I.card = 2 * A * B := by
    simp [I, Finset.card_product, mul_assoc]
  have hSumEq : ∑ _ ∈ I, (1 : ℕ) = 2 * A * B := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, hCardI]
  have hNum : G.numWinningSets = 10 * (2 * A * B) := by
    dsimp only [G]
    rw [toroidalHexagonalGridGame_numWinningSets (by omega) (by omega)]
    ring
  have hNat : G.numWinningSets ≤ 10 * G.pairingScore 4 := by
    rw [hNum]; rw [hSumEq] at hSum; omega
  refine ⟨hNat, ?_⟩
  have hR : (G.numWinningSets : ℝ) ≤ 10 * (G.pairingScore 4 : ℝ) := by exact_mod_cast hNat
  linarith

/-- **Theorem 18 on the Finite Planar Hexagonal Grid**:
for all $R, C \in \mathbb{N}$ on `hexagonalGridGame R C` ($n = R \cdot C$),
$|\mathcal{F}| \le 10 \cdot \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 4) + 25 (R + C)$. -/
theorem thm_hex_s4_pairing_planar (R C : ℕ) :
    (hexagonalGridGame R C).numWinningSets ≤
      10 * (hexagonalGridGame R C).pairingScore 4 + 25 * (R + C) := by
  rw [hexagonalGridGame_numWinningSets]
  by_cases hRC : R < 5 ∨ C < 4
  · rcases hRC with hR | hC <;> nlinarith
  push Not at hRC
  obtain ⟨hR5, hC4⟩ := hRC
  let B := (hexagonalGridGame R C).board
  let S := B.filter (fun u ↦ hexS4Inv u ∈ B)
  let P : Pairing B := hexPairingOfInvolution B S hexS4Inv (Finset.filter_subset _ _)
    (fun u hu ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2,
      (hexS4Inv_invol u).1.symm ▸ (Finset.mem_filter.mp hu).1⟩)
    (fun u _ ↦ (hexS4Inv_invol u).1)
    (fun u _ ↦ (hexS4Inv_invol u).2)
  let A := R / 5
  let K := (C - 2) / 2
  let I : Finset (ℕ × ℕ) := Finset.range A ×ˢ Finset.range K
  let shiftOf : ℕ × ℕ → ℤ × ℤ := fun q ↦ (5 * (q.1 : ℤ), 2 * (q.2 : ℤ) + ((q.1 % 2 : ℕ) : ℤ))
  let cellFn : ℕ × ℕ → ℤ × ℤ → Finset (ℤ × ℤ) := fun q c ↦
    unitHexagon ((shiftOf q).1 + c.1) ((shiftOf q).2 + c.2)
  let W : ℕ × ℕ → Finset (Finset (ℤ × ℤ)) := fun q ↦ hexCoupleCells.image (cellFn q)
  have hCellIn : ∀ q ∈ I, ∀ c ∈ hexCoupleCells,
      0 ≤ (shiftOf q).1 + c.1 ∧ (shiftOf q).1 + c.1 < R ∧
      0 ≤ (shiftOf q).2 + c.2 ∧ (shiftOf q).2 + c.2 < C := by
    intro ⟨a, j⟩ hq c hc
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    have hbc := hexCoupleCells_bounds hc
    have haBound : 5 * a + 5 ≤ R := by
      have h1 : a + 1 ≤ R / 5 := hq.1
      have h2 := Nat.mul_div_le R 5
      omega
    have hjBound : 2 * j + 2 ≤ C - 2 := by
      have h1 : j + 1 ≤ (C - 2) / 2 := hq.2
      have h2 := Nat.mul_div_le (C - 2) 2
      omega
    have hMod2 : (a % 2 : ℤ) ≤ 1 := by omega
    have hMod0 : 0 ≤ ((a % 2 : ℕ) : ℤ) := by omega
    dsimp only [shiftOf]
    omega
  have hWin : ∀ q ∈ I, W q ⊆ (hexagonalGridGame R C).winningSets := by
    intro q hq _ he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
    have hBounds := hCellIn q hq c hc
    have hMem := unitHexagon_mem_hexagonalGridGame (R := R) (C := C)
      (r := ((shiftOf q).1 + c.1).toNat) (c := ((shiftOf q).2 + c.2).toNat)
      (by omega) (by omega)
    rwa [Int.toNat_of_nonneg hBounds.1, Int.toNat_of_nonneg hBounds.2.2.1] at hMem
  have hWinDisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint W := fun ⟨a₁, j₁⟩ _ ⟨a₂, j₂⟩ _ hne ↦ by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro _ he₁ he₂
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨c₂, hc₂, hEq⟩ := Finset.mem_image.mp he₂
    obtain ⟨hrEq, hcEq⟩ := unitHexagon_inj.mp hEq.symm
    have b₁ := hexCoupleCells_bounds hc₁
    have b₂ := hexCoupleCells_bounds hc₂
    dsimp only [shiftOf] at hrEq hcEq
    have ha : a₁ = a₂ := by omega
    subst ha
    have hcEq2 : 2 * (j₁ : ℤ) + c₁.2 = 2 * (j₂ : ℤ) + c₂.2 := by omega
    have hj : j₁ = j₂ := by
      rcases mem_hexCoupleCells.mp hc₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases mem_hexCoupleCells.mp hc₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp at hrEq hcEq2 <;> omega
    exact hne (Prod.ext rfl hj)
  have hBlock : ∀ q ∈ I, ∀ M : Finset (ℤ × ℤ),
      P.IsTransversal M → 1 ≤ ((W q).filter (fun e ↦ 4 ≤ (e ∩ M).card)).card := by
    intro q hq M hM
    let sr : ℤ := (shiftOf q).1
    let sc : ℤ := (shiftOf q).2
    let S₀ : Finset (ℤ × ℤ) := hexCoupleCells.biUnion (fun c ↦ unitHexagon c.1 c.2)
    let f : ℤ × ℤ → ℤ × ℤ := fun u ↦ (u.1 + 2 * sc, u.2 + sr)
    have hfInj : Set.InjOn f S₀ := fun u _ v _ hEq ↦ by
      dsimp only [f] at hEq
      rw [Prod.mk.injEq] at hEq
      exact Prod.ext (by omega) (by omega)
    have hfInB : ∀ u ∈ S₀, f u ∈ B := fun u hu ↦ by
      obtain ⟨c, hc, hu'⟩ := Finset.mem_biUnion.mp hu
      have hWinC : unitHexagon (sr + c.1) (sc + c.2) ∈ (hexagonalGridGame R C).winningSets :=
        hWin q hq (Finset.mem_image_of_mem _ hc)
      have hSubB := (hexagonalGridGame R C).winningSets_subset_board _ hWinC
      have hIn : (u.1 + 2 * sc, u.2 + sr) ∈ unitHexagon (c.1 + sr) (c.2 + sc) := by
        rw [← shiftFinset_unitHexagon, mem_shiftFinset]
        simpa using hu'
      rw [add_comm c.1 sr, add_comm c.2 sc] at hIn
      exact hSubB hIn
    have hPairMem : ∀ p ∈ S₀, hexS4Inv p ∈ S₀ → f p ∈ M ∨ f (hexS4Inv p) ∈ M :=
      fun p hp hInvP ↦ by
      have hShift : hexS4Inv (f p) = f (hexS4Inv p) := by
        dsimp only [f]
        have hsr : sr % 5 = 0 := by dsimp [sr, shiftOf]; omega
        have hsc : (sc - sr) % 2 = 0 := by dsimp [sr, sc, shiftOf]; omega
        exact hexS4Inv_shift sr sc hsr hsc p
      have hfpS : f p ∈ S := Finset.mem_filter.mpr
        ⟨hfInB p hp, hShift ▸ hfInB (hexS4Inv p) hInvP⟩
      have hInP : ({f p, f (hexS4Inv p)} : Finset (ℤ × ℤ)) ∈ P.pairs := by
        rw [← hShift]
        dsimp only [P]
        rw [hexPairingOfInvolution_pairs]
        exact Finset.mem_image_of_mem _ hfpS
      obtain ⟨w, hw⟩ := hM _ hInP
      rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
      exact hw.1.elim (fun h ↦ Or.inl (h ▸ hw.2)) (fun h ↦ Or.inr (h ▸ hw.2))
    have hEv := hexS4Inv_couple_pairs_eval
    have hS0 := couple_pairs_mem_hexCoupleVerts
    dsimp only at hS0
    obtain ⟨c, hc, hScore⟩ := couple_scores_four_of_transversal f hfInj M
      (hEv.1 ▸ hPairMem (2, 1) hS0.1 (hEv.1.symm ▸ hS0.2.1))
      (hEv.2.1 ▸ hPairMem (4, 2) hS0.2.2.1 (hEv.2.1.symm ▸ hS0.2.2.2.1))
      (hEv.2.2.1 ▸ hPairMem (1, 1) hS0.2.2.2.2.1 (hEv.2.2.1.symm ▸ hS0.2.2.2.2.2.1))
      (hEv.2.2.2.1 ▸ hPairMem (2, 2) hS0.2.2.2.2.2.2.1 (hEv.2.2.2.1.symm ▸ hS0.2.2.2.2.2.2.2.1))
      (hEv.2.2.2.2.1 ▸ hPairMem (0, 0) hS0.2.2.2.2.2.2.2.2.1
        (hEv.2.2.2.2.1.symm ▸ hS0.2.2.2.2.2.2.2.2.2.1))
      (hEv.2.2.2.2.2.1 ▸ hPairMem (-1, 0) hS0.2.2.2.2.2.2.2.2.2.2.1
        (hEv.2.2.2.2.2.1.symm ▸ hS0.2.2.2.2.2.2.2.2.2.2.2.1))
      (hEv.2.2.2.2.2.2.1 ▸ hPairMem (3, 0) hS0.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hEv.2.2.2.2.2.2.1.symm ▸ hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hEv.2.2.2.2.2.2.2.1 ▸ hPairMem (1, 2) hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hEv.2.2.2.2.2.2.2.1.symm ▸ hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hEv.2.2.2.2.2.2.2.2.1 ▸ hPairMem (2, 3) hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hEv.2.2.2.2.2.2.2.2.1.symm ▸ hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hEv.2.2.2.2.2.2.2.2.2.1 ▸ hPairMem (3, 4) hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hEv.2.2.2.2.2.2.2.2.2.1.symm ▸ hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hEv.2.2.2.2.2.2.2.2.2.2.1 ▸ hPairMem (1, 3)
        hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hEv.2.2.2.2.2.2.2.2.2.2.1.symm ▸ hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (hEv.2.2.2.2.2.2.2.2.2.2.2 ▸ hPairMem (5, 3)
        hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (hEv.2.2.2.2.2.2.2.2.2.2.2.symm ▸ hS0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2))
    have hImgEq : (unitHexagon c.1 c.2).image f = cellFn q c := by
      dsimp only [cellFn]
      rw [add_comm sr c.1, add_comm sc c.2, ← shiftFinset_unitHexagon, shiftFinset_def]
      exact Finset.image_congr fun _ _ ↦ rfl
    rw [hImgEq] at hScore
    exact Finset.card_pos.mpr ⟨cellFn q c,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hc, hScore⟩⟩
  have hSum := (hexagonalGridGame R C).le_pairingScore_of_disjoint_winningSetBlocks P I W 4
    (fun _ ↦ 1) hWin hWinDisj hBlock
  have hCardI : I.card = A * K := by simp [I, Finset.card_product]
  have hAK : A * K ≤ (hexagonalGridGame R C).pairingScore 4 := by
    simpa [hCardI] using hSum
  have hRA : R ≤ 5 * A + 4 := by dsimp [A]; omega
  have hCK : C ≤ 2 * K + 3 := by dsimp [K]; omega
  have h5A : 5 * A ≤ R := by dsimp [A]; omega
  have h2K : 2 * K ≤ C := by dsimp [K]; omega
  have hProd : R * C ≤ 10 * (A * K) + 25 * (R + C) := by nlinarith
  omega

/-- **Theorem 18 (Asymptotic Finite Planar Form)**:
for every $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $R, C \ge N_0$,
$(1 / 10 - \varepsilon) \cdot n \le \mathrm{SC}_2(\mathcal{G}_{\mathrm{hex}}, 4)$ on
`hexagonalGridGame R C`. -/
theorem thm_hex_s4_pairing_planar_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ R C : ℕ, N₀ ≤ R → N₀ ≤ C →
      (1 / 10 - ε) * ((hexagonalGridGame R C).numWinningSets : ℝ) ≤
        ((hexagonalGridGame R C).pairingScore 4 : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((25 : ℝ) / (5 * ε))
  refine ⟨N₀, fun R C hR hC ↦ le_of_mul_le_mul_right ?_ (by norm_num : (0 : ℝ) < 10)⟩
  have hK : ∀ n : ℕ, N₀ ≤ n → (25 : ℝ) ≤ 5 * ε * (n : ℝ) := fun n hn ↦ by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 5 * ε)).mp
      (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hn))
    linarith
  have h1 := mul_le_mul_of_nonneg_right (hK C hC) (by positivity : (0 : ℝ) ≤ R)
  have h2 := mul_le_mul_of_nonneg_right (hK R hR) (by positivity : (0 : ℝ) ≤ C)
  have hErr : (25 : ℝ) * ((R : ℝ) + (C : ℝ)) ≤
      10 * ε * ((hexagonalGridGame R C).numWinningSets : ℝ) := by
    rw [hexagonalGridGame_numWinningSets]
    push_cast
    linarith
  have hCast : ((hexagonalGridGame R C).numWinningSets : ℝ) ≤
      10 * ((hexagonalGridGame R C).pairingScore 4 : ℝ) + 25 * ((R : ℝ) + (C : ℝ)) := by
    exact_mod_cast thm_hex_s4_pairing_planar R C
  have hDiv : ((1 / 10 - ε) * ((hexagonalGridGame R C).numWinningSets : ℝ)) * 10 =
      (1 - 10 * ε) * ((hexagonalGridGame R C).numWinningSets : ℝ) := by ring
  rw [hDiv]
  linarith

end Theorem18

end Papers.arxiv_2603_05007
