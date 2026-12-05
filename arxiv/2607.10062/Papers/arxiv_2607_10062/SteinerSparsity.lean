module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2607_10062.Basic
public import Papers.arxiv_2607_10062.Tiling
public import Papers.arxiv_2607_10062.PlanarSpanner
public import Papers.arxiv_2607_10062.Multichromatic
public import Papers.arxiv_2607_10062.MultiSparsity
public import Papers.arxiv_2607_10062.SteinerSpanner

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparsity and Theorem 4 (`thm:Steiner`) for Planar Bichromatic Steiner `(2 + ε)`-Spanners

Formalizes the Type-1 and Type-2 sparsity bounds, edge and Steiner-vertex cardinality bounds, and
Theorem 4 (`thm:Steiner`) for the planar bichromatic Steiner `(2 + ε)`-spanner from "Bichromatic
Geometric Spanners" (`arXiv:2607.10062v2`, Section 4.2 / `ssec:SteinerUB`), using `μ = 14` and
`s ∈ {14, 15}`:

* **Type-1 sparsity**: `steiner_type1_edges_card_le` (`≤ 1536 * (R ∪ B).card`).
* **Type-2 sparsity**: `steiner_type2_edges_card_le` (`≤ 37888 * (R ∪ B).card`).
* **Graph size bounds**: `card_steinerSpanner_edges_le`, `card_steinerRhat_le`,
  `card_steinerBhat_le`.
* **Theorem 4 (`thm:Steiner`)**: `exists_planar_bichromatic_steiner_two_add_eps_spanner` and
  `exists_planar_bichromatic_steiner_two_add_eps_spanner_all`.
-/

public section

namespace Papers.arxiv_2607_10062

open scoped Function
open scoped Papers.arxiv_2607_10062

section PairBridge

private theorem pairwise_disjoint_pair {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint R B) : Pairwise (Disjoint on ![R, B]) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact hdisj
  · exact hdisj.symm
  · exact absurd rfl hab

private theorem multiPointUnion_pair (R B : Finset (EuclideanSpace ℝ (Fin 2))) :
    multiPointUnion ![R, B] = R ∪ B := by
  have hdef : multiPointUnion ![R, B] = Finset.univ.biUnion ![R, B] := rfl
  rw [hdef]
  ext x
  simp [Fin.exists_fin_two]

private theorem multiTile_eq_genTile (shift : Bool) (ε θ lam : ℝ) (i j : ℤ) :
    multiTile shift ε θ lam i j = genTile shift ε θ lam i j := by
  cases shift <;> rfl

private theorem multiTileNeighborhood_eq_genTileNeighborhood
    (shift : Bool) (ε θ lam : ℝ) (i j : ℤ) :
    multiTileNeighborhood shift ε θ lam i j = genTileNeighborhood shift ε θ lam i j := by
  ext p
  simp only [mem_multiTileNeighborhood_iff, mem_genTileNeighborhood_iff, multiTile_eq_genTile]

private theorem filterMem_eq_multiTilePts (U : Finset (EuclideanSpace ℝ (Fin 2)))
    (shift : Bool) (ε θ lam : ℝ) (i j : ℤ) :
    filterMem U (· ∈ genTile shift ε θ lam i j) = multiTilePts U ε shift θ lam i j := by
  ext x
  rw [mem_filterMem, mem_multiTilePts_iff, multiTile_eq_genTile]

private theorem filterMem_eq_multiNeighborhoodPts (U : Finset (EuclideanSpace ℝ (Fin 2)))
    (shift : Bool) (ε θ lam : ℝ) (i j : ℤ) :
    filterMem U (· ∈ genTileNeighborhood shift ε θ lam i j) =
      multiNeighborhoodPts U ε shift θ lam i j := by
  ext x
  rw [mem_filterMem, mem_multiNeighborhoodPts_iff, multiTileNeighborhood_eq_genTileNeighborhood]

private theorem multiIsMono_pair_of_noB {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint R B) {ε : ℝ} {shift : Bool} {θ lam : ℝ} {i j : ℤ}
    (hnoB : ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ lam i j)).Nonempty) :
    multiIsMono ![R, B] (multiNeighborhoodPts (R ∪ B) ε shift θ lam i j) := by
  have hdisjP := pairwise_disjoint_pair hdisj
  intro x hx y hy
  rw [mem_multiNeighborhoodPts_iff, multiTileNeighborhood_eq_genTileNeighborhood] at hx hy
  have hxR : x ∈ R := by
    rcases Finset.mem_union.mp hx.1 with hxR | hxB
    · exact hxR
    · exact absurd ⟨x, mem_filterMem.mpr ⟨hxB, hx.2⟩⟩ hnoB
  have hyR : y ∈ R := by
    rcases Finset.mem_union.mp hy.1 with hyR | hyB
    · exact hyR
    · exact absurd ⟨y, mem_filterMem.mpr ⟨hyB, hy.2⟩⟩ hnoB
  rw [multiColorOf_eq_of_mem hdisjP (α := 0) hxR, multiColorOf_eq_of_mem hdisjP (α := 0) hyR]

private theorem multiIsMono_pair_of_noR {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint R B) {ε : ℝ} {shift : Bool} {θ lam : ℝ} {i j : ℤ}
    (hnoR : ¬ (filterMem R (· ∈ genTileNeighborhood shift ε θ lam i j)).Nonempty) :
    multiIsMono ![R, B] (multiNeighborhoodPts (R ∪ B) ε shift θ lam i j) := by
  have hdisjP := pairwise_disjoint_pair hdisj
  intro x hx y hy
  rw [mem_multiNeighborhoodPts_iff, multiTileNeighborhood_eq_genTileNeighborhood] at hx hy
  have hxB : x ∈ B := by
    rcases Finset.mem_union.mp hx.1 with hxR | hxB
    · exact absurd ⟨x, mem_filterMem.mpr ⟨hxR, hx.2⟩⟩ hnoR
    · exact hxB
  have hyB : y ∈ B := by
    rcases Finset.mem_union.mp hy.1 with hyR | hyB
    · exact absurd ⟨y, mem_filterMem.mpr ⟨hyR, hy.2⟩⟩ hnoR
    · exact hyB
  rw [multiColorOf_eq_of_mem hdisjP (α := 1) hxB, multiColorOf_eq_of_mem hdisjP (α := 1) hyB]

end PairBridge

/-! ### Type-1 sparsity (`μ = 14`, `s ∈ {14, 15}`) -/

section SteinerType1Sparsity

private noncomputable def steinerType1PtWeight
    (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) (shift : Bool) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (p : ℤ) : ℕ := by
  classical
  exact if isType1PointScaleMulti ![R, B] ε shift θ x p then 2 else 0

private theorem steinerType1PtWeight_eq_two
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ} {shift : Bool} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {p : ℤ}
    (h : isType1PointScaleMulti ![R, B] ε shift θ x p) :
    steinerType1PtWeight R B ε shift θ x p = 2 := by
  classical
  dsimp [steinerType1PtWeight]
  exact ite_eq_left h

private theorem steinerType1PtWeight_eq_zero
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ} {shift : Bool} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {p : ℤ}
    (h : ¬ isType1PointScaleMulti ![R, B] ε shift θ x p) :
    steinerType1PtWeight R B ε shift θ x p = 0 := by
  classical
  dsimp [steinerType1PtWeight]
  exact ite_eq_right h

private theorem isType1PointScaleMulti_of_opp
    {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {p i j : ℤ} {s : ℕ} (hs : s ∈ ({14, 15} : Finset ℕ))
    (hmono : multiIsMono ![R, B]
      (multiNeighborhoodPts (R ∪ B) ε shift θ (scaleFactor 14 p) i j))
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 14 p) i j))
    {y : EuclideanSpace ℝ (Fin 2)} (hyU : y ∈ R ∪ B)
    (hyN : y ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) (i + s) j ∨
      y ∈ genTileNeighborhood shift ε θ (scaleFactor 14 p) (i - s) j)
    (hcol : multiColorOf ![R, B] x ≠ multiColorOf ![R, B] y) :
    isType1PointScaleMulti ![R, B] ε shift θ x p := by
  obtain ⟨hxU, hxT⟩ := mem_filterMem.mp hx
  refine (isType1PointScaleMulti_def ![R, B] ε shift θ x p).mpr ?_
  rw [multiPointUnion_pair]
  refine ⟨hxU, i, j, s, hs, ?_, hmono, y, hyU, ?_, hcol⟩
  · rwa [multiTile_eq_genTile]
  · rcases hyN with hpos | hneg
    · exact Or.inl (by rwa [multiTileNeighborhood_eq_genTileNeighborhood])
    · exact Or.inr (by rwa [multiTileNeighborhood_eq_genTileNeighborhood])

private theorem steinerPairType1Edges_card_le_weight
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} (hdisj : Disjoint R B)
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) {s : ℕ}
    (hs : s ∈ ({14, 15} : Finset ℕ)) :
    (steinerPairType1Edges R B ε shift θ p i j s).card ≤
      (∑ x ∈ multiTilePts (R ∪ B) ε shift θ (scaleFactor 14 p) i j,
        steinerType1PtWeight R B ε shift θ x p) +
      (∑ y ∈ multiTilePts (R ∪ B) ε shift θ (scaleFactor 14 p) (i + s) j,
        steinerType1PtWeight R B ε shift θ y p) := by
  classical
  have hdisjP := pairwise_disjoint_pair hdisj
  set lam := scaleFactor 14 p
  set T₁ := filterMem (R ∪ B) (· ∈ genTile shift ε θ lam i j)
  set T₂ := filterMem (R ∪ B) (· ∈ genTile shift ε θ lam (i + s) j)
  set N₁R := filterMem R (· ∈ genTileNeighborhood shift ε θ lam i j)
  set N₁B := filterMem B (· ∈ genTileNeighborhood shift ε θ lam i j)
  set N₂R := filterMem R (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)
  set N₂B := filterMem B (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)
  have hT1_eq : T₁ = multiTilePts (R ∪ B) ε shift θ lam i j :=
    filterMem_eq_multiTilePts (R ∪ B) shift ε θ lam i j
  have hT2_eq : T₂ = multiTilePts (R ∪ B) ε shift θ lam (i + s) j :=
    filterMem_eq_multiTilePts (R ∪ B) shift ε θ lam (i + s) j
  have hBack : ((i + (s : ℕ) : ℤ) - (s : ℕ) : ℤ) = i := by omega
  have hbase := steinerPairType1Edges_card_le R B ε shift θ p i j s
  dsimp only at hbase
  change (steinerPairType1Edges R B ε shift θ p i j s).card ≤
    if T₁.Nonempty ∧ T₂.Nonempty then
      if (N₁R.Nonempty ∧ ¬ N₁B.Nonempty ∧ ¬ N₂R.Nonempty ∧ N₂B.Nonempty) ∨
          (¬ N₁R.Nonempty ∧ N₁B.Nonempty ∧ N₂R.Nonempty ∧ ¬ N₂B.Nonempty) then
        T₁.card + T₂.card + 1
      else if (¬ N₁R.Nonempty ∨ ¬ N₁B.Nonempty) ∧ (N₂R.Nonempty ∧ N₂B.Nonempty) then
        T₁.card
      else if (N₁R.Nonempty ∧ N₁B.Nonempty) ∧ (¬ N₂R.Nonempty ∨ ¬ N₂B.Nonempty) then
        T₂.card
      else 0
    else 0 at hbase
  rw [← hT1_eq, ← hT2_eq]
  by_cases hAct : T₁.Nonempty ∧ T₂.Nonempty
  · rw [ite_eq_left hAct] at hbase
    by_cases h1 : (N₁R.Nonempty ∧ ¬ N₁B.Nonempty ∧ ¬ N₂R.Nonempty ∧ N₂B.Nonempty) ∨
        (¬ N₁R.Nonempty ∧ N₁B.Nonempty ∧ N₂R.Nonempty ∧ ¬ N₂B.Nonempty)
    · rw [ite_eq_left h1] at hbase
      have hT1 : ∀ x ∈ T₁, isType1PointScaleMulti ![R, B] ε shift θ x p := by
        intro x hx
        obtain ⟨hxU, hxT⟩ := mem_filterMem.mp hx
        rcases h1 with ⟨_, hn1B, _, ⟨b₀, hb₀⟩⟩ | ⟨hn1R, _, ⟨r₀, hr₀⟩, _⟩
        · obtain ⟨hb₀B, hb₀N⟩ := mem_filterMem.mp hb₀
          have hxR : x ∈ R := by
            rcases Finset.mem_union.mp hxU with hxR | hxB
            · exact hxR
            · exact absurd ⟨x, mem_filterMem.mpr ⟨hxB,
                subset_genTileNeighborhood shift ε θ lam i j hxT⟩⟩ hn1B
          refine isType1PointScaleMulti_of_opp hs (multiIsMono_pair_of_noB hdisj hn1B) hx
            (Finset.mem_union_right R hb₀B) (Or.inl hb₀N) ?_
          rw [multiColorOf_eq_of_mem hdisjP (α := 0) hxR,
            multiColorOf_eq_of_mem hdisjP (α := 1) hb₀B]
          decide
        · obtain ⟨hr₀R, hr₀N⟩ := mem_filterMem.mp hr₀
          have hxB : x ∈ B := by
            rcases Finset.mem_union.mp hxU with hxR | hxB
            · exact absurd ⟨x, mem_filterMem.mpr ⟨hxR,
                subset_genTileNeighborhood shift ε θ lam i j hxT⟩⟩ hn1R
            · exact hxB
          refine isType1PointScaleMulti_of_opp hs (multiIsMono_pair_of_noR hdisj hn1R) hx
            (Finset.mem_union_left B hr₀R) (Or.inl hr₀N) ?_
          rw [multiColorOf_eq_of_mem hdisjP (α := 1) hxB,
            multiColorOf_eq_of_mem hdisjP (α := 0) hr₀R]
          decide
      have hT2 : ∀ y ∈ T₂, isType1PointScaleMulti ![R, B] ε shift θ y p := by
        intro y hy
        obtain ⟨hyU, hyT⟩ := mem_filterMem.mp hy
        rcases h1 with ⟨⟨r₀, hr₀⟩, _, hn2R, _⟩ | ⟨_, ⟨b₀, hb₀⟩, _, hn2B⟩
        · obtain ⟨hr₀R, hr₀N⟩ := mem_filterMem.mp hr₀
          have hyB : y ∈ B := by
            rcases Finset.mem_union.mp hyU with hyR | hyB
            · exact absurd ⟨y, mem_filterMem.mpr ⟨hyR,
                subset_genTileNeighborhood shift ε θ lam (i + s) j hyT⟩⟩ hn2R
            · exact hyB
          refine isType1PointScaleMulti_of_opp hs (multiIsMono_pair_of_noR hdisj hn2R) hy
            (Finset.mem_union_left B hr₀R) (Or.inr (hBack.symm ▸ hr₀N)) ?_
          rw [multiColorOf_eq_of_mem hdisjP (α := 1) hyB,
            multiColorOf_eq_of_mem hdisjP (α := 0) hr₀R]
          decide
        · obtain ⟨hb₀B, hb₀N⟩ := mem_filterMem.mp hb₀
          have hyR : y ∈ R := by
            rcases Finset.mem_union.mp hyU with hyR | hyB
            · exact hyR
            · exact absurd ⟨y, mem_filterMem.mpr ⟨hyB,
                subset_genTileNeighborhood shift ε θ lam (i + s) j hyT⟩⟩ hn2B
          refine isType1PointScaleMulti_of_opp hs (multiIsMono_pair_of_noB hdisj hn2B) hy
            (Finset.mem_union_right R hb₀B) (Or.inr (hBack.symm ▸ hb₀N)) ?_
          rw [multiColorOf_eq_of_mem hdisjP (α := 0) hyR,
            multiColorOf_eq_of_mem hdisjP (α := 1) hb₀B]
          decide
      have hsum1 : (∑ x ∈ T₁, steinerType1PtWeight R B ε shift θ x p) = 2 * T₁.card := by
        rw [Finset.sum_congr rfl fun x hx ↦ steinerType1PtWeight_eq_two (hT1 x hx),
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hsum2 : (∑ y ∈ T₂, steinerType1PtWeight R B ε shift θ y p) = 2 * T₂.card := by
        rw [Finset.sum_congr rfl fun y hy ↦ steinerType1PtWeight_eq_two (hT2 y hy),
          Finset.sum_const, smul_eq_mul, mul_comm]
      have hT1_pos : 1 ≤ T₁.card := Finset.Nonempty.card_pos hAct.1
      rw [hsum1, hsum2]
      omega
    · rw [ite_eq_right h1] at hbase
      by_cases h2L : (¬ N₁R.Nonempty ∨ ¬ N₁B.Nonempty) ∧ (N₂R.Nonempty ∧ N₂B.Nonempty)
      · rw [ite_eq_left h2L] at hbase
        have hmono1 : multiIsMono ![R, B] (multiNeighborhoodPts (R ∪ B) ε shift θ lam i j) := by
          rcases h2L.1 with hnR | hnB
          · exact multiIsMono_pair_of_noR hdisj hnR
          · exact multiIsMono_pair_of_noB hdisj hnB
        have hT1 : ∀ x ∈ T₁, isType1PointScaleMulti ![R, B] ε shift θ x p := by
          intro x hx
          obtain ⟨hxU, _⟩ := mem_filterMem.mp hx
          rcases Finset.mem_union.mp hxU with hxR | hxB
          · obtain ⟨b₀, hb₀⟩ := h2L.2.2
            obtain ⟨hb₀B, hb₀N⟩ := mem_filterMem.mp hb₀
            refine isType1PointScaleMulti_of_opp hs hmono1 hx
              (Finset.mem_union_right R hb₀B) (Or.inl hb₀N) ?_
            rw [multiColorOf_eq_of_mem hdisjP (α := 0) hxR,
              multiColorOf_eq_of_mem hdisjP (α := 1) hb₀B]
            decide
          · obtain ⟨r₀, hr₀⟩ := h2L.2.1
            obtain ⟨hr₀R, hr₀N⟩ := mem_filterMem.mp hr₀
            refine isType1PointScaleMulti_of_opp hs hmono1 hx
              (Finset.mem_union_left B hr₀R) (Or.inl hr₀N) ?_
            rw [multiColorOf_eq_of_mem hdisjP (α := 1) hxB,
              multiColorOf_eq_of_mem hdisjP (α := 0) hr₀R]
            decide
        have hsum1 : (∑ x ∈ T₁, steinerType1PtWeight R B ε shift θ x p) = 2 * T₁.card := by
          rw [Finset.sum_congr rfl fun x hx ↦ steinerType1PtWeight_eq_two (hT1 x hx),
            Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hsum1]
        omega
      · rw [ite_eq_right h2L] at hbase
        by_cases h2R : (N₁R.Nonempty ∧ N₁B.Nonempty) ∧ (¬ N₂R.Nonempty ∨ ¬ N₂B.Nonempty)
        · rw [ite_eq_left h2R] at hbase
          have hmono2 :
              multiIsMono ![R, B] (multiNeighborhoodPts (R ∪ B) ε shift θ lam (i + s) j) := by
            rcases h2R.2 with hnR | hnB
            · exact multiIsMono_pair_of_noR hdisj hnR
            · exact multiIsMono_pair_of_noB hdisj hnB
          have hT2 : ∀ y ∈ T₂, isType1PointScaleMulti ![R, B] ε shift θ y p := by
            intro y hy
            obtain ⟨hyU, _⟩ := mem_filterMem.mp hy
            rcases Finset.mem_union.mp hyU with hyR | hyB
            · obtain ⟨b₀, hb₀⟩ := h2R.1.2
              obtain ⟨hb₀B, hb₀N⟩ := mem_filterMem.mp hb₀
              refine isType1PointScaleMulti_of_opp hs hmono2 hy
                (Finset.mem_union_right R hb₀B) (Or.inr (hBack.symm ▸ hb₀N)) ?_
              rw [multiColorOf_eq_of_mem hdisjP (α := 0) hyR,
                multiColorOf_eq_of_mem hdisjP (α := 1) hb₀B]
              decide
            · obtain ⟨r₀, hr₀⟩ := h2R.1.1
              obtain ⟨hr₀R, hr₀N⟩ := mem_filterMem.mp hr₀
              refine isType1PointScaleMulti_of_opp hs hmono2 hy
                (Finset.mem_union_left B hr₀R) (Or.inr (hBack.symm ▸ hr₀N)) ?_
              rw [multiColorOf_eq_of_mem hdisjP (α := 1) hyB,
                multiColorOf_eq_of_mem hdisjP (α := 0) hr₀R]
              decide
          have hsum2 : (∑ y ∈ T₂, steinerType1PtWeight R B ε shift θ y p) = 2 * T₂.card := by
            rw [Finset.sum_congr rfl fun y hy ↦ steinerType1PtWeight_eq_two (hT2 y hy),
              Finset.sum_const, smul_eq_mul, mul_comm]
          rw [hsum2]
          omega
        · rw [ite_eq_right h2R] at hbase
          omega
  · rw [ite_eq_right hAct] at hbase
    omega

private theorem sum_over_steinerTiles_le_four (U : Finset (EuclideanSpace ℝ (Fin 2)))
    (shift : Bool) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (C : Finset (ℤ × ℤ)) (w : EuclideanSpace ℝ (Fin 2) → ℕ) :
    (∑ c ∈ C, ∑ x ∈ multiTilePts U ε shift θ lam c.1 c.2, w x) ≤
      ∑ x ∈ U, 4 * w x := by
  classical
  have hrew : (∑ c ∈ C, ∑ x ∈ multiTilePts U ε shift θ lam c.1 c.2, w x) =
      ∑ c ∈ C, ∑ x ∈ U, if x ∈ multiTile shift ε θ lam c.1 c.2 then w x else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext x; simp [mem_multiTilePts_iff]) fun _ _ ↦ rfl
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hsub : C.filter (fun c : ℤ × ℤ ↦ x ∈ multiTile shift ε θ lam c.1 c.2) ⊆
      multiTileCodes ε θ lam shift x := fun c hc ↦
    mem_multiTileCodes_of_mem hε hlam (Finset.mem_filter.mp hc).2
  exact Nat.mul_le_mul_right (w x)
    ((Finset.card_le_card hsub).trans (card_multiTileCodes_le ε θ lam shift x))

/-- Type-1 sparsity lemma (`μ = 14`): for fixed `(shift, θ)`, the total number of Steiner Type-1
edges across all scales and active tile pairs is at most `1536 * (R ∪ B).card`. -/
theorem steiner_type1_edges_card_le
    (R B : Finset (EuclideanSpace ℝ (Fin 2))) (hdisj : Disjoint R B)
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ) :
    (∑ p ∈ multiScaleRange (R ∪ B),
      ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
        ∑ s ∈ ({14, 15} : Finset ℕ),
          (steinerPairType1Edges R B ε shift θ p idx.1 idx.2 s).card) ≤
      1536 * (R ∪ B).card := by
  classical
  let U := R ∪ B
  have hper_scale : ∀ p ∈ multiScaleRange U,
      (∑ idx ∈ multiActiveIdxs U ε shift θ (scaleFactor 14 p),
        ∑ s ∈ ({14, 15} : Finset ℕ),
          (steinerPairType1Edges R B ε shift θ p idx.1 idx.2 s).card) ≤
      ∑ x ∈ U, if isType1PointScaleMulti ![R, B] ε shift θ x p then 32 else 0 := by
    intro p _
    let lam := scaleFactor 14 p
    have hlam : 0 < lam := scaleFactor_pos 14 p
    let w : EuclideanSpace ℝ (Fin 2) → ℕ := fun x ↦ steinerType1PtWeight R B ε shift θ x p
    have hsum_s : ∀ s ∈ ({14, 15} : Finset ℕ),
        (∑ idx ∈ multiActiveIdxs U ε shift θ lam,
          (steinerPairType1Edges R B ε shift θ p idx.1 idx.2 s).card) ≤ ∑ x ∈ U, 8 * w x := by
      intro s hs
      have hinj : Function.Injective (fun c : ℤ × ℤ ↦ (c.1 + (s : ℤ), c.2)) := by
        intro c₁ c₂ h
        ext
        · have h1 := congrArg Prod.fst h
          dsimp at h1
          omega
        · have h2 := congrArg Prod.snd h
          exact h2
      have himg : (∑ idx ∈ multiActiveIdxs U ε shift θ lam,
            ∑ y ∈ multiTilePts U ε shift θ lam (idx.1 + s) idx.2, w y) =
          ∑ d ∈ (multiActiveIdxs U ε shift θ lam).image (fun c : ℤ × ℤ ↦ (c.1 + (s : ℤ), c.2)),
            ∑ y ∈ multiTilePts U ε shift θ lam d.1 d.2, w y := by
        rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ hinj h)]
      calc ∑ idx ∈ multiActiveIdxs U ε shift θ lam,
            (steinerPairType1Edges R B ε shift θ p idx.1 idx.2 s).card
          ≤ ∑ idx ∈ multiActiveIdxs U ε shift θ lam,
              ((∑ x ∈ multiTilePts U ε shift θ lam idx.1 idx.2, w x) +
               (∑ y ∈ multiTilePts U ε shift θ lam (idx.1 + s) idx.2, w y)) :=
            Finset.sum_le_sum fun idx _ ↦
              steinerPairType1Edges_card_le_weight hdisj ε shift θ p idx.1 idx.2 hs
        _ = (∑ idx ∈ multiActiveIdxs U ε shift θ lam,
              ∑ x ∈ multiTilePts U ε shift θ lam idx.1 idx.2, w x) +
            (∑ idx ∈ multiActiveIdxs U ε shift θ lam,
              ∑ y ∈ multiTilePts U ε shift θ lam (idx.1 + s) idx.2, w y) :=
            Finset.sum_add_distrib
        _ ≤ (∑ x ∈ U, 4 * w x) + (∑ y ∈ U, 4 * w y) :=
            add_le_add (sum_over_steinerTiles_le_four U shift hε0 θ hlam _ w)
              (himg ▸ sum_over_steinerTiles_le_four U shift hε0 θ hlam _ w)
        _ = ∑ x ∈ U, 8 * w x := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by omega
    calc ∑ idx ∈ multiActiveIdxs U ε shift θ lam,
            ∑ s ∈ ({14, 15} : Finset ℕ),
              (steinerPairType1Edges R B ε shift θ p idx.1 idx.2 s).card
        = ∑ s ∈ ({14, 15} : Finset ℕ), ∑ idx ∈ multiActiveIdxs U ε shift θ lam,
            (steinerPairType1Edges R B ε shift θ p idx.1 idx.2 s).card := Finset.sum_comm
      _ ≤ ∑ _ ∈ ({14, 15} : Finset ℕ), ∑ x ∈ U, 8 * w x := Finset.sum_le_sum hsum_s
      _ = ∑ x ∈ U, if isType1PointScaleMulti ![R, B] ε shift θ x p then 32 else 0 := by
          have hc2 : ({14, 15} : Finset ℕ).card = 2 := by decide
          rw [Finset.sum_const, hc2, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : isType1PointScaleMulti ![R, B] ε shift θ x p
          · dsimp [w]
            rw [steinerType1PtWeight_eq_two hx, ite_eq_left hx]
            norm_num
          · dsimp [w]
            rw [steinerType1PtWeight_eq_zero hx, ite_eq_right hx]
            norm_num
  calc (∑ p ∈ multiScaleRange U, ∑ idx ∈ multiActiveIdxs U ε shift θ (scaleFactor 14 p),
          ∑ s ∈ ({14, 15} : Finset ℕ),
            (steinerPairType1Edges R B ε shift θ p idx.1 idx.2 s).card)
      ≤ ∑ p ∈ multiScaleRange U,
          ∑ x ∈ U, if isType1PointScaleMulti ![R, B] ε shift θ x p then 32 else 0 :=
        Finset.sum_le_sum hper_scale
    _ = ∑ x ∈ U, ∑ p ∈ multiScaleRange U,
          if isType1PointScaleMulti ![R, B] ε shift θ x p then 32 else 0 := Finset.sum_comm
    _ ≤ ∑ _ ∈ U, 1536 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        set S := (multiScaleRange U).filter
          (fun p ↦ isType1PointScaleMulti ![R, B] ε shift θ x p)
        have hScard : S.card ≤ 48 := by
          by_cases hS : S.Nonempty
          · have hsub : S ⊆ Finset.Ico (S.min' hS) (S.min' hS + 48) := fun p hp ↦
              Finset.mem_Ico.mpr ⟨Finset.min'_le S p hp, multi_type1_scale_gap hε0
                (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
                (Finset.mem_filter.mp hp).2⟩
            exact (Finset.card_le_card hsub).trans_eq (by simp)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
            simp
        omega
    _ = 1536 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end SteinerType1Sparsity

/-! ### Type-2 sparsity (`μ = 14`, `s ∈ {14, 15}`) -/

section SteinerType2Sparsity

private theorem genTileNeighborhood_disjoint_of_mem_14_15
    {shift : Bool} {ε θ lam : ℝ} (hlam : 0 < lam) {i j : ℤ} {s : ℕ}
    (hs : s ∈ ({14, 15} : Finset ℕ)) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ genTileNeighborhood shift ε θ lam i j)
    (hy : y ∈ genTileNeighborhood shift ε θ lam (i + s) j) : x ≠ y := by
  intro hxy
  subst hxy
  have hcx := mem_genTileNeighborhood_coords hlam hx
  have hcy := mem_genTileNeighborhood_coords hlam hy
  have hs_ge : (14 : ℝ) ≤ (s : ℝ) := by
    rcases (by simpa using hs : s = 14 ∨ s = 15) with rfl | rfl <;> norm_num
  have hlt : ((i : ℝ) + 1) * lam < (((i + (s : ℤ) : ℤ) : ℝ) - 2) * lam := by
    refine mul_lt_mul_of_pos_right ?_ hlam
    push_cast
    linarith
  linarith [hcx.2.1, hcy.1]

private theorem steinerPairType2Edges_card_le_multi
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} (hdisj : Disjoint R B)
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) {s : ℕ}
    (hs : s ∈ ({14, 15} : Finset ℕ)) :
    (steinerPairType2Edges R B ε shift θ p i j s).card ≤
      (multiPairType2Edges ![R, B] ε shift θ p i j s).card := by
  classical
  have hdisjP := pairwise_disjoint_pair hdisj
  set lam := scaleFactor 14 p
  have hlam : 0 < lam := scaleFactor_pos 14 p
  by_cases hAct :
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ lam i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ lam (i + s) j)).Nonempty
  · by_cases h1R : (filterMem R (· ∈ genTileNeighborhood shift ε θ lam i j)).Nonempty
    · by_cases h1B : (filterMem B (· ∈ genTileNeighborhood shift ε θ lam i j)).Nonempty
      · by_cases h2R : (filterMem R (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)).Nonempty
        · by_cases h2B :
              (filterMem B (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)).Nonempty
          · have hAct' :
                (multiTilePts (multiPointUnion ![R, B]) ε shift θ lam i j).Nonempty ∧
                (multiTilePts (multiPointUnion ![R, B]) ε shift θ lam (i + s) j).Nonempty := by
              rw [multiPointUnion_pair,
                ← filterMem_eq_multiTilePts (R ∪ B) shift ε θ lam i j,
                ← filterMem_eq_multiTilePts (R ∪ B) shift ε θ lam (i + s) j]
              exact hAct
            have h1_not_mono : ¬ multiIsMono ![R, B]
                (multiNeighborhoodPts (multiPointUnion ![R, B]) ε shift θ lam i j) := by
              intro hmono
              obtain ⟨r, hr⟩ := h1R
              obtain ⟨b, hb⟩ := h1B
              obtain ⟨hrR, hrN⟩ := mem_filterMem.mp hr
              obtain ⟨hbB, hbN⟩ := mem_filterMem.mp hb
              have hr_mem : r ∈ multiNeighborhoodPts (multiPointUnion ![R, B]) ε shift θ lam i j :=
                mem_multiNeighborhoodPts_iff.mpr
                  ⟨(by rw [multiPointUnion_pair]; exact Finset.mem_union_left B hrR),
                   (by rw [multiTileNeighborhood_eq_genTileNeighborhood]; exact hrN)⟩
              have hb_mem : b ∈ multiNeighborhoodPts (multiPointUnion ![R, B]) ε shift θ lam i j :=
                mem_multiNeighborhoodPts_iff.mpr
                  ⟨(by rw [multiPointUnion_pair]; exact Finset.mem_union_right R hbB),
                   (by rw [multiTileNeighborhood_eq_genTileNeighborhood]; exact hbN)⟩
              have heq := hmono r hr_mem b hb_mem
              rw [multiColorOf_eq_of_mem hdisjP (α := 0) hrR,
                multiColorOf_eq_of_mem hdisjP (α := 1) hbB] at heq
              exact absurd heq (by decide)
            have h2_not_mono : ¬ multiIsMono ![R, B]
                (multiNeighborhoodPts (multiPointUnion ![R, B]) ε shift θ lam (i + s) j) := by
              intro hmono
              obtain ⟨r, hr⟩ := h2R
              obtain ⟨b, hb⟩ := h2B
              obtain ⟨hrR, hrN⟩ := mem_filterMem.mp hr
              obtain ⟨hbB, hbN⟩ := mem_filterMem.mp hb
              have hr_mem :
                  r ∈ multiNeighborhoodPts (multiPointUnion ![R, B]) ε shift θ lam (i + s) j :=
                mem_multiNeighborhoodPts_iff.mpr
                  ⟨(by rw [multiPointUnion_pair]; exact Finset.mem_union_left B hrR),
                   (by rw [multiTileNeighborhood_eq_genTileNeighborhood]; exact hrN)⟩
              have hb_mem :
                  b ∈ multiNeighborhoodPts (multiPointUnion ![R, B]) ε shift θ lam (i + s) j :=
                mem_multiNeighborhoodPts_iff.mpr
                  ⟨(by rw [multiPointUnion_pair]; exact Finset.mem_union_right R hbB),
                   (by rw [multiTileNeighborhood_eq_genTileNeighborhood]; exact hbN)⟩
              have heq := hmono r hr_mem b hb_mem
              rw [multiColorOf_eq_of_mem hdisjP (α := 0) hrR,
                multiColorOf_eq_of_mem hdisjP (α := 1) hbB] at heq
              exact absurd heq (by decide)
            have hmulti := multiPairType2Edges_case3_eq ![R, B] ε shift θ p i j s
              hAct' h1_not_mono h2_not_mono
            set U := multiPointUnion ![R, B]
            set N₁ := multiNeighborhoodPts U ε shift θ lam i j
            set N₂ := multiNeighborhoodPts U ε shift θ lam (i + s) j
            set fX : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ (rotCW θ q) 0
            have hN1 : N₁.Nonempty := hAct'.1.mono (multiTilePts_subset_nbrPts _ _ _ _ _ _ _)
            set r₁ := multiMaxBy N₁ fX hN1
            have hb1_ne : (N₁.filter fun x ↦ multiColorOf ![R, B] x ≠
                multiColorOf ![R, B] r₁).Nonempty :=
              exists_ne_multiColor_of_not_isMono h1_not_mono (multiColorOf ![R, B] r₁)
            set b₁ := multiMaxBy (N₁.filter fun x ↦ multiColorOf ![R, B] x ≠
              multiColorOf ![R, B] r₁) fX hb1_ne
            set u₂ := multiMinBy (N₂.filter fun y ↦ multiColorOf ![R, B] y ≠
              multiColorOf ![R, B] r₁)
              fX (exists_ne_multiColor_of_not_isMono h2_not_mono (multiColorOf ![R, B] r₁))
            have hv2_ne : (N₂.filter fun y ↦ multiColorOf ![R, B] y ≠
                multiColorOf ![R, B] b₁).Nonempty :=
              exists_ne_multiColor_of_not_isMono h2_not_mono (multiColorOf ![R, B] b₁)
            set v₂ := multiMinBy (N₂.filter fun y ↦ multiColorOf ![R, B] y ≠
              multiColorOf ![R, B] b₁) fX hv2_ne
            have hr₁N : r₁ ∈ genTileNeighborhood shift ε θ lam i j := by
              have hm := (mem_multiNeighborhoodPts_iff.mp (multiMaxBy_mem N₁ fX hN1)).2
              rwa [multiTileNeighborhood_eq_genTileNeighborhood] at hm
            have hb₁_filt := Finset.mem_filter.mp (multiMaxBy_mem
              (N₁.filter fun x ↦ multiColorOf ![R, B] x ≠ multiColorOf ![R, B] r₁) fX hb1_ne)
            have hv₂_filt := Finset.mem_filter.mp (multiMinBy_mem
              (N₂.filter fun y ↦ multiColorOf ![R, B] y ≠ multiColorOf ![R, B] b₁) fX hv2_ne)
            have hv₂N : v₂ ∈ genTileNeighborhood shift ε θ lam (i + s) j := by
              have hm := (mem_multiNeighborhoodPts_iff.mp hv₂_filt.1).2
              rwa [multiTileNeighborhood_eq_genTileNeighborhood] at hm
            have hne_rb : r₁ ≠ b₁ :=
              fun h ↦ hb₁_filt.2 (congrArg (multiColorOf ![R, B]) h.symm)
            have hne_rv : r₁ ≠ v₂ :=
              genTileNeighborhood_disjoint_of_mem_14_15 hlam hs hr₁N hv₂N
            have hpair_ne : s(r₁, u₂) ≠ s(b₁, v₂) := by
              rw [ne_eq, Sym2.eq_iff]
              rintro (⟨h, _⟩ | ⟨h, _⟩)
              · exact hne_rb h
              · exact hne_rv h
            have hcard_multi : (multiPairType2Edges ![R, B] ε shift θ p i j s).card = 2 := by
              rw [hmulti, Finset.card_pair hpair_ne]
            exact (card_steinerPairType2Edges_le R B ε shift θ p i j s).trans_eq hcard_multi.symm
          · rw [steinerPairType2Edges_eq_empty_of_not_case3
              (fun h ↦ h2B h.2.2.2.2)]
            simp
        · rw [steinerPairType2Edges_eq_empty_of_not_case3
            (fun h ↦ h2R h.2.2.2.1)]
          simp
      · rw [steinerPairType2Edges_eq_empty_of_not_case3
          (fun h ↦ h1B h.2.2.1)]
        simp
    · rw [steinerPairType2Edges_eq_empty_of_not_case3
        (fun h ↦ h1R h.2.1)]
      simp
  · rw [steinerPairType2Edges_eq_empty_of_not_case3
      (fun h ↦ hAct h.1)]
    simp

/-- Type-2 sparsity lemma (`μ = 14`): for fixed `(shift, θ)`, the total number of Steiner Type-2
edges across all `16` nonatrees is at most `37888 * (R ∪ B).card`. -/
theorem steiner_type2_edges_card_le
    (R B : Finset (EuclideanSpace ℝ (Fin 2))) (hdisj : Disjoint R B)
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ) :
    (∑ p ∈ multiScaleRange (R ∪ B),
      ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
        ∑ s ∈ ({14, 15} : Finset ℕ),
          (steinerPairType2Edges R B ε shift θ p idx.1 idx.2 s).card) ≤
      37888 * (R ∪ B).card := by
  have hle :
      (∑ p ∈ multiScaleRange (R ∪ B),
        ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
          ∑ s ∈ ({14, 15} : Finset ℕ),
            (steinerPairType2Edges R B ε shift θ p idx.1 idx.2 s).card) ≤
      (∑ p ∈ multiScaleRange (R ∪ B),
        ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
          ∑ s ∈ ({14, 15} : Finset ℕ),
            (multiPairType2Edges ![R, B] ε shift θ p idx.1 idx.2 s).card) :=
    Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun idx _ ↦
      Finset.sum_le_sum fun s hs ↦
        steinerPairType2Edges_card_le_multi hdisj ε shift θ p idx.1 idx.2 hs
  have hmulti := multi_type2_edges_card_le ![R, B] hε0 shift θ
  rw [multiPointUnion_pair] at hmulti
  exact hle.trans hmulti

end SteinerType2Sparsity

/-! ### Main sparsity and Theorem 4 (`thm:Steiner`) -/

section SteinerMainTheorem

/-- Total edge bound for `steinerSpanner R B ε` for disjoint `R, B` and `0 < ε`. -/
theorem card_steinerSpanner_edges_le
    (R B : Finset (EuclideanSpace ℝ (Fin 2))) (hdisj : Disjoint R B)
    {ε : ℝ} (hε0 : 0 < ε) [Fintype (steinerSpanner R B ε).edgeSet] :
    (steinerSpanner R B ε).edgeFinset.card ≤
      78848 * (angleSet ε 14).card * (R ∪ B).card := by
  have hper : ∀ θ ∈ angleSet ε 14, ∀ shift ∈ (Finset.univ : Finset Bool),
      (∑ p ∈ multiScaleRange (R ∪ B),
        ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
          ∑ s ∈ ({14, 15} : Finset ℕ),
            (steinerPairEdges R B ε shift θ p idx.1 idx.2 s).card) ≤
      39424 * (R ∪ B).card := fun θ _ shift _ ↦ by
    have hsplit :
        (∑ p ∈ multiScaleRange (R ∪ B),
          ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
            ∑ s ∈ ({14, 15} : Finset ℕ),
              (steinerPairEdges R B ε shift θ p idx.1 idx.2 s).card) ≤
        (∑ p ∈ multiScaleRange (R ∪ B),
          ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
            ∑ s ∈ ({14, 15} : Finset ℕ),
              (steinerPairType1Edges R B ε shift θ p idx.1 idx.2 s).card) +
        (∑ p ∈ multiScaleRange (R ∪ B),
          ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
            ∑ s ∈ ({14, 15} : Finset ℕ),
              (steinerPairType2Edges R B ε shift θ p idx.1 idx.2 s).card) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun idx _ ↦
        Finset.sum_le_sum fun s _ ↦ card_steinerPairEdges_le_add R B ε shift θ p idx.1 idx.2 s
    have h1 := steiner_type1_edges_card_le R B hdisj hε0 shift θ
    have h2 := steiner_type2_edges_card_le R B hdisj hε0 shift θ
    omega
  calc (steinerSpanner R B ε).edgeFinset.card
      ≤ ∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
          ∑ p ∈ multiScaleRange (R ∪ B),
            ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
              ∑ s ∈ ({14, 15} : Finset ℕ),
                (steinerPairEdges R B ε shift θ p idx.1 idx.2 s).card :=
        card_steinerSpanner_edgeFinset_le_sum R B ε
    _ ≤ ∑ _ ∈ angleSet ε 14, ∑ _ ∈ (Finset.univ : Finset Bool), 39424 * (R ∪ B).card :=
        Finset.sum_le_sum fun θ hθ ↦ Finset.sum_le_sum fun shift hsh ↦ hper θ hθ shift hsh
    _ = 78848 * (angleSet ε 14).card * (R ∪ B).card := by
        have h2 : (Finset.univ : Finset Bool).card = 2 := by decide
        simp only [Finset.sum_const, smul_eq_mul, h2]
        ring

/-- Upper bound on the red vertex set `(steinerRhat R B ε).card`. -/
theorem card_steinerRhat_le
    (R B : Finset (EuclideanSpace ℝ (Fin 2))) (hdisj : Disjoint R B)
    {ε : ℝ} (hε0 : 0 < ε) :
    (steinerRhat R B ε).card ≤ R.card + 3072 * (angleSet ε 14).card * (R ∪ B).card := by
  have hsum :
      (∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
        ∑ p ∈ multiScaleRange (R ∪ B),
          ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
            ∑ s ∈ ({14, 15} : Finset ℕ),
              (steinerPairRhat R B ε shift θ p idx.1 idx.2 s).card) ≤
      3072 * (angleSet ε 14).card * (R ∪ B).card := by
    calc (∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
          ∑ p ∈ multiScaleRange (R ∪ B),
            ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
              ∑ s ∈ ({14, 15} : Finset ℕ),
                (steinerPairRhat R B ε shift θ p idx.1 idx.2 s).card)
        ≤ ∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
            ∑ p ∈ multiScaleRange (R ∪ B),
              ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
                ∑ s ∈ ({14, 15} : Finset ℕ),
                  (steinerPairType1Edges R B ε shift θ p idx.1 idx.2 s).card :=
          Finset.sum_le_sum fun θ _ ↦ Finset.sum_le_sum fun shift _ ↦
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun idx _ ↦
              Finset.sum_le_sum fun s _ ↦
                card_steinerPairRhat_le_type1 R B ε shift θ p idx.1 idx.2 s
      _ ≤ ∑ _ ∈ angleSet ε 14, ∑ _ ∈ (Finset.univ : Finset Bool), 1536 * (R ∪ B).card :=
          Finset.sum_le_sum fun θ _ ↦ Finset.sum_le_sum fun shift _ ↦
            steiner_type1_edges_card_le R B hdisj hε0 shift θ
      _ = 3072 * (angleSet ε 14).card * (R ∪ B).card := by
          have h2 : (Finset.univ : Finset Bool).card = 2 := by decide
          simp only [Finset.sum_const, smul_eq_mul, h2]
          ring
  exact (card_steinerRhat_le_sum R B ε).trans (Nat.add_le_add_left hsum R.card)

/-- Upper bound on the blue vertex set `(steinerBhat R B ε).card`. -/
theorem card_steinerBhat_le
    (R B : Finset (EuclideanSpace ℝ (Fin 2))) (hdisj : Disjoint R B)
    {ε : ℝ} (hε0 : 0 < ε) :
    (steinerBhat R B ε).card ≤ B.card + 3072 * (angleSet ε 14).card * (R ∪ B).card := by
  have hsum :
      (∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
        ∑ p ∈ multiScaleRange (R ∪ B),
          ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
            ∑ s ∈ ({14, 15} : Finset ℕ),
              (steinerPairBhat R B ε shift θ p idx.1 idx.2 s).card) ≤
      3072 * (angleSet ε 14).card * (R ∪ B).card := by
    calc (∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
          ∑ p ∈ multiScaleRange (R ∪ B),
            ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
              ∑ s ∈ ({14, 15} : Finset ℕ),
                (steinerPairBhat R B ε shift θ p idx.1 idx.2 s).card)
        ≤ ∑ θ ∈ angleSet ε 14, ∑ shift ∈ (Finset.univ : Finset Bool),
            ∑ p ∈ multiScaleRange (R ∪ B),
              ∑ idx ∈ multiActiveIdxs (R ∪ B) ε shift θ (scaleFactor 14 p),
                ∑ s ∈ ({14, 15} : Finset ℕ),
                  (steinerPairType1Edges R B ε shift θ p idx.1 idx.2 s).card :=
          Finset.sum_le_sum fun θ _ ↦ Finset.sum_le_sum fun shift _ ↦
            Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun idx _ ↦
              Finset.sum_le_sum fun s _ ↦
                card_steinerPairBhat_le_type1 R B ε shift θ p idx.1 idx.2 s
      _ ≤ ∑ _ ∈ angleSet ε 14, ∑ _ ∈ (Finset.univ : Finset Bool), 1536 * (R ∪ B).card :=
          Finset.sum_le_sum fun θ _ ↦ Finset.sum_le_sum fun shift _ ↦
            steiner_type1_edges_card_le R B hdisj hε0 shift θ
      _ = 3072 * (angleSet ε 14).card * (R ∪ B).card := by
          have h2 : (Finset.univ : Finset Bool).card = 2 := by decide
          simp only [Finset.sum_const, smul_eq_mul, h2]
          ring
  exact (card_steinerBhat_le_sum R B ε).trans (Nat.add_le_add_left hsum B.card)

/-- Theorem 4 (`thm:Steiner`): existence of planar bichromatic Steiner `(2 + ε)`-spanners with
`O(√(1 / ε) · n)` edges for disjoint finite point sets `R, B` in `ℝ²` and `0 < ε < 1`. -/
theorem exists_planar_bichromatic_steiner_two_add_eps_spanner :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R B : Finset (EuclideanSpace ℝ (Fin 2))), Disjoint R B →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
        ∃ (Vhat : Type) (H : SimpleGraph Vhat) (_ : Fintype H.edgeSet)
          (wH : Vhat → Vhat → ℝ) (ι : EuclideanSpace ℝ (Fin 2) ↪ Vhat)
          (Rhat Bhat : Finset Vhat),
          IsBipartiteSteinerSpanner R B H wH ι Rhat Bhat (2 + ε) ∧
          (H.edgeFinset.card : ℝ) ≤ C * Real.sqrt (1 / ε) * ((R ∪ B).card : ℝ) := by
  refine ⟨78848 * (64 * Real.pi * Real.sqrt 7 + 1), by positivity,
    fun R B hdisj {ε} hε0 hε1 ↦ ?_⟩
  let instF : Fintype (steinerSpanner R B ε).edgeSet := fintypeEdgeSetSteinerSpanner R B ε
  refine ⟨SteinerVertex, steinerSpanner R B ε, instF, steinerWeight R B ε, steinerEmbed,
    steinerRhat R B ε, steinerBhat R B ε,
    steinerSpanner_isBipartiteSteinerSpanner hε0 hε1 hdisj, ?_⟩
  have hcard : ((@SimpleGraph.edgeFinset _ (steinerSpanner R B ε) instF).card : ℝ) ≤
      78848 * ((angleSet ε 14).card : ℝ) * ((R ∪ B).card : ℝ) := by
    exact_mod_cast @card_steinerSpanner_edges_le R B hdisj ε hε0 instF
  have hang := card_multiAngleSet_le hε0 hε1
  exact hcard.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hang (by norm_num)) (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Unrestricted `ε > 0` version of Theorem 4 (`thm:Steiner`): reducing `ε` via `min ε (1 / 2)`
yields `O(max 1 (√(1 / ε)) · n)` edges for every `ε > 0`. -/
theorem exists_planar_bichromatic_steiner_two_add_eps_spanner_all :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R B : Finset (EuclideanSpace ℝ (Fin 2))), Disjoint R B →
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (Vhat : Type) (H : SimpleGraph Vhat) (_ : Fintype H.edgeSet)
          (wH : Vhat → Vhat → ℝ) (ι : EuclideanSpace ℝ (Fin 2) ↪ Vhat)
          (Rhat Bhat : Finset Vhat),
          IsBipartiteSteinerSpanner R B H wH ι Rhat Bhat (2 + ε) ∧
          (H.edgeFinset.card : ℝ) ≤ C * max 1 (Real.sqrt (1 / ε)) * ((R ∪ B).card : ℝ) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := exists_planar_bichromatic_steiner_two_add_eps_spanner
  refine ⟨C₀ * Real.sqrt 2, by positivity, fun R B hdisj {ε} hε0 ↦ ?_⟩
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨Vhat, H, instF, wH, ι, Rhat, Bhat, hspan, hcard⟩ := hsmall R B hdisj hε'0 hε'1
  refine ⟨Vhat, H, instF, wH, ι, Rhat, Bhat,
    hspan.mono_stretch (by linarith [min_le_left ε (1 / 2)]), ?_⟩
  have hsqrt_le : Real.sqrt (1 / ε') ≤ Real.sqrt 2 * max 1 (Real.sqrt (1 / ε)) := by
    rcases le_total ε (1 / 2) with hle | hge
    · rw [show ε' = ε from min_eq_left hle]
      have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      calc Real.sqrt (1 / ε) ≤ Real.sqrt 2 * Real.sqrt (1 / ε) := by
            nlinarith [Real.sqrt_nonneg (1 / ε)]
        _ ≤ Real.sqrt 2 * max 1 (Real.sqrt (1 / ε)) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg 2)
    · rw [show ε' = 1 / 2 from min_eq_right hge, one_div_one_div]
      calc Real.sqrt 2 = Real.sqrt 2 * 1 := (mul_one _).symm
        _ ≤ Real.sqrt 2 * max 1 (Real.sqrt (1 / ε)) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg 2)
  calc (H.edgeFinset.card : ℝ)
      ≤ C₀ * Real.sqrt (1 / ε') * ((R ∪ B).card : ℝ) := hcard
    _ ≤ C₀ * (Real.sqrt 2 * max 1 (Real.sqrt (1 / ε))) * ((R ∪ B).card : ℝ) := by gcongr
    _ = (C₀ * Real.sqrt 2) * max 1 (Real.sqrt (1 / ε)) * ((R ∪ B).card : ℝ) := by ring

end SteinerMainTheorem

end Papers.arxiv_2607_10062
