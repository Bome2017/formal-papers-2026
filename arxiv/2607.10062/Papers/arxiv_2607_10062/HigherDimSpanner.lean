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
public import Papers.arxiv_2607_10062.HigherDimTiles

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Multichromatic `(3 + ε)`-Spanner Construction and Stretch

This module constructs the higher-dimensional ($d \ge 2$) multichromatic `(3 + ε)`-spanner
`dSpaceSpanner` from "Bichromatic Geometric Spanners" (`arXiv:2607.10062v2`, Section 2.6) and
proves that it achieves stretch `3 + ε`:

* **Point sets, tile/neighborhood buckets, and scale window**: `validShifts`, `pointUnion`,
  `colorOf`, `tilePts`, `neighborhoodPts`, `isMono`, `minBy`, `maxBy`, and `scaleRange`.
* **Spanner edge families and graph**: `pairType1Edges`, `pairType2Edges`, `dPairEdges`,
  `spannerEdgeFinsetAux`, `spannerEdgeFinset`, and `dSpaceSpanner`, with subgraph inclusion
  `dSpaceSpanner_le_multipartitePointGraph` and edge finiteness.
* **Stretch theorem**: `dSpaceSpanner_isSpanner`, proved by strong induction on interpoint
  distance rank using `spacing_lemma_d` and the four monochromatic/multichromatic cases.

## Main declarations

* `Papers.arxiv_2607_10062.validShifts`, `Papers.arxiv_2607_10062.pointUnion`,
  `Papers.arxiv_2607_10062.tilePts`, `Papers.arxiv_2607_10062.neighborhoodPts`
* `Papers.arxiv_2607_10062.scaleRange`, `Papers.arxiv_2607_10062.pairType1Edges`,
  `Papers.arxiv_2607_10062.pairType2Edges`, `Papers.arxiv_2607_10062.dPairEdges`
* `Papers.arxiv_2607_10062.spannerEdgeFinset`, `Papers.arxiv_2607_10062.dSpaceSpanner`
* `Papers.arxiv_2607_10062.dSpaceSpanner_le_multipartitePointGraph`,
  `Papers.arxiv_2607_10062.card_dSpaceSpanner_edgeFinset_le`,
  `Papers.arxiv_2607_10062.dSpaceSpanner_isSpanner`
-/

public section

namespace Papers.arxiv_2607_10062

open scoped Function

private theorem dist_le_of_coord_bounds {d : ℕ} [NeZero d] {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {x y : EuclideanSpace ℝ (Fin d)}
    {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 ≤ dy)
    (h0 : |(alignFirstAxis u hu y) 0 - (alignFirstAxis u hu x) 0| ≤ dx)
    (hm : ∀ m : Fin d, m ≠ 0 →
      |(alignFirstAxis u hu y) m - (alignFirstAxis u hu x) m| ≤ dy * deltaD d ε) :
    dist x y ≤ dx + dy ^ 2 * ε / (2 * dx) := by
  let T := alignFirstAxis u hu
  have hdist_sq : dist x y ^ 2 = ‖T y - T x‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm, ← map_sub, T.norm_map]
  have hsum_sq : ‖T y - T x‖ ^ 2 ≤ dx ^ 2 + (dy * Real.sqrt ε) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
    have hterm0 : ‖(T y - T x) 0‖ ^ 2 ≤ dx ^ 2 := by
      rw [PiLp.sub_apply, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hrest : ∑ m ∈ Finset.univ.erase 0, ‖(T y - T x) m‖ ^ 2 ≤
        (d : ℝ) * (dy * deltaD d ε) ^ 2 := by
      calc ∑ m ∈ Finset.univ.erase 0, ‖(T y - T x) m‖ ^ 2
          ≤ ∑ _ ∈ Finset.univ.erase 0, (dy * deltaD d ε) ^ 2 :=
            Finset.sum_le_sum fun m hmem => by
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hm m (Finset.ne_of_mem_erase hmem)) 2
        _ = ((Finset.univ.erase (0 : Fin d)).card : ℝ) * (dy * deltaD d ε) ^ 2 := by simp
        _ ≤ (d : ℝ) * (dy * deltaD d ε) ^ 2 := by
            gcongr; exact_mod_cast (Finset.card_erase_le.trans_eq (Finset.card_fin d))
    have htrans : (d : ℝ) * (dy * deltaD d ε) ^ 2 ≤ (dy * Real.sqrt ε) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε.le,
        show (d : ℝ) * (dy ^ 2 * deltaD d ε ^ 2) = dy ^ 2 * ((d : ℝ) * deltaD d ε ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left (mul_sq_deltaD_lt d hε).le (sq_nonneg dy)
    linarith
  have hsqrt : dist x y ≤ Real.sqrt (dx ^ 2 + (dy * Real.sqrt ε) ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg]; exact Real.sqrt_le_sqrt (hdist_sq ▸ hsum_sq)
  have hbound := sqrt_add_sq_le_scaled hdx le_rfl (mul_nonneg hdy (Real.sqrt_nonneg ε))
  have hsq_eq : (dy * Real.sqrt ε) ^ 2 / (2 * dx) = dy ^ 2 * ε / (2 * dx) := by
    rw [mul_pow, Real.sq_sqrt hε.le]
  linarith

private theorem dist_le_of_tile_neighborhood {d : ℕ} [NeZero d] {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (shift : Fin d → Bool)
    {lam : ℝ} (hlam : 0 < lam) (idx : Fin d → ℤ) {p q : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ dTile d ε u shift lam idx) (hq : q ∈ dTileNeighborhood d ε u shift lam idx) :
    dist p q ≤ (2 + ε) * lam := by
  rw [mem_dTile_iff hu shift hlam] at hp; rw [mem_dTileNeighborhood_iff ε hu shift hlam] at hq
  have h0 : |(alignFirstAxis u hu q) 0 - (alignFirstAxis u hu p) 0| ≤ 2 * lam := by
    have hp0 := hp 0; have hq0 := hq 0; simp only [coordWidth_zero, mul_one] at hp0 hq0
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hm : ∀ m : Fin d, m ≠ 0 →
      |(alignFirstAxis u hu q) m - (alignFirstAxis u hu p) m| ≤ (2 * lam) * deltaD d ε := by
    intro m hm; have hpm := hp m; have hqm := hq m; rw [coordWidth_of_ne ε hm] at hpm hqm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbox := dist_le_of_coord_bounds hε hu (by positivity) (by positivity) h0 hm
  have hdiv : (2 * lam) ^ 2 * ε / (2 * (2 * lam)) = ε * lam := by field_simp
  linarith

private theorem dist_le_of_long_neighborhood {d : ℕ} [NeZero d] {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (shift : Fin d → Bool)
    {lam : ℝ} (hlam : 0 < lam) (idx : Fin d → ℤ) (s : ℕ)
    {p₁ p₂ : EuclideanSpace ℝ (Fin d)}
    (hp₁ : p₁ ∈ dTileNeighborhood d ε u shift lam idx ∪
      dTileNeighborhood d ε u shift lam (Function.update idx 0 (idx 0 + (s : ℤ))))
    (hp₂ : p₂ ∈ dTileNeighborhood d ε u shift lam idx ∪
      dTileNeighborhood d ε u shift lam (Function.update idx 0 (idx 0 + (s : ℤ))))
    (hdx24 : 24 * lam ≤ (alignFirstAxis u hu p₂) 0 - (alignFirstAxis u hu p₁) 0) :
    dist p₁ p₂ ≤ ((alignFirstAxis u hu p₂) 0 - (alignFirstAxis u hu p₁) 0) +
      3 / 16 * ε * lam := by
  have hm : ∀ m : Fin d, m ≠ 0 →
      |(alignFirstAxis u hu p₂) m - (alignFirstAxis u hu p₁) m| ≤ (3 * lam) * deltaD d ε := by
    intro m hm
    have hbd : ∀ q ∈ dTileNeighborhood d ε u shift lam idx ∪
        dTileNeighborhood d ε u shift lam (Function.update idx 0 (idx 0 + (s : ℤ))),
        ((idx m : ℝ) - 2 + coordShift shift m) * deltaD d ε * lam ≤
          (alignFirstAxis u hu q) m ∧ (alignFirstAxis u hu q) m ≤
          ((idx m : ℝ) + 1 + coordShift shift m) * deltaD d ε * lam := by
      intro q hq; have hcw := coordWidth_of_ne ε hm
      rcases hq with hq | hq <;> rw [mem_dTileNeighborhood_iff ε hu shift hlam] at hq
      · simpa [hcw] using hq m
      · simpa [Function.update_of_ne hm, hcw] using hq m
    have h1 := hbd p₁ hp₁; have h2 := hbd p₂ hp₂; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbox := dist_le_of_coord_bounds hε hu
    (by linarith : 0 < (alignFirstAxis u hu p₂) 0 - (alignFirstAxis u hu p₁) 0) (by positivity)
    (abs_of_nonneg
      (by linarith : 0 ≤ (alignFirstAxis u hu p₂) 0 - (alignFirstAxis u hu p₁) 0)).le hm
  have hdiv : (3 * lam) ^ 2 * ε / (2 * ((alignFirstAxis u hu p₂) 0 -
      (alignFirstAxis u hu p₁) 0)) ≤ 3 / 16 * ε * lam := by
    rw [div_le_iff₀ (by linarith)]
    have hmul := mul_le_mul_of_nonneg_left hdx24 (by positivity : 0 ≤ 3 / 8 * ε * lam)
    linarith
  linarith

/-! ### Coordinate shifts, color classes, tile buckets, and scale window -/

/-- Valid shift vectors `shift : Fin d → Bool` with `shift 0 = false`. -/
def validShifts (d : ℕ) : Finset (Fin d → Bool) :=
  match d with
  | 0 => ∅
  | d' + 1 => Finset.univ.filter (fun f : Fin (d' + 1) → Bool => f 0 = false)

/-- Membership characterization for `validShifts`. -/
theorem mem_validShifts_iff {d' : ℕ} (shift : Fin (d' + 1) → Bool) :
    shift ∈ validShifts (d' + 1) ↔ shift 0 = false := by simp [validShifts]

/-- Any shift in `validShifts d` has `0`-th coordinate `false` when `0 < d`. -/
theorem validShifts_zero_of_mem {d : ℕ} (hd : 0 < d) {shift : Fin d → Bool}
    (h : shift ∈ validShifts d) : shift ⟨0, hd⟩ = false := by
  rcases d with _ | d'
  · omega
  · exact (mem_validShifts_iff shift).mp h

/-- Upper bound `(validShifts d).card ≤ 2 ^ d`. -/
theorem card_validShifts_le (d : ℕ) : (validShifts d).card ≤ 2 ^ d := by
  rcases d with _ | d'
  · simp [validShifts]
  · exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Union of all color classes in a multipartite point configuration `P`. -/
noncomputable def pointUnion {d k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical exact Finset.univ.biUnion P

/-- Cardinality of `pointUnion P` equals `(Finset.univ.biUnion P).card`. -/
theorem card_pointUnion_eq {d k : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) :
    (pointUnion P).card = (Finset.univ.biUnion P).card := by
  classical congr 1; ext x; simp [pointUnion]

/-- Membership characterization for `pointUnion`. -/
theorem mem_pointUnion_iff {d k : ℕ} {P : Fin k → Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} : x ∈ pointUnion P ↔ ∃ α : Fin k, x ∈ P α := by
  classical simp [pointUnion]

/-- Color index of `x` in `P` (unique when `P` is pairwise disjoint). -/
noncomputable def colorOf {d k : ℕ} (P : Fin k → Finset (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℕ :=
  @dite ℕ (∃ α : Fin k, x ∈ P α) (Classical.propDecidable _)
    (fun h => (Classical.choose h).1) (fun _ => 0)

/-- Color value of a point belonging to class `P α` under pairwise disjointness. -/
theorem colorOf_eq_of_mem {d k : ℕ} {P : Fin k → Finset (EuclideanSpace ℝ (Fin d))}
    (hdisj : Pairwise (Disjoint on P)) {α : Fin k} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P α) : colorOf P x = α.1 := by
  have hex : ∃ β : Fin k, x ∈ P β := ⟨α, hx⟩
  dsimp [colorOf]; rw [dite_eq_left hex]
  have hβ := Classical.choose_spec hex; by_contra hne
  exact Finset.disjoint_left.mp (hdisj (Fin.val_ne_iff.mp hne)) hβ hx

/-- Points of `pointUnion P` with distinct `colorOf P` values are adjacent in
`multipartitePointGraph P`. -/
theorem adj_of_colorOf_ne {d k : ℕ} {P : Fin k → Finset (EuclideanSpace ℝ (Fin d))}
    (hdisj : Pairwise (Disjoint on P)) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ pointUnion P) (hy : y ∈ pointUnion P) (hne : colorOf P x ≠ colorOf P y) :
    (multipartitePointGraph P).Adj x y := by
  rw [mem_pointUnion_iff] at hx hy; obtain ⟨α, hα⟩ := hx; obtain ⟨β, hβ⟩ := hy
  have hαβ : α ≠ β := fun h =>
    hne (by rw [colorOf_eq_of_mem hdisj hα, colorOf_eq_of_mem hdisj hβ, h])
  rw [multipartitePointGraph_adj]; exact ⟨fun h => hne (by rw [h]), α, β, hαβ, hα, hβ⟩

/-- Points of `U` whose canonical tile index equals `idx`. -/
noncomputable def tilePts {d : ℕ} [NeZero d] (U : Finset (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (lam : ℝ)
    (idx : Fin d → ℤ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical exact U.filter (fun x => dCanonIdx ε u shift lam x = idx)

/-- Membership characterization for `tilePts`. -/
theorem mem_tilePts_iff {d : ℕ} [NeZero d] {U : Finset (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} {u : EuclideanSpace ℝ (Fin d)} {shift : Fin d → Bool} {lam : ℝ}
    {idx : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ tilePts U ε u shift lam idx ↔ x ∈ U ∧ dCanonIdx ε u shift lam x = idx := by
  classical simp [tilePts]

/-- Subset inclusion `tilePts U ε u shift lam idx ⊆ U`. -/
theorem tilePts_subset_self {d : ℕ} [NeZero d] (U : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (lam : ℝ) (idx : Fin d → ℤ) :
    tilePts U ε u shift lam idx ⊆ U := fun _ hx => (mem_tilePts_iff.mp hx).1

/-- Distinct canonical tile buckets are disjoint. -/
theorem disjoint_tilePts {d : ℕ} [NeZero d] (U : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (lam : ℝ)
    {idx₁ idx₂ : Fin d → ℤ} (hne : idx₁ ≠ idx₂) :
    Disjoint (tilePts U ε u shift lam idx₁) (tilePts U ε u shift lam idx₂) := by
  classical
  exact Finset.disjoint_left.mpr fun _ h1 h2 =>
    hne ((mem_tilePts_iff.mp h1).2.symm.trans (mem_tilePts_iff.mp h2).2)

/-- Points of `U` whose canonical tile index lies in the `3^d` neighborhood of `idx`. -/
noncomputable def neighborhoodPts {d : ℕ} [NeZero d] (U : Finset (EuclideanSpace ℝ (Fin d)))
    (ε : ℝ) (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (lam : ℝ)
    (idx : Fin d → ℤ) : Finset (EuclideanSpace ℝ (Fin d)) := by
  classical exact U.filter (fun x => dCanonIdx ε u shift lam x ∈ neighborIndices d idx)

/-- Membership characterization for `neighborhoodPts`. -/
theorem mem_neighborhoodPts_iff {d : ℕ} [NeZero d] {U : Finset (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} {u : EuclideanSpace ℝ (Fin d)} {shift : Fin d → Bool} {lam : ℝ}
    {idx : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ neighborhoodPts U ε u shift lam idx ↔
      x ∈ U ∧ dCanonIdx ε u shift lam x ∈ neighborIndices d idx := by
  classical simp [neighborhoodPts]

/-- Subset inclusion `tilePts U ... idx ⊆ neighborhoodPts U ... idx`. -/
theorem tilePts_subset_neighborhoodPts {d : ℕ} [NeZero d]
    (U : Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (shift : Fin d → Bool) (lam : ℝ) (idx : Fin d → ℤ) :
    tilePts U ε u shift lam idx ⊆ neighborhoodPts U ε u shift lam idx := fun _ hx =>
  have h := mem_tilePts_iff.mp hx
  mem_neighborhoodPts_iff.mpr ⟨h.1, h.2 ▸ self_mem_neighborIndices idx⟩

/-- Any `x ∈ tilePts U ... idx` lies in `U` and in `dCanonTile ... idx`. -/
theorem mem_dCanonTile_of_mem_tilePts {d : ℕ} [NeZero d]
    {U : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {shift : Fin d → Bool} {lam : ℝ} {idx : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ tilePts U ε u shift lam idx) :
    x ∈ U ∧ x ∈ dCanonTile d ε u shift lam idx := by
  let h := mem_tilePts_iff.mp hx
  exact ⟨h.1, (mem_dCanonTile_iff_dCanonIdx ε u shift lam idx x).mpr h.2⟩

/-- Any `x ∈ neighborhoodPts U ... idx` lies in `U` and in `dTileNeighborhood ... idx`. -/
theorem mem_dTileNeighborhood_of_mem_neighborhoodPts {d : ℕ} [NeZero d]
    {U : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    {shift : Fin d → Bool} {lam : ℝ} (hlam : 0 < lam)
    {idx : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ neighborhoodPts U ε u shift lam idx) :
    x ∈ U ∧ x ∈ dTileNeighborhood d ε u shift lam idx := by
  let h := mem_neighborhoodPts_iff.mp hx
  refine ⟨h.1, (mem_dTileNeighborhood_iff ε hu shift hlam idx x).mpr fun m => ?_⟩
  have hmem := (mem_dCanonTile_iff hε hu shift hlam (dCanonIdx ε u shift lam x) x).mp
    (mem_dCanonTile_self ε u shift lam x) m
  have hnb := abs_le.mp ((mem_neighborIndices_iff idx _).mp h.2 m)
  have hw : 0 ≤ coordWidth d ε m * lam := mul_nonneg (coordWidth_nonneg d ε m) hlam.le
  have hidx_lo : (idx m : ℝ) - 1 ≤ (dCanonIdx ε u shift lam x m : ℝ) := by
    exact_mod_cast (show idx m - 1 ≤ dCanonIdx ε u shift lam x m by omega)
  have hidx_hi : (dCanonIdx ε u shift lam x m : ℝ) ≤ (idx m : ℝ) + 1 := by
    exact_mod_cast (show dCanonIdx ε u shift lam x m ≤ idx m + 1 by omega)
  have hlo : ((idx m : ℝ) - 2 + coordShift shift m) * (coordWidth d ε m * lam) ≤
      ((dCanonIdx ε u shift lam x m : ℝ) - 1 + coordShift shift m) *
        (coordWidth d ε m * lam) :=
    mul_le_mul_of_nonneg_right (by linarith) hw
  have hhi : ((dCanonIdx ε u shift lam x m : ℝ) + coordShift shift m) *
        (coordWidth d ε m * lam) ≤
      ((idx m : ℝ) + 1 + coordShift shift m) * (coordWidth d ε m * lam) :=
    mul_le_mul_of_nonneg_right (by linarith) hw
  rw [← mul_assoc] at hlo hhi
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Predicate expressing that all points of `A` share the same color under `colorOf P`. -/
def isMono {d k : ℕ} (P : Fin k → Finset (EuclideanSpace ℝ (Fin d)))
    (A : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, colorOf P x = colorOf P y

/-- Unfolding equivalence for `isMono`. -/
theorem isMono_iff {d k : ℕ} (P : Fin k → Finset (EuclideanSpace ℝ (Fin d)))
    (A : Finset (EuclideanSpace ℝ (Fin d))) :
    isMono P A ↔ ∀ x ∈ A, ∀ y ∈ A, colorOf P x = colorOf P y := Iff.rfl

/-- If `A` is not monochromatic, it contains a point whose color differs from `c`. -/
theorem exists_ne_color_of_not_isMono {d k : ℕ}
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin d))}
    {A : Finset (EuclideanSpace ℝ (Fin d))} (hnot : ¬ isMono P A) (c : ℕ) :
    (A.filter (fun y => colorOf P y ≠ c)).Nonempty := by
  obtain ⟨x, hx, y, hy, hxy⟩ := by dsimp [isMono] at hnot; push Not at hnot; exact hnot
  by_cases hxc : colorOf P x = c
  · exact ⟨y, Finset.mem_filter.mpr ⟨hy, by rw [← hxc]; exact hxy.symm⟩⟩
  · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxc⟩⟩

/-- Nonempty finset minimizer with respect to `f : α → ℝ`. -/
noncomputable def minBy {α : Type*} (s : Finset α) (f : α → ℝ) (hs : s.Nonempty) : α :=
  Classical.choose (Finset.exists_min_image s f hs)

/-- Membership of `minBy s f hs` in `s`. -/
theorem minBy_mem {α : Type*} (s : Finset α) (f : α → ℝ) (hs : s.Nonempty) :
    minBy s f hs ∈ s := (Classical.choose_spec (Finset.exists_min_image s f hs)).1

/-- Minimality property of `minBy s f hs`. -/
theorem minBy_le {α : Type*} (s : Finset α) (f : α → ℝ) (hs : s.Nonempty)
    {y : α} (hy : y ∈ s) : f (minBy s f hs) ≤ f y :=
  (Classical.choose_spec (Finset.exists_min_image s f hs)).2 y hy

/-- Nonempty finset maximizer with respect to `f : α → ℝ`. -/
noncomputable def maxBy {α : Type*} (s : Finset α) (f : α → ℝ) (hs : s.Nonempty) : α :=
  Classical.choose (Finset.exists_max_image s f hs)

/-- Membership of `maxBy s f hs` in `s`. -/
theorem maxBy_mem {α : Type*} (s : Finset α) (f : α → ℝ) (hs : s.Nonempty) :
    maxBy s f hs ∈ s := (Classical.choose_spec (Finset.exists_max_image s f hs)).1

/-- Maximality property of `maxBy s f hs`. -/
theorem le_maxBy {α : Type*} (s : Finset α) (f : α → ℝ) (hs : s.Nonempty)
    {y : α} (hy : y ∈ s) : f y ≤ f (maxBy s f hs) :=
  (Classical.choose_spec (Finset.exists_max_image s f hs)).2 y hy

/-- Finite scale exponent interval covering all interpoint distances in `U`. -/
noncomputable def scaleRange {d : ℕ} (U : Finset (EuclideanSpace ℝ (Fin d))) : Finset ℤ := by
  classical
  exact
    let offDiag := (U ×ˢ U).filter (fun q => ¬ q.1 = q.2)
    if h : offDiag.Nonempty then
      let qMin := minBy offDiag (fun q => dist q.1 q.2) h
      let qMax := maxBy offDiag (fun q => dist q.1 q.2) h
      let pLo : ℤ := Int.floor (Real.log (dist qMin.1 qMin.2 / 30) / Real.log scaleBaseD) - 1
      let pHi : ℤ := Int.ceil (Real.log (dist qMax.1 qMax.2) / Real.log scaleBaseD) + 1
      Finset.Icc pLo pHi
    else ∅

/-- Any scale exponent `p` admitting an `s`-separated tile pair (`s ∈ {27, 28}`) containing
points `x, y ∈ U` belongs to `scaleRange U`. -/
theorem mem_scaleRange_of_separated {d : ℕ} [NeZero d] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {U : Finset (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    {shift : Fin d → Bool} (hshift0 : shift 0 = false) {p : ℤ} {idx : Fin d → ℤ}
    {s : ℕ} (hs : s = 27 ∨ s = 28) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ tilePts U ε u shift (scaleFactorD p) idx)
    (hy : y ∈ tilePts U ε u shift (scaleFactorD p) (Function.update idx 0 (idx 0 + (s : ℤ)))) :
    p ∈ scaleRange U := by
  classical
  let lam := scaleFactorD p; have hlam : 0 < lam := scaleFactorD_pos p
  obtain ⟨hxU, hxT⟩ := mem_dCanonTile_of_mem_tilePts hx
  obtain ⟨hyU, hyT⟩ := mem_dCanonTile_of_mem_tilePts hy
  rw [mem_dCanonTile_iff hε0 hu shift hlam] at hxT hyT
  let T := alignFirstAxis u hu
  have hx0 := hxT 0; have hy0 := hyT 0
  simp only [coordWidth_zero, coordShift_false hshift0, add_zero, mul_one,
    Function.update_self, Int.cast_add, Int.cast_natCast] at hx0 hy0
  have hs_bds : (27 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 28 := by rcases hs with rfl | rfl <;> norm_num
  have hdx_lo : 26 * lam ≤ (T y) 0 - (T x) 0 := by
    have hmul : ((idx 0 : ℝ) + 26) * lam ≤ ((idx 0 : ℝ) + (s : ℝ) - 1) * lam :=
      mul_le_mul_of_nonneg_right (by linarith) hlam.le
    linarith [hx0.2, hy0.1]
  have hdx_hi : (T y) 0 - (T x) 0 ≤ 29 * lam := by
    have hmul : ((idx 0 : ℝ) + (s : ℝ)) * lam ≤ ((idx 0 : ℝ) + 28) * lam :=
      mul_le_mul_of_nonneg_right (by linarith) hlam.le
    linarith [hx0.1, hy0.2]
  have hxy_ne : x ≠ y := fun hxy => by subst hxy; linarith
  have hdist_lo : 26 * lam ≤ dist x y := by linarith [alignFirstAxis_zero_sub_le_dist hu x y]
  have hdist_hi : dist x y < 30 * lam := by
    have hm_abs : ∀ m : Fin d, m ≠ 0 → |(T y) m - (T x) m| ≤ lam * deltaD d ε := by
      intro m hm; have hxm := hxT m; have hym := hyT m
      rw [Function.update_of_ne hm] at hym; rw [coordWidth_of_ne ε hm] at hxm hym
      exact abs_le.mpr ⟨by linarith [hxm.2, hym.1], by linarith [hxm.1, hym.2]⟩
    have hbox := dist_le_of_coord_bounds hε0 hu (by positivity) hlam.le
      (abs_le.mpr ⟨by linarith, hdx_hi⟩) hm_abs
    have heps : lam ^ 2 * ε / (2 * (29 * lam)) < lam := by
      rw [show lam ^ 2 * ε / (2 * (29 * lam)) = (ε / 58) * lam by field_simp; ring]; nlinarith
    linarith
  dsimp [scaleRange]; split_ifs with hoff
  · rw [Finset.mem_Icc]
    have hmem_off : (x, y) ∈ (U ×ˢ U).filter (fun q => ¬ q.1 = q.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxU, hyU⟩, hxy_ne⟩
    let qMin := minBy ((U ×ˢ U).filter (fun q => ¬ q.1 = q.2)) (fun q => dist q.1 q.2) hoff
    let qMax := maxBy ((U ×ˢ U).filter (fun q => ¬ q.1 = q.2)) (fun q => dist q.1 q.2) hoff
    have hqMin_pos : 0 < dist qMin.1 qMin.2 :=
      dist_pos.mpr (Finset.mem_filter.mp (minBy_mem _ _ hoff)).2
    have hqMin_le : dist qMin.1 qMin.2 ≤ dist x y :=
      minBy_le _ (fun q => dist q.1 q.2) hoff hmem_off
    have hqMax_ge : dist x y ≤ dist qMax.1 qMax.2 :=
      le_maxBy _ (fun q => dist q.1 q.2) hoff hmem_off
    have hlogγ : 0 < Real.log scaleBaseD := log_scaleBaseD_pos
    have hlam_exp : lam = Real.exp ((p : ℝ) * Real.log scaleBaseD) := scaleFactorD_eq_exp p
    constructor
    · have hlt : Real.log (dist qMin.1 qMin.2 / 30) / Real.log scaleBaseD < (p : ℝ) := by
        rw [div_lt_iff₀ hlogγ, ← Real.exp_lt_exp, ← hlam_exp,
          Real.exp_log (div_pos hqMin_pos (by norm_num))]
        linarith
      have hltZ : Int.floor (Real.log (dist qMin.1 qMin.2 / 30) / Real.log scaleBaseD) < p :=
        Int.cast_lt.mp ((Int.floor_le _).trans_lt hlt)
      dsimp only [qMin] at hltZ; omega
    · have hle : (p : ℝ) ≤ Real.log (dist qMax.1 qMax.2) / Real.log scaleBaseD := by
        rw [le_div_iff₀ hlogγ, ← Real.exp_le_exp, ← hlam_exp, Real.exp_log (by linarith)]
        linarith
      have hleZ : p ≤ Int.ceil (Real.log (dist qMax.1 qMax.2) / Real.log scaleBaseD) :=
        Int.cast_le.mp (hle.trans (Int.le_ceil _))
      dsimp only [qMax] at hleZ; omega
  · exact absurd ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxU, hyU⟩, hxy_ne⟩⟩
      hoff

/-! ### Type 1 / Type 2 pair edges and spanner graph -/

/-- Type 1 edges for the tile pair `(idx, update idx 0 (idx 0 + s))` (Cases 1 and 2). -/
noncomputable def pairType1Edges {d k : ℕ} [NeZero d]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (p : ℤ)
    (idx : Fin d → ℤ) (s : ℕ) : Finset (Sym2 (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact
    let U := pointUnion P; let lam := scaleFactorD p
    let idx' := Function.update idx 0 (idx 0 + (s : ℤ))
    let T₁ := tilePts U ε u shift lam idx; let T₂ := tilePts U ε u shift lam idx'
    let N₁ := neighborhoodPts U ε u shift lam idx; let N₂ := neighborhoodPts U ε u shift lam idx'
    let fX : EuclideanSpace ℝ (Fin d) → ℝ := fun q => (orientFrame u q) 0
    if h : T₁.Nonempty ∧ T₂.Nonempty then
      have hN1 : N₁.Nonempty := h.1.mono (tilePts_subset_neighborhoodPts U ε u shift lam idx)
      have hN2 : N₂.Nonempty := h.2.mono (tilePts_subset_neighborhoodPts U ε u shift lam idx')
      if h1 : isMono P N₁ ∧ isMono P N₂ then
        let rStar := maxBy N₁ fX hN1; let bStar := minBy N₂ fX hN2
        if colorOf P rStar = colorOf P bStar then ∅
        else (T₁.image fun r => s(r, bStar)) ∪ (T₂.image fun b => s(rStar, b)) ∪
          {s(rStar, bStar)}
      else if h2L : isMono P N₁ ∧ ¬ isMono P N₂ then
        let r₀ := maxBy T₁ fX h.1
        have hN2' := exists_ne_color_of_not_isMono h2L.2 (colorOf P r₀)
        let vStar := minBy (N₂.filter fun y => colorOf P y ≠ colorOf P r₀) fX hN2'
        T₁.image fun r => s(r, vStar)
      else if h2R : ¬ isMono P N₁ ∧ isMono P N₂ then
        let b₀ := minBy T₂ fX h.2
        have hN1' := exists_ne_color_of_not_isMono h2R.1 (colorOf P b₀)
        let uStar := maxBy (N₁.filter fun x => colorOf P x ≠ colorOf P b₀) fX hN1'
        T₂.image fun b => s(uStar, b)
      else ∅
    else ∅

/-- Type 2 edges for the tile pair `(idx, update idx 0 (idx 0 + s))` (Case 3). -/
noncomputable def pairType2Edges {d k : ℕ} [NeZero d]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (p : ℤ)
    (idx : Fin d → ℤ) (s : ℕ) : Finset (Sym2 (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact
    let U := pointUnion P; let lam := scaleFactorD p
    let idx' := Function.update idx 0 (idx 0 + (s : ℤ))
    let T₁ := tilePts U ε u shift lam idx; let T₂ := tilePts U ε u shift lam idx'
    let N₁ := neighborhoodPts U ε u shift lam idx; let N₂ := neighborhoodPts U ε u shift lam idx'
    let fX : EuclideanSpace ℝ (Fin d) → ℝ := fun q => (orientFrame u q) 0
    if h : T₁.Nonempty ∧ T₂.Nonempty then
      have hN1 : N₁.Nonempty := h.1.mono (tilePts_subset_neighborhoodPts U ε u shift lam idx)
      have hN2 : N₂.Nonempty := h.2.mono (tilePts_subset_neighborhoodPts U ε u shift lam idx')
      if h3 : ¬ isMono P N₁ ∧ ¬ isMono P N₂ then
        let r₁ := maxBy N₁ fX hN1
        have hN1' := exists_ne_color_of_not_isMono h3.1 (colorOf P r₁)
        let b₁ := maxBy (N₁.filter fun x => colorOf P x ≠ colorOf P r₁) fX hN1'
        have hN2a := exists_ne_color_of_not_isMono h3.2 (colorOf P r₁)
        have hN2b := exists_ne_color_of_not_isMono h3.2 (colorOf P b₁)
        let u₂ := minBy (N₂.filter fun y => colorOf P y ≠ colorOf P r₁) fX hN2a
        let v₂ := minBy (N₂.filter fun y => colorOf P y ≠ colorOf P b₁) fX hN2b
        {s(r₁, u₂), s(b₁, v₂)}
      else ∅
    else ∅

/-- Total edges (`pairType1Edges ∪ pairType2Edges`) for the tile pair `(idx, idx')`. -/
noncomputable def dPairEdges {d k : ℕ} [NeZero d]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (p : ℤ)
    (idx : Fin d → ℤ) (s : ℕ) : Finset (Sym2 (EuclideanSpace ℝ (Fin d))) := by
  classical exact pairType1Edges P ε u shift p idx s ∪ pairType2Edges P ε u shift p idx s

/-- Charging bound for `pairType1Edges`: each endpoint tile pays `2` (left) or `1` (right) per
vertex only when its neighborhood is monochromatic and witnesses a different-colored point in the
partner neighborhood. -/
theorem card_pairType1Edges_le {d k : ℕ} [NeZero d]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (p : ℤ)
    (idx : Fin d → ℤ) (s : ℕ) :
    let U := pointUnion P; let lam := scaleFactorD p
    let idx' := Function.update idx 0 (idx 0 + (s : ℤ))
    let T₁ := tilePts U ε u shift lam idx; let T₂ := tilePts U ε u shift lam idx'
    let N₁ := neighborhoodPts U ε u shift lam idx; let N₂ := neighborhoodPts U ε u shift lam idx'
    ∃ a b : ℕ, (pairType1Edges P ε u shift p idx s).card ≤ a * T₁.card + b * T₂.card ∧
      (a ≠ 0 → a ≤ 2 ∧ isMono P N₁ ∧ ∃ y ∈ N₂, ∀ x ∈ N₁, colorOf P y ≠ colorOf P x) ∧
      (b ≠ 0 → b ≤ 1 ∧ isMono P N₂ ∧ ∃ x ∈ N₁, ∀ y ∈ N₂, colorOf P x ≠ colorOf P y) := by
  classical
  set T₁ := tilePts (pointUnion P) ε u shift (scaleFactorD p) idx
  set T₂ := tilePts (pointUnion P) ε u shift (scaleFactorD p)
    (Function.update idx 0 (idx 0 + (s : ℤ)))
  dsimp [pairType1Edges]
  split_ifs with hT h1 hcol h2L h2R
  · exact ⟨0, 0, by simp, fun h => absurd rfl h, fun h => absurd rfl h⟩
  · have hN1 := hT.1.mono (tilePts_subset_neighborhoodPts _ _ _ _ _ _)
    have hN2 := hT.2.mono (tilePts_subset_neighborhoodPts _ _ _ _ _ _)
    have hpos : 1 ≤ T₁.card := Finset.Nonempty.card_pos hT.1
    refine ⟨2, 1, ?_, fun _ => ⟨le_rfl, h1.1, minBy _ _ hN2, minBy_mem _ _ hN2,
      fun x hx => by rw [h1.1 x hx _ (maxBy_mem _ _ hN1)]; exact Ne.symm hcol⟩,
      fun _ => ⟨le_rfl, h1.2, maxBy _ _ hN1, maxBy_mem _ _ hN1,
      fun y hy => by rw [h1.2 y hy _ (minBy_mem _ _ hN2)]; exact hcol⟩⟩
    calc ((T₁.image _ ∪ T₂.image _) ∪ {s(maxBy _ _ hN1, minBy _ _ hN2)}).card
        ≤ (T₁.image _ ∪ T₂.image _).card +
            ({s(maxBy _ _ hN1, minBy _ _ hN2)} : Finset _).card :=
          Finset.card_union_le _ _
      _ ≤ (T₁.image _).card + (T₂.image _).card + 1 :=
          add_le_add (Finset.card_union_le _ _) (Finset.card_singleton _).le
      _ ≤ T₁.card + T₂.card + 1 :=
          add_le_add (add_le_add Finset.card_image_le Finset.card_image_le) le_rfl
      _ ≤ 2 * T₁.card + 1 * T₂.card := by omega
  · have hv := Finset.mem_filter.mp (minBy_mem _ (fun q => (orientFrame u q) 0)
      (exists_ne_color_of_not_isMono h2L.2
        (colorOf P (maxBy _ (fun q => (orientFrame u q) 0) hT.1))))
    refine ⟨1, 0, Finset.card_image_le.trans (by omega),
      fun _ => ⟨by omega, h2L.1, _, hv.1, fun x hx => ?_⟩,
      fun h => absurd rfl h⟩
    rw [h2L.1 x hx _ (tilePts_subset_neighborhoodPts _ _ _ _ _ _ (maxBy_mem _ _ hT.1))]
    exact hv.2
  · have hu := Finset.mem_filter.mp (maxBy_mem _ (fun q => (orientFrame u q) 0)
      (exists_ne_color_of_not_isMono h2R.1
        (colorOf P (minBy _ (fun q => (orientFrame u q) 0) hT.2))))
    refine ⟨0, 1, Finset.card_image_le.trans (by omega), fun h => absurd rfl h,
      fun _ => ⟨le_rfl, h2R.2, _, hu.1, fun y hy => ?_⟩⟩
    rw [h2R.2 y hy _ (tilePts_subset_neighborhoodPts _ _ _ _ _ _ (minBy_mem _ _ hT.2))]
    exact hu.2
  · exact ⟨0, 0, by simp, fun h => absurd rfl h, fun h => absurd rfl h⟩
  · exact ⟨0, 0, by simp, fun h => absurd rfl h, fun h => absurd rfl h⟩

/-- If either tile of a pair is empty, `pairType2Edges` is empty. -/
theorem pairType2Edges_eq_empty_of_not_nonempty {d k : ℕ} [NeZero d]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (p : ℤ)
    (idx : Fin d → ℤ) (s : ℕ)
    (h : ¬ ((tilePts (pointUnion P) ε u shift (scaleFactorD p) idx).Nonempty ∧
      (tilePts (pointUnion P) ε u shift (scaleFactorD p)
        (Function.update idx 0 (idx 0 + (s : ℤ)))).Nonempty)) :
    pairType2Edges P ε u shift p idx s = ∅ := by
  classical dsimp [pairType2Edges]; rw [dite_eq_right h]

/-- Each `(p, idx, s)` contributes at most `2` edges to `pairType2Edges`. -/
theorem card_pairType2Edges_le {d k : ℕ} [NeZero d]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (shift : Fin d → Bool) (p : ℤ)
    (idx : Fin d → ℤ) (s : ℕ) : (pairType2Edges P ε u shift p idx s).card ≤ 2 := by
  classical dsimp [pairType2Edges]
  split_ifs
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · simp
  · simp

/-- Auxiliary finite union of all Type 1 and Type 2 spanner edges for `0 < d`. -/
noncomputable def spannerEdgeFinsetAux {d k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if hd : 0 < d then
    have : NeZero d := ⟨hd.ne'⟩
    let U := pointUnion P
    (directionNet d ε).biUnion fun u =>
      (validShifts d).biUnion fun shift =>
        (scaleRange U).biUnion fun p =>
          (U.image (dCanonIdx ε u shift (scaleFactorD p))).biUnion fun idx =>
            ({27, 28} : Finset ℕ).biUnion fun s => dPairEdges P ε u shift p idx s
  else ∅

/-- Finite edge set of the `d`-dimensional multichromatic `(3 + ε)`-spanner. -/
noncomputable def spannerEdgeFinset {d k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if Pairwise (Disjoint on P) then spannerEdgeFinsetAux P ε else ∅

/-- Upper bound on `(spannerEdgeFinset P ε).card` summing Type 1 and Type 2 pair edge counts. -/
theorem card_spannerEdgeFinset_le {d k : ℕ} [NeZero d]
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    (spannerEdgeFinset P ε).card ≤
      ∑ u ∈ directionNet d ε, ∑ shift ∈ validShifts d,
        ∑ p ∈ scaleRange (pointUnion P),
          ∑ idx ∈ (pointUnion P).image (dCanonIdx ε u shift (scaleFactorD p)),
            ∑ s ∈ ({27, 28} : Finset ℕ),
              ((pairType1Edges P ε u shift p idx s).card +
                (pairType2Edges P ε u shift p idx s).card) := by
  classical
  dsimp [spannerEdgeFinset]
  split_ifs with hdisj
  · dsimp [spannerEdgeFinsetAux, dPairEdges]; rw [dite_eq_left (NeZero.pos d)]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
              Finset.card_union_le _ _)))))
  · simp

/-- Higher-dimensional multichromatic `(3 + ε)`-spanner on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def dSpaceSpanner {d k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    SimpleGraph (EuclideanSpace ℝ (Fin d)) :=
  SimpleGraph.fromEdgeSet (spannerEdgeFinset P ε : Set (Sym2 (EuclideanSpace ℝ (Fin d))))

private theorem dPairEdges_endpoints {d k : ℕ} [NeZero d]
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} {u : EuclideanSpace ℝ (Fin d)} {shift : Fin d → Bool}
    {p : ℤ} {idx : Fin d → ℤ} {s : ℕ} {e : Sym2 (EuclideanSpace ℝ (Fin d))}
    (he : e ∈ dPairEdges P ε u shift p idx s) :
    ∃ x y, e = s(x, y) ∧ x ∈ pointUnion P ∧ y ∈ pointUnion P ∧ colorOf P x ≠ colorOf P y := by
  classical
  dsimp [dPairEdges] at he
  set U := pointUnion P; set lam := scaleFactorD p
  set idx' := Function.update idx 0 (idx 0 + (s : ℤ))
  set T₁ := tilePts U ε u shift lam idx; set T₂ := tilePts U ε u shift lam idx'
  set N₁ := neighborhoodPts U ε u shift lam idx; set N₂ := neighborhoodPts U ε u shift lam idx'
  have hT1N1 : ∀ x ∈ T₁, x ∈ N₁ := fun _ hx => tilePts_subset_neighborhoodPts _ _ _ _ _ _ hx
  have hT2N2 : ∀ y ∈ T₂, y ∈ N₂ := fun _ hy => tilePts_subset_neighborhoodPts _ _ _ _ _ _ hy
  have hN1U : ∀ x ∈ N₁, x ∈ U := fun _ hx => (mem_neighborhoodPts_iff.mp hx).1
  have hN2U : ∀ y ∈ N₂, y ∈ U := fun _ hy => (mem_neighborhoodPts_iff.mp hy).1
  rcases Finset.mem_union.mp he with he1 | he2
  · dsimp [pairType1Edges] at he1
    split_ifs at he1 with h h1 hcol h2L h2R <;> try exact absurd he1 (Finset.notMem_empty _)
    · have hN1 := h.1.mono (tilePts_subset_neighborhoodPts _ _ _ _ _ _)
      have hN2 := h.2.mono (tilePts_subset_neighborhoodPts _ _ _ _ _ _)
      set rStar := maxBy N₁ (fun q => (orientFrame u q) 0) hN1
      set bStar := minBy N₂ (fun q => (orientFrame u q) 0) hN2
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at he1
      rcases he1 with (⟨r, hr, rfl⟩ | ⟨b, hb, rfl⟩) | rfl
      · exact ⟨r, bStar, rfl, hN1U r (hT1N1 r hr), hN2U bStar (minBy_mem N₂ _ hN2),
          by rw [h1.1 r (hT1N1 r hr) rStar (maxBy_mem N₁ _ hN1)]; exact hcol⟩
      · exact ⟨rStar, b, rfl, hN1U rStar (maxBy_mem N₁ _ hN1), hN2U b (hT2N2 b hb),
          by rw [h1.2 b (hT2N2 b hb) bStar (minBy_mem N₂ _ hN2)]; exact hcol⟩
      · exact ⟨rStar, bStar, rfl, hN1U rStar (maxBy_mem N₁ _ hN1),
          hN2U bStar (minBy_mem N₂ _ hN2), hcol⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he1
      set r₀ := maxBy T₁ (fun q => (orientFrame u q) 0) h.1
      have hvStar := Finset.mem_filter.mp (minBy_mem _ (fun q => (orientFrame u q) 0)
        (exists_ne_color_of_not_isMono h2L.2 (colorOf P r₀)))
      exact ⟨r, _, rfl, hN1U r (hT1N1 r hr), hN2U _ hvStar.1,
        by rw [h2L.1 r (hT1N1 r hr) r₀ (hT1N1 r₀ (maxBy_mem T₁ _ h.1))]; exact hvStar.2.symm⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he1
      set b₀ := minBy T₂ (fun q => (orientFrame u q) 0) h.2
      have huStar := Finset.mem_filter.mp (maxBy_mem _ (fun q => (orientFrame u q) 0)
        (exists_ne_color_of_not_isMono h2R.1 (colorOf P b₀)))
      exact ⟨_, b, rfl, hN1U _ huStar.1, hN2U b (hT2N2 b hb),
        by rw [h2R.2 b (hT2N2 b hb) b₀ (hT2N2 b₀ (minBy_mem T₂ _ h.2))]; exact huStar.2⟩
  · dsimp [pairType2Edges] at he2
    split_ifs at he2 with h h3 <;> try exact absurd he2 (Finset.notMem_empty _)
    have hN1 := h.1.mono (tilePts_subset_neighborhoodPts _ _ _ _ _ _)
    set r₁ := maxBy N₁ (fun q => (orientFrame u q) 0) hN1
    set b₁ := maxBy (N₁.filter fun x => colorOf P x ≠ colorOf P r₁)
      (fun q => (orientFrame u q) 0) (exists_ne_color_of_not_isMono h3.1 (colorOf P r₁))
    have hb₁ := Finset.mem_filter.mp (maxBy_mem _ (fun q => (orientFrame u q) 0)
      (exists_ne_color_of_not_isMono h3.1 (colorOf P r₁)))
    have hu₂ := Finset.mem_filter.mp (minBy_mem _ (fun q => (orientFrame u q) 0)
      (exists_ne_color_of_not_isMono h3.2 (colorOf P r₁)))
    have hv₂ := Finset.mem_filter.mp (minBy_mem _ (fun q => (orientFrame u q) 0)
      (exists_ne_color_of_not_isMono h3.2 (colorOf P b₁)))
    simp only [Finset.mem_insert, Finset.mem_singleton] at he2
    rcases he2 with rfl | rfl
    · exact ⟨r₁, _, rfl, hN1U r₁ (maxBy_mem N₁ _ hN1), hN2U _ hu₂.1, hu₂.2.symm⟩
    · exact ⟨b₁, _, rfl, hN1U b₁ hb₁.1, hN2U _ hv₂.1, hv₂.2.symm⟩

/-- `dSpaceSpanner P ε` is a subgraph of `multipartitePointGraph P`. -/
theorem dSpaceSpanner_le_multipartitePointGraph {d k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    dSpaceSpanner P ε ≤ multipartitePointGraph P := by
  classical
  intro x y hxy; rw [dSpaceSpanner, SimpleGraph.fromEdgeSet_adj] at hxy
  dsimp [spannerEdgeFinset, spannerEdgeFinsetAux] at hxy
  split_ifs at hxy with hdisj hd
  · have : NeZero d := ⟨hd.ne'⟩
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hxy
    obtain ⟨u, _, shift, _, p, _, idx, _, s, _, he⟩ := hxy.1
    obtain ⟨a, b, hab, haU, hbU, hcol⟩ := dPairEdges_endpoints he
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact adj_of_colorOf_ne hdisj haU hbU hcol
    · exact adj_of_colorOf_ne hdisj hbU haU hcol.symm
  · simp at hxy
  · simp at hxy

/-- Unfolding identity for `dSpaceSpanner`. -/
theorem dSpaceSpanner_def {d k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    dSpaceSpanner P ε =
      SimpleGraph.fromEdgeSet (spannerEdgeFinset P ε : Set (Sym2 (EuclideanSpace ℝ (Fin d)))) := by
  rw [dSpaceSpanner]

/-- Finiteness of `(dSpaceSpanner P ε).edgeSet`. -/
noncomputable scoped instance fintypeEdgeSetDSpaceSpanner {d k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    Fintype (dSpaceSpanner P ε).edgeSet := by
  classical
  refine Fintype.ofFinset ((spannerEdgeFinset P ε).filter (fun e => ¬ e.IsDiag)) fun e => ?_
  induction e using Sym2.ind
  rw [Finset.mem_filter, dSpaceSpanner_def, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
  simp [and_comm]

/-- Edge cardinality of `dSpaceSpanner P ε` is bounded by `(spannerEdgeFinset P ε).card`. -/
theorem card_dSpaceSpanner_edgeFinset_le {d k : ℕ}
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    [Fintype (dSpaceSpanner P ε).edgeSet] :
    (dSpaceSpanner P ε).edgeFinset.card ≤ (spannerEdgeFinset P ε).card := by
  classical
  refine Finset.card_le_card fun e he => ?_
  induction e using Sym2.ind
  rw [SimpleGraph.mem_edgeFinset, dSpaceSpanner, SimpleGraph.mem_edgeSet,
    SimpleGraph.fromEdgeSet_adj] at he
  exact he.1

private theorem walk_tile_to_neighborhood {d k : ℕ} [NeZero d]
    {P : Fin k → Finset (EuclideanSpace ℝ (Fin d))} (hdisj : Pairwise (Disjoint on P))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    {shift : Fin d → Bool} {lam : ℝ} (hlam : 0 < lam)
    {idx : Fin d → ℤ} {a x : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ tilePts (pointUnion P) ε u shift lam idx)
    (hx : x ∈ neighborhoodPts (pointUnion P) ε u shift lam idx)
    (hmono : ¬ isMono P (neighborhoodPts (pointUnion P) ε u shift lam idx))
    (hIH : ∀ a' b', (multipartitePointGraph P).Adj a' b' → dist a' b' < (6 : ℝ) * lam →
      ∃ w : (dSpaceSpanner P ε).Walk a' b', walkWeight dist w ≤ (3 + ε) * dist a' b') :
    ∃ w : (dSpaceSpanner P ε).Walk a x,
      walkWeight dist w ≤ (3 + ε) * (5 + 5 / 2 * ε) * lam := by
  obtain ⟨haU, haC⟩ := mem_dCanonTile_of_mem_tilePts ha
  obtain ⟨hxU, hxN⟩ := mem_dTileNeighborhood_of_mem_neighborhoodPts hε0 hu hlam hx
  have haT : a ∈ dTile d ε u shift lam idx := dCanonTile_subset_dTile hε0 hu shift hlam idx haC
  by_cases hcol : colorOf P a ≠ colorOf P x
  · have hdist : dist a x ≤ (2 + ε) * lam :=
      dist_le_of_tile_neighborhood hε0 hu shift hlam idx haT hxN
    obtain ⟨w, hw⟩ := hIH a x (adj_of_colorOf_ne hdisj haU hxU hcol) (by nlinarith)
    have h1 : dist a x ≤ (5 + 5 / 2 * ε) * lam := by nlinarith
    exact ⟨w, hw.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity))⟩
  · push Not at hcol
    obtain ⟨z, hz⟩ := exists_ne_color_of_not_isMono hmono (colorOf P a)
    rw [Finset.mem_filter] at hz
    obtain ⟨hzU, hzN⟩ := mem_dTileNeighborhood_of_mem_neighborhoodPts hε0 hu hlam hz.1
    have haz_dist : dist a z ≤ (2 + ε) * lam :=
      dist_le_of_tile_neighborhood hε0 hu shift hlam idx haT hzN
    have hzx_dist : dist z x ≤ (3 + 3 / 2 * ε) * lam := by
      rw [mem_dTileNeighborhood_iff ε hu shift hlam] at hzN hxN
      have h0 : |(alignFirstAxis u hu x) 0 - (alignFirstAxis u hu z) 0| ≤ 3 * lam := by
        have hz0 := hzN 0; have hx0 := hxN 0; simp only [coordWidth_zero, mul_one] at hz0 hx0
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hm : ∀ m : Fin d, m ≠ 0 →
          |(alignFirstAxis u hu x) m - (alignFirstAxis u hu z) m| ≤ (3 * lam) * deltaD d ε := by
        intro m hm; have hzm := hzN m; have hxm := hxN m; rw [coordWidth_of_ne ε hm] at hzm hxm
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hbox := dist_le_of_coord_bounds hε0 hu (by positivity) (by positivity) h0 hm
      have hdiv : (3 * lam) ^ 2 * ε / (2 * (3 * lam)) = 3 / 2 * ε * lam := by field_simp
      linarith
    obtain ⟨w₁, hw₁⟩ := hIH a z (adj_of_colorOf_ne hdisj haU hzU hz.2.symm) (by nlinarith)
    obtain ⟨w₂, hw₂⟩ := hIH z x (adj_of_colorOf_ne hdisj hzU hxU (by rw [← hcol]; exact hz.2))
      (by nlinarith)
    refine ⟨w₁.append w₂, ?_⟩; rw [walkWeight_append]
    calc walkWeight dist w₁ + walkWeight dist w₂
        ≤ (3 + ε) * dist a z + (3 + ε) * dist z x := add_le_add hw₁ hw₂
      _ ≤ (3 + ε) * ((2 + ε) * lam) + (3 + ε) * ((3 + 3 / 2 * ε) * lam) := by gcongr
      _ = (3 + ε) * (5 + 5 / 2 * ε) * lam := by ring

private theorem stretch_case23_alg {ε lam distXY : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlam : 0 < lam) (hdist : 26 * lam ≤ distXY) :
    (3 + ε) * ((2 + ε) * lam) + (31 + ε) * lam + (3 + ε) * (5 + 5 / 2 * ε) * lam ≤
      (3 + ε) * distXY := by
  have hε2 : ε ^ 2 < ε := by nlinarith
  have hcoeff : (3 + ε) * (2 + ε) + (31 + ε) + (3 + ε) * (5 + 5 / 2 * ε) ≤ (3 + ε) * 26 := by
    linarith
  calc (3 + ε) * ((2 + ε) * lam) + (31 + ε) * lam + (3 + ε) * (5 + 5 / 2 * ε) * lam
      = ((3 + ε) * (2 + ε) + (31 + ε) + (3 + ε) * (5 + 5 / 2 * ε)) * lam := by ring
    _ ≤ ((3 + ε) * 26) * lam := mul_le_mul_of_nonneg_right hcoeff hlam.le
    _ = (3 + ε) * (26 * lam) := by ring
    _ ≤ (3 + ε) * distXY := mul_le_mul_of_nonneg_left hdist (by linarith)

/-- Stretch theorem: for `2 ≤ d`, `0 < ε < 1`, `k ≥ 2`, and pairwise disjoint
`P : Fin k → Finset (EuclideanSpace ℝ (Fin d))`, `dSpaceSpanner P ε` is a `(3 + ε)`-spanner of
`multipartitePointGraph P`. -/
theorem dSpaceSpanner_isSpanner {d k : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (P : Fin k → Finset (EuclideanSpace ℝ (Fin d)))
    (hdisj : Pairwise (Disjoint on P)) :
    IsEuclideanSpanner (multipartitePointGraph P) (dSpaceSpanner P ε) (3 + ε) := by
  classical
  refine ⟨dSpaceSpanner_le_multipartitePointGraph P ε, fun a b hab => ?_⟩
  have hd_pos : 0 < d := by omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  let U := pointUnion P
  let pairSet := (U ×ˢ U).filter (fun q => (multipartitePointGraph P).Adj q.1 q.2)
  let rank : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℕ :=
    fun q => (pairSet.filter (fun q' => dist q'.1 q'.2 < dist q.1 q.2)).card
  have hmem_pairSet : ∀ a' b', (multipartitePointGraph P).Adj a' b' → (a', b') ∈ pairSet := by
    intro a' b' hab'; rw [multipartitePointGraph_adj] at hab'
    obtain ⟨hne', α, β, hαβ, haα, hbβ⟩ := hab'
    rw [Finset.mem_filter, Finset.mem_product, mem_pointUnion_iff, mem_pointUnion_iff,
      multipartitePointGraph_adj]
    exact ⟨⟨⟨α, haα⟩, ⟨β, hbβ⟩⟩, hne', α, β, hαβ, haα, hbβ⟩
  suffices hmain : ∀ n : ℕ, ∀ q ∈ pairSet, rank q ≤ n →
      ∃ w : (dSpaceSpanner P ε).Walk q.1 q.2, walkWeight dist w ≤ (3 + ε) * dist q.1 q.2 from
    hmain (rank (a, b)) (a, b) (hmem_pairSet a b hab) le_rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨x, y⟩ hxy hrank; dsimp only at *
    have hxy_adj : (multipartitePointGraph P).Adj x y := (Finset.mem_filter.mp hxy).2
    have hxy_mem := Finset.mem_product.mp (Finset.mem_filter.mp hxy).1
    have hxU : x ∈ U := hxy_mem.1; have hyU : y ∈ U := hxy_mem.2
    have hcol_ne : colorOf P x ≠ colorOf P y := by
      rw [multipartitePointGraph_adj] at hxy_adj; obtain ⟨_, α, β, hαβ, hxα, hyβ⟩ := hxy_adj
      rw [colorOf_eq_of_mem hdisj hxα, colorOf_eq_of_mem hdisj hyβ]
      exact Fin.val_ne_iff.mpr hαβ
    have hIH : ∀ a' b', (multipartitePointGraph P).Adj a' b' → dist a' b' < dist x y →
        ∃ w : (dSpaceSpanner P ε).Walk a' b', walkWeight dist w ≤ (3 + ε) * dist a' b' := by
      intro a' b' hab' hlt; have hab'_mem := hmem_pairSet a' b' hab'
      have hrank_lt : rank (a', b') < rank (x, y) := by
        refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq => ?_, fun hsub => ?_⟩)
        · rw [Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.trans hlt⟩
        · have hmem : (a', b') ∈ {q' ∈ pairSet | dist q'.1 q'.2 < dist (x, y).1 (x, y).2} :=
            Finset.mem_filter.mpr ⟨hab'_mem, hlt⟩
          rw [← hsub, Finset.mem_filter] at hmem
          exact lt_irrefl (dist a' b') hmem.2
      exact ih (rank (a', b')) (lt_of_lt_of_le hrank_lt hrank) (a', b') hab'_mem le_rfl
    obtain ⟨u, hu_mem, shift, p, idx, s, hshift0, hs, hxC, hyC⟩ :=
      spacing_lemma_d hd hε0 hε1 hxy_adj.ne
    change shift 0 = false at hshift0
    change y ∈ dCanonTile d ε u shift (scaleFactorD p) (Function.update idx 0 (idx 0 + (s : ℤ)))
      at hyC
    have hu_norm : ‖u‖ = 1 := directionNet_unit d ε hu_mem
    let lam := scaleFactorD p; have hlam : 0 < lam := scaleFactorD_pos p
    let idx' := Function.update idx 0 (idx 0 + (s : ℤ))
    have hxT₁ : x ∈ tilePts U ε u shift lam idx :=
      mem_tilePts_iff.mpr ⟨hxU, (mem_dCanonTile_iff_dCanonIdx ε u shift lam idx x).mp hxC⟩
    have hyT₂ : y ∈ tilePts U ε u shift lam idx' :=
      mem_tilePts_iff.mpr ⟨hyU, (mem_dCanonTile_iff_dCanonIdx ε u shift lam idx' y).mp hyC⟩
    have hp_range : p ∈ scaleRange U :=
      mem_scaleRange_of_separated hε0 hε1 hu_norm hshift0 hs hxT₁ hyT₂
    have hshift_valid : shift ∈ validShifts d := by
      rcases d with _ | d'
      · omega
      · exact (mem_validShifts_iff shift).mpr hshift0
    have hidx_act : idx ∈ U.image (dCanonIdx ε u shift lam) :=
      Finset.mem_image.mpr ⟨x, hxU, (mem_tilePts_iff.mp hxT₁).2⟩
    have hs_mem : s ∈ ({27, 28} : Finset ℕ) := by rcases hs with rfl | rfl <;> simp
    have hadj_of_mem : ∀ {p₁ p₂ : EuclideanSpace ℝ (Fin d)},
        s(p₁, p₂) ∈ dPairEdges P ε u shift p idx s → (dSpaceSpanner P ε).Adj p₁ p₂ := by
      intro p₁ p₂ he; obtain ⟨q₁, q₂, hq, _, _, hqcol⟩ := dPairEdges_endpoints he
      have hne12 : p₁ ≠ p₂ := by
        rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact fun h => hqcol (by rw [h])
      rw [dSpaceSpanner, SimpleGraph.fromEdgeSet_adj]; refine ⟨?_, hne12⟩
      dsimp [spannerEdgeFinset, spannerEdgeFinsetAux]
      rw [ite_eq_left hdisj, dite_eq_left hd_pos]
      exact Finset.mem_biUnion.mpr ⟨u, hu_mem, Finset.mem_biUnion.mpr ⟨shift, hshift_valid,
        Finset.mem_biUnion.mpr ⟨p, hp_range, Finset.mem_biUnion.mpr ⟨idx, hidx_act,
          Finset.mem_biUnion.mpr ⟨s, hs_mem, he⟩⟩⟩⟩⟩
    let T := alignFirstAxis u hu_norm
    have hdist_xy_lo : 26 * lam ≤ dist x y := by
      rw [mem_dCanonTile_iff hε0 hu_norm shift hlam] at hxC hyC
      have hx0 := hxC 0; have hy0 := hyC 0
      simp only [coordWidth_zero, coordShift_false hshift0, add_zero, mul_one,
        Function.update_self, Int.cast_add, Int.cast_natCast] at hx0 hy0
      have hs27 : (27 : ℝ) ≤ (s : ℝ) := by rcases hs with rfl | rfl <;> norm_num
      have hmul : ((idx 0 : ℝ) + 26) * lam ≤ ((idx 0 : ℝ) + (s : ℝ) - 1) * lam :=
        mul_le_mul_of_nonneg_right (by linarith) hlam.le
      linarith [alignFirstAxis_zero_sub_le_dist hu_norm x y, hx0.2, hy0.1]
    have hIH_lam : ∀ a' b', (multipartitePointGraph P).Adj a' b' → dist a' b' < 6 * lam →
        ∃ w : (dSpaceSpanner P ε).Walk a' b', walkWeight dist w ≤ (3 + ε) * dist a' b' :=
      fun a' b' hab' hlt => hIH a' b' hab' (by linarith)
    have hcross_dist : ∀ p₁ p₂, p₁ ∈ dTileNeighborhood d ε u shift lam idx →
        p₂ ∈ dTileNeighborhood d ε u shift lam idx' → dist p₁ p₂ ≤ (31 + ε) * lam := by
      intro p₁ p₂ hp₁ hp₂
      rw [mem_dTileNeighborhood_iff ε hu_norm shift hlam] at hp₁ hp₂
      have hs28 : (s : ℝ) ≤ 28 := by rcases hs with rfl | rfl <;> norm_num
      have h0 : |(T p₂) 0 - (T p₁) 0| ≤ 31 * lam := by
        have h1 := hp₁ 0; have h2 := hp₂ 0; dsimp [idx'] at h2
        simp only [coordWidth_zero, coordShift_false hshift0, add_zero, mul_one] at h1
        simp only [coordWidth_zero, coordShift_false hshift0, add_zero, mul_one,
          Function.update_self, Int.cast_add, Int.cast_natCast] at h2
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
        have hlo : ((idx 0 : ℝ) - 2) * lam ≤ ((idx 0 : ℝ) + (s : ℝ) - 2) * lam :=
          mul_le_mul_of_nonneg_right (by linarith) hlam.le
        have hhi : ((idx 0 : ℝ) + (s : ℝ) + 1) * lam ≤ ((idx 0 : ℝ) + 29) * lam :=
          mul_le_mul_of_nonneg_right (by linarith) hlam.le
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hm : ∀ m : Fin d, m ≠ 0 → |(T p₂) m - (T p₁) m| ≤ (3 * lam) * deltaD d ε := by
        intro m hm; have h1 := hp₁ m; have h2 := hp₂ m; dsimp [idx'] at h2
        rw [Function.update_of_ne hm, coordWidth_of_ne ε hm] at h2
        rw [coordWidth_of_ne ε hm] at h1; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hbox := dist_le_of_coord_bounds hε0 hu_norm (by positivity) (by positivity) h0 hm
      have hdiv : (3 * lam) ^ 2 * ε / (2 * (31 * lam)) ≤ ε * lam := by
        rw [show (3 * lam) ^ 2 * ε / (2 * (31 * lam)) = (9 / 62) * (ε * lam) by
          field_simp; ring]
        nlinarith
      linarith
    let N₁ := neighborhoodPts U ε u shift lam idx; let N₂ := neighborhoodPts U ε u shift lam idx'
    have hTpair : (tilePts U ε u shift lam idx).Nonempty ∧
        (tilePts U ε u shift lam idx').Nonempty := ⟨⟨x, hxT₁⟩, ⟨y, hyT₂⟩⟩
    have hN1 : N₁.Nonempty := hTpair.1.mono (tilePts_subset_neighborhoodPts U ε u shift lam idx)
    have hN2 : N₂.Nonempty := hTpair.2.mono (tilePts_subset_neighborhoodPts U ε u shift lam idx')
    let fX : EuclideanSpace ℝ (Fin d) → ℝ := fun q => (orientFrame u q) 0
    by_cases hmono1 : isMono P N₁ <;> by_cases hmono2 : isMono P N₂
    · let rStar := maxBy N₁ fX hN1; let bStar := minBy N₂ fX hN2
      have hrStar_mem : rStar ∈ N₁ := maxBy_mem N₁ fX hN1
      have hbStar_mem : bStar ∈ N₂ := minBy_mem N₂ fX hN2
      have hxN1 : x ∈ N₁ := tilePts_subset_neighborhoodPts U ε u shift lam idx hxT₁
      have hyN2 : y ∈ N₂ := tilePts_subset_neighborhoodPts U ε u shift lam idx' hyT₂
      have hcol_rb : colorOf P rStar ≠ colorOf P bStar := by
        rw [hmono1 rStar hrStar_mem x hxN1, hmono2 bStar hbStar_mem y hyN2]; exact hcol_ne
      have hedge_mem : ∀ e ∈ (tilePts U ε u shift lam idx).image (fun r => s(r, bStar)) ∪
          (tilePts U ε u shift lam idx').image (fun b => s(rStar, b)) ∪ {s(rStar, bStar)},
          e ∈ dPairEdges P ε u shift p idx s := fun e he => Finset.mem_union_left _
        (by dsimp [pairType1Edges]; rw [dite_eq_left hTpair, ite_eq_left ⟨hmono1, hmono2⟩,
          ite_eq_right hcol_rb]; exact he)
      have hadj1 : (dSpaceSpanner P ε).Adj x bStar := hadj_of_mem (hedge_mem _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxT₁))))
      have hadj2 : (dSpaceSpanner P ε).Adj bStar rStar := by
        rw [Sym2.eq_swap] at *
        exact hadj_of_mem (hedge_mem _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
      have hadj3 : (dSpaceSpanner P ε).Adj rStar y := hadj_of_mem (hedge_mem _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyT₂))))
      have hx_le_r : (T x) 0 ≤ (T rStar) 0 := by
        simpa [fX, orientFrame_of_norm_eq_one hu_norm, T, rStar] using le_maxBy N₁ fX hN1 hxN1
      have hb_le_y : (T bStar) 0 ≤ (T y) 0 := by
        simpa [fX, orientFrame_of_norm_eq_one hu_norm, T, bStar] using minBy_le N₂ fX hN2 hyN2
      obtain ⟨_, hrStarN⟩ :=
        mem_dTileNeighborhood_of_mem_neighborhoodPts hε0 hu_norm hlam hrStar_mem
      obtain ⟨_, hbStarN⟩ :=
        mem_dTileNeighborhood_of_mem_neighborhoodPts hε0 hu_norm hlam hbStar_mem
      obtain ⟨_, hxN⟩ := mem_dTileNeighborhood_of_mem_neighborhoodPts hε0 hu_norm hlam hxN1
      obtain ⟨_, hyN⟩ := mem_dTileNeighborhood_of_mem_neighborhoodPts hε0 hu_norm hlam hyN2
      have hr_lt_b : 24 * lam ≤ (T bStar) 0 - (T rStar) 0 := by
        rw [mem_dTileNeighborhood_iff ε hu_norm shift hlam] at hrStarN hbStarN
        have hr0 := (hrStarN 0).2; have hb0 := (hbStarN 0).1; dsimp [idx'] at hb0
        simp only [coordWidth_zero, coordShift_false hshift0, add_zero, mul_one] at hr0
        simp only [coordWidth_zero, coordShift_false hshift0, add_zero, mul_one,
          Function.update_self, Int.cast_add, Int.cast_natCast] at hb0
        have hs27 : (27 : ℝ) ≤ (s : ℝ) := by rcases hs with rfl | rfl <;> norm_num
        have hmul : ((idx 0 : ℝ) + 25) * lam ≤ ((idx 0 : ℝ) + (s : ℝ) - 2) * lam :=
          mul_le_mul_of_nonneg_right (by linarith) hlam.le
        linarith
      have hd1 := dist_le_of_long_neighborhood hε0 hu_norm shift hlam idx s
        (Or.inl hxN) (Or.inr hbStarN) (by linarith)
      have hd2 := dist_le_of_long_neighborhood hε0 hu_norm shift hlam idx s
        (Or.inl hrStarN) (Or.inr hbStarN) hr_lt_b
      have hd3 := dist_le_of_long_neighborhood hε0 hu_norm shift hlam idx s
        (Or.inl hrStarN) (Or.inr hyN) (by linarith)
      rw [dist_comm rStar bStar] at hd2
      refine ⟨SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2
        (SimpleGraph.Walk.cons hadj3 .nil)), ?_⟩
      simp only [walkWeight_cons, walkWeight_nil, add_zero]
      have hdx_xy : (T y) 0 - (T x) 0 ≤ dist x y := alignFirstAxis_zero_sub_le_dist hu_norm x y
      nlinarith
    · let r₀ := maxBy (tilePts U ε u shift lam idx) fX hTpair.1
      have hN2' := exists_ne_color_of_not_isMono hmono2 (colorOf P r₀)
      let vStar := minBy (N₂.filter fun z => colorOf P z ≠ colorOf P r₀) fX hN2'
      have hvStar_N2 : vStar ∈ N₂ := (Finset.mem_filter.mp (minBy_mem _ fX hN2')).1
      have hadj1 : (dSpaceSpanner P ε).Adj x vStar := by
        refine hadj_of_mem (Finset.mem_union_left _ ?_); dsimp [pairType1Edges]
        rw [dite_eq_left hTpair, ite_eq_right (fun h => hmono2 h.2),
          dite_eq_left ⟨hmono1, hmono2⟩]
        exact Finset.mem_image_of_mem _ hxT₁
      obtain ⟨_, hxT⟩ := mem_dCanonTile_of_mem_tilePts hxT₁
      obtain ⟨_, hvStarN⟩ :=
        mem_dTileNeighborhood_of_mem_neighborhoodPts hε0 hu_norm hlam hvStar_N2
      have hdist1 : dist x vStar ≤ (31 + ε) * lam := hcross_dist x vStar
        (dTile_subset_dTileNeighborhood d ε u shift lam idx
          (dCanonTile_subset_dTile hε0 hu_norm shift hlam idx hxT)) hvStarN
      obtain ⟨w₂, hw₂⟩ := walk_tile_to_neighborhood hdisj hε0 hε1 hu_norm hlam hyT₂
        hvStar_N2 hmono2 hIH_lam
      refine ⟨SimpleGraph.Walk.cons hadj1 w₂.reverse, ?_⟩
      rw [walkWeight_cons, walkWeight_reverse _ dist_comm]
      have : 0 ≤ (3 + ε) * ((2 + ε) * lam) := by positivity
      linarith [stretch_case23_alg hε0 hε1 hlam hdist_xy_lo]
    · let b₀ := minBy (tilePts U ε u shift lam idx') fX hTpair.2
      have hN1' := exists_ne_color_of_not_isMono hmono1 (colorOf P b₀)
      let uStar := maxBy (N₁.filter fun z => colorOf P z ≠ colorOf P b₀) fX hN1'
      have huStar_N1 : uStar ∈ N₁ := (Finset.mem_filter.mp (maxBy_mem _ fX hN1')).1
      have hadj2 : (dSpaceSpanner P ε).Adj uStar y := by
        refine hadj_of_mem (Finset.mem_union_left _ ?_); dsimp [pairType1Edges]
        rw [dite_eq_left hTpair, ite_eq_right (fun h => hmono1 h.1),
          dite_eq_right (fun h => hmono1 h.1), dite_eq_left ⟨hmono1, hmono2⟩]
        exact Finset.mem_image_of_mem _ hyT₂
      obtain ⟨_, hyT⟩ := mem_dCanonTile_of_mem_tilePts hyT₂
      obtain ⟨_, huStarN⟩ :=
        mem_dTileNeighborhood_of_mem_neighborhoodPts hε0 hu_norm hlam huStar_N1
      have hdist2 : dist uStar y ≤ (31 + ε) * lam := hcross_dist uStar y huStarN
        (dTile_subset_dTileNeighborhood d ε u shift lam idx'
          (dCanonTile_subset_dTile hε0 hu_norm shift hlam idx' hyT))
      obtain ⟨w₁, hw₁⟩ := walk_tile_to_neighborhood hdisj hε0 hε1 hu_norm hlam hxT₁
        huStar_N1 hmono1 hIH_lam
      refine ⟨w₁.append (SimpleGraph.Walk.cons hadj2 .nil), ?_⟩
      rw [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero]
      have : 0 ≤ (3 + ε) * ((2 + ε) * lam) := by positivity
      linarith [stretch_case23_alg hε0 hε1 hlam hdist_xy_lo]
    · let r₁ := maxBy N₁ fX hN1; have hr₁_N1 : r₁ ∈ N₁ := maxBy_mem N₁ fX hN1
      have hN1' := exists_ne_color_of_not_isMono hmono1 (colorOf P r₁)
      let b₁ := maxBy (N₁.filter fun z => colorOf P z ≠ colorOf P r₁) fX hN1'
      have hb₁_mem := Finset.mem_filter.mp (maxBy_mem _ fX hN1')
      have hN2a := exists_ne_color_of_not_isMono hmono2 (colorOf P r₁)
      have hN2b := exists_ne_color_of_not_isMono hmono2 (colorOf P b₁)
      let u₂ := minBy (N₂.filter fun z => colorOf P z ≠ colorOf P r₁) fX hN2a
      let v₂ := minBy (N₂.filter fun z => colorOf P z ≠ colorOf P b₁) fX hN2b
      have hu₂_N2 : u₂ ∈ N₂ := (Finset.mem_filter.mp (minBy_mem _ fX hN2a)).1
      have hv₂_N2 : v₂ ∈ N₂ := (Finset.mem_filter.mp (minBy_mem _ fX hN2b)).1
      have hedge_mem : ∀ e ∈ ({s(r₁, u₂), s(b₁, v₂)} : Finset (Sym2 (EuclideanSpace ℝ (Fin d)))),
          e ∈ dPairEdges P ε u shift p idx s := fun e he => Finset.mem_union_right _
        (by
          dsimp [pairType2Edges]; rw [dite_eq_left hTpair, dite_eq_left ⟨hmono1, hmono2⟩]
          exact he)
      have hbridge : ∃ x₁ ∈ N₁, ∃ y₂ ∈ N₂,
          colorOf P x₁ ≠ colorOf P x ∧ (dSpaceSpanner P ε).Adj x₁ y₂ := by
        by_cases hxr : colorOf P r₁ = colorOf P x
        · exact ⟨b₁, hb₁_mem.1, v₂, hv₂_N2, by rw [← hxr]; exact hb₁_mem.2,
            hadj_of_mem (hedge_mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
        · exact ⟨r₁, hr₁_N1, u₂, hu₂_N2, hxr,
            hadj_of_mem (hedge_mem _ (Finset.mem_insert_self _ _))⟩
      obtain ⟨x₁, hx₁N1, y₂, hy₂N2, hx₁_col, hadj_bridge⟩ := hbridge
      obtain ⟨hx₁U, hx₁N⟩ := mem_dTileNeighborhood_of_mem_neighborhoodPts hε0 hu_norm hlam hx₁N1
      obtain ⟨_, hy₂N⟩ := mem_dTileNeighborhood_of_mem_neighborhoodPts hε0 hu_norm hlam hy₂N2
      obtain ⟨_, hxT⟩ := mem_dCanonTile_of_mem_tilePts hxT₁
      have hdist_xx1 : dist x x₁ ≤ (2 + ε) * lam := dist_le_of_tile_neighborhood hε0 hu_norm shift
        hlam idx (dCanonTile_subset_dTile hε0 hu_norm shift hlam idx hxT) hx₁N
      obtain ⟨w₁, hw₁⟩ := hIH_lam x x₁ (adj_of_colorOf_ne hdisj hxU hx₁U hx₁_col.symm)
        (by nlinarith)
      have hdist_bridge : dist x₁ y₂ ≤ (31 + ε) * lam := hcross_dist x₁ y₂ hx₁N hy₂N
      obtain ⟨w₂, hw₂⟩ := walk_tile_to_neighborhood hdisj hε0 hε1 hu_norm hlam hyT₂ hy₂N2 hmono2
        hIH_lam
      refine ⟨w₁.append (SimpleGraph.Walk.cons hadj_bridge w₂.reverse), ?_⟩
      rw [walkWeight_append, walkWeight_cons, walkWeight_reverse _ dist_comm]
      have hmul1 : (3 + ε) * dist x x₁ ≤ (3 + ε) * ((2 + ε) * lam) :=
        mul_le_mul_of_nonneg_left hdist_xx1 (by linarith)
      linarith [stretch_case23_alg hε0 hε1 hlam hdist_xy_lo]

end Papers.arxiv_2607_10062

end
