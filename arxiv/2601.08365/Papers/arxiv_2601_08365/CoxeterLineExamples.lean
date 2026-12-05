module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, Zander Karaganis,
   "Impacted Buildings for GL(2)", arXiv:2601.08365v1, https://arxiv.org/abs/2601.08365. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08365.ImpactedBuildingGenFun

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Coxeter Line Apartment and Explicit Generating Function Examples

This module formalizes Examples 1 and 2 from Section 2 of Malors Espinosa and Zander Karaganis,
*Impacted Buildings for $\mathrm{GL}(2)$* (`arXiv:2601.08365v1`), on the integer line apartment of
type $\widetilde{A}_1$ (`coxeterLineGraph`) under standard Lean axioms:

1. **The Coxeter line tree** (`coxeterLineGraph`, `instLocallyFiniteCoxeterLineGraph`,
   `isRegularOfDegree_coxeterLineGraph`, `isTree_coxeterLineGraph`, `dist_coxeterLineGraph`,
   `dist_coxeterLineGraph_natCast`, `exists_two_adj_coxeterLineGraph`).
2. **Single-vertex and single-chamber impacted buildings** (`coxeterSingleVertexBuilding`,
   `coxeterSingleVertexWayOut`, `coxeterSingleChamberBuilding`, `coxeterSingleChamberWayOut`).
3. **Explicit formulas of Examples 1 and 2** (`coxeterSingleVertex_layerWalkCoeff`,
   `coxeterSingleVertex_layerGeoGenFun_zero`, `coxeterSingleVertex_layerGeoGenFun_of_pos`,
   `coxeterSingleVertex_one_sub_X_sq_mul_layerGenFun_zero`,
   `coxeterSingleVertex_one_sub_X_sq_mul_layerGenFun_of_pos`,
   `coxeterSingleVertex_basinGeoGenFun`, `coxeterSingleVertex_one_sub_X_mul_basinGeoGenFun`,
   `coxeterSingleVertex_one_sub_X_mul_one_sub_X_sq_mul_basinGenFun`,
   `coxeterSingleChamber_basinGeoGenFun`, `coxeterSingleChamber_one_sub_X_mul_basinGenFun`).

## Source correspondence

Corresponds to Examples `\label{ex: unram and ram basins}` and
`\label{ex: rationality and basin zetas}` of Section 2 of `arXiv:2601.08365v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_08365

open SimpleGraph

section CoxeterExamples

/-- The Coxeter complex of type $\widetilde{A}_1$, modeled as the bi-infinite integer line graph
on `ℤ` with consecutive integers adjacent. -/
def coxeterLineGraph : SimpleGraph ℤ where
  Adj i j := (i - j).natAbs = 1
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp, grind =] theorem coxeterLineGraph_adj {i j : ℤ} :
    coxeterLineGraph.Adj i j ↔ (i - j).natAbs = 1 := by rfl

/-- `coxeterLineGraph` is locally finite, with neighbor set `{i - 1, i + 1}` at every
`i : ℤ`. -/
noncomputable instance instLocallyFiniteCoxeterLineGraph : coxeterLineGraph.LocallyFinite :=
  fun i ↦ Fintype.ofFinset ({i - 1, i + 1} : Finset ℤ) fun j ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_neighborSet, coxeterLineGraph_adj]
    omega

/-- `coxeterLineGraph` is regular of degree `2`. -/
theorem isRegularOfDegree_coxeterLineGraph : coxeterLineGraph.IsRegularOfDegree 2 := fun i ↦ by
  have hfin : coxeterLineGraph.neighborFinset i = ({i - 1, i + 1} : Finset ℤ) := by
    ext j
    simp only [mem_neighborFinset, coxeterLineGraph_adj, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← card_neighborFinset_eq_degree, hfin, Finset.card_pair (by omega)]

private def coxeterWalkAdd (i : ℤ) : (k : ℕ) → coxeterLineGraph.Walk i (i + k)
  | 0 => Walk.nil.copy rfl (by omega)
  | k + 1 => (coxeterWalkAdd i k).concat <| by rw [coxeterLineGraph_adj]; omega
private lemma coxeterWalkAdd_length (i : ℤ) (k : ℕ) : (coxeterWalkAdd i k).length = k := by
  induction k with
  | zero => simp [coxeterWalkAdd]
  | succ k ih => simp [coxeterWalkAdd, ih]
private lemma exists_coxeterWalk_length (i j : ℤ) :
    ∃ w : coxeterLineGraph.Walk i j, w.length = (i - j).natAbs := by
  rcases le_total i j with hij | hji
  · exact ⟨(coxeterWalkAdd i (j - i).natAbs).copy rfl (by omega),
      by rw [Walk.length_copy, coxeterWalkAdd_length]; omega⟩
  · exact ⟨((coxeterWalkAdd j (i - j).natAbs).copy rfl (by omega)).reverse,
      by rw [Walk.length_reverse, Walk.length_copy, coxeterWalkAdd_length]⟩
private lemma natAbs_sub_le_coxeterWalk_length {i j : ℤ} (w : coxeterLineGraph.Walk i j) :
    (i - j).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | @cons _ _ _ hadj _ _ => rw [coxeterLineGraph_adj] at hadj; rw [Walk.length_cons]; omega

/-- The Coxeter line graph on `ℤ` is a tree. -/
theorem isTree_coxeterLineGraph : coxeterLineGraph.IsTree where
  connected := ⟨fun i j ↦ let ⟨w, _⟩ := exists_coxeterWalk_length i j; ⟨w⟩⟩
  isAcyclic := isAcyclic_of_forall_adj_le_eq (id : ℤ → ℤ) fun _ _ _ huv hvw huv_le hvw_le ↦ by
    rw [coxeterLineGraph_adj] at huv hvw; simp only [id_eq] at huv_le hvw_le; omega

/-- Graph distance in `coxeterLineGraph` equals integer absolute difference `(i - j).natAbs`. -/
@[simp, grind =] theorem dist_coxeterLineGraph (i j : ℤ) :
    coxeterLineGraph.dist i j = (i - j).natAbs := by
  obtain ⟨w₁, hw₁⟩ := exists_coxeterWalk_length i j
  obtain ⟨w₂, hw₂⟩ := isTree_coxeterLineGraph.connected.exists_walk_length_eq_dist i j
  have hle₁ : coxeterLineGraph.dist i j ≤ (i - j).natAbs := hw₁ ▸ dist_le w₁
  have hle₂ : (i - j).natAbs ≤ coxeterLineGraph.dist i j :=
    hw₂ ▸ natAbs_sub_le_coxeterWalk_length w₂
  omega

/-- Embedding `ℕ → ℤ` into `coxeterLineGraph` is isometric. -/
theorem dist_coxeterLineGraph_natCast (i j : ℕ) :
    coxeterLineGraph.dist (i : ℤ) (j : ℤ) = Nat.dist i j := by
  rw [dist_coxeterLineGraph]
  rcases le_total i j with hij | hji
  · rw [Nat.dist_eq_sub_of_le hij]; omega
  · rw [Nat.dist_eq_sub_of_le_right hji]; omega

/-- Every vertex `i : ℤ` in `coxeterLineGraph` has the two distinct neighbors `i - 1` and
`i + 1`. -/
theorem exists_two_adj_coxeterLineGraph (i : ℤ) :
    ∃ u w : ℤ, u ≠ w ∧ coxeterLineGraph.Adj i u ∧ coxeterLineGraph.Adj i w :=
  ⟨i - 1, i + 1, by omega, by rw [coxeterLineGraph_adj]; omega,
    by rw [coxeterLineGraph_adj]; omega⟩

/-- **Example 1, single-vertex impacted building**:
the Coxeter complex `coxeterLineGraph` impacted by `{0}`. -/
def coxeterSingleVertexBuilding : ImpactedBuilding coxeterLineGraph where
  isTree := isTree_coxeterLineGraph
  exists_two_adj := exists_two_adj_coxeterLineGraph
  basin := {0}
  basin_connected := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
    simp only [Set.mem_singleton_iff] at ha hb; subst ha hb; exact .rfl⟩

@[simp, grind =] theorem coxeterSingleVertexBuilding_basin :
    coxeterSingleVertexBuilding.basin = {0} := by rfl

/-- Standard way out `n ↦ (n : ℤ)` for `coxeterSingleVertexBuilding`. -/
def coxeterSingleVertexWayOut : coxeterSingleVertexBuilding.WayOut :=
  ImpactedBuilding.WayOut.ofRay coxeterSingleVertexBuilding (fun n : ℕ ↦ (n : ℤ))
    dist_coxeterLineGraph_natCast (by simp) (by simp)

@[simp, grind =] theorem coxeterSingleVertexWayOut_vertex (n : ℕ) :
    coxeterSingleVertexWayOut.vertex n = (n : ℤ) := by
  simp only [coxeterSingleVertexWayOut, ImpactedBuilding.WayOut.ofRay_vertex]

/-- **Example 1, single-chamber impacted building**:
the Coxeter complex `coxeterLineGraph` impacted by the chamber `{-1, 0}`. -/
def coxeterSingleChamberBuilding : ImpactedBuilding coxeterLineGraph where
  isTree := isTree_coxeterLineGraph
  exists_two_adj := exists_two_adj_coxeterLineGraph
  basin := {-1, 0}
  basin_connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨0, by simp⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Adj.reachable (show coxeterLineGraph.Adj 0 (-1) by simp)
    · exact .rfl

@[simp, grind =] theorem coxeterSingleChamberBuilding_basin :
    coxeterSingleChamberBuilding.basin = {-1, 0} := by rfl

/-- Standard way out `n ↦ (n : ℤ)` for `coxeterSingleChamberBuilding`. -/
def coxeterSingleChamberWayOut : coxeterSingleChamberBuilding.WayOut :=
  ImpactedBuilding.WayOut.ofRay coxeterSingleChamberBuilding (fun n : ℕ ↦ (n : ℤ))
    dist_coxeterLineGraph_natCast (by simp) (by simp)

@[simp, grind =] theorem coxeterSingleChamberWayOut_vertex (n : ℕ) :
    coxeterSingleChamberWayOut.vertex n = (n : ℤ) := by
  simp only [coxeterSingleChamberWayOut, ImpactedBuilding.WayOut.ofRay_vertex]

@[simp, grind =] theorem coxeterSingleVertex_basinProj (x : ℤ) :
    coxeterSingleVertexBuilding.basinProj x = 0 := by
  have hm := coxeterSingleVertexBuilding.basinProj_mem x
  rwa [coxeterSingleVertexBuilding_basin, Set.mem_singleton_iff] at hm
@[simp, grind =] theorem coxeterSingleVertex_height (x : ℤ) :
    coxeterSingleVertexBuilding.height x = x.natAbs := by
  rw [coxeterSingleVertexBuilding.height_eq_dist_basinProj, coxeterSingleVertex_basinProj,
    dist_coxeterLineGraph, sub_zero]

private lemma coxeterSingleVertex_layer_of_pos {n : ℕ} (hn : 1 ≤ n) :
    coxeterSingleVertexBuilding.layer n = {(n : ℤ), -(n : ℤ)} := by
  ext x
  simp only [coxeterSingleVertexBuilding.mem_layer_iff_height_eq, coxeterSingleVertex_height,
    Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private lemma coxeterSingleVertex_layerGeoCoeff_of_pos {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    coxeterSingleVertexBuilding.layerGeoCoeff d (n : ℤ) =
      if d = 0 then 1 else if d = 2 * n then 1 else 0 := by
  have hlayer : coxeterSingleVertexBuilding.layer
      (coxeterSingleVertexBuilding.height (n : ℤ)) = {(n : ℤ), -(n : ℤ)} := by
    simpa using coxeterSingleVertex_layer_of_pos hn
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · simp only [hd0, ↓reduceIte]
    split_ifs with hd2n
    · subst hd2n
      have hset : coxeterSingleVertexBuilding.layerGeoSet (2 * n) (n : ℤ) = {-(n : ℤ)} := by
        ext x
        simp only [ImpactedBuilding.mem_layerGeoSet_iff, hlayer, Set.mem_insert_iff,
          Set.mem_singleton_iff, dist_coxeterLineGraph]
        refine ⟨?_, fun h ↦ h ▸ ⟨.inr rfl, by omega⟩⟩
        rintro ⟨rfl | rfl, _⟩ <;> [omega; rfl]
      simp [ImpactedBuilding.layerGeoCoeff_def, hset]
    · have hemp : coxeterSingleVertexBuilding.layerGeoSet d (n : ℤ) = ∅ := by
        ext x
        simp only [ImpactedBuilding.mem_layerGeoSet_iff, hlayer, Set.mem_insert_iff,
          Set.mem_singleton_iff, dist_coxeterLineGraph, Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, _⟩ <;> omega
      simp [ImpactedBuilding.layerGeoCoeff_def, hemp]

/-- **Example 1, explicit layer walk coefficients**:
for `1 ≤ n`, $r(d, \mathcal{O}_n)$ equals `0` if `d` is odd, `1` if `d` is even and `d < 2 * n`,
and `2` if `d` is even and `2 * n ≤ d`. -/
theorem coxeterSingleVertex_layerWalkCoeff {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    coxeterSingleVertexBuilding.layerWalkCoeff d (n : ℤ) =
      if d % 2 = 1 then 0 else if d < 2 * n then 1 else 2 := by
  induction d using Nat.twoStepInduction with
  | zero => simp; omega
  | one =>
    rw [coxeterSingleVertexBuilding.layerWalkCoeff_one,
      coxeterSingleVertex_layerGeoCoeff_of_pos hn]
    split_ifs <;> omega
  | more d ih₀ ih₁ =>
    rw [coxeterSingleVertexBuilding.layerWalkCoeff_add_two, ih₀,
      coxeterSingleVertex_layerGeoCoeff_of_pos hn, Nat.add_mod_right]
    clear ih₀ ih₁
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    by_cases hodd : d % 2 = 1
    · simp only [hodd, ↓reduceIte]; split_ifs <;> omega
    · simp only [hodd, ↓reduceIte]; split_ifs <;> omega

/-- **Example 1, geodesic layer generating function at `0`**:
$\widetilde{\zeta}_{\mathcal{O}_0}(X) = 1$. -/
theorem coxeterSingleVertex_layerGeoGenFun_zero :
    coxeterSingleVertexBuilding.layerGeoGenFun (0 : ℤ) = 1 := by
  ext d; rw [coxeterSingleVertexBuilding.coeff_layerGeoGenFun, PowerSeries.coeff_one]
  split_ifs with hd
  · subst hd; simp
  · have hemp : coxeterSingleVertexBuilding.layerGeoSet d (0 : ℤ) = ∅ := by
      ext x
      rw [ImpactedBuilding.mem_layerGeoSet_iff, coxeterSingleVertex_height, Int.natAbs_zero,
        ImpactedBuilding.layer_zero, coxeterSingleVertexBuilding_basin, Set.mem_singleton_iff,
        dist_coxeterLineGraph]
      simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨rfl, _⟩; omega
    simp [ImpactedBuilding.layerGeoCoeff_def, hemp]

/-- **Examples 1 & 2, geodesic layer generating function for `1 ≤ n`**:
$\widetilde{\zeta}_{\mathcal{O}_n}(X) = 1 + X^{2n}$. -/
theorem coxeterSingleVertex_layerGeoGenFun_of_pos {n : ℕ} (hn : 1 ≤ n) :
    coxeterSingleVertexBuilding.layerGeoGenFun (n : ℤ) = 1 + PowerSeries.X ^ (2 * n) := by
  ext d
  rw [coxeterSingleVertexBuilding.coeff_layerGeoGenFun,
    coxeterSingleVertex_layerGeoCoeff_of_pos hn, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow]
  rcases eq_or_ne d 0 with rfl | hd0
  · have h2n : (0 : ℕ) ≠ 2 * n := by omega
    simp [h2n]
  · simp only [hd0, ↓reduceIte, zero_add]; split_ifs <;> norm_num

/-- **Example 1, walk layer generating function at `0`**:
$(1 - X^2) \zeta_{\mathcal{O}_0}(X) = 1$. -/
theorem coxeterSingleVertex_one_sub_X_sq_mul_layerGenFun_zero :
    (1 - PowerSeries.X ^ 2) * coxeterSingleVertexBuilding.layerGenFun (0 : ℤ) = 1 := by
  rw [coxeterSingleVertexBuilding.one_sub_X_sq_mul_layerGenFun,
    coxeterSingleVertex_layerGeoGenFun_zero]

/-- **Examples 1 & 2, walk layer generating function for `1 ≤ n`**:
$(1 - X^2) \zeta_{\mathcal{O}_n}(X) = 1 + X^{2n}$. -/
theorem coxeterSingleVertex_one_sub_X_sq_mul_layerGenFun_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (1 - PowerSeries.X ^ 2) * coxeterSingleVertexBuilding.layerGenFun (n : ℤ) =
      1 + PowerSeries.X ^ (2 * n) := by
  rw [coxeterSingleVertexBuilding.one_sub_X_sq_mul_layerGenFun,
    coxeterSingleVertex_layerGeoGenFun_of_pos hn]

private lemma basinGeoGenFun_of_interval (B : ImpactedBuilding coxeterLineGraph) {n M : ℕ}
    (hh : B.height (n : ℤ) = n)
    (hint : ∀ x : ℤ, x ∈ B.basinAt n ↔ (n : ℤ) - (M : ℤ) ≤ x ∧ x ≤ (n : ℤ)) :
    B.basinGeoGenFun (n : ℤ) = ∑ d ∈ Finset.range (M + 1), PowerSeries.X ^ d := by
  ext d; rw [B.coeff_basinGeoGenFun, map_sum]; simp only [PowerSeries.coeff_X_pow]
  rcases le_or_gt d M with hle | hgt
  · have hset : B.basinGeoSet d (n : ℤ) = {(n : ℤ) - (d : ℤ)} := by
      ext x; simp only [ImpactedBuilding.mem_basinGeoSet_iff, hh, hint, dist_coxeterLineGraph,
        Set.mem_singleton_iff]; omega
    have hsum : (∑ x ∈ Finset.range (M + 1), if d = x then (1 : ℚ) else 0) = 1 := by
      simp [Finset.sum_ite_eq, show d < M + 1 by omega]
    simp [ImpactedBuilding.basinGeoCoeff_def, hset, hsum]
  · have hemp : B.basinGeoSet d (n : ℤ) = ∅ := by
      ext x; simp only [ImpactedBuilding.mem_basinGeoSet_iff, hh, hint, dist_coxeterLineGraph,
        Set.mem_empty_iff_false, iff_false]; omega
    have hsum : (∑ x ∈ Finset.range (M + 1), if d = x then (1 : ℚ) else 0) = 0 := by
      simp [Finset.sum_ite_eq, show ¬(d < M + 1) by omega]
    simp [ImpactedBuilding.basinGeoCoeff_def, hemp, hsum]

/-- **Example 2, single-vertex geodesic basin
generating function**:
$\widetilde{\zeta}_{\mathcal{O}_n}^{\mathscr{P}}(X) = \sum_{d=0}^{2n} X^d$. -/
theorem coxeterSingleVertex_basinGeoGenFun (n : ℕ) :
    coxeterSingleVertexBuilding.basinGeoGenFun (n : ℤ) =
      ∑ d ∈ Finset.range (2 * n + 1), PowerSeries.X ^ d := by
  refine basinGeoGenFun_of_interval coxeterSingleVertexBuilding (by simp) fun x ↦ ?_
  rw [coxeterSingleVertexBuilding.mem_basinAt_iff_height_le, coxeterSingleVertex_height]; omega

private lemma one_sub_X_mul_sum_range (m : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℚ)) * ∑ d ∈ Finset.range (m + 1), PowerSeries.X ^ d =
      1 - PowerSeries.X ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- **Example 2, single-vertex geodesic basin
rational form**: $(1 - X) \widetilde{\zeta}_{\mathcal{O}_n}^{\mathscr{P}}(X) = 1 - X^{2n+1}$. -/
theorem coxeterSingleVertex_one_sub_X_mul_basinGeoGenFun (n : ℕ) :
    (1 - PowerSeries.X) * coxeterSingleVertexBuilding.basinGeoGenFun (n : ℤ) =
      1 - PowerSeries.X ^ (2 * n + 1) := by
  rw [coxeterSingleVertex_basinGeoGenFun, one_sub_X_mul_sum_range]

/-- **Example 2, single-vertex walk basin rational
form**: $(1 - X)(1 - X^2) \zeta_{\mathcal{O}_n}^{\mathscr{P}}(X) = 1 - X^{2n+1}$. -/
theorem coxeterSingleVertex_one_sub_X_mul_one_sub_X_sq_mul_basinGenFun (n : ℕ) :
    (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
        coxeterSingleVertexBuilding.basinGenFun (n : ℤ) =
      1 - PowerSeries.X ^ (2 * n + 1) := by
  rw [mul_assoc, coxeterSingleVertexBuilding.one_sub_X_sq_mul_basinGenFun,
    coxeterSingleVertex_one_sub_X_mul_basinGeoGenFun]

/-- **Example 2, single-chamber geodesic basin
generating function**:
$\widetilde{\zeta}_{\mathcal{O}_n}^{\mathscr{P}}(X) = \sum_{d=0}^{2n+1} X^d$. -/
theorem coxeterSingleChamber_basinGeoGenFun (n : ℕ) :
    coxeterSingleChamberBuilding.basinGeoGenFun (n : ℤ) =
      ∑ d ∈ Finset.range (2 * n + 2), PowerSeries.X ^ d := by
  refine basinGeoGenFun_of_interval coxeterSingleChamberBuilding (M := 2 * n + 1)
    (by simpa using coxeterSingleChamberWayOut.height_vertex n) fun x ↦ ?_
  rw [coxeterSingleChamberBuilding.mem_basinAt_iff_exists_dist_le]
  simp only [coxeterSingleChamberBuilding_basin, Set.mem_insert_iff, Set.mem_singleton_iff,
    dist_coxeterLineGraph]
  refine ⟨?_, fun ⟨_, _⟩ ↦ ?_⟩
  · rintro ⟨_, rfl | rfl, _⟩ <;> omega
  · rcases lt_or_ge x 0 with _ | _
    · exact ⟨-1, .inl rfl, by omega⟩
    · exact ⟨0, .inr rfl, by omega⟩

private lemma sum_range_even_succ_eq_one_add_X_mul (n : ℕ) :
    ∑ d ∈ Finset.range (2 * n + 2), (PowerSeries.X : PowerSeries ℚ) ^ d =
      (1 + PowerSeries.X) * ∑ k ∈ Finset.range (n + 1), PowerSeries.X ^ (2 * k) := by
  induction n with
  | zero => simp [Finset.sum_range_succ]
  | succ n ih =>
    have h2 : 2 * (n + 1) + 2 = (2 * n + 2) + 2 := by omega
    have hp : (PowerSeries.X : PowerSeries ℚ) ^ (2 * n + 2) + PowerSeries.X ^ (2 * n + 2 + 1) =
        (1 + PowerSeries.X) * PowerSeries.X ^ (2 * (n + 1)) := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, hp, ih, ← mul_add,
      ← Finset.sum_range_succ (f := fun k ↦ (PowerSeries.X : PowerSeries ℚ) ^ (2 * k))]

/-- **Example 2, single-chamber walk basin rational
form**: $(1 - X) \zeta_{\mathcal{O}_n}^{\mathscr{P}}(X) = \sum_{k=0}^{n} X^{2k}$. -/
theorem coxeterSingleChamber_one_sub_X_mul_basinGenFun (n : ℕ) :
    (1 - PowerSeries.X) * coxeterSingleChamberBuilding.basinGenFun (n : ℤ) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.X ^ (2 * k) := by
  have hu : IsUnit (1 + (PowerSeries.X : PowerSeries ℚ)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  apply hu.mul_right_inj.mp
  have h1 : (1 + (PowerSeries.X : PowerSeries ℚ)) * (1 - PowerSeries.X) =
      1 - PowerSeries.X ^ 2 := by ring
  rw [← mul_assoc, h1, coxeterSingleChamberBuilding.one_sub_X_sq_mul_basinGenFun,
    coxeterSingleChamber_basinGeoGenFun, sum_range_even_succ_eq_one_add_X_mul]

end CoxeterExamples

end Papers.arxiv_2601_08365
